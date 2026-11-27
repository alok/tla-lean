import Std.Data.HashMap
import Tla.Syntax.Ast
import Tla.Core.Value
import Tla.Core.Fingerprint
import Tla.Core.StdModules
import Tla.Core.Env

/-!
# TLA+ Expression Evaluator & Action Successor Generator (`Tla.Core.Eval`)

Provides:
1. Full TLA+ expression evaluation (`evalExpr`, `evalStateExpr`, `evalTransitionExpr`,
   `evalConstExpr`) covering all operators, quantifiers, `CHOOSE`, set filter/map,
   functions (including recursive `f[x \in S] == ...`), `EXCEPT`/`@`, `LET`/`IN`,
   `CASE`, `IF`, `ENABLED`, `UNCHANGED`, `RECURSIVE`, `LAMBDA`, higher-order operators,
   and `INSTANCE!Op`.
2. Action & initial-state successor generation (`evalInit`, `evalAction`, `evalNext`,
   `evalEnabled`) handling `x' = e`, `e = x'`, `x' \in S`, `x' \subseteq S`, `UNCHANGED`,
   disjunctions, `\E`, `\A`, `IF`/`CASE`/`LET`, deferred primed-variable conjuncts,
   and exact `ActionDisjunct` name & index tracking for `pstack/statechart` and traces.
-/

namespace Tla.Core

open Tla.Syntax
open TlaValue

/-! ### Closure, Local Scope & Evaluation Context -/

/-- A single generated next-state transition tagged with its top-level action disjunct. -/
structure ActionSuccessor where
  state      : Array TlaValue
  actionName : String
  actionIdx  : Nat
  deriving Repr, Inhabited

/-- Lightweight local lexical binding (stored in a `List` to avoid per-quantifier HashMap allocation). -/
inductive LocalBinding where
  | val (v : TlaValue)
  | op (name : String) (params : Array OpParam) (body : Expr) (isFuncDef : Bool)
       (captured : List (String × LocalBinding))
  | builtin (name : String) (arity : Nat)
  | inst (decl : InstanceDecl) (captured : List (String × LocalBinding))
  | thunk (expr : Expr) (captured : List (String × LocalBinding))
          (modScope : Option String) (substs : List (String × Expr))

/-- Reserved `.opVal` marker names for lazy functions and lazy filtered sets over infinite domains. -/
private def lazyFnMarker : String := "<lazyFn>"
private def lazyFilterMarker : String := "<lazyFilter>"

/-- Closure entry stored in `EvalState` for first-class `LAMBDA`, operator values, lazy functions,
    and lazy filtered sets over infinite domains. -/
inductive ClosureEntry where
  | lambda (params : Array Ident) (body : Expr) (captured : List (String × LocalBinding))
  | userOp (opDef : OpDef) (moduleScope : Option String) (substs : List (String × Expr))
  | localOp (params : Array OpParam) (body : Expr) (captured : List (String × LocalBinding))
  | stdOp (name : String) (arity : Nat)
  | lazyFn (fnName : Option String) (bounds : Array Bound) (body : Expr)
           (domVal : TlaValue) (captured : List (String × LocalBinding))
           (modScope : Option String) (substs : List (String × Expr))
           (excepts : Array (List TlaValue × TlaValue))
  | lazyFilter (bound : Bound) (pred : Expr) (baseVal : TlaValue)
               (captured : List (String × LocalBinding))
               (modScope : Option String) (substs : List (String × Expr))

/-- Mutable evaluation state threaded through expression evaluation. -/
structure EvalState where
  runtime  : TlcRuntime := {}
  closures : Array ClosureEntry := #[]
  deriving Inhabited

/-- Immutable lexical & state context passed down recursive evaluation. -/
structure EvalCtx where
  env         : EvalEnv
  curState    : Array (Option TlaValue)
  nextState   : Option (Array (Option TlaValue)) := none
  locals      : List (String × LocalBinding) := []
  exceptAt    : Option TlaValue := none
  primed      : Bool := false
  moduleScope : Option String := none
  substs      : List (String × Expr) := []
  depth       : Nat := 0
  maxDepth    : Nat := 512

private def lookupLocal (locals : List (String × LocalBinding)) (name : String) : Option LocalBinding :=
  match locals with
  | [] => none
  | (k, v) :: rest => if k == name then some v else lookupLocal rest name

private def lookupSubst (substs : List (String × Expr)) (name : String) : Option Expr :=
  match substs with
  | [] => none
  | (k, v) :: rest => if k == name then some v else lookupSubst rest name

/-- Special error tag indicating an unassigned state variable (used for deferred conjunct resolution). -/
private def unassignedMarker : String := "[UNASSIGNED_VAR]"

private def isUnassignedErr (e : TlaError) : Bool :=
  e.message.startsWith unassignedMarker

private def unassignedErr {α : Type} (varName : String) (isPrimed : Bool) : EvalM α :=
  let suf := if isPrimed then "'" else ""
  evalErr s!"{unassignedMarker} State variable {varName}{suf} is not yet assigned." .eval

/-- Bind a `BoundPattern` (`x` or `<<x, y>>`) against a value into `locals`. -/
private def bindPattern (pat : BoundPattern) (v : TlaValue) (locals : List (String × LocalBinding)) :
    EvalM (List (String × LocalBinding)) :=
  match pat with
  | .var name => .ok ((name, .val v) :: locals)
  | .tuple names => do
    let seq ← asSequence v
    if seq.size != names.size then
      return ← evalErr s!"Tuple pattern of arity {names.size} cannot match {formatValue v}" .typeError
    let mut loc := locals
    for i in [:names.size] do
      loc := (names[i]!, .val seq[i]!) :: loc
    return loc

/-- Register a closure in `EvalState` and return its `.opVal` handle. -/
private def registerClosure (name : String) (arity : Nat) (entry : ClosureEntry) (st : EvalState) :
    TlaValue × EvalState :=
  let id := st.closures.size
  (.opVal name arity id, { st with closures := st.closures.push entry })

/-- Look up a module-level `OpDef` respecting active `moduleScope` (for `INSTANCE`) and overrides. -/
private def resolveOpDef (ctx : EvalCtx) (name : String) : Option OpDef :=
  match ctx.moduleScope with
  | some modName =>
    let ov := ctx.env.moduleOpOverrides.getD (modName, name) (ctx.env.opOverrides.getD name name)
    match ctx.env.moduleOpDefs.get? (modName, ov) with
    | some od => some od
    | none => ctx.env.opDefs.get? ov
  | none =>
    let ov := ctx.env.opOverrides.getD name name
    ctx.env.opDefs.get? ov

/-- Look up a constant value respecting `moduleScope`. -/
private def resolveConstant (ctx : EvalCtx) (name : String) : Option TlaValue :=
  match ctx.moduleScope with
  | some modName =>
    match ctx.env.moduleConstants.get? (modName, name) with
    | some v => some v
    | none => ctx.env.constants.get? name
  | none => ctx.env.constants.get? name

/-- Map user-definable `BinaryOp` constructors to their TLA+ operator symbol names. -/
private def binaryOpSymbol : BinaryOp → Option String
  | .add => some "+"
  | .sub => some "-"
  | .mul => some "*"
  | .div => some "\\div"
  | .fdiv => some "/"
  | .mod => some "%"
  | .pow => some "^"
  | .range => some ".."
  | .lt => some "<"
  | .gt => some ">"
  | .le => some "<="
  | .ge => some ">="
  | .subset => some "\\subset"
  | .supseteq => some "\\supseteq"
  | .supset => some "\\supset"
  | .sqsubseteq => some "\\sqsubseteq"
  | .sqsupseteq => some "\\sqsupseteq"
  | .sqsubset => some "\\sqsubset"
  | .sqsupset => some "\\sqsupset"
  | .concat => some "\\o"
  | .mapTo => some ":>"
  | .fnMerge => some "@@"
  | .bagAdd => some "\\oplus"
  | .bagSub => some "\\ominus"
  | .custom s => some s
  | _ => none

/-- Map user-definable `UnaryOp` constructors to their TLA+ operator symbol names. -/
private def unaryOpSymbol : UnaryOp → Option String
  | .neg => some "-."
  | .transClosure => some "^+"
  | .reflTransClosure => some "^*"
  | .seqClosure => some "^#"
  | .custom s => some s
  | _ => none

/-- Check whether `sym` has an active user/local definition (distinct from standard builtins). -/
private def hasUserDefForSymbol (ctx : EvalCtx) (sym : String) : Bool :=
  match lookupLocal ctx.locals sym with
  | some (.op _ _ _ _ _) => true
  | some (.val (.opVal _ _ _)) => true
  | _ =>
    if ctx.env.opArgOverrides.contains sym then true
    else if (resolveOpDef ctx sym).isSome then true
    else false

/-- Check whether an argument expression in an action call may reference a state variable,
    a primed expression, a call-by-name thunk, or a 0-arity operator (requiring lazy call-by-name
    binding so primed/variable targets like `M!Jump(x, x')` and `Op(x) == UNCHANGED x` work). -/
private partial def exprMayNeedThunk (ctx : EvalCtx) (e : Expr) : Bool :=
  match e with
  | .intLit _ | .strLit _ | .boolLit _ | .decimalLit _ | .opRef _ => false
  | .unary .prime _ => true
  | .ident name =>
    match lookupLocal ctx.locals name with
    | some (.val _) => false
    | some (.thunk _ _ _ _) => true
    | some _ => true
    | none =>
      if ctx.env.varIndex.contains name then true
      else if (lookupSubst ctx.substs name).isSome then true
      else if (resolveConstant ctx name).isSome then false
      else if (stdConstant? name).isSome then false
      else true
  | .tuple elems => elems.any (exprMayNeedThunk ctx)
  | .unary _ arg => exprMayNeedThunk ctx arg
  | .binary _ l r => exprMayNeedThunk ctx l || exprMayNeedThunk ctx r
  | .conj xs _ | .disj xs _ | .product xs | .setEnum xs => xs.any (exprMayNeedThunk ctx)
  | .ite c t f => exprMayNeedThunk ctx c || exprMayNeedThunk ctx t || exprMayNeedThunk ctx f
  | .apply _ args => args.any (exprMayNeedThunk ctx)
  | .fnApply f args => exprMayNeedThunk ctx f || args.any (exprMayNeedThunk ctx)
  | .fieldAccess r _ => exprMayNeedThunk ctx r
  | .label _ _ b => exprMayNeedThunk ctx b
  | _ => true

/-- Convert a complete `Array TlaValue` state into `Array (Option TlaValue)`. -/
@[inline] def toOptState (s : Array TlaValue) : Array (Option TlaValue) :=
  s.map some

/-- Convert a complete `Array (Option TlaValue)` back to `Array TlaValue`, failing if any slot is `none`. -/
def finalizePartialState (env : EvalEnv) (partialSt : Array (Option TlaValue)) : EvalM (Array TlaValue) := do
  let mut out : Array TlaValue := Array.mkEmpty partialSt.size
  for i in [:partialSt.size] do
    match partialSt[i]! with
    | some v => out := out.push v
    | none =>
      let vn := env.varNames.getD i s!"#{i}"
      return ← evalErr s!"State variable '{vn}' was not assigned." .eval
  return out

/-! ### Core Expression Evaluator & Action Solver (Mutually Recursive for `ENABLED`) -/

mutual

  /-- Evaluate a TLA+ expression `e` under `ctx` and `st`. -/
  partial def evalExprCore (ctx : EvalCtx) (e : Expr) (st : EvalState) : EvalM (TlaValue × EvalState) := do
    if ctx.depth ≥ ctx.maxDepth then
      return ← evalErr "Maximum recursion depth exceeded during evaluation." .eval
    let maxSz := st.runtime.maxSetSize
    match e with
    | .intLit n => return (.int n, st)
    | .decimalLit txt =>
      evalErr s!"Decimal literal '{txt}' is not supported by TLC model checking." .unsupported
    | .strLit s => return (.str s, st)
    | .boolLit b => return (.bool b, st)
    | .exceptAt =>
      match ctx.exceptAt with
      | some v => return (v, st)
      | none => evalErr "'@' used outside of EXCEPT expression." .eval
    | .opRef op =>
      match lookupLocal ctx.locals op with
      | some (.op opName params body _ captured) =>
        return registerClosure opName params.size (.localOp params body captured) st
      | some (.val v@(.opVal _ _ _)) => return (v, st)
      | _ =>
        match resolveOpDef ctx op with
        | some od =>
          return registerClosure od.name od.params.size (.userOp od ctx.moduleScope ctx.substs) st
        | none =>
          let arity := (stdOpArity? op).getD 2
          return registerClosure op arity (.stdOp op arity) st
    | .lambda params body =>
      return registerClosure "<lambda>" params.size (.lambda params body ctx.locals) st
    | .label _ _ body =>
      evalExprCore ctx body st
    | .ident name =>
      evalIdent ctx name st
    | .apply op args =>
      evalApply ctx op args st
    | .unary op arg =>
      evalUnary ctx op arg st
    | .binary op lhs rhs =>
      evalBinary ctx op lhs rhs st
    | .conj items _ =>
      let mut curSt := st
      for item in items do
        let (v, st') ← evalExprCore ctx item curSt
        curSt := st'
        if !(← asBool v) then
          return (.bool false, curSt)
      return (.bool true, curSt)
    | .disj items _ =>
      let mut curSt := st
      for item in items do
        let (v, st') ← evalExprCore ctx item curSt
        curSt := st'
        if ← asBool v then
          return (.bool true, curSt)
      return (.bool false, curSt)
    | .product factors =>
      let mut curSt := st
      let mut vals : Array TlaValue := Array.mkEmpty factors.size
      for f in factors do
        let (v, st') ← evalExprCore ctx f curSt
        curSt := st'
        if !v.isSet then
          return ← evalErr s!"Operand of \\X is not a set: {formatValue v}" .typeError
        vals := vals.push v
      return (.lazySet (.product vals), curSt)
    | .ite cond thenBr elseBr =>
      let (cv, st1) ← evalExprCore ctx cond st
      if ← asBool cv then
        evalExprCore ctx thenBr st1
      else
        evalExprCore ctx elseBr st1
    | .caseExpr arms other =>
      let mut curSt := st
      for arm in arms do
        let (cv, st') ← evalExprCore ctx arm.cond curSt
        curSt := st'
        if ← asBool cv then
          return ← evalExprCore ctx arm.body curSt
      match other with
      | some otherBr => evalExprCore ctx otherBr curSt
      | none => evalErr "No CASE arm guard evaluated to TRUE and no OTHER clause present." .eval
    | .letIn defs body =>
      let ctx' := bindLetDecls ctx defs
      evalExprCore ctx' body st
    | .forallExpr bounds body =>
      evalQuant true ctx bounds 0 body st
    | .existsExpr bounds body =>
      evalQuant false ctx bounds 0 body st
    | .unboundedQuant isForall _ _ _ =>
      let q := if isForall then "\\A" else "\\E"
      evalErr s!"TLC cannot evaluate unbounded quantifier {q}." .unsupported
    | .choose pat domOpt body =>
      match domOpt with
      | none => evalErr "TLC cannot evaluate unbounded CHOOSE." .unsupported
      | some domExpr =>
        let (domVal, st1) ← evalExprCore ctx domExpr st
        let elems ← toSetArray domVal maxSz
        let mut curSt := st1
        for elem in elems do
          let loc' ← bindPattern pat elem ctx.locals
          let (res, st') ← evalExprCore { ctx with locals := loc' } body curSt
          curSt := st'
          if ← asBool res then
            return (elem, curSt)
        evalErr "CHOOSE failed: no element of domain satisfied the predicate." .eval
    | .setEnum elems =>
      let mut curSt := st
      let mut vals : Array TlaValue := Array.mkEmpty elems.size
      for el in elems do
        let (v, st') ← evalExprCore ctx el curSt
        curSt := st'
        vals := vals.push v
      return (mkSet vals, curSt)
    | .setFilter bound pred =>
      let (domVal, st1) ← evalExprCore ctx bound.domain st
      match domVal with
      | .opVal name _ _ =>
        if name == lazyFilterMarker then
          return registerClosure lazyFilterMarker 0
            (.lazyFilter bound pred domVal ctx.locals ctx.moduleScope ctx.substs) st1
        else
          evalErr s!"Attempted to filter non-set {formatValue domVal}" .typeError
      | _ =>
        match toSetArray domVal maxSz with
        | .ok elems =>
          let mut curSt := st1
          let mut kept : Array TlaValue := #[]
          for elem in elems do
            let loc' ← bindPattern bound.pattern elem ctx.locals
            let (res, st') ← evalExprCore { ctx with locals := loc' } pred curSt
            curSt := st'
            if ← asBool res then
              kept := kept.push elem
          return (.set kept, curSt)
        | .error e =>
          if e.kind != .setBound && domVal.isSet then
            return registerClosure lazyFilterMarker 0
              (.lazyFilter bound pred domVal ctx.locals ctx.moduleScope ctx.substs) st1
          else
            return ← .error e
    | .setMap body bounds =>
      let (vals, st') ← evalSetMap ctx bounds 0 body #[] st
      return (mkSet vals, st')
    | .tuple elems =>
      let mut curSt := st
      let mut vals : Array TlaValue := Array.mkEmpty elems.size
      for el in elems do
        let (v, st') ← evalExprCore ctx el curSt
        curSt := st'
        vals := vals.push v
      return (.tuple vals, curSt)
    | .fnConstruct bounds body =>
      evalFnConstruct ctx bounds body st
    | .fnSet domExpr ranExpr =>
      let (dv, st1) ← evalExprCore ctx domExpr st
      let (rv, st2) ← evalExprCore ctx ranExpr st1
      if !dv.isSet then return ← evalErr s!"Function set domain is not a set: {formatValue dv}" .typeError
      if !rv.isSet then return ← evalErr s!"Function set range is not a set: {formatValue rv}" .typeError
      return (.lazySet (.funcSet dv rv), st2)
    | .fnApply fnExpr args =>
      let (fv, st1) ← evalExprCore ctx fnExpr st
      let mut curSt := st1
      let mut argVals : Array TlaValue := Array.mkEmpty args.size
      for a in args do
        let (av, st') ← evalExprCore ctx a curSt
        curSt := st'
        argVals := argVals.push av
      let keyVal :=
        if argVals.size == 1 then argVals[0]!
        else .tuple argVals
      match fv with
      | .opVal name _ cid =>
        if name == lazyFnMarker then
          return ← applyLazyFn ctx cid keyVal curSt
        else
          let res ← apply fv keyVal
          return (res, curSt)
      | _ =>
        let res ← apply fv keyVal
        return (res, curSt)
    | .record fields =>
      let mut curSt := st
      let mut rfs : Array (String × TlaValue) := Array.mkEmpty fields.size
      for (k, vExpr) in fields do
        let (v, st') ← evalExprCore ctx vExpr curSt
        curSt := st'
        rfs := rfs.push (k, v)
      return (mkRecord rfs, curSt)
    | .recordSet fields =>
      let mut curSt := st
      let mut rfs : Array (String × TlaValue) := Array.mkEmpty fields.size
      for (k, sExpr) in fields do
        let (sv, st') ← evalExprCore ctx sExpr curSt
        curSt := st'
        if !sv.isSet then
          return ← evalErr s!"Record set field '{k}' is not a set: {formatValue sv}" .typeError
        rfs := rfs.push (k, sv)
      return (.lazySet (.recSet rfs), curSt)
    | .fieldAccess recExpr field =>
      let (rv, st1) ← evalExprCore ctx recExpr st
      let res ← applyField rv field
      return (res, st1)
    | .except fnExpr updates =>
      let (fv, st1) ← evalExprCore ctx fnExpr st
      let mut curFn := fv
      let mut curSt := st1
      for upd in updates do
        -- Evaluate all path keys
        let mut pathKeys : List TlaValue := []
        for seg in upd.path do
          match seg with
          | .field name => pathKeys := pathKeys ++ [.str name]
          | .index idxArgs =>
            let mut idxVals : Array TlaValue := Array.mkEmpty idxArgs.size
            for ia in idxArgs do
              let (iv, st') ← evalExprCore ctx ia curSt
              curSt := st'
              idxVals := idxVals.push iv
            let keyVal := if idxVals.size == 1 then idxVals[0]! else .tuple idxVals
            pathKeys := pathKeys ++ [keyVal]
        -- Extract current value at path (for `@`), if path exists in domain
        match curFn with
        | .opVal name _ cid =>
          if name == lazyFnMarker then
            let (oldOpt, st') ← selectLazyFnPath ctx cid pathKeys curSt
            curSt := st'
            match oldOpt with
            | none => pure ()
            | some oldVal =>
              let (newVal, st'') ← evalExprCore { ctx with exceptAt := some oldVal } upd.value curSt
              curSt := st''
              if h : cid < curSt.closures.size then
                match curSt.closures[cid] with
                | .lazyFn fnNameOpt bounds body domVal cap modSc substs excepts =>
                  -- Capture the original un-excepted recursive function in `cap` so `F` inside `body`
                  -- still refers to the original definition rather than the EXCEPT'd copy!
                  let cap' := match fnNameOpt with
                    | some fnName => (fnName, .val (.opVal lazyFnMarker 0 cid)) :: cap
                    | none => cap
                  let (newFn, st''') := registerClosure lazyFnMarker 0
                    (.lazyFn none bounds body domVal cap' modSc substs (excepts.push (pathKeys, newVal))) curSt
                  curFn := newFn
                  curSt := st'''
                | _ => pure ()
          else
            match selectExceptPath curFn pathKeys with
            | none => pure ()
            | some oldVal =>
              let (newVal, st') ← evalExprCore { ctx with exceptAt := some oldVal } upd.value curSt
              curSt := st'
              curFn ← exceptUpdate curFn pathKeys (fun _ => .ok newVal)
        | _ =>
          match selectExceptPath curFn pathKeys with
          | none => pure () -- out-of-domain EXCEPT is a no-op in TLC
          | some oldVal =>
            let (newVal, st') ← evalExprCore { ctx with exceptAt := some oldVal } upd.value curSt
            curSt := st'
            curFn ← exceptUpdate curFn pathKeys (fun _ => .ok newVal)
      return (curFn, curSt)
    | .boxAction action sub =>
      -- `[A]_v` evaluated on a transition (curState, nextState)
      let (unch, st1) ← evalUnchanged ctx sub st
      if unch then return (.bool true, st1)
      evalExprCore ctx action st1
    | .angleAction action sub =>
      -- `<<A>>_v` evaluated on a transition
      let (unch, st1) ← evalUnchanged ctx sub st
      if unch then return (.bool false, st1)
      evalExprCore ctx action st1
    | .weakFairness _ _ | .strongFairness _ _ =>
      evalErr "Fairness formula (WF/SF) cannot be evaluated at state/action level." .eval
    | .subexpr selectors =>
      evalSubexpr ctx selectors st

  /-- Extract existing value at a multi-step EXCEPT path, returning `none` if any key is out of domain. -/
  partial def selectExceptPath (v : TlaValue) (path : List TlaValue) : Option TlaValue :=
    match path with
    | [] => some v
    | k :: rest =>
      match apply v k with
      | .ok nextV => selectExceptPath nextV rest
      | .error _ => none

  /-- Bind `LET` declarations into `ctx.locals`. -/
  partial def bindLetDecls (ctx : EvalCtx) (defs : Array LetDecl) : EvalCtx :=
    let rec go (i : Nat) (loc : List (String × LocalBinding)) : List (String × LocalBinding) :=
      if h : i < defs.size then
        match defs[i] with
        | .opDef od =>
          let loc' := (od.name, .op od.name od.params od.body od.isFuncDef loc) :: loc
          go (i + 1) loc'
        | .instanceDecl inst =>
          match inst.name with
          | some aliasName =>
            let loc' := (aliasName, .inst inst loc) :: loc
            go (i + 1) loc'
          | none => go (i + 1) loc
        | .recursive _ _ => go (i + 1) loc
      else
        loc
    { ctx with locals := go 0 ctx.locals }

  /-- Split a `"!"`-qualified identifier/operator name into `SubexprSelector` segments. -/
  partial def splitQualifiedSelectors (name : String) (lastArgs : Array Expr) : Array SubexprSelector :=
    let parts := name.splitOn "!" |>.toArray
    Id.run do
      let mut sels : Array SubexprSelector := Array.mkEmpty parts.size
      for i in [:parts.size] do
        let args := if i + 1 == parts.size then lastArgs else #[]
        sels := sels.push (.name parts[i]! args)
      return sels

  /-- Evaluate an identifier reference. -/
  partial def evalIdent (ctx : EvalCtx) (name : String) (st : EvalState) : EvalM (TlaValue × EvalState) := do
    -- 0. Qualified module/instance reference `M!Op` (emitted by Parser as `.ident "M!Op"`)
    if name.contains '!' then
      return ← evalSubexpr ctx (splitQualifiedSelectors name #[]) st
    -- 1. Check local lexical bindings
    match lookupLocal ctx.locals name with
    | some (.val v) => return (v, st)
    | some (.op opName params body isFuncDef captured) =>
      if params.isEmpty then
        if isFuncDef then
          return ← evalRecursiveFunc { ctx with locals := captured, depth := ctx.depth + 1 } opName body st
        else
          -- Allow local recursion by keeping self in scope
          let selfLoc := (opName, .op opName params body isFuncDef captured) :: captured
          return ← evalExprCore { ctx with locals := selfLoc, depth := ctx.depth + 1 } body st
      else
        return registerClosure opName params.size (.localOp params body captured) st
    | some (.builtin bName arity) =>
      return registerClosure bName arity (.stdOp bName arity) st
    | some (.inst _ _) =>
      return ← evalErr s!"Instance '{name}' cannot be used as a standalone value." .eval
    | some (.thunk expr capLoc capMod capSubst) =>
      return ← evalExprCore {
        ctx with
        locals := capLoc
        moduleScope := capMod
        substs := capSubst
        depth := ctx.depth + 1
      } expr st
    | none => pure ()
    -- 2. Check active `INSTANCE WITH` substitutions
    match lookupSubst ctx.substs name with
    | some replExpr =>
      -- Evaluate substitution in the outer (unsubstituted) scope
      return ← evalExprCore { ctx with substs := [], moduleScope := none, depth := ctx.depth + 1 } replExpr st
    | none => pure ()
    -- 3. Check state variables (`curState` or `nextState` when `ctx.primed`)
    match ctx.env.varIndex.get? name with
    | some idx =>
      if ctx.primed then
        match ctx.nextState with
        | none => return ← unassignedErr name true
        | some ns =>
          match ns.getD idx none with
          | some v => return (v, st)
          | none => return ← unassignedErr name true
      else
        match ctx.curState.getD idx none with
        | some v => return (v, st)
        | none => return ← unassignedErr name false
    | none => pure ()
    -- 4. Check `.cfg` constant bindings
    match resolveConstant ctx name with
    | some v => return (v, st)
    | none => pure ()
    -- 5. Check module operator definitions
    match resolveOpDef ctx name with
    | some od =>
      if od.params.isEmpty then
        if od.isFuncDef then
          return ← evalRecursiveFunc { ctx with locals := [], depth := ctx.depth + 1 } od.name od.body st
        else
          return ← evalExprCore { ctx with locals := [], depth := ctx.depth + 1 } od.body st
      else
        return registerClosure od.name od.params.size (.userOp od ctx.moduleScope ctx.substs) st
    | none => pure ()
    -- 6. Check built-in standard constants (`TRUE`, `FALSE`, `BOOLEAN`, `Nat`, `Int`, `STRING`, etc.)
    match stdConstant? name with
    | some v => return (v, st)
    | none => pure ()
    -- 6b. `TLCExt!Trace`: requires a complete state (fails in POSTCONDITION / ASSUME / partial Init)
    if name == "Trace" then
      let mut missing : Array String := #[]
      for i in [:ctx.env.varNames.size] do
        if (ctx.curState.getD i none).isNone then
          missing := missing.push ctx.env.varNames[i]!
      if !missing.isEmpty then
        let plural := if missing.size > 1 then "s" else ""
        return ← evalErr s!"In evaluating TLCExt!Trace, the state is not completely specified yet (variable{plural} {String.intercalate ", " missing.toList} undefined)." .eval
      let mut fields : Array (String × TlaValue) := Array.mkEmpty ctx.env.varNames.size
      for i in [:ctx.env.varNames.size] do
        fields := fields.push (ctx.env.varNames[i]!, (ctx.curState.getD i none).getD (.bool false))
      return (.tuple #[mkRecord fields], st)
    -- 7. Check 0-arity standard ops (`JavaTime`, `CounterExample`)
    match stdOpArity? name with
    | some 0 =>
      let (v, rt') ← evalStdOp name #[] st.runtime
      return (v, { st with runtime := rt' })
    | some arity =>
      return registerClosure name arity (.stdOp name arity) st
    | none =>
      evalErr s!"Unresolved identifier '{name}'." .eval

  /-- Evaluate a membership test `elem \in setVal`, supporting lazy filtered sets over infinite domains. -/
  partial def evalIsMemberCore (ctx : EvalCtx) (elem setVal : TlaValue) (st : EvalState) :
      EvalM (Bool × EvalState) := do
    match setVal with
    | .opVal name _ cid =>
      if name == lazyFilterMarker then
        if h : cid < st.closures.size then
          match st.closures[cid] with
          | .lazyFilter bound pred baseVal capLoc modSc substs =>
            let (inBase, st1) ← evalIsMemberCore ctx elem baseVal st
            if !inBase then return (false, st1)
            let loc' ← bindPattern bound.pattern elem capLoc
            let (pv, st2) ← evalExprCore {
              ctx with
              locals := loc'
              moduleScope := modSc
              substs := substs
              depth := ctx.depth + 1
            } pred st1
            return (← asBool pv, st2)
          | _ => evalErr s!"Invalid lazy filter reference #{cid}." .eval
        else
          evalErr s!"Invalid lazy filter reference #{cid}." .eval
      else
        let ok ← isMember elem setVal st.runtime.maxSetSize
        return (ok, st)
    | _ =>
      let ok ← isMember elem setVal st.runtime.maxSetSize
      return (ok, st)

  /-- Apply a lazy function closure (`ClosureEntry.lazyFn`) to `keyVal` without enumerating its domain. -/
  partial def applyLazyFn (ctx : EvalCtx) (cid : Nat) (keyVal : TlaValue) (st : EvalState) :
      EvalM (TlaValue × EvalState) := do
    if h : cid < st.closures.size then
      match st.closures[cid] with
      | .lazyFn fnNameOpt bounds body domVal captured modScope substs excepts =>
        let (inDom, st1) ← evalIsMemberCore ctx keyVal domVal st
        if !inDom then
          return ← evalErr s!"Attempted to apply lazy function to out-of-domain argument {formatValue keyVal}" .domainError
        -- Check EXCEPT overrides in reverse (most recent wins)
        let mut idx := excepts.size
        while idx > 0 do
          idx := idx - 1
          let (path, overrideVal) := excepts[idx]!
          match path with
          | [k] =>
            if ← tlaEqual k keyVal st1.runtime.maxSetSize then
              return (overrideVal, st1)
          | _ => pure ()
        -- Bind bound variable(s) to keyVal
        let mut loc := captured
        if bounds.size == 1 then
          loc ← bindPattern bounds[0]!.pattern keyVal loc
        else
          let seq ← asSequence keyVal
          if seq.size != bounds.size then
            return ← evalErr s!"Lazy function expected {bounds.size}-tuple argument, got {formatValue keyVal}" .domainError
          for i in [:bounds.size] do
            loc ← bindPattern bounds[i]!.pattern seq[i]! loc
        if let some fnName := fnNameOpt then
          loc := (fnName, .val (.opVal lazyFnMarker 0 cid)) :: loc
        let (baseRes, st2) ← evalExprCore {
          ctx with
          locals := loc
          moduleScope := modScope
          substs := substs
          depth := ctx.depth + 1
        } body st1
        -- Apply any deeper multi-step EXCEPT paths matching `keyVal` in chronological order
        let mut res := baseRes
        for (path, overrideVal) in excepts do
          match path with
          | k :: rest =>
            if !rest.isEmpty then
              if ← tlaEqual k keyVal st2.runtime.maxSetSize then
                res ← exceptUpdate res rest (fun _ => .ok overrideVal)
          | [] => pure ()
        return (res, st2)
      | _ => evalErr s!"Invalid lazy function reference #{cid}." .eval
    else
      evalErr s!"Invalid lazy function reference #{cid}." .eval

  /-- Select existing value at a multi-step path on a lazy function (for `EXCEPT` `@`). -/
  partial def selectLazyFnPath (ctx : EvalCtx) (cid : Nat) (path : List TlaValue) (st : EvalState) :
      EvalM (Option TlaValue × EvalState) := do
    match path with
    | [] => return (some (.opVal lazyFnMarker 0 cid), st)
    | k :: rest =>
      match applyLazyFn ctx cid k st with
      | .ok (val, st1) =>
        if rest.isEmpty then return (some val, st1)
        else return (selectExceptPath val rest, st1)
      | .error e =>
        if e.kind == .domainError then return (none, st)
        else return ← .error e

  /-- Compute the symbolic domain value of a multi-bound function constructor without enumerating infinite domains. -/
  partial def evalBoundDomainVal (ctx : EvalCtx) (bounds : Array Bound) (st : EvalState) :
      EvalM (TlaValue × EvalState) := do
    if bounds.size == 1 then
      evalExprCore ctx bounds[0]!.domain st
    else
      let mut curSt := st
      let mut doms : Array TlaValue := Array.mkEmpty bounds.size
      for b in bounds do
        let (dv, st') ← evalExprCore ctx b.domain curSt
        curSt := st'
        doms := doms.push dv
      return (.lazySet (.product doms), curSt)

  /-- Evaluate a recursive function definition `f[x \in S] == body`.
      Materializes eagerly on finite domains and stays lazy on infinite domains (`Nat`, `Int`, `STRING`, etc.). -/
  partial def evalRecursiveFunc (ctx : EvalCtx) (fnName : String) (body : Expr) (st : EvalState) :
      EvalM (TlaValue × EvalState) := do
    match body with
    | .fnConstruct bounds fnBody =>
      let maxSz := st.runtime.maxSetSize
      -- First check whether all domain expressions evaluate cleanly and whether they are enumerable
      let (domVal, st0) ← evalBoundDomainVal ctx bounds st
      match enumerateBounds ctx bounds maxSz st0 with
      | .error e =>
        if e.kind == .setBound then
          return ← .error e
        else if domVal.isSet || (match domVal with | .opVal n _ _ => n == lazyFilterMarker | _ => false) then
          return registerClosure lazyFnMarker 0
            (.lazyFn (some fnName) bounds fnBody domVal ctx.locals ctx.moduleScope ctx.substs #[]) st0
        else
          return ← .error e
      | .ok (bindings, st1) =>
        -- Build recursive self-call via lazy repeated evaluation over bounded keys
        let mut curSt := st1
        let mut memo : Std.HashMap TlaValue TlaValue := {}
        let rec evalAt (key : TlaValue) (bLoc : List (String × LocalBinding))
            (memoMap : Std.HashMap TlaValue TlaValue) (depth : Nat) (s : EvalState) :
            EvalM (TlaValue × Std.HashMap TlaValue TlaValue × EvalState) := do
          if depth ≥ 256 then
            return ← evalErr s!"Recursion limit exceeded in recursive function '{fnName}'." .eval
          match memoMap.get? key with
          | some v => return (v, memoMap, s)
          | none =>
            let curEntries := memoMap.toList.toArray
            let curFn := mkFn curEntries
            let locWithSelf := (fnName, .val curFn) :: bLoc
            match evalExprCore { ctx with locals := locWithSelf, depth := ctx.depth + 1 } fnBody s with
            | .ok (v, s') =>
              return (v, memoMap.insert key v, s')
            | .error e =>
              return ← .error e
        let mut remaining := bindings
        let mut pass : Nat := 0
        let maxPasses := bindings.size + 1
        while !remaining.isEmpty && pass < maxPasses do
          pass := pass + 1
          let mut nextRem : Array (TlaValue × List (String × LocalBinding)) := #[]
          let mut progressed := false
          let mut lastErr : Option TlaError := none
          for (key, bLoc) in remaining do
            match evalAt key bLoc memo 0 curSt with
            | .ok (_, memo', s') =>
              memo := memo'
              curSt := s'
              progressed := true
            | .error e =>
              lastErr := some e
              nextRem := nextRem.push (key, bLoc)
          if !progressed then
            match lastErr with
            | some e => return ← .error e
            | none => break
          remaining := nextRem
        let entries := memo.toList.toArray
        return (mkFn entries, curSt)
    | _ =>
      evalExprCore ctx body st

  /-- Enumerate multi-bound domain into `(domainKey, localBindings)` pairs for function construction. -/
  partial def enumerateBounds (ctx : EvalCtx) (bounds : Array Bound) (maxSz : Nat) (st : EvalState) :
      EvalM (Array (TlaValue × List (String × LocalBinding)) × EvalState) := do
    if bounds.isEmpty then
      return (#[], st)
    else if bounds.size == 1 then
      let b := bounds[0]!
      let (domVal, st1) ← evalExprCore ctx b.domain st
      let elems ← toSetArray domVal maxSz
      let mut out : Array (TlaValue × List (String × LocalBinding)) := Array.mkEmpty elems.size
      for elem in elems do
        let loc' ← bindPattern b.pattern elem ctx.locals
        out := out.push (elem, loc')
      return (out, st1)
    else
      -- Multi-bound: `[x \in S, y \in T |-> e]` has domain `S \X T` (tuples `<<x, y>>`)
      let rec go (idx : Nat) (curLoc : List (String × LocalBinding)) (keys : Array TlaValue)
          (s : EvalState) (acc : Array (TlaValue × List (String × LocalBinding))) :
          EvalM (Array (TlaValue × List (String × LocalBinding)) × EvalState) := do
        if h : idx < bounds.size then
          let b := bounds[idx]
          let (domVal, s1) ← evalExprCore { ctx with locals := curLoc } b.domain s
          let elems ← toSetArray domVal maxSz
          let mut curS := s1
          let mut curAcc := acc
          for elem in elems do
            let loc' ← bindPattern b.pattern elem curLoc
            let (acc', s') ← go (idx + 1) loc' (keys.push elem) curS curAcc
            curAcc := acc'
            curS := s'
          return (curAcc, curS)
        else
          return (acc.push (.tuple keys, curLoc), s)
      go 0 ctx.locals #[] st #[]

  /-- Evaluate function construction `[x \in S |-> body]`, staying lazy over infinite domains (`Nat`, `Int`, etc.). -/
  partial def evalFnConstruct (ctx : EvalCtx) (bounds : Array Bound) (body : Expr) (st : EvalState) :
      EvalM (TlaValue × EvalState) := do
    let maxSz := st.runtime.maxSetSize
    let (domVal, st0) ← evalBoundDomainVal ctx bounds st
    match enumerateBounds ctx bounds maxSz st0 with
    | .error e =>
      if e.kind == .setBound then
        return ← .error e
      else if domVal.isSet || (match domVal with | .opVal n _ _ => n == lazyFilterMarker | _ => false) then
        return registerClosure lazyFnMarker 0
          (.lazyFn none bounds body domVal ctx.locals ctx.moduleScope ctx.substs #[]) st0
      else
        return ← .error e
    | .ok (bindings, st1) =>
      let mut curSt := st1
      let mut entries : Array (TlaValue × TlaValue) := Array.mkEmpty bindings.size
      for (key, bLoc) in bindings do
        let (v, st') ← evalExprCore { ctx with locals := bLoc } body curSt
        curSt := st'
        entries := entries.push (key, v)
      return (mkFn entries, curSt)

  /-- Evaluate an operator application `op(args...)`. -/
  partial def evalApply (ctx : EvalCtx) (op : String) (args : Array Expr) (st : EvalState) :
      EvalM (TlaValue × EvalState) := do
    -- 0. Qualified instance/module application `M!Op(args)`
    if op.contains '!' then
      return ← evalSubexpr ctx (splitQualifiedSelectors op args) st
    -- Special lazy standard operators first (`AssertError`, `TLCEvalDefinition`, `TLCDefer`, `TLCCache`, `PickSuccessor`)
    match op with
    | "AssertError" =>
      if args.size != 2 then
        return ← evalErr "AssertError expects 2 arguments." .eval
      let (expectedVal, st1) ← evalExprCore ctx args[0]! st
      let expectedMsg ← asStr expectedVal
      match evalExprCore ctx args[1]! st1 with
      | .ok (_, st2) => return (.bool false, st2)
      | .error e => return (.bool (e.message == expectedMsg), st1)
    | "TLCEvalDefinition" =>
      if args.size != 1 then
        return ← evalErr "TLCEvalDefinition expects 1 argument." .eval
      let (nv, st1) ← evalExprCore ctx args[0]! st
      let defName ← asStr nv
      return ← evalIdent { ctx with locals := [] } defName st1
    | "TLCDefer" =>
      return (.bool true, st)
    | "PickSuccessor" =>
      return (.bool true, st)
    | "TLCCache" =>
      if args.size != 2 then return ← evalErr "TLCCache expects 2 arguments." .eval
      return ← evalExprCore ctx args[0]! st
    | _ => pure ()
    -- Check local bindings first
    match lookupLocal ctx.locals op with
    | some (.op _ params body _ captured) =>
      return ← callWithParams ctx params body captured ctx.moduleScope ctx.substs args st
    | some (.val (.opVal _ _ cid)) =>
      let (argVals, st1) ← evalArgs ctx args st
      return ← invokeClosure ctx cid argVals st1
    | some (.builtin bName _) =>
      return ← evalStdApply ctx bName args st
    | _ => pure ()
    -- Check `.cfg` argument-specific overrides `Op(v1, v2) = val`
    match ctx.env.opArgOverrides.get? op with
    | some overrides =>
      let (argVals, st1) ← evalArgs ctx args st
      for (patArgs, retVal) in overrides do
        if patArgs.size == argVals.size then
          let mut matched := true
          for i in [:patArgs.size] do
            if !(← tlaEqual patArgs[i]! argVals[i]! st1.runtime.maxSetSize) then
              matched := false
              break
          if matched then
            return (retVal, st1)
    | none => pure ()
    -- Check `INSTANCE WITH` substitutions
    match lookupSubst ctx.substs op with
    | some (.ident newOp) =>
      return ← evalApply { ctx with substs := [], moduleScope := none, depth := ctx.depth + 1 } newOp args st
    | some (.opRef newOp) =>
      return ← evalStdApply { ctx with substs := [], moduleScope := none } newOp args st
    | _ => pure ()
    -- Check module-level user `OpDef`
    match resolveOpDef ctx op with
    | some od =>
      return ← callWithParams ctx od.params od.body [] ctx.moduleScope ctx.substs args st
    | none =>
      evalStdApply ctx op args st

  /-- Evaluate an array of argument expressions. -/
  partial def evalArgs (ctx : EvalCtx) (args : Array Expr) (st : EvalState) :
      EvalM (Array TlaValue × EvalState) := do
    let mut curSt := st
    let mut out : Array TlaValue := Array.mkEmpty args.size
    for a in args do
      let (v, st') ← evalExprCore ctx a curSt
      curSt := st'
      out := out.push v
    return (out, curSt)

  /-- Bind formal parameters (supporting both value params and higher-order `Op(_, _)` params) and evaluate body. -/
  partial def callWithParams (ctx : EvalCtx) (params : Array OpParam) (body : Expr)
      (baseLocals : List (String × LocalBinding))
      (modScope : Option String) (substs : List (String × Expr))
      (args : Array Expr) (st : EvalState) : EvalM (TlaValue × EvalState) := do
    if params.size != args.size then
      return ← evalErr s!"Operator expected {params.size} argument(s), got {args.size}." .eval
    let mut curSt := st
    let mut callLocals := baseLocals
    for i in [:params.size] do
      let p := params[i]!
      let a := args[i]!
      if p.arity > 0 then
        -- Higher-order operator argument
        let binding ← bindHigherOrderArg ctx a p.arity
        callLocals := (p.name, binding) :: callLocals
      else
        let (v, st') ← evalExprCore ctx a curSt
        curSt := st'
        callLocals := (p.name, .val v) :: callLocals
    evalExprCore {
      ctx with
      locals := callLocals
      moduleScope := modScope
      substs := substs
      depth := ctx.depth + 1
    } body curSt

  /-- Convert an argument expression passed to a higher-order parameter into a `LocalBinding`. -/
  partial def bindHigherOrderArg (ctx : EvalCtx) (arg : Expr) (arity : Nat) : EvalM LocalBinding :=
    match arg with
    | .lambda ps b =>
      .ok (.op "<lambda>" (ps.map fun n => { name := n, arity := 0 }) b false ctx.locals)
    | .opRef op =>
      match lookupLocal ctx.locals op with
      | some b => .ok b
      | none =>
        match resolveOpDef ctx op with
        | some od => .ok (.op od.name od.params od.body od.isFuncDef [])
        | none => .ok (.builtin op arity)
    | .ident name =>
      match lookupLocal ctx.locals name with
      | some b => .ok b
      | none =>
        match resolveOpDef ctx name with
        | some od => .ok (.op od.name od.params od.body od.isFuncDef [])
        | none => .ok (.builtin name arity)
    | _ =>
      evalErr s!"Expected an operator of arity {arity} as higher-order argument." .typeError

  /-- Invoke a registered `.opVal` closure handle with already-evaluated `TlaValue` arguments. -/
  partial def invokeClosure (ctx : EvalCtx) (cid : Nat) (argVals : Array TlaValue) (st : EvalState) :
      EvalM (TlaValue × EvalState) := do
    if h : cid < st.closures.size then
      match st.closures[cid] with
      | .lambda params body captured =>
        if params.size != argVals.size then
          return ← evalErr s!"Lambda expected {params.size} argument(s), got {argVals.size}." .eval
        let mut loc := captured
        for i in [:params.size] do
          loc := (params[i]!, .val argVals[i]!) :: loc
        evalExprCore { ctx with locals := loc, depth := ctx.depth + 1 } body st
      | .userOp od modScope substs =>
        if od.params.size != argVals.size then
          return ← evalErr s!"Operator '{od.name}' expected {od.params.size} argument(s), got {argVals.size}." .eval
        let mut loc : List (String × LocalBinding) := []
        for i in [:od.params.size] do
          loc := (od.params[i]!.name, .val argVals[i]!) :: loc
        evalExprCore { ctx with locals := loc, moduleScope := modScope, substs, depth := ctx.depth + 1 } od.body st
      | .localOp params body captured =>
        if params.size != argVals.size then
          return ← evalErr s!"Local operator expected {params.size} argument(s), got {argVals.size}." .eval
        let mut loc := captured
        for i in [:params.size] do
          loc := (params[i]!.name, .val argVals[i]!) :: loc
        evalExprCore { ctx with locals := loc, depth := ctx.depth + 1 } body st
      | .stdOp name _ =>
        let (v, rt') ← evalStdOp name argVals st.runtime
        return (v, { st with runtime := rt' })
      | .lazyFn _ _ _ _ _ _ _ _ =>
        evalErr "Lazy function must be applied with f[x], not operator syntax f(x)." .typeError
      | .lazyFilter _ _ _ _ _ _ =>
        evalErr "Filtered set is not an operator." .typeError
    else
      evalErr s!"Invalid closure reference #{cid}." .eval

  /-- Evaluate a standard operator application (including higher-order ops and lazy values). -/
  partial def evalStdApply (ctx : EvalCtx) (name : String) (args : Array Expr) (st : EvalState) :
      EvalM (TlaValue × EvalState) := do
    let (argVals, st1) ← evalArgs ctx args st
    match name with
    | "\\in" =>
      if argVals.size != 2 then return ← evalErr "\\in expects 2 arguments." .eval
      let (ok, st2) ← evalIsMemberCore ctx argVals[0]! argVals[1]! st1
      return (.bool ok, st2)
    | "\\notin" =>
      if argVals.size != 2 then return ← evalErr "\\notin expects 2 arguments." .eval
      let (ok, st2) ← evalIsMemberCore ctx argVals[0]! argVals[1]! st1
      return (.bool !ok, st2)
    | "IsFiniteSet" =>
      if argVals.size != 1 then return ← evalErr "IsFiniteSet expects 1 argument." .eval
      match argVals[0]! with
      | .opVal marker _ cid =>
        if marker == lazyFilterMarker then
          if h : cid < st1.closures.size then
            match st1.closures[cid] with
            | .lazyFilter _ _ baseVal _ _ _ =>
              match isFiniteSet baseVal st1.runtime.maxSetSize with
              | .ok true => return (.bool true, st1)
              | _ =>
                return ← evalErr s!"Attempted to check if expression of form \{x \\in S : p(x)} is a finite set, but cannot check if S:\n{formatValue baseVal}\nis finite." .eval
            | _ => pure ()
        else if marker == lazyFnMarker then
          return ← evalErr "Attempted to check if lazy function is a finite set." .eval
      | _ => pure ()
      let (res, rt') ← evalStdOp name argVals st1.runtime
      return (res, { st1 with runtime := rt' })
    | "TLCEval" =>
      if argVals.size != 1 then return ← evalErr "TLCEval expects 1 argument." .eval
      match argVals[0]! with
      | .opVal marker _ _ =>
        if marker == lazyFnMarker || marker == lazyFilterMarker then
          return ← evalErr "Attempted to enumerate an infinite lazy function or filtered set in TLCEval." .eval
      | _ => pure ()
      let (res, rt') ← evalStdOp name argVals st1.runtime
      return (res, { st1 with runtime := rt' })
    | "Cardinality" =>
      if argVals.size != 1 then return ← evalErr "Cardinality expects 1 argument." .eval
      match argVals[0]! with
      | .opVal marker _ _ =>
        if marker == lazyFilterMarker then
          return ← evalErr "Attempted to compute cardinality of an unenumerable filtered set." .eval
      | _ => pure ()
      let (res, rt') ← evalStdOp name argVals st1.runtime
      return (res, { st1 with runtime := rt' })
    | "SelectSeq" | "SortSeq" | "BagOfAll" | "TLCGetAndSet" =>
      let callOp : TlaValue → Array TlaValue → TlcRuntime → EvalM (TlaValue × TlcRuntime) :=
        fun fnVal callArgs rt => do
          match fnVal with
          | .opVal _ _ cid =>
            let (res, st') ← invokeClosure ctx cid callArgs { st1 with runtime := rt }
            return (res, st'.runtime)
          | _ => evalErr s!"Expected an operator argument to {name}, got {formatValue fnVal}" .typeError
      let (res, rt') ← evalHigherOrderStdOp name argVals callOp st1.runtime
      return (res, { st1 with runtime := rt' })
    | _ =>
      let (res, rt') ← evalStdOp name argVals st1.runtime
      return (res, { st1 with runtime := rt' })

  /-- Evaluate a unary prefix/postfix operator. -/
  partial def evalUnary (ctx : EvalCtx) (op : UnaryOp) (arg : Expr) (st : EvalState) :
      EvalM (TlaValue × EvalState) := do
    if ctx.env.hasCustomOpDefs || !ctx.locals.isEmpty then
      if let some sym := unaryOpSymbol op then
        if hasUserDefForSymbol ctx sym then
          return ← evalApply ctx sym #[arg] st
    match op with
    | .not =>
      let (v, st1) ← evalExprCore ctx arg st
      return (.bool !(← asBool v), st1)
    | .neg =>
      let (v, st1) ← evalExprCore ctx arg st
      let n ← asInt v
      return (.int (← checkInt32 (-n) st1.runtime s!"-{n}"), st1)
    | .subset =>
      let (v, st1) ← evalExprCore ctx arg st
      if !v.isSet then return ← evalErr s!"SUBSET expects a set, got {formatValue v}" .typeError
      return (.lazySet (.subset v), st1)
    | .union =>
      let (v, st1) ← evalExprCore ctx arg st
      let (res, rt') ← evalStdOp "UNION" #[v] st1.runtime
      return (res, { st1 with runtime := rt' })
    | .domain =>
      let (v, st1) ← evalExprCore ctx arg st
      match v with
      | .opVal marker _ cid =>
        if marker == lazyFnMarker then
          if h : cid < st1.closures.size then
            match st1.closures[cid] with
            | .lazyFn _ _ _ domVal _ _ _ _ => return (domVal, st1)
            | _ => pure ()
      | _ => pure ()
      return (← domain v, st1)
    | .prime =>
      evalExprCore { ctx with primed := true } arg st
    | .unchanged =>
      let (b, st1) ← evalUnchanged ctx arg st
      return (.bool b, st1)
    | .enabled =>
      let (b, st1) ← evalEnabledCore ctx arg st
      return (.bool b, st1)
    | .always | .eventually =>
      evalErr "Temporal operator [] / <> cannot be evaluated at state level." .eval
    | .transClosure | .reflTransClosure | .seqClosure =>
      evalErr "Closure postfix operator (^+, ^*, ^#) is not supported directly." .unsupported
    | .custom sym =>
      evalApply ctx sym #[arg] st

  /-- Evaluate `UNCHANGED e` on `(curState, nextState)`. -/
  partial def evalUnchanged (ctx : EvalCtx) (arg : Expr) (st : EvalState) : EvalM (Bool × EvalState) := do
    let (before, st1) ← evalExprCore { ctx with primed := false } arg st
    let (after, st2) ← evalExprCore { ctx with primed := true } arg st1
    let eq ← tlaEqual before after st2.runtime.maxSetSize
    return (eq, st2)

  /-- Evaluate a binary infix operator (respecting user-defined infix operators and short-circuiting `=>`). -/
  partial def evalBinary (ctx : EvalCtx) (op : BinaryOp) (lhs rhs : Expr) (st : EvalState) :
      EvalM (TlaValue × EvalState) := do
    if ctx.env.hasCustomOpDefs || !ctx.locals.isEmpty then
      if let some sym := binaryOpSymbol op then
        if hasUserDefForSymbol ctx sym then
          return ← evalApply ctx sym #[lhs, rhs] st
    let maxSz := st.runtime.maxSetSize
    match op with
    | .implies =>
      let (lv, st1) ← evalExprCore ctx lhs st
      if !(← asBool lv) then return (.bool true, st1)
      let (rv, st2) ← evalExprCore ctx rhs st1
      return (.bool (← asBool rv), st2)
    | .iff =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      return (.bool ((← asBool lv) == (← asBool rv)), st2)
    | .eq =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      return (.bool (← tlaEqual lv rv maxSz), st2)
    | .neq =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      return (.bool !(← tlaEqual lv rv maxSz), st2)
    | .lt =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      return (.bool ((← asInt lv) < (← asInt rv)), st2)
    | .gt =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      return (.bool ((← asInt lv) > (← asInt rv)), st2)
    | .le =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      return (.bool ((← asInt lv) ≤ (← asInt rv)), st2)
    | .ge =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      return (.bool ((← asInt lv) ≥ (← asInt rv)), st2)
    | .mem =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      let (ok, st3) ← evalIsMemberCore ctx lv rv st2
      return (.bool ok, st3)
    | .notMem =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      let (ok, st3) ← evalIsMemberCore ctx lv rv st2
      return (.bool !ok, st3)
    | .subseteq =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      return (.bool (← isSubset lv rv maxSz), st2)
    | .subset =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      let sub ← isSubset lv rv maxSz
      if !sub then return (.bool false, st2)
      return (.bool !(← tlaEqual lv rv maxSz), st2)
    | .supseteq =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      return (.bool (← isSubset rv lv maxSz), st2)
    | .supset =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      let sub ← isSubset rv lv maxSz
      if !sub then return (.bool false, st2)
      return (.bool !(← tlaEqual lv rv maxSz), st2)
    | .cup =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      return (← setUnion lv rv maxSz, st2)
    | .cap =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      return (← setInter lv rv, st2)
    | .setDiff =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      return (← setDiff lv rv, st2)
    | .range =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      return (.interval (← asInt lv) (← asInt rv), st2)
    | .add =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      let a ← asInt lv; let b ← asInt rv
      return (.int (← checkInt32 (a + b) st2.runtime s!"{a}+{b}"), st2)
    | .sub =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      let a ← asInt lv; let b ← asInt rv
      return (.int (← checkInt32 (a - b) st2.runtime s!"{a}-{b}"), st2)
    | .mul =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      let a ← asInt lv; let b ← asInt rv
      return (.int (← checkInt32 (a * b) st2.runtime s!"{a}*{b}"), st2)
    | .div =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      return (.int (← tlaDiv (← asInt lv) (← asInt rv) st2.runtime), st2)
    | .fdiv =>
      evalErr "Real division '/' is not supported by TLC." .unsupported
    | .mod =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      return (.int (← tlaMod (← asInt lv) (← asInt rv)), st2)
    | .pow =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      return (.int (← tlaPow (← asInt lv) (← asInt rv) st2.runtime), st2)
    | .concat =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      let (res, rt') ← evalStdOp "\\o" #[lv, rv] st2.runtime
      return (res, { st2 with runtime := rt' })
    | .mapTo =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      return (.fn #[(lv, rv)], st2)
    | .fnMerge =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      return (← fnOverride lv rv, st2)
    | .bagAdd =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      let (res, rt') ← evalStdOp "\\oplus" #[lv, rv] st2.runtime
      return (res, { st2 with runtime := rt' })
    | .bagSub =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      let (res, rt') ← evalStdOp "\\ominus" #[lv, rv] st2.runtime
      return (res, { st2 with runtime := rt' })
    | .sqsubseteq =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      let (res, rt') ← evalStdOp "\\sqsubseteq" #[lv, rv] st2.runtime
      return (res, { st2 with runtime := rt' })
    | .sqsupseteq =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      let (res, rt') ← evalStdOp "\\sqsubseteq" #[rv, lv] st2.runtime
      return (res, { st2 with runtime := rt' })
    | .sqsubset =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      let (res, rt') ← evalStdOp "\\sqsubseteq" #[lv, rv] st2.runtime
      let st3 := { st2 with runtime := rt' }
      if !(← asBool res) then return (.bool false, st3)
      return (.bool !(← tlaEqual lv rv maxSz), st3)
    | .sqsupset =>
      let (lv, st1) ← evalExprCore ctx lhs st
      let (rv, st2) ← evalExprCore ctx rhs st1
      let (res, rt') ← evalStdOp "\\sqsubseteq" #[rv, lv] st2.runtime
      let st3 := { st2 with runtime := rt' }
      if !(← asBool res) then return (.bool false, st3)
      return (.bool !(← tlaEqual lv rv maxSz), st3)
    | .compose =>
      -- Action composition `A \cdot B`: exists intermediate state `mid` with `A(s, mid) ∧ B(mid, s')`
      let emptyMid : Array (Option TlaValue) := Array.replicate ctx.env.varNames.size none
      let (mids, st1) ← solveAction { ctx with nextState := some emptyMid } false lhs emptyMid st
      let mut curSt := st1
      for midOpt in mids do
        let (ok, st') ← evalExprCore { ctx with curState := midOpt } rhs curSt
        curSt := st'
        if ← asBool ok then
          return (.bool true, curSt)
      return (.bool false, curSt)
    | .leadsTo | .plusArrow =>
      evalErr "Temporal operator ~> / -+-> cannot be evaluated at state level." .eval
    | .custom sym =>
      evalApply ctx sym #[lhs, rhs] st

  /-- Evaluate bounded `\A` (`isForall = true`) or `\E` (`isForall = false`). -/
  partial def evalQuant (isForall : Bool) (ctx : EvalCtx) (bounds : Array Bound) (idx : Nat)
      (body : Expr) (st : EvalState) : EvalM (TlaValue × EvalState) := do
    if h : idx < bounds.size then
      let b := bounds[idx]
      let (domVal, st1) ← evalExprCore ctx b.domain st
      let elems ← toSetArray domVal st1.runtime.maxSetSize
      let mut curSt := st1
      for elem in elems do
        let loc' ← bindPattern b.pattern elem ctx.locals
        let (res, st') ← evalQuant isForall { ctx with locals := loc' } bounds (idx + 1) body curSt
        curSt := st'
        let bRes ← asBool res
        if isForall && !bRes then return (.bool false, curSt)
        if !isForall && bRes then return (.bool true, curSt)
      return (.bool isForall, curSt)
    else
      let (v, st') ← evalExprCore ctx body st
      let b ← asBool v
      return (.bool b, st')

  /-- Evaluate `{body : x \in S, y \in T}` set map. -/
  partial def evalSetMap (ctx : EvalCtx) (bounds : Array Bound) (idx : Nat) (body : Expr)
      (acc : Array TlaValue) (st : EvalState) : EvalM (Array TlaValue × EvalState) := do
    if h : idx < bounds.size then
      let b := bounds[idx]
      let (domVal, st1) ← evalExprCore ctx b.domain st
      let elems ← toSetArray domVal st1.runtime.maxSetSize
      let mut curSt := st1
      let mut curAcc := acc
      for elem in elems do
        let loc' ← bindPattern b.pattern elem ctx.locals
        let (acc', st') ← evalSetMap { ctx with locals := loc' } bounds (idx + 1) body curAcc curSt
        curAcc := acc'
        curSt := st'
      return (curAcc, curSt)
    else
      if acc.size ≥ st.runtime.maxSetSize then
        return ← evalErr s!"Attempted to construct a set with too many elements (>{st.runtime.maxSetSize})." .setBound
      let (v, st') ← evalExprCore ctx body st
      return (acc.push v, st')

  /-- Evaluate `INSTANCE` qualified reference `M!Op`, `M(a)!Op(b)`, or `M1!M2!Op`. -/
  partial def evalSubexpr (ctx : EvalCtx) (selectors : Array SubexprSelector) (st : EvalState) :
      EvalM (TlaValue × EvalState) := do
    if selectors.isEmpty then
      return ← evalErr "Empty subexpression selector." .eval
    match selectors[0]! with
    | .name headName headArgs =>
      -- Check if headName is a standard module qualifier (e.g. `TLC!Print`, `Naturals!+`, `Sequences!Len`)
      if isStandardModule headName && selectors.size == 2 then
        match selectors[1]! with
        | .name opName opArgs =>
          if opArgs.isEmpty then
            match stdConstant? opName with
            | some v => return (v, st)
            | none => return ← evalStdApply ctx opName #[] st
          else
            return ← evalStdApply ctx opName opArgs st
        | _ => return ← evalErr s!"Unsupported selector on standard module '{headName}'." .unsupported
      -- Resolve named `INSTANCE` chain
      let mut curInstOpt := ctx.env.instances.get? headName
      let mut curSt := st
      let mut extraSubsts : List (String × Expr) := []
      -- Also check local `LET` `INSTANCE`
      match curInstOpt with
      | none =>
        match lookupLocal ctx.locals headName with
        | some (.inst instDecl _) =>
          let mut ss : List (String × Expr) := []
          for s in instDecl.substitutions do
            ss := (s.target, s.expr) :: ss
          for i in [:min instDecl.params.size headArgs.size] do
            ss := (instDecl.params[i]!.name, headArgs[i]!) :: ss
          if selectors.size == 2 then
            match selectors[1]! with
            | .name opName opArgs =>
              match ctx.env.moduleOpDefs.get? (instDecl.moduleName, opName) with
              | some od =>
                return ← callWithParams ctx od.params od.body [] (some instDecl.moduleName) ss opArgs curSt
              | none =>
                return ← evalErr s!"Operator '{opName}' not found in local instance '{headName}'." .eval
            | _ => return ← evalErr s!"Unsupported subexpression selector in '{headName}'." .unsupported
          else
            return ← evalErr s!"Unsupported nested local instance '{headName}'." .unsupported
        | _ =>
          return ← evalErr s!"Unknown instance or module prefix '{headName}'." .eval
      | some im0 =>
        -- Bind head instance parameters (if any)
        for s in im0.substs do
          extraSubsts := (s.target, s.expr) :: extraSubsts
        for i in [:min im0.params.size headArgs.size] do
          extraSubsts := (im0.params[i]!.name, headArgs[i]!) :: extraSubsts
        let mut curIm := im0
        let mut pos : Nat := 1
        while pos + 1 < selectors.size do
          match selectors[pos]! with
          | .name subAlias subArgs =>
            match curIm.subInstances.get? subAlias with
            | some qualKey =>
              match ctx.env.instances.get? qualKey with
              | some nextIm =>
                for s in nextIm.substs do
                  extraSubsts := (s.target, s.expr) :: extraSubsts
                for i in [:min nextIm.params.size subArgs.size] do
                  extraSubsts := (nextIm.params[i]!.name, subArgs[i]!) :: extraSubsts
                curIm := nextIm
                pos := pos + 1
              | none => return ← evalErr s!"Missing nested instance '{qualKey}'." .eval
            | none => return ← evalErr s!"Unknown nested instance '{subAlias}' in '{curIm.aliasName}'." .eval
          | _ => return ← evalErr "Unsupported intermediate subexpression selector." .unsupported
        -- Final selector must be the target operator in `curIm`
        match selectors[pos]! with
        | .name opName opArgs =>
          if isStandardModule curIm.moduleName then
            return ← evalStdApply ctx opName opArgs curSt
          match curIm.opDefs.get? opName with
          | some od =>
            if opArgs.isEmpty && od.params.isEmpty then
              if od.isFuncDef then
                evalRecursiveFunc {
                  ctx with
                  locals := []
                  moduleScope := some curIm.moduleName
                  substs := extraSubsts
                  depth := ctx.depth + 1
                } od.name od.body curSt
              else
                evalExprCore {
                  ctx with
                  locals := []
                  moduleScope := some curIm.moduleName
                  substs := extraSubsts
                  depth := ctx.depth + 1
                } od.body curSt
            else
              callWithParams ctx od.params od.body [] (some curIm.moduleName) extraSubsts opArgs curSt
          | none =>
            evalErr s!"Operator '{opName}' not found in instance '{curIm.aliasName}' (module '{curIm.moduleName}')." .eval
        | _ =>
          evalErr "Unsupported final subexpression selector." .unsupported
    | _ =>
      evalErr "Unsupported subexpression selector syntax." .unsupported

  -- Action & Init State Solver

  /-- Evaluate `ENABLED actionExpr` by checking if at least one complete successor exists. -/
  partial def evalEnabledCore (ctx : EvalCtx) (actionExpr : Expr) (st : EvalState) :
      EvalM (Bool × EvalState) := do
    let emptyNext : Array (Option TlaValue) := Array.replicate ctx.env.varNames.size none
    let (succs, st1) ← solveAction { ctx with nextState := some emptyNext, primed := false } false actionExpr emptyNext st
    return (!succs.isEmpty, st1)

  /-- Determine if an expression statically refers to a state variable (or primed variable when `!isInit`),
      returning its variable slot index if assignable (respecting `INSTANCE WITH` substitutions and
      call-by-name action parameter thunks like `M!Jump(x, x')`). -/
  partial def extractAssignTarget (ctx : EvalCtx) (isInit : Bool) (e : Expr) : Option Nat :=
    if isInit then
      match e with
      | .ident name =>
        match lookupLocal ctx.locals name with
        | some (.thunk expr capLoc capMod capSubst) =>
          extractAssignTarget { ctx with locals := capLoc, moduleScope := capMod, substs := capSubst } true expr
        | some _ => none
        | none =>
          match lookupSubst ctx.substs name with
          | some repl => extractAssignTarget { ctx with substs := [], moduleScope := none } true repl
          | none => ctx.env.varIndex.get? name
      | .label _ _ b => extractAssignTarget ctx isInit b
      | _ => none
    else
      match e with
      | .ident name =>
        -- A call-by-name thunk parameter bound to a primed expression (e.g. `b` bound to `x'` in `M!Jump(x, x')`)!
        match lookupLocal ctx.locals name with
        | some (.thunk expr capLoc capMod capSubst) =>
          extractAssignTarget { ctx with locals := capLoc, moduleScope := capMod, substs := capSubst } false expr
        | _ => none
      | .unary .prime inner =>
        match inner with
        | .ident name =>
          match lookupLocal ctx.locals name with
          | some (.thunk expr capLoc capMod capSubst) =>
            extractAssignTarget { ctx with locals := capLoc, moduleScope := capMod, substs := capSubst } true expr
          | some _ => none
          | none =>
            match lookupSubst ctx.substs name with
            | some repl => extractAssignTarget { ctx with substs := [], moduleScope := none } true repl
            | none => ctx.env.varIndex.get? name
        | _ => none
      | .label _ _ b => extractAssignTarget ctx isInit b
      | _ => none

  /-- Extract tuple of assignable variable indices for `<<x, y>>' = e` or `<<x', y'>> = e`. -/
  partial def extractTupleTargets (ctx : EvalCtx) (isInit : Bool) (e : Expr) : Option (Array Nat) :=
    let elemsOpt : Option (Array Expr) :=
      if isInit then
        match e with | .tuple xs => some xs | _ => none
      else
        match e with
        | .unary .prime (.tuple xs) => some (xs.map fun x => .unary .prime x)
        | .tuple xs => some xs
        | _ => none
    match elemsOpt with
    | none => none
    | some xs =>
      let idxs := xs.filterMap (extractAssignTarget ctx isInit)
      if idxs.size == xs.size then some idxs else none

  /-- Strictly sequential `UNCHANGED target` solver matching TLC `Tool.java#processUnchangedImpl`:
      - Tuple `<<e1, e2, ...>>`: processes components strictly left-to-right (so `UNCHANGED <<x, x + 1>>`
        assigns `x'` before comparing `(x + 1)' = x + 1`, while `UNCHANGED <<x + 1, x>>` fails).
      - Variables, 0-arity operator aliases, `INSTANCE WITH` substitutions, and call-by-name action
        parameter thunks (`Op(x) == UNCHANGED x`, `Op(<<x, y>>) == UNCHANGED <<x, y>>`): assign in place.
      - Arbitrary expressions: compare `before = after` under the current `partialSt`. -/
  partial def solveUnchanged (ctx : EvalCtx) (target : Expr)
      (partialSt : Array (Option TlaValue)) (st : EvalState)
      (vis : Std.HashSet String := {}) :
      EvalM (Option (Array (Option TlaValue)) × EvalState) := do
    let maxSz := st.runtime.maxSetSize
    match target with
    | .label _ _ b => solveUnchanged ctx b partialSt st vis
    | .tuple elems =>
      let mut curP := partialSt
      let mut curSt := st
      for el in elems do
        match ← solveUnchanged ctx el curP curSt vis with
        | (none, st') => return (none, st')
        | (some p', st') =>
          curP := p'
          curSt := st'
      return (some curP, curSt)
    | .ident name =>
      match lookupLocal ctx.locals name with
      | some (.thunk expr capLoc capMod capSubst) =>
        solveUnchanged { ctx with locals := capLoc, moduleScope := capMod, substs := capSubst } expr partialSt st vis
      | some (.op opName params body isFuncDef capLoc) =>
        if params.isEmpty && !isFuncDef && !vis.contains opName then
          solveUnchanged { ctx with locals := capLoc } body partialSt st (vis.insert opName)
        else
          let (ok, st1) ← evalUnchanged (makeSolverCtx ctx false partialSt) target st
          return (if ok then some partialSt else none, st1)
      | some _ =>
        let (ok, st1) ← evalUnchanged (makeSolverCtx ctx false partialSt) target st
        return (if ok then some partialSt else none, st1)
      | none =>
        match lookupSubst ctx.substs name with
        | some repl =>
          solveUnchanged { ctx with substs := [], moduleScope := none } repl partialSt st vis
        | none =>
          match ctx.env.varIndex.get? name with
          | some idx =>
            match ctx.curState.getD idx none with
            | none => return ← unassignedErr name false
            | some curVal =>
              let pOpt ← assignVarSlot partialSt idx curVal maxSz
              return (pOpt, st)
          | none =>
            if !vis.contains name then
              match resolveOpDef ctx name with
              | some od =>
                if od.params.isEmpty && !od.isFuncDef then
                  return ← solveUnchanged { ctx with locals := [] } od.body partialSt st (vis.insert name)
              | none => pure ()
            let (ok, st1) ← evalUnchanged (makeSolverCtx ctx false partialSt) target st
            return (if ok then some partialSt else none, st1)
    | _ =>
      let (ok, st1) ← evalUnchanged (makeSolverCtx ctx false partialSt) target st
      return (if ok then some partialSt else none, st1)

  /-- Assign a single variable slot `idx := val` in `partialSt`, or check equality if already assigned. -/
  partial def assignVarSlot (partialSt : Array (Option TlaValue)) (idx : Nat) (val : TlaValue)
      (maxSz : Nat) : EvalM (Option (Array (Option TlaValue))) := do
    match partialSt.getD idx none with
    | none => return some (partialSt.set! idx (some val))
    | some existing =>
      if ← tlaEqual existing val maxSz then
        return some partialSt
      else
        return none

  /-- Build evaluation context appropriate for evaluating an expression inside `solveAction`. -/
  @[inline] partial def makeSolverCtx (ctx : EvalCtx) (isInit : Bool) (partialSt : Array (Option TlaValue)) :
      EvalCtx :=
    if isInit then
      { ctx with curState := partialSt, nextState := none, primed := false }
    else
      { ctx with nextState := some partialSt, primed := false }

  /-- Core nondeterministic state-assignment solver for `Init` (`isInit = true`) and `Next` (`isInit = false`).
      Returns all partial states satisfying `e` starting from `partialSt`. -/
  partial def solveAction (ctx : EvalCtx) (isInit : Bool) (e : Expr)
      (partialSt : Array (Option TlaValue)) (st : EvalState) :
      EvalM (Array (Array (Option TlaValue)) × EvalState) := do
    if ctx.depth ≥ ctx.maxDepth then
      return ← evalErr "Maximum recursion depth exceeded in action solver." .eval
    let maxSz := st.runtime.maxSetSize
    let evalCtx := makeSolverCtx ctx isInit partialSt
    match e with
    | .boolLit true => return (#[partialSt], st)
    | .boolLit false => return (#[], st)
    | .label _ _ body =>
      solveAction ctx isInit body partialSt st
    | .conj _ _ =>
      let flat := e.flattenConj
      solveConjList ctx isInit flat.toList [] #[partialSt] st
    | .disj items _ =>
      let mut curSt := st
      let mut out : Array (Array (Option TlaValue)) := #[]
      for item in items do
        let (branchRes, st') ← solveAction ctx isInit item partialSt curSt
        curSt := st'
        out := out ++ branchRes
      return (out, curSt)
    | .existsExpr bounds body =>
      solveExists ctx isInit bounds 0 body partialSt st
    | .forallExpr bounds body =>
      solveForall ctx isInit bounds 0 body #[partialSt] st
    | .ite cond thenBr elseBr =>
      let (cv, st1) ← evalExprCore evalCtx cond st
      if ← asBool cv then
        solveAction ctx isInit thenBr partialSt st1
      else
        solveAction ctx isInit elseBr partialSt st1
    | .caseExpr arms other =>
      let mut curSt := st
      for arm in arms do
        let (cv, st') ← evalExprCore evalCtx arm.cond curSt
        curSt := st'
        if ← asBool cv then
          return ← solveAction ctx isInit arm.body partialSt curSt
      match other with
      | some otherBr => solveAction ctx isInit otherBr partialSt curSt
      | none => evalErr "No CASE arm matched in action." .eval
    | .letIn defs body =>
      let ctx' := bindLetDecls ctx defs
      solveAction ctx' isInit body partialSt st
    | .unary .unchanged target =>
      if isInit then
        return ← evalErr "UNCHANGED is not valid in Init predicate." .eval
      match ← solveUnchanged evalCtx target partialSt st with
      | (some p', st1) => return (#[p'], st1)
      | (none, st1) => return (#[], st1)
    | .boxAction act sub =>
      if isInit then
        return ← evalErr "[A]_v is not valid in Init predicate." .eval
      let (r1, st1) ← solveAction ctx false act partialSt st
      let (r2, st2) ← solveAction ctx false (.unary .unchanged sub) partialSt st1
      return (r1 ++ r2, st2)
    | .angleAction act sub =>
      if isInit then
        return ← evalErr "<<A>>_v is not valid in Init predicate." .eval
      let (r1, st1) ← solveAction ctx false act partialSt st
      let mut curSt := st1
      let mut kept : Array (Array (Option TlaValue)) := #[]
      for cand in r1 do
        let (unch, st') ← evalUnchanged (makeSolverCtx ctx false cand) sub curSt
        curSt := st'
        if !unch then
          kept := kept.push cand
      return (kept, curSt)
    | .binary .eq lhs rhs =>
      -- Check `x' = e`, `e = x'`, `<<x, y>>' = e`, or guard equality
      match extractAssignTarget evalCtx isInit lhs with
      | some idx =>
        let (val, st1) ← evalExprCore evalCtx rhs st
        match ← assignVarSlot partialSt idx val maxSz with
        | some p' => return (#[p'], st1)
        | none => return (#[], st1)
      | none =>
        match extractAssignTarget evalCtx isInit rhs with
        | some idx =>
          let (val, st1) ← evalExprCore evalCtx lhs st
          match ← assignVarSlot partialSt idx val maxSz with
          | some p' => return (#[p'], st1)
          | none => return (#[], st1)
        | none =>
          match extractTupleTargets evalCtx isInit lhs with
          | some idxs =>
            let (val, st1) ← evalExprCore evalCtx rhs st
            let seq ← asSequence val
            if seq.size != idxs.size then return (#[], st1)
            let mut p := partialSt
            for i in [:idxs.size] do
              match ← assignVarSlot p idxs[i]! seq[i]! maxSz with
              | some p' => p := p'
              | none => return (#[], st1)
            return (#[p], st1)
          | none =>
            let (v, st1) ← evalExprCore evalCtx e st
            return (if ← asBool v then #[partialSt] else #[], st1)
    | .binary .mem lhs rhs =>
      match extractAssignTarget evalCtx isInit lhs with
      | some idx =>
        match partialSt.getD idx none with
        | none =>
          let (setVal, st1) ← evalExprCore evalCtx rhs st
          let elems ← toSetArray setVal maxSz
          let mut out : Array (Array (Option TlaValue)) := Array.mkEmpty elems.size
          for elem in elems do
            out := out.push (partialSt.set! idx (some elem))
          return (out, st1)
        | some existing =>
          let (setVal, st1) ← evalExprCore evalCtx rhs st
          let ok ← isMember existing setVal maxSz
          return (if ok then #[partialSt] else #[], st1)
      | none =>
        let (v, st1) ← evalExprCore evalCtx e st
        return (if ← asBool v then #[partialSt] else #[], st1)
    | .binary .subseteq lhs rhs =>
      match extractAssignTarget evalCtx isInit lhs with
      | some idx =>
        match partialSt.getD idx none with
        | none =>
          let (setVal, st1) ← evalExprCore evalCtx rhs st
          let subsets ← toSetArray (.lazySet (.subset setVal)) maxSz
          let mut out : Array (Array (Option TlaValue)) := Array.mkEmpty subsets.size
          for sub in subsets do
            out := out.push (partialSt.set! idx (some sub))
          return (out, st1)
        | some existing =>
          let (setVal, st1) ← evalExprCore evalCtx rhs st
          let ok ← isSubset existing setVal maxSz
          return (if ok then #[partialSt] else #[], st1)
      | none =>
        let (v, st1) ← evalExprCore evalCtx e st
        return (if ← asBool v then #[partialSt] else #[], st1)
    | .binary .implies lhs rhs =>
      -- `P => Q` in action position: if `P` is false keep `partialSt`, else solve `Q`!
      let (lv, st1) ← evalExprCore evalCtx lhs st
      if !(← asBool lv) then return (#[partialSt], st1)
      solveAction ctx isInit rhs partialSt st1
    | .ident name =>
      if name.contains '!' then
        solveSubexprAction ctx isInit (splitQualifiedSelectors name #[]) partialSt st
      else
      -- Unfold 0-arity user/local operator as an action (or evaluate bool variable/constant as guard)
      match lookupLocal ctx.locals name with
      | some (.op opName params body isFuncDef captured) =>
        if params.isEmpty && !isFuncDef then
          let selfLoc := (opName, .op opName params body isFuncDef captured) :: captured
          return ← solveAction { ctx with locals := selfLoc, depth := ctx.depth + 1 } isInit body partialSt st
        else
          let (v, st1) ← evalExprCore evalCtx e st
          return (if ← asBool v then #[partialSt] else #[], st1)
      | some (.val v) =>
        return (if ← asBool v then #[partialSt] else #[], st)
      | some (.thunk expr capLoc capMod capSubst) =>
        solveAction { ctx with locals := capLoc, moduleScope := capMod, substs := capSubst, depth := ctx.depth + 1 } isInit expr partialSt st
      | _ =>
        match resolveOpDef ctx name with
        | some od =>
          if od.params.isEmpty && !od.isFuncDef then
            solveAction { ctx with locals := [], depth := ctx.depth + 1 } isInit od.body partialSt st
          else
            let (v, st1) ← evalExprCore evalCtx e st
            return (if ← asBool v then #[partialSt] else #[], st1)
        | none =>
          let (v, st1) ← evalExprCore evalCtx e st
          return (if ← asBool v then #[partialSt] else #[], st1)
    | .apply op args =>
      if op.contains '!' then
        solveSubexprAction ctx isInit (splitQualifiedSelectors op args) partialSt st
      else
      -- Unfold user/local operator application as an action
      match lookupLocal ctx.locals op with
      | some (.op _ params body _ captured) =>
        solveOpAction ctx isInit params body captured ctx.moduleScope ctx.substs args partialSt st
      | _ =>
        match resolveOpDef ctx op with
        | some od =>
          solveOpAction ctx isInit od.params od.body [] ctx.moduleScope ctx.substs args partialSt st
        | none =>
          let (v, st1) ← evalExprCore evalCtx e st
          return (if ← asBool v then #[partialSt] else #[], st1)
    | .subexpr selectors =>
      -- Unfold `INSTANCE!Action(args)` as an action
      solveSubexprAction ctx isInit selectors partialSt st
    | _ =>
      -- Any other expression is a boolean guard predicate
      let (v, st1) ← evalExprCore evalCtx e st
      return (if ← asBool v then #[partialSt] else #[], st1)

  /-- Unfold a parameterized operator call as an action, using call-by-name thunks for arguments
      that may reference state variables or primed expressions (e.g. `M!Jump(x, x')`, `Op(x)`). -/
  partial def solveOpAction (ctx : EvalCtx) (isInit : Bool) (params : Array OpParam) (body : Expr)
      (baseLocals : List (String × LocalBinding)) (modScope : Option String) (substs : List (String × Expr))
      (args : Array Expr) (partialSt : Array (Option TlaValue)) (st : EvalState) :
      EvalM (Array (Array (Option TlaValue)) × EvalState) := do
    if params.size != args.size then
      return ← evalErr s!"Action operator expected {params.size} argument(s), got {args.size}." .eval
    let evalCtx := makeSolverCtx ctx isInit partialSt
    let mut curSt := st
    let mut callLocals := baseLocals
    for i in [:params.size] do
      let p := params[i]!
      let a := args[i]!
      if p.arity > 0 then
        let b ← bindHigherOrderArg evalCtx a p.arity
        callLocals := (p.name, b) :: callLocals
      else if exprMayNeedThunk evalCtx a then
        callLocals := (p.name, .thunk a ctx.locals ctx.moduleScope ctx.substs) :: callLocals
      else
        match evalExprCore evalCtx a curSt with
        | .ok (v, st') =>
          curSt := st'
          callLocals := (p.name, .val v) :: callLocals
        | .error e =>
          if isUnassignedErr e then
            callLocals := (p.name, .thunk a ctx.locals ctx.moduleScope ctx.substs) :: callLocals
          else
            return ← .error e
    solveAction {
      ctx with
      locals := callLocals
      moduleScope := modScope
      substs := substs
      depth := ctx.depth + 1
    } isInit body partialSt curSt

  /-- Unfold `M!Action(args)` or `M1!M2!Action(args)` as an action. -/
  partial def solveSubexprAction (ctx : EvalCtx) (isInit : Bool) (selectors : Array SubexprSelector)
      (partialSt : Array (Option TlaValue)) (st : EvalState) :
      EvalM (Array (Array (Option TlaValue)) × EvalState) := do
    let evalCtx := makeSolverCtx ctx isInit partialSt
    if selectors.size ≥ 2 then
      match selectors[0]! with
      | .name headName headArgs =>
        let mut extraSubsts : List (String × Expr) := []
        -- Handle local `LET` `INSTANCE`
        if selectors.size == 2 then
          if let some (.inst instDecl _) := lookupLocal ctx.locals headName then
            for s in instDecl.substitutions do
              extraSubsts := (s.target, s.expr) :: extraSubsts
            for i in [:min instDecl.params.size headArgs.size] do
              extraSubsts := (instDecl.params[i]!.name, headArgs[i]!) :: extraSubsts
            if let .name opName opArgs := selectors[1]! then
              if let some od := ctx.env.moduleOpDefs.get? (instDecl.moduleName, opName) then
                return ← solveOpAction ctx isInit od.params od.body [] (some instDecl.moduleName) extraSubsts opArgs partialSt st
        -- Handle top-level / nested `INSTANCE` chains
        if let some im0 := ctx.env.instances.get? headName then
          for s in im0.substs do
            extraSubsts := (s.target, s.expr) :: extraSubsts
          for i in [:min im0.params.size headArgs.size] do
            extraSubsts := (im0.params[i]!.name, headArgs[i]!) :: extraSubsts
          let mut curIm := im0
          let mut pos : Nat := 1
          let mut okChain := true
          while pos + 1 < selectors.size do
            match selectors[pos]! with
            | .name subAlias subArgs =>
              match curIm.subInstances.get? subAlias >>= ctx.env.instances.get? with
              | some nextIm =>
                for s in nextIm.substs do
                  extraSubsts := (s.target, s.expr) :: extraSubsts
                for i in [:min nextIm.params.size subArgs.size] do
                  extraSubsts := (nextIm.params[i]!.name, subArgs[i]!) :: extraSubsts
                curIm := nextIm
                pos := pos + 1
              | none => okChain := false; break
            | _ => okChain := false; break
          if okChain then
            if let .name opName opArgs := selectors[pos]! then
              if let some od := curIm.opDefs.get? opName then
                return ← solveOpAction ctx isInit od.params od.body [] (some curIm.moduleName) extraSubsts opArgs partialSt st
      | _ => pure ()
    let (v, st1) ← evalExprCore evalCtx (.subexpr selectors) st
    return (if ← asBool v then #[partialSt] else #[], st1)

  /-- Thread a list of conjuncts across a set of partial states, deferring any conjunct that hits
      an unassigned variable until remaining conjuncts have assigned more variables. -/
  partial def solveConjList (ctx : EvalCtx) (isInit : Bool)
      (conjuncts : List Expr) (deferred : List Expr)
      (states : Array (Array (Option TlaValue))) (st : EvalState) :
      EvalM (Array (Array (Option TlaValue)) × EvalState) := do
    if states.isEmpty then
      return (#[], st)
    match conjuncts with
    | [] =>
      if deferred.isEmpty then
        return (states, st)
      else
        -- Retry deferred conjuncts once more (if still unassigned, report the error)
        let mut curStates := states
        let mut curSt := st
        for c in deferred.reverse do
          let mut nextStates : Array (Array (Option TlaValue)) := #[]
          for ps in curStates do
            let (res, st') ← solveAction ctx isInit c ps curSt
            curSt := st'
            nextStates := nextStates ++ res
          curStates := nextStates
          if curStates.isEmpty then return (#[], curSt)
        return (curStates, curSt)
    | c :: rest =>
      let mut curSt := st
      let mut nextStates : Array (Array (Option TlaValue)) := #[]
      let mut wasDeferred := false
      for ps in states do
        match solveAction ctx isInit c ps curSt with
        | .ok (res, st') =>
          curSt := st'
          nextStates := nextStates ++ res
        | .error e =>
          if isUnassignedErr e && !rest.isEmpty then
            wasDeferred := true
            break
          else
            return ← .error e
      if wasDeferred then
        solveConjList ctx isInit rest (c :: deferred) states st
      else
        solveConjList ctx isInit rest deferred nextStates curSt

  /-- Nondeterministic existential `\E x \in S : action` solver. -/
  partial def solveExists (ctx : EvalCtx) (isInit : Bool) (bounds : Array Bound) (idx : Nat)
      (body : Expr) (partialSt : Array (Option TlaValue)) (st : EvalState) :
      EvalM (Array (Array (Option TlaValue)) × EvalState) := do
    if h : idx < bounds.size then
      let b := bounds[idx]
      let evalCtx := makeSolverCtx ctx isInit partialSt
      let (domVal, st1) ← evalExprCore evalCtx b.domain st
      let elems ← toSetArray domVal st1.runtime.maxSetSize
      let mut curSt := st1
      let mut out : Array (Array (Option TlaValue)) := #[]
      for elem in elems do
        let loc' ← bindPattern b.pattern elem ctx.locals
        let (res, st') ← solveExists { ctx with locals := loc' } isInit bounds (idx + 1) body partialSt curSt
        curSt := st'
        out := out ++ res
      return (out, curSt)
    else
      solveAction ctx isInit body partialSt st

  /-- Universal `\A x \in S : action` solver (conjunction over all bound elements). -/
  partial def solveForall (ctx : EvalCtx) (isInit : Bool) (bounds : Array Bound) (idx : Nat)
      (body : Expr) (states : Array (Array (Option TlaValue))) (st : EvalState) :
      EvalM (Array (Array (Option TlaValue)) × EvalState) := do
    if states.isEmpty then return (#[], st)
    if h : idx < bounds.size then
      let b := bounds[idx]
      let mut curStates := states
      let mut curSt := st
      -- Evaluate domain per partial state (or once if constant)
      let mut out : Array (Array (Option TlaValue)) := #[]
      for ps in curStates do
        let evalCtx := makeSolverCtx ctx isInit ps
        let (domVal, st1) ← evalExprCore evalCtx b.domain curSt
        curSt := st1
        let elems ← toSetArray domVal curSt.runtime.maxSetSize
        let mut branchStates := #[ps]
        for elem in elems do
          let loc' ← bindPattern b.pattern elem ctx.locals
          let (bs', st') ← solveForall { ctx with locals := loc' } isInit bounds (idx + 1) body branchStates curSt
          curSt := st'
          branchStates := bs'
          if branchStates.isEmpty then break
        out := out ++ branchStates
      return (out, curSt)
    else
      let mut curSt := st
      let mut out : Array (Array (Option TlaValue)) := #[]
      for ps in states do
        let (res, st') ← solveAction ctx isInit body ps curSt
        curSt := st'
        out := out ++ res
      return (out, curSt)

end

/-! ### Public Evaluation & Successor Generation Entry Points -/

/-- General expression evaluator with optional current and next states. -/
def evalExpr (env : EvalEnv) (expr : Expr)
    (curState : Array (Option TlaValue))
    (nextState : Option (Array (Option TlaValue)) := none)
    (rt : TlcRuntime := {}) : EvalM (TlaValue × TlcRuntime) := do
  let ctx : EvalCtx := { env, curState, nextState }
  let st : EvalState := { runtime := { rt with maxSetSize := env.maxSetSize, modelRanks := env.modelRanks } }
  let (v, st') ← evalExprCore ctx expr st
  return (v, st'.runtime)

/-- Evaluate a constant-level expression (e.g. `ASSUME`, `SYMMETRY`, `POSTCONDITION`). -/
def evalConstExpr (env : EvalEnv) (expr : Expr) (rt : TlcRuntime := {}) :
    EvalM (TlaValue × TlcRuntime) :=
  evalExpr env expr (Array.replicate env.varNames.size none) none rt

/-- Evaluate a state-level expression (e.g. `INVARIANT`, `CONSTRAINT`, `VIEW`, `ALIAS`). -/
def evalStateExpr (env : EvalEnv) (expr : Expr) (state : Array TlaValue) (rt : TlcRuntime := {}) :
    EvalM (TlaValue × TlcRuntime) :=
  evalExpr env expr (toOptState state) none rt

/-- Evaluate an action-level expression on a concrete transition `(curState, nextState)`
    (e.g. `ACTION_CONSTRAINT`, `[][A]_v` action property, fairness). -/
def evalTransitionExpr (env : EvalEnv) (expr : Expr)
    (curState nextState : Array TlaValue) (rt : TlcRuntime := {}) :
    EvalM (TlaValue × TlcRuntime) :=
  evalExpr env expr (toOptState curState) (some (toOptState nextState)) rt

/-- Generate all initial states satisfying `Init`. -/
def evalInit (env : EvalEnv) (initExpr : Expr) (rt : TlcRuntime := {}) :
    EvalM (Array (Array TlaValue) × TlcRuntime) := do
  let emptyPartial : Array (Option TlaValue) := Array.replicate env.varNames.size none
  let ctx : EvalCtx := { env, curState := emptyPartial }
  let st : EvalState := { runtime := { rt with maxSetSize := env.maxSetSize, modelRanks := env.modelRanks } }
  let (partials, st') ← solveAction ctx true initExpr emptyPartial st
  let mut states : Array (Array TlaValue) := Array.mkEmpty partials.size
  for p in partials do
    states := states.push (← finalizePartialState env p)
  return (states, st'.runtime)

/-- Generate all successor states of `curState` for a single action expression, tagged with
    `actionName` and `actionIdx`. -/
def evalAction (env : EvalEnv) (actionExpr : Expr) (curState : Array TlaValue)
    (actionName : String := "Next") (actionIdx : Nat := 0) (rt : TlcRuntime := {}) :
    EvalM (Array ActionSuccessor × TlcRuntime) := do
  let emptyNext : Array (Option TlaValue) := Array.replicate env.varNames.size none
  let ctx : EvalCtx := { env, curState := toOptState curState, nextState := some emptyNext }
  let st : EvalState := { runtime := { rt with maxSetSize := env.maxSetSize, modelRanks := env.modelRanks } }
  let (partials, st') ← solveAction ctx false actionExpr emptyNext st
  let mut succs : Array ActionSuccessor := Array.mkEmpty partials.size
  for p in partials do
    let full ← finalizePartialState env p
    succs := succs.push { state := full, actionName, actionIdx }
  return (succs, st'.runtime)

/-- Generate all successor states of `curState` across all top-level `Next` action disjuncts,
    tracking which action disjunct fired for each successor. -/
def evalNext (env : EvalEnv) (actions : Array ActionDisjunct) (curState : Array TlaValue)
    (rt : TlcRuntime := {}) : EvalM (Array ActionSuccessor × TlcRuntime) := do
  let mut curRt := rt
  let mut allSuccs : Array ActionSuccessor := #[]
  for act in actions do
    let (succs, rt') ← evalAction env act.expr curState act.name act.index curRt
    curRt := rt'
    allSuccs := allSuccs ++ succs
  return (allSuccs, curRt)

/-- Check `ENABLED actionExpr` in concrete state `curState`. -/
def evalEnabled (env : EvalEnv) (actionExpr : Expr) (curState : Array TlaValue)
    (rt : TlcRuntime := {}) : EvalM (Bool × TlcRuntime) := do
  let emptyNext : Array (Option TlaValue) := Array.replicate env.varNames.size none
  let ctx : EvalCtx := { env, curState := toOptState curState, nextState := some emptyNext }
  let st : EvalState := { runtime := { rt with maxSetSize := env.maxSetSize, modelRanks := env.modelRanks } }
  let (b, st') ← evalEnabledCore ctx actionExpr st
  return (b, st'.runtime)

end Tla.Core
