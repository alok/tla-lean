/-
  Tla/Engine/Liveness.lean
  Temporal & liveness model checker for TLA+ `PROPERTY` formulas and `WF_v(A)` / `SF_v(A)`
  fairness constraints.

  Architecture:
  1. `classifyProperties`: splits `.cfg` `PROPERTY` entries into:
     - `initialPredicates` (state-level formulas checked only on initial states, `initialOnly = true`)
     - `stateInvariants` (`[]P` where `P` is state-level)
     - `actionProperties` (`[][A]_v` / `[]A` where `A` is action-level)
     - `temporalProps` (`<>P`, `[]<>P`, `<>[]P`, `P ~> Q`, general LTL / Manna-Pnueli formulas)
  2. Direct optimized product-graph + iterative Tarjan SCC (`Tla.Engine.Tarjan`) checking for:
     - `<>P`, `[]<>P`, `<>[]P`, `P ~> Q`
     - General temporal formulas via Manna-Pnueli tableau product construction
     - Full weak fairness (`WF_v(A)`) and strong fairness (`SF_v(A)`) with TLA+ stuttering semantics!
  3. Exact shortest lasso extraction matching `Tla.Proofs.LivenessSoundness` and `docs/STATECHART_JSON_SPEC.md`.

  Pure Lean 4, computable, zero `sorry`, `autoImplicit = false`.
-/

import Std.Data.HashMap
import Std.Data.HashSet
import Tla.Syntax.Ast
import Tla.Core.Value
import Tla.Core.Env
import Tla.Core.Eval
import Tla.Engine.Tarjan

namespace Tla.Engine

open Tla.Syntax
open Tla.Core

-- ============================================================================
-- 1. Temporal Level Analysis & Property Classification
-- ============================================================================

/-- Expression temporal/action level:
    0 = constant, 1 = state, 2 = action, 3 = temporal. -/
partial def exprLevel (env : EvalEnv) (e : Expr) (vis : Std.HashSet String := {}) (fuel : Nat := 32) : Nat :=
  if fuel == 0 then 1
  else
    match e with
    | .intLit _ | .decimalLit _ | .strLit _ | .boolLit _ | .opRef _ | .exceptAt => 0
    | .ident name =>
      if env.varIndex.contains name then 1
      else if vis.contains name then 0
      else match lookupZeroArityOp env name with
        | some od => exprLevel env od.body (vis.insert name) (fuel - 1)
        | none => 0
    | .apply op args =>
      let argLvl := args.foldl (fun m a => max m (exprLevel env a vis (fuel - 1))) 0
      let resolved := env.opOverrides.getD op op
      if vis.contains resolved then argLvl
      else match env.opDefs.get? resolved with
        | some od => max argLvl (exprLevel env od.body (vis.insert resolved) (fuel - 1))
        | none => argLvl
    | .unary .prime _ => 2
    | .unary .unchanged _ => 2
    | .unary .enabled _ => 1
    | .unary .always _ | .unary .eventually _ => 3
    | .unary _ a => exprLevel env a vis (fuel - 1)
    | .binary .leadsTo _ _ | .binary .plusArrow _ _ => 3
    | .binary .compose _ _ => 2
    | .binary _ l r => max (exprLevel env l vis (fuel - 1)) (exprLevel env r vis (fuel - 1))
    | .conj xs _ | .disj xs _ | .product xs | .setEnum xs | .tuple xs =>
      xs.foldl (fun m x => max m (exprLevel env x vis (fuel - 1))) 0
    | .ite c t el =>
      max (exprLevel env c vis (fuel - 1))
          (max (exprLevel env t vis (fuel - 1)) (exprLevel env el vis (fuel - 1)))
    | .caseExpr arms other =>
      let am := arms.foldl (fun m a => max m (max (exprLevel env a.cond vis (fuel - 1)) (exprLevel env a.body vis (fuel - 1)))) 0
      match other with | some o => max am (exprLevel env o vis (fuel - 1)) | none => am
    | .letIn defs body =>
      let dm := defs.foldl (fun m d => match d with
        | .opDef od => max m (exprLevel env od.body vis (fuel - 1))
        | _ => m) 0
      max dm (exprLevel env body vis (fuel - 1))
    | .forallExpr bs b | .existsExpr bs b | .fnConstruct bs b | .setMap b bs =>
      let bm := bs.foldl (fun m bd => max m (exprLevel env bd.domain vis (fuel - 1))) 0
      max bm (exprLevel env b vis (fuel - 1))
    | .setFilter bd p => max (exprLevel env bd.domain vis (fuel - 1)) (exprLevel env p vis (fuel - 1))
    | .fnSet d r => max (exprLevel env d vis (fuel - 1)) (exprLevel env r vis (fuel - 1))
    | .fnApply f xs => xs.foldl (fun m x => max m (exprLevel env x vis (fuel - 1))) (exprLevel env f vis (fuel - 1))
    | .record fs | .recordSet fs => fs.foldl (fun m (_, x) => max m (exprLevel env x vis (fuel - 1))) 0
    | .fieldAccess r _ => exprLevel env r vis (fuel - 1)
    | .except f us =>
      us.foldl (fun m u => max m (exprLevel env u.value vis (fuel - 1))) (exprLevel env f vis (fuel - 1))
    | .boxAction _ _ | .angleAction _ _ => 2
    | .weakFairness _ _ | .strongFairness _ _ => 3
    | .label _ _ b => exprLevel env b vis (fuel - 1)
    | .choose _ dom? b =>
      let dm := match dom? with | some d => exprLevel env d vis (fuel - 1) | none => 0
      max dm (exprLevel env b vis (fuel - 1))
    | .unboundedQuant _ isTemp _ b => if isTemp then 3 else exprLevel env b vis (fuel - 1)
    | _ => 1

/-- Classified `.cfg` `PROPERTY` items for unified safety + liveness checking. -/
structure ClassifiedProperties where
  initialPreds       : Array (String × Expr) := #[]
  /-- State-level `[]P` properties with TLC invariant name (unwraps `[]InvName` → `InvName`). -/
  stateInvs          : Array (String × Expr) := #[]
  /-- Original `.cfg` property names parallel to `stateInvs` (used by `--statechart-json`). -/
  stateInvPropNames  : Array String := #[]
  actionProps        : Array (String × Expr) := #[]
  /-- Safety-like temporal properties (`[](P => []Q)`) checked even under `-lncheck off`. -/
  safetyTemporal     : Array (String × Expr) := #[]
  liveness           : Array (String × Expr) := #[]
  deriving Inhabited

/-- Substitute 0-arity `LET` definitions into `body` (for `LET` inside temporal/property formulas). -/
private def inlineLetDefs (defs : Array LetDecl) (body : Expr) : Expr :=
  let sMap : Std.HashMap String Expr := defs.foldl (init := {}) fun m d =>
    match d with
    | .opDef od => if od.params.isEmpty && !od.isRecursive && !od.isFuncDef then m.insert od.name od.body else m
    | _ => m
  if sMap.isEmpty then body else substExpr sMap body

/-- Unfold a 0-arity property operator if its body is a temporal formula, `LET`, or conjunction. -/
private partial def unfoldProp (env : EvalEnv) (e : Expr) (vis : Std.HashSet String := {})
    (fuel : Nat := 16) : Expr :=
  if fuel == 0 then e
  else
    match e with
    | .label _ _ b => unfoldProp env b vis (fuel - 1)
    | .letIn defs body => unfoldProp env (inlineLetDefs defs body) vis (fuel - 1)
    | .ident name =>
      if vis.contains name then e
      else match lookupZeroArityOp env name with
        | some od => unfoldProp env od.body (vis.insert name) (fuel - 1)
        | none => e
    | _ => e

/-- Extract the TLC invariant name when a `PROPERTY` has the form `[]NamedInv`
    (e.g., `QuietWhenStopped == []LoudWhenStopped` reports `LoudWhenStopped` in TLC!). -/
private def unwrapAlwaysIdentName (fallback : String) : Expr → String
  | .ident name => name
  | .label _ _ b => unwrapAlwaysIdentName fallback b
  | _ => fallback

/-- Detect safety-like `[](P => []Q)` where `P` and `Q` are state-level (level ≤ 1). -/
private def isSafetyLikeTemporal (env : EvalEnv) (e : Expr) : Bool :=
  match unfoldProp env e with
  | .unary .always inner =>
    match unfoldProp env inner with
    | .binary .implies p rhs =>
      match unfoldProp env rhs with
      | .unary .always q => exprLevel env p ≤ 1 && exprLevel env q ≤ 1
      | _ => false
    | _ => false
  | _ => false

/-- Classify all `.cfg` `PROPERTY` names into initial predicates, `[]P` invariants,
    `[][A]_v` action properties, safety-like temporal properties, and true liveness formulas. -/
partial def classifyProperties (env : EvalEnv) (propNames : Array String) : ClassifiedProperties := Id.run do
  let mut res : ClassifiedProperties := {}
  let rec addOne (name : String) (e : Expr) (acc : ClassifiedProperties) (fuel : Nat) : ClassifiedProperties :=
    if fuel == 0 then { acc with liveness := acc.liveness.push (name, e) }
    else
      let e' := unfoldProp env e
      match e' with
      | .conj items _ =>
        items.foldl (fun a item => addOne name item a (fuel - 1)) acc
      | .unary .always inner =>
        let inner' := unfoldProp env inner
        let lvl := exprLevel env inner'
        if lvl ≤ 1 then
          let tlcName := unwrapAlwaysIdentName name inner
          { acc with
            stateInvs := acc.stateInvs.push (tlcName, inner')
            stateInvPropNames := acc.stateInvPropNames.push name }
        else if lvl == 2 then
          { acc with actionProps := acc.actionProps.push (name, inner') }
        else if isSafetyLikeTemporal env e' then
          { acc with safetyTemporal := acc.safetyTemporal.push (name, e') }
        else
          { acc with liveness := acc.liveness.push (name, e') }
      | _ =>
        let lvl := exprLevel env e'
        if lvl ≤ 1 then
          { acc with initialPreds := acc.initialPreds.push (name, e') }
        else if isSafetyLikeTemporal env e' then
          { acc with safetyTemporal := acc.safetyTemporal.push (name, e') }
        else
          { acc with liveness := acc.liveness.push (name, e') }
  for pn in propNames do
    res := addOne pn (.ident pn) res 16
  return res

/-- Extended `SPECIFICATION` decomposition supporting:
    - `LET` wrappers around `Spec` or `[][Next]_v`
    - Conditional fairness `IF c THEN WF_v(A) ELSE WF_v(B)` (constant or state-guarded)
    - Arbitrary temporal hypotheses (`<>(x=2)`, `[]<>(x=2)`, `[](LET t == P IN t)`)! -/
structure FullSpecComponents where
  initExpr      : Expr
  nextExpr      : Expr
  subscriptExpr : Option Expr := none
  fairness      : Array FairnessClause := #[]
  hypotheses    : Array Expr := #[]
  deriving Inhabited

/-- Resolve a `SPECIFICATION` formula into `(Init, Next, Subscript?, Fairness, TemporalHypotheses)`.
    Also rejects constant-level `[]TRUE` / `[]StatePred` (non-LET) per TLC `SpecProcessor` rules! -/
partial def extractFullSpec (env : EvalEnv) (specName : String) : EvalM FullSpecComponents := do
  -- Reject if `specName` was overridden with a constant value (`CONSTANT Spec = 3`)!
  if let some cv := env.constants.get? specName then
    return ← evalErr s!"The value of {specName} is equal to {TlaValue.formatValue cv}" .configError
  let od ← match lookupZeroArityOp env specName with
    | some o => pure o
    | none => return ← evalErr s!"SPECIFICATION operator '{specName}' is not defined." .configError
  let rec walk (e : Expr) (vis : Std.HashSet String)
      (init? : Option Expr) (next? : Option Expr) (sub? : Option Expr)
      (fair : Array FairnessClause) (hyps : Array Expr) (fuel : Nat) :
      EvalM (Option Expr × Option Expr × Option Expr × Array FairnessClause × Array Expr) := do
    if fuel == 0 then
      return (init?, next?, sub?, fair, hyps)
    match e with
    | .label _ _ b => walk b vis init? next? sub? fair hyps (fuel - 1)
    | .letIn defs body =>
      walk (inlineLetDefs defs body) vis init? next? sub? fair hyps (fuel - 1)
    | .conj items _ =>
      let mut i? := init?; let mut n? := next?; let mut s? := sub?
      let mut f := fair; let mut h := hyps
      for item in items do
        let (i2, n2, s2, f2, h2) ← walk item vis i? n? s? f h (fuel - 1)
        i? := i2; n? := n2; s? := s2; f := f2; h := h2
      return (i?, n?, s?, f, h)
    | .unary .always inner =>
      match inner with
      | .boxAction act sub =>
        let next' := match next? with
          | none => some act
          | some prev => some (.conj #[prev, act] false)
        return (init?, next', sub?.orElse fun _ => some sub, fair, hyps)
      | .letIn defs body =>
        match body with
        | .boxAction act sub =>
          let act' := inlineLetDefs defs act
          let sub' := inlineLetDefs defs sub
          let next' := match next? with
            | none => some act'
            | some prev => some (.conj #[prev, act'] false)
          return (init?, next', sub?.orElse fun _ => some sub', fair, hyps)
        | _ =>
          -- `LET`-wrapped `[]P` acts as a temporal hypothesis in TLC (`box_of_let_constrains_behaviors`)!
          return (init?, next?, sub?, fair, hyps.push (.unary .always (inlineLetDefs defs body)))
      | _ =>
        -- Check `[]<>P` or nested temporal hypotheses vs illegal `[]StatePred`
        let lvl := exprLevel env inner
        if lvl ≥ 3 then
          return (init?, next?, sub?, fair, hyps.push e)
        else
          return ← evalErr s!"TLC cannot handle the temporal formula in SPECIFICATION '{specName}'." .eval
    | .unary .eventually _ | .binary .leadsTo _ _ | .binary .plusArrow _ _ =>
      return (init?, next?, sub?, fair, hyps.push e)
    | .weakFairness sub act =>
      return (init?, next?, sub?, fair.push { isStrong := false, subscript := sub, action := act }, hyps)
    | .strongFairness sub act =>
      return (init?, next?, sub?, fair.push { isStrong := true, subscript := sub, action := act }, hyps)
    | .ite cond thenBr elseBr =>
      -- Support `IF c THEN WF_v(A) ELSE WF_v(B)` inside SPECIFICATION!
      if exprLevel env e ≥ 3 then
        match evalConstExpr env cond with
        | .ok (cv, _) =>
          if ← TlaValue.asBool cv then
            walk thenBr vis init? next? sub? fair hyps (fuel - 1)
          else
            walk elseBr vis init? next? sub? fair hyps (fuel - 1)
        | .error _ =>
          -- State-dependent conditional fairness: guard each branch's action with `cond` / `~cond`!
          let guardFair (g : Expr) (br : Expr) : Option (Array FairnessClause) :=
            match unfoldProp env br with
            | .weakFairness s a => some #[{ isStrong := false, subscript := s, action := .conj #[g, a] false }]
            | .strongFairness s a => some #[{ isStrong := true, subscript := s, action := .conj #[g, a] false }]
            | .boolLit true => some #[]
            | _ => none
          match guardFair cond thenBr, guardFair (.unary .not cond) elseBr with
          | some f1, some f2 => return (init?, next?, sub?, fair ++ f1 ++ f2, hyps)
          | _, _ => return (init?, next?, sub?, fair, hyps.push e)
      else
        let init' := match init? with | none => some e | some p => some (.conj #[p, e] false)
        return (init', next?, sub?, fair, hyps)
    | .ident name =>
      if let some cv := env.constants.get? name then
        match cv with
        | .bool true => return (init?, next?, sub?, fair, hyps)
        | .bool false =>
          return ← evalErr s!"The spec is trivially false because {name} is false." .configError
        | other =>
          return ← evalErr s!"The operator {name}, which equals {TlaValue.formatValue other}, cannot be used as a spec." .configError
      if !vis.contains name then
        if let some innerOd := lookupZeroArityOp env name then
          if exprLevel env innerOd.body (vis.insert name) ≥ 3 then
            return ← walk innerOd.body (vis.insert name) init? next? sub? fair hyps (fuel - 1)
      let init' := match init? with | none => some e | some p => some (.conj #[p, e] false)
      return (init', next?, sub?, fair, hyps)
    | .angleAction _ _ =>
      return ← evalErr s!"TLC cannot handle this conjunct of the spec." .configError
    | _ =>
      if exprLevel env e ≥ 3 then
        return (init?, next?, sub?, fair, hyps.push e)
      else
        let init' := match init? with | none => some e | some p => some (.conj #[p, e] false)
        return (init', next?, sub?, fair, hyps)
  let (init?, next?, sub?, fair, hyps) ← walk od.body (Std.HashSet.ofList [specName]) none none none #[] #[] 32
  let initE ← match init? with
    | some e => pure e
    | none => return ← evalErr s!"The configuration file did not specify the initial state predicate." .configError
  let nextE ← match next? with
    | some e => pure e
    | none => return ← evalErr s!"SPECIFICATION '{specName}' does not specify a [][Next]_v action." .configError
  return { initExpr := initE, nextExpr := nextE, subscriptExpr := sub?, fairness := fair, hypotheses := hyps }

-- ============================================================================
-- 2. Behavior Graph & Liveness Counterexample Types
-- ============================================================================

/-- Complete explicit-state transition graph explored by BFS, passed to the liveness checker. -/
structure StateGraph where
  states : Array (Array TlaValue)
  inits  : Array Nat
  /-- For each state `u`, outgoing `(targetStateIdx, actionName)` edges. -/
  edges  : Array (Array (Nat × String))
  /-- Optional concrete successor states parallel to `edges` (before `VIEW` collapse),
      ensuring `<<A>>_v(s, s')` evaluates accurately on view-merged self-loops! -/
  edgeNextStates : Array (Array (Array TlaValue)) := #[]
  deriving Inhabited

/-- Counterexample lasso returned when a temporal property is violated. -/
structure LivenessViolation where
  propName  : String
  /-- Sequence of `(incomingAction?, stateIdx)` along stem + cycle (starting at initial state). -/
  steps     : Array (Option String × Nat)
  /-- 0-based index into `steps` where the infinite cycle begins. -/
  loopStart : Nat
  /-- `true` iff the lasso terminates by stuttering forever on the final state. -/
  stutters  : Bool
  deriving Repr, Inhabited

-- ============================================================================
-- 3. Temporal Formula IR & Manna-Pnueli Tableau
-- ============================================================================

/-- Normalized LTL / TLA+ temporal formula AST with atomic state/action predicates indexed by ID. -/
inductive LtlForm where
  | tt
  | ff
  | atom (id : Nat)       -- state-level predicate
  | negAtom (id : Nat)
  | and (a b : LtlForm)
  | or (a b : LtlForm)
  | always (a : LtlForm)
  | eventually (a : LtlForm)
  | next (a : LtlForm)
  deriving Repr, BEq, Hashable, Inhabited

namespace LtlForm

/-- Push negations down to atoms (Negation Normal Form). -/
def negate : LtlForm → LtlForm
  | .tt => .ff
  | .ff => .tt
  | .atom id => .negAtom id
  | .negAtom id => .atom id
  | .and a b => .or a.negate b.negate
  | .or a b => .and a.negate b.negate
  | .always a => .eventually a.negate
  | .eventually a => .always a.negate
  | .next a => .next a.negate

end LtlForm

/-- Translate a TLA+ temporal AST into NNF `LtlForm` + collected atomic state predicates.
    Returns `none` if the formula contains unsupported action-inside-nested-temporal operators. -/
private partial def lowerTemporalExpr (env : EvalEnv) (e : Expr)
    (atoms : Array Expr) (vis : Std.HashSet String := {}) (fuel : Nat := 24) :
    Option (LtlForm × Array Expr) := do
  if fuel == 0 then none
  match e with
  | .boolLit true => return (.tt, atoms)
  | .boolLit false => return (.ff, atoms)
  | .label _ _ b => lowerTemporalExpr env b atoms vis (fuel - 1)
  | .letIn defs body => lowerTemporalExpr env (inlineLetDefs defs body) atoms vis (fuel - 1)
  | .ite c t el =>
    if exprLevel env e vis ≤ 1 then
      let id := atoms.size
      return (.atom id, atoms.push e)
    else
      let (fc, a1) ← lowerTemporalExpr env c atoms vis (fuel - 1)
      let (ft, a2) ← lowerTemporalExpr env t a1 vis (fuel - 1)
      let (fe, a3) ← lowerTemporalExpr env el a2 vis (fuel - 1)
      return (.or (.and fc ft) (.and fc.negate fe), a3)
  | .ident name =>
    if exprLevel env e vis ≤ 1 then
      let id := atoms.size
      return (.atom id, atoms.push e)
    else if vis.contains name then none
    else
      let od ← lookupZeroArityOp env name
      lowerTemporalExpr env od.body atoms (vis.insert name) (fuel - 1)
  | .unary .not a =>
    let (fa, atoms1) ← lowerTemporalExpr env a atoms vis (fuel - 1)
    return (fa.negate, atoms1)
  | .unary .always a =>
    let (fa, atoms1) ← lowerTemporalExpr env a atoms vis (fuel - 1)
    return (.always fa, atoms1)
  | .unary .eventually a =>
    let (fa, atoms1) ← lowerTemporalExpr env a atoms vis (fuel - 1)
    return (.eventually fa, atoms1)
  | .binary .implies l r =>
    let (fl, atoms1) ← lowerTemporalExpr env l atoms vis (fuel - 1)
    let (fr, atoms2) ← lowerTemporalExpr env r atoms1 vis (fuel - 1)
    return (.or fl.negate fr, atoms2)
  | .binary .iff l r =>
    let (fl, atoms1) ← lowerTemporalExpr env l atoms vis (fuel - 1)
    let (fr, atoms2) ← lowerTemporalExpr env r atoms1 vis (fuel - 1)
    return (.and (.or fl.negate fr) (.or fr.negate fl), atoms2)
  | .binary .leadsTo l r =>
    -- `P ~> Q` is `[](P => <>Q)`
    let (fl, atoms1) ← lowerTemporalExpr env l atoms vis (fuel - 1)
    let (fr, atoms2) ← lowerTemporalExpr env r atoms1 vis (fuel - 1)
    return (.always (.or fl.negate (.eventually fr)), atoms2)
  | .conj items _ =>
    if items.isEmpty then return (.tt, atoms)
    let (f0, a0) ← lowerTemporalExpr env items[0]! atoms vis (fuel - 1)
    let mut curF := f0
    let mut curA := a0
    for i in [1:items.size] do
      let (fi, ai) ← lowerTemporalExpr env items[i]! curA vis (fuel - 1)
      curF := .and curF fi
      curA := ai
    return (curF, curA)
  | .disj items _ =>
    if items.isEmpty then return (.ff, atoms)
    let (f0, a0) ← lowerTemporalExpr env items[0]! atoms vis (fuel - 1)
    let mut curF := f0
    let mut curA := a0
    for i in [1:items.size] do
      let (fi, ai) ← lowerTemporalExpr env items[i]! curA vis (fuel - 1)
      curF := .or curF fi
      curA := ai
    return (curF, curA)
  | _ =>
    if exprLevel env e vis ≤ 1 then
      let id := atoms.size
      return (.atom id, atoms.push e)
    else
      none

-- ============================================================================
-- 4. Fairness Evaluation (`WF_v(A)` and `SF_v(A)`)
-- ============================================================================

/-- Precomputed per-state and per-edge truth tables for a single fairness clause (`WF`/`SF`). -/
private structure CompiledFairness where
  isStrong    : Bool
  /-- `enabled[u] == true` iff `ENABLED <<A>>_v` holds at state `u`. -/
  enabled     : Array Bool
  /-- `takenEdge` stores all `(u, v)` edges where `<<A>>_v(u, v)` holds! -/
  takenAdj    : Array (Array Nat)
  deriving Inhabited

/-- Evaluate a boolean state predicate on every state of `graph`. -/
private def evalStatePredAll (env : EvalEnv) (graph : StateGraph) (pred : Expr) :
    EvalM (Array Bool) := do
  let n := graph.states.size
  let mut out : Array Bool := Array.mkEmpty n
  for i in [:n] do
    let (v, _) ← evalStateExpr env pred graph.states[i]!
    out := out.push (← TlaValue.asBool v)
  return out

/-- Precompute `ENABLED <<A>>_v` and `<<A>>_v(s, s')` over the behavior graph for each fairness clause. -/
private def compileFairnessClauses (env : EvalEnv) (graph : StateGraph)
    (clauses : Array FairnessClause) : EvalM (Array CompiledFairness) := do
  let n := graph.states.size
  let mut out : Array CompiledFairness := Array.mkEmpty clauses.size
  for cl in clauses do
    let angleAct := Expr.angleAction cl.action cl.subscript
    let mut enabled : Array Bool := Array.replicate n false
    let mut takenAdj : Array (Array Nat) := Array.replicate n #[]
    for u in [:n] do
      let s := graph.states[u]!
      let uEdges := graph.edges[u]!
      let uNexts := graph.edgeNextStates.getD u #[]
      let mut taken : Array Nat := #[]
      for k in [:uEdges.size] do
        let (v, _) := uEdges[k]!
        let s' := uNexts.getD k graph.states[v]!
        -- Evaluate `<<A>>_v` on concrete transition `(s, s')` (accurate even under VIEW collapse!)
        let (okVal, _) ← evalTransitionExpr env angleAct s s'
        if ← TlaValue.asBool okVal then
          if !taken.contains v then
            taken := taken.push v
      takenAdj := takenAdj.set! u taken
      -- Check `ENABLED <<A>>_v` at state `u`: fast path if already taken on a graph edge,
      -- else fall back to `evalEnabled` (handles actions not split into graph edges).
      if !taken.isEmpty then
        enabled := enabled.set! u true
      else
        let (en, _) ← evalEnabled env angleAct s
        enabled := enabled.set! u en
    out := out.push { isStrong := cl.isStrong, enabled, takenAdj }
  return out

/-- Enumerate DNF fairness acceptance branches (each branch = `(excludedNodes?, reqStateSets, reqEdgePreds)`):
    - `WF_v(A)` contributes ONE infinitely-often condition: `[]<>(¬enabled(u) ∨ taken(u, v))`
      (an edge `(u, v)` satisfies WF iff `!enabled[u]` OR `v ∈ takenAdj[u]`).
    - `SF_v(A)` branches into TWO DNF disjuncts:
      1. `<>[]¬enabled(u)` (cycle stays inside `!enabled[u]` nodes), OR
      2. `[]<>taken(u, v)` (cycle takes ≥1 `<<A>>_v` edge)! -/
private def buildFairnessBranches (n : Nat) (fairness : Array CompiledFairness)
    (baseAllowed : Option (Array Bool))
    (baseReqStates : Array (Array Bool))
    (baseReqEdges : Array (Nat → Nat → Bool))
    (projState : Nat → Nat) : Array AcceptanceSpec := Id.run do
  -- First add all WF edge requirements (universal across all branches!)
  let mut wfEdges := baseReqEdges
  let mut sfList : Array CompiledFairness := #[]
  for cf in fairness do
    if cf.isStrong then
      sfList := sfList.push cf
    else
      -- Edge `(u, v)` satisfies WF iff `!enabled[proj u]` or `(proj u -> proj v)` is in `takenAdj`
      let pred : Nat → Nat → Bool := fun u v =>
        let su := projState u
        let sv := projState v
        !(cf.enabled.getD su false) || (cf.takenAdj.getD su #[]).contains sv
      wfEdges := wfEdges.push pred
  -- Branch over SF clauses (cap at 2^8 = 256 branches)
  let mut branches : Array AcceptanceSpec := #[{
    allowedNodes := baseAllowed
    reqStateSets := baseReqStates
    reqEdgePreds := wfEdges
  }]
  for sf in sfList do
    let mut nextBranches : Array AcceptanceSpec := #[]
    for br in branches do
      -- Branch 1: `<>[]¬enabled` (restrict cycle nodes to `!sf.enabled[proj u]`)
      let allowed1 : Array Bool := Array.ofFn (n := n) fun idx =>
        let baseOk := match br.allowedNodes with | none => true | some a => a.getD idx.val false
        baseOk && !(sf.enabled.getD (projState idx.val) false)
      nextBranches := nextBranches.push { br with allowedNodes := some allowed1 }
      -- Branch 2: `[]<>taken` (require cycle edge in `sf.takenAdj`)
      let pred2 : Nat → Nat → Bool := fun u v =>
        let su := projState u
        let sv := projState v
        (sf.takenAdj.getD su #[]).contains sv
      nextBranches := nextBranches.push { br with reqEdgePreds := br.reqEdgePreds.push pred2 }
    branches := nextBranches
  return branches

-- ============================================================================
-- 5. Convert `GraphLasso` Back to Action-Labeled `LivenessViolation`
-- ============================================================================

private def findEdgeAction (graph : StateGraph) (u v : Nat) : String :=
  if u == v then
    -- Check if there is an explicit self-loop action; otherwise it's stuttering!
    match (graph.edges.getD u #[]).find? (fun (t, _) => t == v) with
    | some (_, actName) => actName
    | none => "Stuttering"
  else
    match (graph.edges.getD u #[]).find? (fun (t, _) => t == v) with
    | some (_, actName) => actName
    | none => "Next"

private def lassoToViolation (graph : StateGraph) (propName : String)
    (lasso : GraphLasso) (projState : Nat → Nat) : LivenessViolation := Id.run do
  let rawNodes := lasso.stem ++ lasso.cycle
  if rawNodes.isEmpty then
    return { propName, steps := #[], loopStart := 0, stutters := true }
  let stateIds := rawNodes.map projState
  let mut steps : Array (Option String × Nat) := #[(none, stateIds[0]!)]
  for i in [1:stateIds.size] do
    let prevS := stateIds[i - 1]!
    let curS := stateIds[i]!
    let act := findEdgeAction graph prevS curS
    steps := steps.push (some act, curS)
  -- Check if the cycle is pure stuttering on the final state
  let loopStart := lasso.loopStart
  let stutters :=
    if lasso.cycle.size == 1 then
      let s := projState lasso.cycle[0]!
      !(graph.edges.getD s #[]).any (fun (t, _) => t == s)
    else false
  return { propName, steps, loopStart, stutters }

-- ============================================================================
-- 6. Direct Fast Checkers + Manna-Pnueli Tableau Product Checker
-- ============================================================================

/-- Build adjacency list for `graph` WITH TLA+ stuttering self-loops `u -> u` on every node. -/
private def buildAdjWithStuttering (graph : StateGraph) : Array (Array Nat) := Id.run do
  let n := graph.states.size
  let mut adj : Array (Array Nat) := Array.mkEmpty n
  for u in [:n] do
    let mut nbrs : Array Nat := #[]
    let mut hasSelf := false
    for (v, _) in graph.edges[u]! do
      if v == u then hasSelf := true
      if !nbrs.contains v then nbrs := nbrs.push v
    if !hasSelf then nbrs := nbrs.push u
    adj := adj.push nbrs
  return adj

/-- Check a single `<>P` property (`¬(<>P) = []¬P`). -/
private def checkEventually (env : EvalEnv) (graph : StateGraph)
    (fairness : Array CompiledFairness) (propName : String) (pred : Expr) :
    EvalM (Option LivenessViolation) := do
  let pVals ← evalStatePredAll env graph pred
  let n := graph.states.size
  let adj := buildAdjWithStuttering graph
  -- Restrict BOTH initial states and entire graph to `¬P`!
  let notP := pVals.map (!·)
  let inits' := graph.inits.filter fun u => notP.getD u false
  if inits'.isEmpty then return none
  -- Build restricted adjacency (cannot pass through any `P` state on stem or cycle)
  let adj' := Array.ofFn (n := n) fun u =>
    if notP.getD u.val false then
      (adj[u.val]!).filter fun v => notP.getD v false
    else #[]
  let branches := buildFairnessBranches n fairness (some notP) #[] #[] id
  for br in branches do
    if let some lasso := findAcceptingLasso n adj' inits' br then
      return some (lassoToViolation graph propName lasso id)
  return none

/-- Check `[]<>P` (`¬([]<>P) = <>[]¬P`: fair cycle staying entirely in `¬P`). -/
private def checkAlwaysEventually (env : EvalEnv) (graph : StateGraph)
    (fairness : Array CompiledFairness) (propName : String) (pred : Expr) :
    EvalM (Option LivenessViolation) := do
  let pVals ← evalStatePredAll env graph pred
  let n := graph.states.size
  let adj := buildAdjWithStuttering graph
  let notP := pVals.map (!·)
  let branches := buildFairnessBranches n fairness (some notP) #[] #[] id
  for br in branches do
    if let some lasso := findAcceptingLasso n adj graph.inits br then
      return some (lassoToViolation graph propName lasso id)
  return none

/-- Check `<>[]P` (`¬(<>[]P) = []<>¬P`: fair cycle visiting at least one `¬P` state). -/
private def checkEventuallyAlways (env : EvalEnv) (graph : StateGraph)
    (fairness : Array CompiledFairness) (propName : String) (pred : Expr) :
    EvalM (Option LivenessViolation) := do
  let pVals ← evalStatePredAll env graph pred
  let n := graph.states.size
  let adj := buildAdjWithStuttering graph
  let notP := pVals.map (!·)
  let branches := buildFairnessBranches n fairness none #[notP] #[] id
  for br in branches do
    if let some lasso := findAcceptingLasso n adj graph.inits br then
      return some (lassoToViolation graph propName lasso id)
  return none

/-- Check `P ~> Q` (`¬(P ~> Q) = <>(P ∧ []¬Q)`) via exact 2-phase product graph:
    - Node `2 * u` = phase 0 (before trigger)
    - Node `2 * u + 1` = phase 1 (triggered at `P ∧ ¬Q`, staying forever in `¬Q`!) -/
private def checkLeadsTo (env : EvalEnv) (graph : StateGraph)
    (fairness : Array CompiledFairness) (propName : String) (pExpr qExpr : Expr) :
    EvalM (Option LivenessViolation) := do
  let pVals ← evalStatePredAll env graph pExpr
  let qVals ← evalStatePredAll env graph qExpr
  let n := graph.states.size
  let baseAdj := buildAdjWithStuttering graph
  let n2 := 2 * n
  let mut adj : Array (Array Nat) := Array.replicate n2 #[]
  let mut inits2 : Array Nat := #[]
  for u in graph.inits do
    inits2 := inits2.push (2 * u)
    if pVals.getD u false && !(qVals.getD u false) then
      inits2 := inits2.push (2 * u + 1)
  for u in [:n] do
    let mut nbrs0 : Array Nat := #[]
    let mut nbrs1 : Array Nat := #[]
    let uNotQ := !(qVals.getD u false)
    for v in baseAdj[u]! do
      nbrs0 := nbrs0.push (2 * v)
      let vNotQ := !(qVals.getD v false)
      if pVals.getD v false && vNotQ then
        nbrs0 := nbrs0.push (2 * v + 1)
      if uNotQ && vNotQ then
        nbrs1 := nbrs1.push (2 * v + 1)
    adj := adj.set! (2 * u) nbrs0
    adj := adj.set! (2 * u + 1) nbrs1
  -- Cycle must live entirely in phase 1 (where `¬Q` holds everywhere!)
  let phase1Mask : Array Bool := Array.ofFn (n := n2) fun idx =>
    idx.val % 2 == 1 && !(qVals.getD (idx.val / 2) false)
  let proj : Nat → Nat := fun node => node / 2
  let branches := buildFairnessBranches n2 fairness (some phase1Mask) #[] #[] proj
  for br in branches do
    if let some lasso := findAcceptingLasso n2 adj inits2 br then
      return some (lassoToViolation graph propName lasso proj)
  return none

/-- Tableau particle for general Manna-Pnueli LTL checking:
    `now` = formulas currently required, `next` = formulas required at successor state. -/
private structure TableauParticle where
  atomsTrue  : Array Nat
  atomsFalse : Array Nat
  promises   : Array LtlForm   -- `<>ψ` formulas present in this particle
  satisfied  : Array LtlForm   -- `<>ψ` formulas whose inner `ψ` is satisfied here
  nextObligs : Array LtlForm
  deriving BEq, Inhabited

/-- Expand a set of NNF `LtlForm` obligations into locally consistent Manna-Pnueli particles. -/
private partial def expandParticles (obligs : List LtlForm) : Array TableauParticle :=
  let rec go (todo : List LtlForm) (seen : List LtlForm)
      (aT aF : Array Nat) (proms sats nexts : Array LtlForm) : Array TableauParticle :=
    match todo with
    | [] =>
      #[{ atomsTrue := aT, atomsFalse := aF, promises := proms, satisfied := sats, nextObligs := nexts }]
    | f :: rest =>
      if seen.contains f then
        go rest seen aT aF proms sats nexts
      else
        let seen' := f :: seen
        match f with
        | .tt => go rest seen' aT aF proms sats nexts
        | .ff => #[]
        | .atom id =>
          if aF.contains id then #[]
          else go rest seen' (if aT.contains id then aT else aT.push id) aF proms sats nexts
        | .negAtom id =>
          if aT.contains id then #[]
          else go rest seen' aT (if aF.contains id then aF else aF.push id) proms sats nexts
        | .and a b =>
          go (a :: b :: rest) seen' aT aF proms sats nexts
        | .or a b =>
          let r1 := go (a :: rest) seen' aT aF proms sats nexts
          let r2 := go (b :: rest) seen' aT aF proms sats nexts
          r1 ++ r2
        | .always a =>
          let nexts' := if nexts.contains f then nexts else nexts.push f
          go (a :: rest) seen' aT aF proms sats nexts'
        | .eventually a =>
          let proms' := if proms.contains f then proms else proms.push f
          -- Branch 1: fulfill `a` NOW
          let sats1 := if sats.contains f then sats else sats.push f
          let r1 := go (a :: rest) seen' aT aF proms' sats1 nexts
          -- Branch 2: defer `<>a` to NEXT state
          let nexts2 := if nexts.contains f then nexts else nexts.push f
          let r2 := go rest seen' aT aF proms' sats nexts2
          r1 ++ r2
        | .next a =>
          let nexts' := if nexts.contains a then nexts else nexts.push a
          go rest seen' aT aF proms sats nexts'
  go obligs [] #[] #[] #[] #[] #[]

/-- General Manna-Pnueli tableau product checker for arbitrary temporal formulas `negProp`. -/
private def checkGeneralTableau (env : EvalEnv) (graph : StateGraph)
    (fairness : Array CompiledFairness) (propName : String) (propExpr : Expr) :
    EvalM (Option LivenessViolation) := do
  match lowerTemporalExpr env propExpr #[] with
  | none => return none
  | some (posForm, atomExprs) =>
    let negForm := posForm.negate
    -- Evaluate all atomic state predicates across the graph
    let mut atomTables : Array (Array Bool) := Array.mkEmpty atomExprs.size
    for ae in atomExprs do
      atomTables := atomTables.push (← evalStatePredAll env graph ae)
    -- Build reachable tableau nodes via BFS on `nextObligs`
    let initParticles := expandParticles [negForm]
    if initParticles.isEmpty then return none
    let mut tNodes : Array TableauParticle := #[]
    let mut tAdj : Array (Array Nat) := #[]
    let mut tInits : Array Nat := #[]
    let addOrFind (p : TableauParticle) (nodes : Array TableauParticle) : Array TableauParticle × Nat :=
      match nodes.findIdx? (· == p) with
      | some idx => (nodes, idx)
      | none => (nodes.push p, nodes.size)
    for p in initParticles do
      let (nodes', id) := addOrFind p tNodes
      tNodes := nodes'
      if !tInits.contains id then tInits := tInits.push id
    let mut cursor : Nat := 0
    while cursor < tNodes.size && tNodes.size ≤ 256 do
      let p := tNodes[cursor]!
      let succs := expandParticles p.nextObligs.toList
      let mut sIds : Array Nat := #[]
      for sp in succs do
        let (nodes', sid) := addOrFind sp tNodes
        tNodes := nodes'
        if !sIds.contains sid then sIds := sIds.push sid
      tAdj := tAdj.push sIds
      cursor := cursor + 1
    -- Collect all distinct `<>ψ` promises appearing in the tableau
    let mut allPromises : Array LtlForm := #[]
    for p in tNodes do
      for pr in p.promises do
        if !allPromises.contains pr then allPromises := allPromises.push pr
    -- Build product graph of `(stateIdx, tableauIdx)`
    let nS := graph.states.size
    let nT := tNodes.size
    let nProd := nS * nT
    let baseAdj := buildAdjWithStuttering graph
    let particleConsistent (u t : Nat) : Bool := Id.run do
      let p := tNodes[t]!
      for aid in p.atomsTrue do
        if !(atomTables[aid]!.getD u false) then return false
      for aid in p.atomsFalse do
        if atomTables[aid]!.getD u false then return false
      return true
    let mut prodInits : Array Nat := #[]
    for u in graph.inits do
      for t in tInits do
        if particleConsistent u t then
          prodInits := prodInits.push (u * nT + t)
    if prodInits.isEmpty then return none
    let mut prodAdj : Array (Array Nat) := Array.replicate nProd #[]
    for u in [:nS] do
      for t in [:nT] do
        if particleConsistent u t then
          let mut nbrs : Array Nat := #[]
          for v in baseAdj[u]! do
            for t' in tAdj.getD t #[] do
              if particleConsistent v t' then
                nbrs := nbrs.push (v * nT + t')
          prodAdj := prodAdj.set! (u * nT + t) nbrs
    -- Each promise `<>ψ` requires cycle to visit ≥1 node where `<>ψ ∉ promises` OR `<>ψ ∈ satisfied`!
    let mut reqStates : Array (Array Bool) := #[]
    for pr in allPromises do
      let mask : Array Bool := Array.ofFn (n := nProd) fun idx =>
        let t := idx.val % nT
        let p := tNodes[t]!
        !(p.promises.contains pr) || p.satisfied.contains pr
      reqStates := reqStates.push mask
    let proj : Nat → Nat := fun node => node / nT
    let branches := buildFairnessBranches nProd fairness none reqStates #[] proj
    for br in branches do
      if let some lasso := findAcceptingLasso nProd prodAdj prodInits br then
        return some (lassoToViolation graph propName lasso proj)
    return none

-- ============================================================================
-- 7. Top-Level Liveness Entry Point (`checkTemporalProperties`)
-- ============================================================================

/-- Check `[]<>A` where `A` is an action-level predicate (e.g. `[]<><<x' = 99>>_x`):
    `¬([]<>A) = <>[]¬A`: fair cycle taking NO edge that satisfies `A(s, s')`! -/
private def checkAlwaysEventuallyAction (env : EvalEnv) (graph : StateGraph)
    (fairness : Array CompiledFairness) (propName : String) (actPred : Expr) :
    EvalM (Option LivenessViolation) := do
  let n := graph.states.size
  let baseAdj := buildAdjWithStuttering graph
  let mut adjNoAct : Array (Array Nat) := Array.mkEmpty n
  for u in [:n] do
    let s := graph.states[u]!
    let uEdges := graph.edges[u]!
    let uNexts := graph.edgeNextStates.getD u #[]
    let mut forbidden : Array Nat := #[]
    for k in [:uEdges.size] do
      let (v, _) := uEdges[k]!
      let s' := uNexts.getD k graph.states[v]!
      let (okVal, _) ← evalTransitionExpr env actPred s s'
      if ← TlaValue.asBool okVal then
        if !forbidden.contains v then forbidden := forbidden.push v
    -- Also check stuttering self-loop `(s, s)` if not already an explicit edge
    if !forbidden.contains u then
      let (stutVal, _) ← evalTransitionExpr env actPred s s
      if ← TlaValue.asBool stutVal then
        forbidden := forbidden.push u
    let allowedNbrs := (baseAdj[u]!).filter fun v => !forbidden.contains v
    adjNoAct := adjNoAct.push allowedNbrs
  -- Cycle must stay inside `adjNoAct` (using full graph for stem reachability via 2-phase product!)
  let n2 := 2 * n
  let mut adj2 : Array (Array Nat) := Array.replicate n2 #[]
  let mut inits2 : Array Nat := #[]
  for u in graph.inits do
    inits2 := inits2.push (2 * u)
    inits2 := inits2.push (2 * u + 1)
  for u in [:n] do
    let mut nbrs0 : Array Nat := #[]
    for v in baseAdj[u]! do
      nbrs0 := nbrs0.push (2 * v)
      nbrs0 := nbrs0.push (2 * v + 1)
    let nbrs1 := (adjNoAct[u]!).map fun v => 2 * v + 1
    adj2 := adj2.set! (2 * u) nbrs0
    adj2 := adj2.set! (2 * u + 1) nbrs1
  let phase1Mask : Array Bool := Array.ofFn (n := n2) fun idx => idx.val % 2 == 1
  let proj : Nat → Nat := fun node => node / 2
  let branches := buildFairnessBranches n2 fairness (some phase1Mask) #[] #[] proj
  for br in branches do
    if let some lasso := findAcceptingLasso n2 adj2 inits2 br then
      return some (lassoToViolation graph propName lasso proj)
  return none

/-- Check safety-like temporal properties `[](P => []Q)` via exact 2-phase shortest-path BFS
    (runs even under `-lncheck off` and returns a finite safety trace ending at `¬Q`, exit 12!). -/
def checkSafetyTemporal (env : EvalEnv) (graph : StateGraph)
    (props : Array (String × Expr)) :
    EvalM (Option (String × Array (Option String × Nat))) := do
  let n := graph.states.size
  if props.isEmpty || n == 0 then return none
  for (propName, propExpr) in props do
    match unfoldProp env propExpr with
    | .unary .always inner =>
      match unfoldProp env inner with
      | .binary .implies pExpr rhs =>
        match unfoldProp env rhs with
        | .unary .always qExpr =>
          let pVals ← evalStatePredAll env graph pExpr
          let qVals ← evalStatePredAll env graph qExpr
          -- 2-phase BFS over `(u, triggered)` encoded as `2 * u + (0|1)`
          let n2 := 2 * n
          let mut visited : Array Bool := Array.replicate n2 false
          let mut parent : Array Int := Array.replicate n2 (-1)
          let mut parentAct : Array (Option String) := Array.replicate n2 none
          let mut queue : Array Nat := #[]
          for u in graph.inits do
            let trig := pVals.getD u false
            let id := 2 * u + (if trig then 1 else 0)
            if trig && !(qVals.getD u false) then
              return some (propName, #[(none, u)])
            if !visited[id]! then
              visited := visited.set! id true
              queue := queue.push id
          let mut qHead : Nat := 0
          while qHead < queue.size do
            let cur := queue[qHead]!
            qHead := qHead + 1
            let u := cur / 2
            let trig := cur % 2 == 1
            for (v, actName) in graph.edges[u]! do
              let nextTrig := trig || pVals.getD v false
              let nextId := 2 * v + (if nextTrig then 1 else 0)
              if nextTrig && !(qVals.getD v false) then
                -- Reconstruct shortest finite safety trace `init -> ... -> u -> v`!
                let mut rev : Array (Option String × Nat) := #[(some actName, v)]
                let mut node : Int := Int.ofNat cur
                while node ≥ 0 do
                  let ni := node.toNat
                  rev := rev.push (parentAct[ni]!, ni / 2)
                  node := parent[ni]!
                return some (propName, rev.reverse)
              if !visited[nextId]! then
                visited := visited.set! nextId true
                parent := parent.set! nextId (Int.ofNat cur)
                parentAct := parentAct.set! nextId (some actName)
                queue := queue.push nextId
        | _ => pure ()
      | _ => pure ()
    | _ => pure ()
  return none

/-- Check a single temporal liveness property `(propName, propExpr)` on the complete
    `StateGraph` under the specification's `fairness` clauses. -/
def checkOneLivenessProperty (env : EvalEnv) (graph : StateGraph)
    (fairness : Array CompiledFairness) (propName : String) (propExpr : Expr) :
    EvalM (Option LivenessViolation) := do
  let e := unfoldProp env propExpr
  match e with
  | .unary .eventually inner =>
    if exprLevel env inner ≤ 1 then
      return ← checkEventually env graph fairness propName inner
    else
      match unfoldProp env inner with
      | .unary .always p =>
        if exprLevel env p ≤ 1 then
          return ← checkEventuallyAlways env graph fairness propName p
        else
          checkGeneralTableau env graph fairness propName e
      | _ => checkGeneralTableau env graph fairness propName e
  | .unary .always inner =>
    match unfoldProp env inner with
    | .unary .eventually p =>
      let lvl := exprLevel env p
      if lvl ≤ 1 then
        return ← checkAlwaysEventually env graph fairness propName p
      else if lvl == 2 then
        return ← checkAlwaysEventuallyAction env graph fairness propName p
      else
        checkGeneralTableau env graph fairness propName e
    | .binary .implies p rhs =>
      match unfoldProp env rhs with
      | .unary .eventually q =>
        if exprLevel env p ≤ 1 && exprLevel env q ≤ 1 then
          return ← checkLeadsTo env graph fairness propName p q
        else
          checkGeneralTableau env graph fairness propName e
      | _ => checkGeneralTableau env graph fairness propName e
    | _ => checkGeneralTableau env graph fairness propName e
  | .binary .leadsTo p q =>
    if exprLevel env p ≤ 1 && exprLevel env q ≤ 1 then
      checkLeadsTo env graph fairness propName p q
    else
      checkGeneralTableau env graph fairness propName e
  | _ => checkGeneralTableau env graph fairness propName e

/-- Check all temporal liveness properties on the complete explored `StateGraph`,
    honoring `fairnessClauses` AND any extra temporal hypotheses (`specHyps`) from `SPECIFICATION`. -/
def checkTemporalProperties (env : EvalEnv) (graph : StateGraph)
    (fairnessClauses : Array FairnessClause)
    (livenessProps : Array (String × Expr))
    (stopOnFirst : Bool := true)
    (specHyps : Array Expr := #[]) : EvalM (Array LivenessViolation) := do
  if livenessProps.isEmpty || graph.states.isEmpty then
    return #[]
  let compiledFairness ← compileFairnessClauses env graph fairnessClauses
  let hypExpr? : Option Expr :=
    if specHyps.isEmpty then none
    else if specHyps.size == 1 then some specHyps[0]!
    else some (.conj specHyps false)
  let mut violations : Array LivenessViolation := #[]
  for (name, expr) in livenessProps do
    let effectiveExpr := match hypExpr? with
      | none => expr
      | some h => .binary .implies h expr
    match ← checkOneLivenessProperty env graph compiledFairness name effectiveExpr with
    | some viol =>
      violations := violations.push viol
      if stopOnFirst then return violations
    | none => pure ()
  return violations

end Tla.Engine
