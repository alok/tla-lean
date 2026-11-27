/-
  Tla/Engine/TypedIR.lean
  Static analyzer and unboxed compiler from resolved TLA+ specifications (`EvalEnv` + AST)
  to `TypedSpec` (`Tla.Engine.TypedExec`), backed by kernel-verified `Tla.Proofs.BitSet64`
  and `Tla.Proofs.parent_skip_disjoint_sound`.

  Features:
  - Automatic unboxed type inference from initial states + invariant `TypeOK` hints + `Next` AST:
    `Bool` (`u8Bool`), interned atoms (`u8Atom`), signed `Int64` (`i64`), 64-element bitmask sets
    (`bitset64` over interned scalars/records/tuples), packed `SmallSeq8` (`UInt64` sequences up
    to 7 elements with automatic `.deopt` on overflow), and fixed-domain dense functions
    (`denseU8`, `denseI64`, `denseBitSet64`).
  - Compile-time operator inlining and constant existential unrolling (`\E p \in Participants`).
  - Peephole specialization to flat zero-allocation `TGuard` and `TUpdate` opcodes.
  - Per-conjunct invariant splitting with exact `readMask : BitSet64` for parent-skip optimization.
  - 100% sound automatic fallback (`none`) whenever a spec uses unsupported dynamic constructs,
    impure TLC operators, `SYMMETRY`, `VIEW`, sets > 64 elements, or > 64 state variables.

  Pure Lean 4, computable, zero `sorry`, `autoImplicit = false`.
-/

import Std.Data.HashMap
import Std.Data.HashSet
import Tla.Syntax.Ast
import Tla.Core.Value
import Tla.Core.Env
import Tla.Core.Eval
import Tla.Proofs.Bitmask
import Tla.Engine.StateTable
import Tla.Engine.TypedExec

namespace Tla.Engine

open Tla.Syntax
open Tla.Core
open Tla.Proofs

-- ============================================================================
-- 1. Purity & Static AST Helpers
-- ============================================================================

private def impureOps : Std.HashSet String :=
  Std.HashSet.ofList [
    "Print", "PrintT", "Assert", "AssertEq", "AssertError",
    "TLCGet", "TLCSet", "TLCGetOrDefault", "TLCGetAndSet",
    "RandomElement", "RandomSubset", "RandomSetOfSubsets", "RandomSubsetSet",
    "JavaTime", "Trace", "CounterExample", "ToTrace", "TLCFP", "PickSuccessor",
    "JsonSerialize", "JsonDeserialize", "ndJsonSerialize", "ndJsonDeserialize",
    "Serialize"
  ]

private partial def exprHasImpureOp (env : EvalEnv) (e : Expr) (vis : Std.HashSet String) (fuel : Nat) : Bool :=
  if fuel == 0 then true
  else
    match e with
    | .ident name =>
      if impureOps.contains name then true
      else if vis.contains name then false
      else
        match lookupZeroArityOp env name with
        | some od => exprHasImpureOp env od.body (vis.insert name) (fuel - 1)
        | none => false
    | .apply op args =>
      if impureOps.contains op then true
      else if args.any (exprHasImpureOp env · vis (fuel - 1)) then true
      else if vis.contains op then false
      else
        let resolved := env.opOverrides.getD op op
        match env.opDefs.get? resolved with
        | some od => exprHasImpureOp env od.body (vis.insert op) (fuel - 1)
        | none => false
    | .unary .enabled _ => true  -- ENABLED requires dynamic action solver; fall back cleanly
    | .unary _ a => exprHasImpureOp env a vis (fuel - 1)
    | .binary .compose _ _ => true
    | .binary _ l r => exprHasImpureOp env l vis (fuel - 1) || exprHasImpureOp env r vis (fuel - 1)
    | .conj xs _ | .disj xs _ | .product xs | .setEnum xs | .tuple xs =>
      xs.any (exprHasImpureOp env · vis (fuel - 1))
    | .ite c t f =>
      exprHasImpureOp env c vis (fuel - 1) ||
      exprHasImpureOp env t vis (fuel - 1) ||
      exprHasImpureOp env f vis (fuel - 1)
    | .caseExpr arms other =>
      arms.any (fun a => exprHasImpureOp env a.cond vis (fuel - 1) || exprHasImpureOp env a.body vis (fuel - 1)) ||
      (match other with | some o => exprHasImpureOp env o vis (fuel - 1) | none => false)
    | .letIn defs body =>
      defs.any (fun d => match d with
        | .opDef od => exprHasImpureOp env od.body vis (fuel - 1)
        | _ => true) || exprHasImpureOp env body vis (fuel - 1)
    | .forallExpr bs b | .existsExpr bs b | .fnConstruct bs b | .setMap b bs =>
      bs.any (fun bd => exprHasImpureOp env bd.domain vis (fuel - 1)) ||
      exprHasImpureOp env b vis (fuel - 1)
    | .setFilter bd p =>
      exprHasImpureOp env bd.domain vis (fuel - 1) || exprHasImpureOp env p vis (fuel - 1)
    | .fnSet d r => exprHasImpureOp env d vis (fuel - 1) || exprHasImpureOp env r vis (fuel - 1)
    | .fnApply f xs =>
      exprHasImpureOp env f vis (fuel - 1) || xs.any (exprHasImpureOp env · vis (fuel - 1))
    | .record fs | .recordSet fs => fs.any (fun (_, v) => exprHasImpureOp env v vis (fuel - 1))
    | .fieldAccess r _ => exprHasImpureOp env r vis (fuel - 1)
    | .except f us =>
      exprHasImpureOp env f vis (fuel - 1) ||
      us.any (fun u => exprHasImpureOp env u.value vis (fuel - 1) ||
        u.path.any (fun p => match p with | .field _ => false | .index xs => xs.any (exprHasImpureOp env · vis (fuel - 1))))
    | .label _ _ b => exprHasImpureOp env b vis (fuel - 1)
    | .choose _ dom? b =>
      (match dom? with | some d => exprHasImpureOp env d vis (fuel - 1) | none => true) ||
      exprHasImpureOp env b vis (fuel - 1)
    | .subexpr _ | .lambda _ _ | .unboundedQuant _ _ _ _ => true
    | _ => false

/-- Evaluate a closed expression under constant environment + constant local bindings. -/
private def evalConstWithLocals (env : EvalEnv) (constLocals : Std.HashMap String TlaValue)
    (e : Expr) : Option TlaValue :=
  let localsList : List (String × LocalBinding) :=
    constLocals.toList.map fun (k, v) => (k, .val v)
  let ctx : EvalCtx := {
    env := env
    curState := Array.replicate env.varNames.size none
    locals := localsList
  }
  let st : EvalState := { runtime := { maxSetSize := min env.maxSetSize 4096, modelRanks := env.modelRanks } }
  match evalExprCore ctx e st with
  | .ok (v, _) => some v
  | .error _ => none

/-- Check whether an expression mentions any state variable (accounting for shadowed locals and
    unfolding module operators). -/
private partial def exprDependsOnVars (env : EvalEnv) (shadowed : Std.HashSet String)
    (e : Expr) (vis : Std.HashSet String := {}) (fuel : Nat := 32) : BitSet64 :=
  if fuel == 0 then ⟨(0xffffffffffffffff : UInt64)⟩
  else
    let rec go (e : Expr) (sh : Std.HashSet String) (v : Std.HashSet String) (f : Nat) : BitSet64 :=
      if f == 0 then ⟨(0xffffffffffffffff : UInt64)⟩
      else
        match e with
        | .ident name =>
          if sh.contains name then BitSet64.empty
          else
            match env.varIndex.get? name with
            | some idx => BitSet64.singletonNat idx
            | none =>
              if v.contains name then BitSet64.empty
              else
                match lookupZeroArityOp env name with
                | some od => go od.body {} (v.insert name) (f - 1)
                | none => BitSet64.empty
        | .apply op args =>
          let argsMask := args.foldl (fun acc a => acc.union (go a sh v (f - 1))) BitSet64.empty
          let resolved := env.opOverrides.getD op op
          if v.contains resolved then argsMask
          else
            match env.opDefs.get? resolved with
            | some od =>
              let pSh := od.params.foldl (fun s p => s.insert p.name) {}
              argsMask.union (go od.body pSh (v.insert resolved) (f - 1))
            | none => argsMask
        | .unary _ a => go a sh v (f - 1)
        | .binary _ l r => (go l sh v (f - 1)).union (go r sh v (f - 1))
        | .conj xs _ | .disj xs _ | .product xs | .setEnum xs | .tuple xs =>
          xs.foldl (fun acc x => acc.union (go x sh v (f - 1))) BitSet64.empty
        | .ite c t el =>
          ((go c sh v (f - 1)).union (go t sh v (f - 1))).union (go el sh v (f - 1))
        | .caseExpr arms other =>
          let am := arms.foldl (fun acc a => (acc.union (go a.cond sh v (f - 1))).union (go a.body sh v (f - 1))) BitSet64.empty
          match other with | some o => am.union (go o sh v (f - 1)) | none => am
        | .letIn defs body =>
          let (dm, sh') := defs.foldl (init := (BitSet64.empty, sh)) fun (acc, s) d =>
            match d with
            | .opDef od =>
              let pSh := od.params.foldl (fun t p => t.insert p.name) s
              (acc.union (go od.body pSh v (f - 1)), s.insert od.name)
            | _ => (acc, s)
          dm.union (go body sh' v (f - 1))
        | .forallExpr bs b | .existsExpr bs b | .fnConstruct bs b | .setMap b bs =>
          let (bm, sh') := bs.foldl (init := (BitSet64.empty, sh)) fun (acc, s) bd =>
            let s' := match bd.pattern with
              | .var n => s.insert n
              | .tuple ns => ns.foldl (·.insert ·) s
            (acc.union (go bd.domain s v (f - 1)), s')
          bm.union (go b sh' v (f - 1))
        | .setFilter bd p =>
          let s' := match bd.pattern with
            | .var n => sh.insert n
            | .tuple ns => ns.foldl (·.insert ·) sh
          (go bd.domain sh v (f - 1)).union (go p s' v (f - 1))
        | .fnSet d r => (go d sh v (f - 1)).union (go r sh v (f - 1))
        | .fnApply fn args =>
          args.foldl (fun acc a => acc.union (go a sh v (f - 1))) (go fn sh v (f - 1))
        | .record fs | .recordSet fs =>
          fs.foldl (fun acc (_, x) => acc.union (go x sh v (f - 1))) BitSet64.empty
        | .fieldAccess r _ => go r sh v (f - 1)
        | .except fn us =>
          let base := go fn sh v (f - 1)
          us.foldl (fun acc u =>
            let pm := u.path.foldl (fun a p => match p with
              | .field _ => a
              | .index xs => xs.foldl (fun b x => b.union (go x sh v (f - 1))) a) acc
            pm.union (go u.value sh v (f - 1))) base
        | .label _ _ b => go b sh v (f - 1)
        | .choose pat dom? b =>
          let dm := match dom? with | some d => go d sh v (f - 1) | none => BitSet64.empty
          let s' := match pat with | .var n => sh.insert n | .tuple ns => ns.foldl (·.insert ·) sh
          dm.union (go b s' v (f - 1))
        | _ => BitSet64.empty
    go e shadowed vis fuel

-- ============================================================================
-- 2. Static Type & Universe Inference (`inferStateLayout`)
-- ============================================================================

/-- Hints collected for each state variable from `INVARIANT`s (`TypeOK`) and `Next` AST. -/
private structure VarHint where
  atomHints    : Array TlaValue := #[]
  setElemHints : Array TlaValue := #[]
  seqElemHints : Array TlaValue := #[]
  fnDomHint    : Option (Array TlaValue) := none
  fnRanHints   : Array TlaValue := #[]
  fnRanIsBool  : Bool := false
  fnRanIsInt   : Bool := false
  fnRanIsSet   : Bool := false
  fnRanSetUniv : Array TlaValue := #[]
  isSeq        : Bool := false
  isSet        : Bool := false
  deriving Inhabited

/-- Unfold a 0-arity operator chain into its top-level conjuncts (for scanning `TypeOK`). -/
private partial def unfoldConjuncts (env : EvalEnv) (e : Expr) (vis : Std.HashSet String := {})
    (fuel : Nat := 16) : Array Expr :=
  if fuel == 0 then #[e]
  else
    match e with
    | .conj items _ => items.foldl (fun acc x => acc ++ unfoldConjuncts env x vis (fuel - 1)) #[]
    | .label _ _ b => unfoldConjuncts env b vis (fuel - 1)
    | .ident name =>
      if vis.contains name then #[e]
      else
        match lookupZeroArityOp env name with
        | some od => unfoldConjuncts env od.body (vis.insert name) (fuel - 1)
        | none => #[e]
    | _ => #[e]

/-- Scan `TypeOK`-like invariants and `Next` expressions to gather finite element/atom universes
    (e.g., `Messages` in `Commit`, `Items` in `Queue`, `{"thinking", "hungry", "eating"}` in `Philosophers`). -/
private def collectVarHints (env : EvalEnv) (invExprs : Array (String × Expr))
    (nextExpr : Expr) : Array VarHint := Id.run do
  let n := env.varNames.size
  let mut hints : Array VarHint := Array.replicate n {}
  -- 1. Scan invariant conjuncts (`v \in S`, `v \subseteq S`, `v \in [D -> R]`, `v \in Seq(S)`)
  for (_, invE) in invExprs do
    for c in unfoldConjuncts env invE do
      match c with
      | .binary .mem (.ident vName) rhs =>
        if let some vi := env.varIndex.get? vName then
          let mut h := hints[vi]!
          match evalConstWithLocals env {} rhs with
          | some (.lazySet (.funcSet dom ran)) =>
            if let .ok domElems := TlaValue.toSetArray dom 64 then
              h := { h with fnDomHint := some domElems }
            match ran with
            | .lazySet .boolean => h := { h with fnRanIsBool := true }
            | .lazySet .nat | .lazySet .int | .interval _ _ => h := { h with fnRanIsInt := true }
            | .lazySet (.subset base) =>
              if let .ok elems := TlaValue.toSetArray base 64 then
                h := { h with fnRanIsSet := true, fnRanSetUniv := h.fnRanSetUniv ++ elems }
            | _ =>
              if let .ok elems := TlaValue.toSetArray ran 256 then
                if !elems.isEmpty && elems.all (fun x => match x with | .int _ => true | _ => false) then
                  h := { h with fnRanIsInt := true }
                else if !elems.isEmpty && elems.all (fun x => match x with | .bool _ => true | _ => false) then
                  h := { h with fnRanIsBool := true }
                else
                  h := { h with fnRanHints := h.fnRanHints ++ elems }
          | some (.lazySet (.seqSet base)) =>
            h := { h with isSeq := true }
            if let .ok elems := TlaValue.toSetArray base 256 then
              h := { h with seqElemHints := h.seqElemHints ++ elems }
          | some (.lazySet (.subset base)) =>
            h := { h with isSet := true }
            if let .ok elems := TlaValue.toSetArray base 64 then
              h := { h with setElemHints := h.setElemHints ++ elems }
          | some sv =>
            if let .ok elems := TlaValue.toSetArray sv 256 then
              h := { h with atomHints := h.atomHints ++ elems }
          | none => pure ()
          hints := hints.set! vi h
      | .binary .subseteq (.ident vName) rhs =>
        if let some vi := env.varIndex.get? vName then
          let mut h := hints[vi]!
          h := { h with isSet := true }
          if let some sv := evalConstWithLocals env {} rhs then
            if let .ok elems := TlaValue.toSetArray sv 64 then
              h := { h with setElemHints := h.setElemHints ++ elems }
          hints := hints.set! vi h
      | _ => pure ()
  -- 2. Also scan string literals / assignments inside `Next` (unfolding ops) so even specs
  --    WITHOUT a `TypeOK` invariant discover all string/model atoms!
  let rec scanExpr (e : Expr) (vis : Std.HashSet String) (fuel : Nat)
      (hs : Array VarHint) : Array VarHint :=
    match fuel with
    | 0 => hs
    | fuel' + 1 =>
      match e with
      | .binary .eq (.unary .prime (.ident vName)) rhs =>
        match env.varIndex.get? vName with
        | none => hs
        | some vi =>
          let h := hs[vi]!
          match rhs with
          | .strLit s => hs.set! vi { h with atomHints := h.atomHints.push (.str s) }
          | .except (.ident fnName) us =>
            if fnName == vName then
              let h' := us.foldl (init := h) fun acc u =>
                match u.value with
                | .strLit s => { acc with fnRanHints := acc.fnRanHints.push (.str s) }
                | _ => acc
              hs.set! vi h'
            else hs
          | _ => scanExpr rhs vis fuel' hs
      | .binary .mem (.unary .prime (.ident vName)) rhs =>
        match env.varIndex.get? vName with
        | none => hs
        | some vi =>
          match evalConstWithLocals env {} rhs with
          | some sv =>
            if let .ok elems := TlaValue.toSetArray sv 256 then
              let h := hs[vi]!
              hs.set! vi { h with atomHints := h.atomHints ++ elems }
            else hs
          | none => hs
      | .conj xs _ | .disj xs _ => xs.foldl (fun acc x => scanExpr x vis fuel' acc) hs
      | .existsExpr _ b | .forallExpr _ b | .label _ _ b | .letIn _ b => scanExpr b vis fuel' hs
      | .ite c t el => scanExpr el vis fuel' (scanExpr t vis fuel' (scanExpr c vis fuel' hs))
      | .ident name =>
        if vis.contains name then hs
        else match lookupZeroArityOp env name with
          | some od => scanExpr od.body (vis.insert name) fuel' hs
          | none => hs
      | .apply op _ =>
        let resolved := env.opOverrides.getD op op
        if vis.contains resolved then hs
        else match env.opDefs.get? resolved with
          | some od => scanExpr od.body (vis.insert resolved) fuel' hs
          | none => hs
      | _ => hs
  hints := scanExpr nextExpr {} 24 hints
  return hints

/-- Infer a sound fixed-stride `StateLayout` from initial states and variable hints.
    Returns `none` if any variable has an unsupported dynamic type. -/
private def inferStateLayout (env : EvalEnv) (initStates : Array (Array TlaValue))
    (hints : Array VarHint) : Option StateLayout := do
  if initStates.isEmpty || env.varNames.isEmpty || env.varNames.size > 64 then none
  let mut varSpecs : Array (String × SlotKind) := Array.mkEmpty env.varNames.size
  for vi in [:env.varNames.size] do
    let name := env.varNames[vi]!
    let h := hints[vi]!
    let firstVal := initStates[0]![vi]!
    -- Verify consistent value class across all initial states
    let kind : SlotKind ←
      match firstVal with
      | .bool _ =>
        if initStates.all (fun s => match s[vi]! with | .bool _ => true | _ => false) then
          some .u8Bool
        else none
      | .int _ =>
        if initStates.all (fun s => match s[vi]! with | .int n => (StateLayout.intToI64? n).isSome | _ => false) then
          some .i64
        else none
      | .str _ | .modelVal _ =>
        let mut atoms := AtomTable.empty
        for st in initStates do
          match st[vi]! with
          | .str _ | .modelVal _ => atoms := (atoms.intern st[vi]!).1
          | _ => none
        for hv in h.atomHints do
          match hv with
          | .str _ | .modelVal _ => atoms := (atoms.intern hv).1
          | _ => pure ()
        if atoms.size > 255 then none
        some (.u8Atom atoms)
      | .set _ | .interval _ _ =>
        let mut univ := AtomTable.empty
        for st in initStates do
          match TlaValue.toSetArray st[vi]! 64 with
          | .ok elems =>
            for e in elems do univ := (univ.intern e).1
          | .error _ => none
        for e in h.setElemHints do
          univ := (univ.intern e).1
        if univ.size > 64 then none
        some (.bitset64 univ)
      | .tuple _ =>
        -- Check whether this is a dynamic sequence (`Seq(S)`) or fixed-domain tuple function
        if h.isSeq || h.fnDomHint.isNone then
          let mut atoms := AtomTable.empty
          for st in initStates do
            match st[vi]! with
            | .tuple elems =>
              if elems.size > 7 then none
              for e in elems do atoms := (atoms.intern e).1
            | _ => none
          for e in h.seqElemHints do
            atoms := (atoms.intern e).1
          if atoms.size > 255 then none
          some (.smallSeq8 atoms)
        else none
      | .fn _ | .record _ =>
        -- Dense fixed-domain function!
        let entries0 ← (TlaValue.toFnEntries firstVal).toOption
        if entries0.isEmpty then
          -- Empty function in Init (e.g. empty sequence represented as `<<>>` = `.fn #[]`)
          if h.isSeq then
            let mut atoms := AtomTable.empty
            for e in h.seqElemHints do atoms := (atoms.intern e).1
            if atoms.size > 255 then none
            some (.smallSeq8 atoms)
          else none
        else
          let dom := entries0.map (·.1)
          if dom.size > 64 then none
          let mut domIdx : Std.HashMap TlaValue Nat := {}
          for i in [:dom.size] do
            domIdx := domIdx.insert dom[i]! i
          -- Check all initial states share this exact domain
          let mut allSameDom := true
          let mut allBool := true
          let mut allInt := true
          let mut allSet := true
          let mut allAtom := true
          let mut valAtoms := AtomTable.empty
          let mut setUniv := AtomTable.empty
          for st in initStates do
            match TlaValue.toFnEntries st[vi]! with
            | .error _ => allSameDom := false
            | .ok es =>
              if es.size != dom.size then allSameDom := false
              else
                for i in [:dom.size] do
                  if es[i]!.1 != dom[i]! then allSameDom := false
                  match es[i]!.2 with
                  | .bool _ => allInt := false; allSet := false; allAtom := false
                  | .int n =>
                    allBool := false; allSet := false; allAtom := false
                    if (StateLayout.intToI64? n).isNone then allInt := false
                  | .str _ | .modelVal _ =>
                    allBool := false; allInt := false; allSet := false
                    valAtoms := (valAtoms.intern es[i]!.2).1
                  | .set _ | .interval _ _ =>
                    allBool := false; allInt := false; allAtom := false
                    match TlaValue.toSetArray es[i]!.2 64 with
                    | .ok elems => for e in elems do setUniv := (setUniv.intern e).1
                    | .error _ => allSet := false
                  | _ => allBool := false; allInt := false; allSet := false; allAtom := false
          if !allSameDom then none
          if allBool && !h.fnRanIsInt && !h.fnRanIsSet then
            some (.denseU8 dom domIdx true AtomTable.empty)
          else if allInt && !h.fnRanIsBool && !h.fnRanIsSet then
            some (.denseI64 dom domIdx)
          else if allSet || h.fnRanIsSet then
            for e in h.fnRanSetUniv do setUniv := (setUniv.intern e).1
            if setUniv.size > 64 then none
            some (.denseBitSet64 dom domIdx setUniv)
          else if allAtom then
            for hv in h.fnRanHints do
              match hv with
              | .str _ | .modelVal _ => valAtoms := (valAtoms.intern hv).1
              | _ => pure ()
            if valAtoms.size > 255 then none
            some (.denseU8 dom domIdx false valAtoms)
          else none
      | _ => none
    varSpecs := varSpecs.push (name, kind)
  return StateLayout.build varSpecs

-- ============================================================================
-- 3. Expression, Guard, Update & Action Compiler (`CompileCtx`)
-- ============================================================================

/-- Static type tag of a compiled `TExpr` value (ensures 100% sound operator matching!). -/
private inductive ExprType where
  | bool
  | int
  | atom (atoms : AtomTable)
  | bitset (univ : AtomTable)
  | smallSeq (atoms : AtomTable)
  | domIdx (domValues : Array TlaValue) (domIndex : Std.HashMap TlaValue Nat)
  deriving Inhabited

/-- Compilation context tracking constant locals, runtime loop locals, and `EXCEPT @` value. -/
private structure CompileCtx where
  env          : EvalEnv
  layout       : StateLayout
  varSlotByIdx : Array VarSlot
  constLocals  : Std.HashMap String TlaValue := {}
  rtLocals     : Std.HashMap String (Nat × ExprType) := {}
  nextLocalIdx : Nat := 0
  exceptAt?    : Option (TExpr × ExprType) := none
  primed       : Bool := false
  inlineDepth  : Nat := 0

private def mkCompileCtx (env : EvalEnv) (layout : StateLayout) : CompileCtx :=
  { env, layout, varSlotByIdx := layout.slots }

private partial def mentionsRtLocal (e : Expr) (rts : Std.HashMap String (Nat × ExprType)) : Bool :=
  if rts.isEmpty then false
  else
    match e with
    | .ident n => rts.contains n
    | .exceptAt => true
    | .apply _ xs | .conj xs _ | .disj xs _ | .product xs | .setEnum xs | .tuple xs =>
      xs.any (mentionsRtLocal · rts)
    | .unary _ a | .fieldAccess a _ | .label _ _ a => mentionsRtLocal a rts
    | .binary _ l r | .fnSet l r => mentionsRtLocal l rts || mentionsRtLocal r rts
    | .ite c t el => mentionsRtLocal c rts || mentionsRtLocal t rts || mentionsRtLocal el rts
    | .fnApply f xs => mentionsRtLocal f rts || xs.any (mentionsRtLocal · rts)
    | .record fs | .recordSet fs => fs.any (fun (_, x) => mentionsRtLocal x rts)
    | .forallExpr bs b | .existsExpr bs b | .fnConstruct bs b | .setMap b bs =>
      bs.any (fun bd => mentionsRtLocal bd.domain rts) || mentionsRtLocal b rts
    | .setFilter bd p => mentionsRtLocal bd.domain rts || mentionsRtLocal p rts
    | .except f us => mentionsRtLocal f rts || us.any (fun u => mentionsRtLocal u.value rts)
    | .letIn _ _ | .caseExpr _ _ | .choose _ _ _ => true
    | _ => false

/-- Try to evaluate an expression as a compile-time constant (only when it depends on zero
    state variables and zero runtime locals!). -/
private def tryEvalConst (ctx : CompileCtx) (e : Expr) : Option TlaValue :=
  let sh := ctx.rtLocals.toList.foldl (fun s (k, _) => s.insert k) {}
  let constSh := ctx.constLocals.toList.foldl (fun s (k, _) => s.insert k) sh
  if !(exprDependsOnVars ctx.env constSh e).isEmpty then none
  else if mentionsRtLocal e ctx.rtLocals then none
  else evalConstWithLocals ctx.env ctx.constLocals e

/-- Convert a constant `TlaValue` to its unboxed `UInt64` encoding under expected `ExprType`. -/
private def encodeConstForType (v : TlaValue) (ty : ExprType) : Option UInt64 :=
  match ty, v with
  | .bool, .bool b => some (if b then 1 else 0)
  | .int, .int n => (StateLayout.intToI64? n).map (·.toUInt64)
  | .atom atoms, _ => (atoms.find? v).map (·.toUInt64)
  | .domIdx _ domIdx, _ => (domIdx.get? v).map (·.toUInt64)
  | .bitset univ, _ =>
    match TlaValue.toSetArray v 64 with
    | .error _ => none
    | .ok elems => Id.run do
      let mut bs := BitSet64.empty
      for e in elems do
        match univ.find? e with
        | some id =>
          if h : id < 64 then bs := bs.insert ⟨id, h⟩ else return none
        | none => return none
      return some bs.bits
  | .smallSeq atoms, .tuple elems => StateLayout.packSmallSeq8? elems atoms
  | .smallSeq _, .fn entries => if entries.isEmpty then some 0 else none
  | _, _ => none

/-- Compile an expression into `(TExpr, ExprType)` with optional expected type hint (for interning
    atom/bitset/domain literals against the right `AtomTable`). -/
private partial def compileTExpr (ctx : CompileCtx) (e : Expr)
    (expectedTy : Option ExprType := none) : Option (TExpr × ExprType) := do
  if ctx.inlineDepth > 24 then none
  -- 1. Try constant folding first!
  if let some cv := tryEvalConst ctx e then
    match expectedTy with
    | some ty =>
      if let some u := encodeConstForType cv ty then
        return (.constU64 u, ty)
    | none =>
      match cv with
      | .bool b => return (.constU64 (if b then 1 else 0), .bool)
      | .int n =>
        let i64 ← StateLayout.intToI64? n
        return (.constU64 i64.toUInt64, .int)
      | _ => pure ()
  match e with
  | .boolLit b => return (.constU64 (if b then 1 else 0), .bool)
  | .intLit n =>
    let i64 ← StateLayout.intToI64? n
    return (.constU64 i64.toUInt64, .int)
  | .exceptAt => ctx.exceptAt?
  | .label _ _ b => compileTExpr ctx b expectedTy
  | .ident name =>
    -- Runtime local variable
    if let some (idx, ty) := ctx.rtLocals.get? name then
      -- Convert domIdx -> int if the domain is `0..k-1`!
      match ty, expectedTy with
      | .domIdx domVals _, some .int =>
        let allIntIdx := Id.run do
          for i in [:domVals.size] do
            if domVals[i]! != .int (Int.ofNat i) then return false
          return true
        if allIntIdx then return (.localVar idx, .int)
        else
          -- Build lookup table from domIdx -> int64!
          let mut tbl : Array UInt64 := Array.mkEmpty domVals.size
          for dv in domVals do
            match dv with
            | .int n =>
              let i64 ← StateLayout.intToI64? n
              tbl := tbl.push i64.toUInt64
            | _ => none
          return (.tableLookup (.localVar idx) tbl, .int)
      | _, _ => return (.localVar idx, ty)
    -- Constant local variable
    if let some cv := ctx.constLocals.get? name then
      match expectedTy with
      | some ty =>
        let u ← encodeConstForType cv ty
        return (.constU64 u, ty)
      | none =>
        match cv with
        | .bool b => return (.constU64 (if b then 1 else 0), .bool)
        | .int n => return (.constU64 (← StateLayout.intToI64? n).toUInt64, .int)
        | _ => none
    -- State variable
    if let some vi := ctx.env.varIndex.get? name then
      let slot := ctx.varSlotByIdx[vi]!
      let mkReadU8 := if ctx.primed then TExpr.readNextU8 slot.byteOff else TExpr.readU8 slot.byteOff
      let mkReadU64 := if ctx.primed then TExpr.readNextU64 slot.byteOff else TExpr.readU64 slot.byteOff
      match slot.kind with
      | .u8Bool => return (mkReadU8, .bool)
      | .u8Atom atoms => return (mkReadU8, .atom atoms)
      | .i64 => return (mkReadU64, .int)
      | .bitset64 univ => return (mkReadU64, .bitset univ)
      | .smallSeq8 atoms => return (mkReadU64, .smallSeq atoms)
      | .denseU8 _ _ _ _ | .denseI64 _ _ | .denseBitSet64 _ _ _ => none
    -- Unfold 0-arity operator
    if let some od := lookupZeroArityOp ctx.env name then
      return ← compileTExpr { ctx with inlineDepth := ctx.inlineDepth + 1 } od.body expectedTy
    none
  | .apply op args =>
    -- Built-in standard ops on unboxed types
    match op, args.size with
    | "Len", 1 =>
      let (se, sty) ← compileTExpr ctx args[0]! none
      match sty with
      | .smallSeq _ => return (.seqLen se, .int)
      | _ => none
    | "Head", 1 =>
      let (se, sty) ← compileTExpr ctx args[0]! none
      match sty with
      | .smallSeq atoms => return (.seqHead se, .atom atoms)
      | _ => none
    | "Tail", 1 =>
      let (se, sty) ← compileTExpr ctx args[0]! none
      match sty with
      | .smallSeq atoms => return (.seqTail se, .smallSeq atoms)
      | _ => none
    | "Append", 2 =>
      let (se, sty) ← compileTExpr ctx args[0]! none
      match sty with
      | .smallSeq atoms =>
        let (ee, _) ← compileTExpr ctx args[1]! (some (.atom atoms))
        return (.seqAppend se ee, .smallSeq atoms)
      | _ => none
    | "Cardinality", 1 =>
      let (se, sty) ← compileTExpr ctx args[0]! none
      match sty with
      | .bitset _ => return (.bsCard se, .int)
      | _ => none
    | _, _ =>
      -- Inline user-defined operator with constant or compiled args!
      let resolved := ctx.env.opOverrides.getD op op
      let od ← ctx.env.opDefs.get? resolved
      if od.params.size != args.size || od.isRecursive || od.isFuncDef then none
      -- Check if all args are constants or runtime locals
      let mut constLocs := ctx.constLocals
      let mut rtLocs := ctx.rtLocals
      let mut nextLoc := ctx.nextLocalIdx
      for i in [:args.size] do
        let p := od.params[i]!
        if p.arity > 0 then none
        match tryEvalConst ctx args[i]! with
        | some cv => constLocs := constLocs.insert p.name cv
        | none =>
          -- Only allow aliasing an already-bound rtLocal (avoids re-evaluating side effects / lets)
          match args[i]! with
          | .ident argName =>
            if let some pair := ctx.rtLocals.get? argName then
              rtLocs := rtLocs.insert p.name pair
            else none
          | _ => none
      let _ := nextLoc
      compileTExpr { ctx with constLocals := constLocs, rtLocals := rtLocs,
                              inlineDepth := ctx.inlineDepth + 1 } od.body expectedTy
  | .fnApply fnExpr args =>
    if args.size != 1 then none
    match fnExpr with
    | .ident fnName =>
      if let some vi := ctx.env.varIndex.get? fnName then
        let slot := ctx.varSlotByIdx[vi]!
        match slot.kind with
        | .denseU8 domVals domIdx isBool valAtoms =>
          let (idxE, _) ← compileDenseIdx ctx args[0]! domVals domIdx
          let ty := if isBool then .bool else .atom valAtoms
          match idxE with
          | .constU64 ci =>
            if ci.toNat < domVals.size then return (.readU8 (slot.byteOff + ci.toNat), ty)
            else return (.readDenseU8 slot.byteOff domVals.size idxE, ty)
          | _ => return (.readDenseU8 slot.byteOff domVals.size idxE, ty)
        | .denseI64 domVals domIdx =>
          let (idxE, _) ← compileDenseIdx ctx args[0]! domVals domIdx
          match idxE with
          | .constU64 ci =>
            if ci.toNat < domVals.size then return (.readU64 (slot.byteOff + ci.toNat * 8), .int)
            else return (.readDenseU64 slot.byteOff domVals.size idxE, .int)
          | _ => return (.readDenseU64 slot.byteOff domVals.size idxE, .int)
        | .denseBitSet64 domVals domIdx elemUniv =>
          let (idxE, _) ← compileDenseIdx ctx args[0]! domVals domIdx
          match idxE with
          | .constU64 ci =>
            if ci.toNat < domVals.size then return (.readU64 (slot.byteOff + ci.toNat * 8), .bitset elemUniv)
            else return (.readDenseU64 slot.byteOff domVals.size idxE, .bitset elemUniv)
          | _ => return (.readDenseU64 slot.byteOff domVals.size idxE, .bitset elemUniv)
        | .smallSeq8 atoms =>
          let (idxE, _) ← compileTExpr ctx args[0]! (some .int)
          return (.seqAt (.readU64 slot.byteOff) idxE, .atom atoms)
        | _ => none
      else none
    | _ => none
  | .unary op arg =>
    match op with
    | .not =>
      let (ae, _) ← compileTExpr ctx arg (some .bool)
      return (.notBool ae, .bool)
    | .neg =>
      let (ae, _) ← compileTExpr ctx arg (some .int)
      return (.negI64 ae, .int)
    | .prime =>
      compileTExpr { ctx with primed := true } arg expectedTy
    | _ => none
  | .binary op lhs rhs =>
    match op with
    | .add =>
      let (le, _) ← compileTExpr ctx lhs (some .int)
      let (re, _) ← compileTExpr ctx rhs (some .int)
      return (.addI64 le re, .int)
    | .sub =>
      let (le, _) ← compileTExpr ctx lhs (some .int)
      let (re, _) ← compileTExpr ctx rhs (some .int)
      return (.subI64 le re, .int)
    | .mul =>
      let (le, _) ← compileTExpr ctx lhs (some .int)
      let (re, _) ← compileTExpr ctx rhs (some .int)
      return (.mulI64 le re, .int)
    | .div =>
      let (le, _) ← compileTExpr ctx lhs (some .int)
      let (re, _) ← compileTExpr ctx rhs (some .int)
      return (.divI64 le re, .int)
    | .mod =>
      let (le, _) ← compileTExpr ctx lhs (some .int)
      let (re, _) ← compileTExpr ctx rhs (some .int)
      return (.modI64 le re, .int)
    | .lt =>
      let (le, _) ← compileTExpr ctx lhs (some .int)
      let (re, _) ← compileTExpr ctx rhs (some .int)
      return (.ltI64 le re, .bool)
    | .le =>
      let (le, _) ← compileTExpr ctx lhs (some .int)
      let (re, _) ← compileTExpr ctx rhs (some .int)
      return (.leI64 le re, .bool)
    | .gt =>
      let (le, _) ← compileTExpr ctx lhs (some .int)
      let (re, _) ← compileTExpr ctx rhs (some .int)
      return (.gtI64 le re, .bool)
    | .ge =>
      let (le, _) ← compileTExpr ctx lhs (some .int)
      let (re, _) ← compileTExpr ctx rhs (some .int)
      return (.geI64 le re, .bool)
    | .implies =>
      let (le, _) ← compileTExpr ctx lhs (some .bool)
      let (re, _) ← compileTExpr ctx rhs (some .bool)
      return (.implBool le re, .bool)
    | .iff =>
      let (le, _) ← compileTExpr ctx lhs (some .bool)
      let (re, _) ← compileTExpr ctx rhs (some .bool)
      return (.eqU64 le re, .bool)
    | .eq | .neq =>
      let isNeq := op == .neq
      let (le, re) ← compileEqPair ctx lhs rhs
      return (if isNeq then .neU64 le re else .eqU64 le re, .bool)
    | .mem | .notMem =>
      let isNot := op == .notMem
      let eRes ← compileMemExpr ctx lhs rhs
      return (if isNot then .notBool eRes else eRes, .bool)
    | .subseteq =>
      let (le, lty) ← compileTExpr ctx lhs none
      match lty with
      | .bitset univ =>
        let (re, _) ← compileTExpr ctx rhs (some (.bitset univ))
        return (.bsSubset le re, .bool)
      | _ => none
    | .cup =>
      let (le, lty) ← compileTExpr ctx lhs expectedTy
      match lty with
      | .bitset univ =>
        match rhs with
        | .setEnum #[single] =>
          let (ee, _) ← compileTExpr ctx single (some (.atom univ))
          return (.bsInsert le ee, .bitset univ)
        | _ =>
          let (re, _) ← compileTExpr ctx rhs (some (.bitset univ))
          return (.bsUnion le re, .bitset univ)
      | _ => none
    | .cap =>
      let (le, lty) ← compileTExpr ctx lhs expectedTy
      match lty with
      | .bitset univ =>
        let (re, _) ← compileTExpr ctx rhs (some (.bitset univ))
        return (.bsInter le re, .bitset univ)
      | _ => none
    | .setDiff =>
      let (le, lty) ← compileTExpr ctx lhs expectedTy
      match lty with
      | .bitset univ =>
        match rhs with
        | .setEnum #[single] =>
          let (ee, _) ← compileTExpr ctx single (some (.atom univ))
          return (.bsErase le ee, .bitset univ)
        | _ =>
          let (re, _) ← compileTExpr ctx rhs (some (.bitset univ))
          return (.bsDiff le re, .bitset univ)
      | _ => none
    | _ => none
  | .conj items _ =>
    if items.isEmpty then return (.constU64 1, .bool)
    let mut acc ← (compileTExpr ctx items[0]! (some .bool)).map (·.1)
    for i in [1:items.size] do
      let (ei, _) ← compileTExpr ctx items[i]! (some .bool)
      acc := .andBool acc ei
    return (acc, .bool)
  | .disj items _ =>
    if items.isEmpty then return (.constU64 0, .bool)
    let mut acc ← (compileTExpr ctx items[0]! (some .bool)).map (·.1)
    for i in [1:items.size] do
      let (ei, _) ← compileTExpr ctx items[i]! (some .bool)
      acc := .orBool acc ei
    return (acc, .bool)
  | .ite c t el =>
    let (ce, _) ← compileTExpr ctx c (some .bool)
    let (te, ty) ← compileTExpr ctx t expectedTy
    let (ee, _) ← compileTExpr ctx el (some ty)
    return (.ite ce te ee, ty)
  | .setEnum elems =>
    match expectedTy with
    | some (.bitset univ) =>
      if elems.isEmpty then return (.constU64 0, .bitset univ)
      let mut acc := TExpr.constU64 0
      for el in elems do
        let (ee, _) ← compileTExpr ctx el (some (.atom univ))
        acc := .bsInsert acc ee
      return (acc, .bitset univ)
    | _ => none
  | .forallExpr bounds body =>
    compileQuantTExpr ctx true bounds 0 body
  | .existsExpr bounds body =>
    compileQuantTExpr ctx false bounds 0 body
  | _ => none
where
  compileDenseIdx (ctx : CompileCtx) (idxAst : Expr) (domVals : Array TlaValue)
      (domIdx : Std.HashMap TlaValue Nat) : Option (TExpr × ExprType) := do
    -- Case A: constant domain key
    if let some cv := tryEvalConst ctx idxAst then
      let id ← domIdx.get? cv
      return (.constU64 id.toUInt64, .domIdx domVals domIdx)
    -- Case B: runtime local ranging over the exact same domain
    match idxAst with
    | .ident name =>
      if let some (locIdx, .domIdx d2 _) := ctx.rtLocals.get? name then
        if d2 == domVals then
          return (.localVar locIdx, .domIdx domVals domIdx)
    | _ => pure ()
    -- Case C: integer domain `0 .. k-1` (like `Seats` in `Philosophers`, including `Left(seat)`, `Right(seat)`)!
    let isZeroBasedInt := Id.run do
      for i in [:domVals.size] do
        if domVals[i]! != .int (Int.ofNat i) then return false
      return true
    if isZeroBasedInt then
      let (ie, _) ← compileTExpr ctx idxAst (some .int)
      return (ie, .domIdx domVals domIdx)
    -- Case D: 1-based integer domain `1 .. k`
    let isOneBasedInt := Id.run do
      for i in [:domVals.size] do
        if domVals[i]! != .int (Int.ofNat (i + 1)) then return false
      return true
    if isOneBasedInt then
      let (ie, _) ← compileTExpr ctx idxAst (some .int)
      return (.subI64 ie (.constU64 1), .domIdx domVals domIdx)
    none

  compileEqPair (ctx : CompileCtx) (lhs rhs : Expr) : Option (TExpr × TExpr) :=
    match compileTExpr ctx lhs none with
    | some (le, lty) =>
      match compileTExpr ctx rhs (some lty) with
      | some (re, _) => some (le, re)
      | none => none
    | none =>
      match compileTExpr ctx rhs none with
      | some (re, rty) =>
        match compileTExpr ctx lhs (some rty) with
        | some (le, _) => some (le, re)
        | none => none
      | none => none

  compileMemExpr (ctx : CompileCtx) (lhs rhs : Expr) : Option TExpr := do
    -- Case 1: RHS is a dynamic BitSet64 expression (`e \in messages`, `p \in prepared`)
    if let some (se, .bitset univ) := compileTExpr ctx rhs none then
      let (ee, _) ← compileTExpr ctx lhs (some (.atom univ))
      return .bsMem ee se
    -- Case 2: RHS is a constant set (e.g., `x \in 0..2`, `x \in {"a", "b"}`, `q \in Seq(Items)`)
    if let some rhsVal := tryEvalConst ctx rhs then
      match rhsVal with
      | .interval lo hi =>
        let loI ← StateLayout.intToI64? lo
        let hiI ← StateLayout.intToI64? hi
        let (le, _) ← compileTExpr ctx lhs (some .int)
        return .andBool (.leI64 (.constU64 loI.toUInt64) le) (.leI64 le (.constU64 hiI.toUInt64))
      | .lazySet .boolean =>
        let (_, lty) ← compileTExpr ctx lhs none
        match lty with
        | .bool => return .constU64 1
        | _ => none
      | .lazySet (.seqSet base) =>
        let (le, lty) ← compileTExpr ctx lhs none
        match lty with
        | .smallSeq atoms =>
          let elems ← (TlaValue.toSetArray base 64).toOption
          let mut mask := BitSet64.empty
          for el in elems do
            let id ← atoms.find? el
            if h : id < 64 then mask := mask.insert ⟨id, h⟩ else none
          return .seqAllInMask le mask.bits
        | _ => none
      | .lazySet (.subset base) =>
        let (le, lty) ← compileTExpr ctx lhs none
        match lty with
        | .bitset univ =>
          let elems ← (TlaValue.toSetArray base 64).toOption
          let mut mask := BitSet64.empty
          for el in elems do
            let id ← univ.find? el
            if h : id < 64 then mask := mask.insert ⟨id, h⟩ else none
          return .bsSubset le (.constU64 mask.bits)
        | _ => none
      | _ =>
        -- Finite constant set membership via BitSet64 mask or OR chain
        let elems ← (TlaValue.toSetArray rhsVal 64).toOption
        let (le, lty) ← compileTExpr ctx lhs none
        match lty with
        | .atom atoms =>
          let mut mask := BitSet64.empty
          for el in elems do
            if let some id := atoms.find? el then
              if h : id < 64 then mask := mask.insert ⟨id, h⟩ else none
            else none
          return .bsMem le (.constU64 mask.bits)
        | .int =>
          if elems.isEmpty then return .constU64 0
          let mut acc : Option TExpr := none
          for el in elems do
            match el with
            | .int n =>
              let i64 ← StateLayout.intToI64? n
              let eqE := TExpr.eqU64 le (.constU64 i64.toUInt64)
              acc := match acc with | none => some eqE | some a => some (.orBool a eqE)
            | _ => none
          acc
        | _ => none
    else none

  compileQuantTExpr (ctx : CompileCtx) (isForall : Bool) (bounds : Array Bound) (bi : Nat)
      (body : Expr) : Option (TExpr × ExprType) := do
    if h : bi < bounds.size then
      let b := bounds[bi]
      match b.pattern with
      | .var vName =>
        let domVal ← tryEvalConst ctx b.domain
        let domElems ← (TlaValue.toSetArray domVal 64).toOption
        let mut domIdx : Std.HashMap TlaValue Nat := {}
        for i in [:domElems.size] do domIdx := domIdx.insert domElems[i]! i
        let locIdx := ctx.nextLocalIdx
        let ctx' := {
          ctx with
          rtLocals := ctx.rtLocals.insert vName (locIdx, .domIdx domElems domIdx)
          nextLocalIdx := locIdx + 1
        }
        let (innerE, _) ← compileQuantTExpr ctx' isForall bounds (bi + 1) body
        if isForall then
          return (.forallRange locIdx domElems.size innerE, .bool)
        else
          return (.existsRange locIdx domElems.size innerE, .bool)
      | .tuple _ => none
    else
      compileTExpr ctx body (some .bool)

-- ============================================================================
-- 4. Peephole Specialization to Ultra-Fast `TGuard` & `TUpdate` Opcodes
-- ============================================================================

/-- Peephole-optimize a boolean `TExpr` into a flat specialized `TGuard` opcode. -/
private partial def specializeGuardExpr (e : TExpr) : TGuard :=
  match e with
  | .constU64 1 => .constTrue
  | .readU8 off => .neByte off 0
  | .notBool (.readU8 off) => .eqByte off 0
  | .eqU64 (.readU8 off) (.constU64 v) | .eqU64 (.constU64 v) (.readU8 off) =>
    if v < 256 then .eqByte off v.toUInt8 else .expr e
  | .neU64 (.readU8 off) (.constU64 v) | .neU64 (.constU64 v) (.readU8 off) =>
    if v < 256 then .neByte off v.toUInt8 else .expr e
  | .eqU64 (.readU8 offA) (.readU8 offB) => .eqByteSlot offA offB
  | .eqU64 (.readU64 off) (.constU64 v) | .eqU64 (.constU64 v) (.readU64 off) =>
    .eqU64 off v
  | .neU64 (.readU64 off) (.constU64 v) | .neU64 (.constU64 v) (.readU64 off) =>
    if v == 0 then .seqNonEmpty off else .neU64 off v
  | .eqU64 (.readU64 offA) (.readU64 offB) => .eqU64Slot offA offB
  | .ltI64 (.readU64 off) (.constU64 v) => .ltI64 off v.toInt64
  | .leI64 (.readU64 off) (.constU64 v) => .leI64 off v.toInt64
  | .gtI64 (.readU64 off) (.constU64 v) => .gtI64 off v.toInt64
  | .geI64 (.readU64 off) (.constU64 v) => .geI64 off v.toInt64
  | .ltI64 (.seqLen (.readU64 off)) (.constU64 v) => .seqLenLt off v
  | .leI64 (.seqLen (.readU64 off)) (.constU64 v) => .seqLenLe off v
  | .bsMem (.constU64 bit) (.readU64 off) =>
    if bit < 64 then .bitSet off ((1 : UInt64) <<< bit) else .expr e
  | .notBool (.bsMem (.constU64 bit) (.readU64 off)) =>
    if bit < 64 then .bitClear off ((1 : UInt64) <<< bit) else .expr e
  | .bsSubset (.readU64 off) (.constU64 mask) => .subsetMask off mask
  | .seqAllInMask (.readU64 off) mask => .seqElemsInMask off mask
  -- Dense U8/U64 constant-index reads specialize to direct byte/u64 guards!
  | .eqU64 (.readDenseU8 bOff _ (.constU64 idx)) (.constU64 v)
  | .eqU64 (.constU64 v) (.readDenseU8 bOff _ (.constU64 idx)) =>
    if v < 256 then .eqByte (bOff + idx.toNat) v.toUInt8 else .expr e
  | .eqU64 (.readDenseU64 bOff _ (.constU64 idx)) (.constU64 v)
  | .eqU64 (.constU64 v) (.readDenseU64 bOff _ (.constU64 idx)) =>
    .eqU64 (bOff + idx.toNat * 8) v
  | .ltI64 (.readDenseU64 bOff _ (.constU64 idx)) (.constU64 v) =>
    .ltI64 (bOff + idx.toNat * 8) v.toInt64
  | .leI64 (.readDenseU64 bOff _ (.constU64 idx)) (.constU64 v) =>
    .leI64 (bOff + idx.toNat * 8) v.toInt64
  | .gtI64 (.readDenseU64 bOff _ (.constU64 idx)) (.constU64 v) =>
    .gtI64 (bOff + idx.toNat * 8) v.toInt64
  | .geI64 (.readDenseU64 bOff _ (.constU64 idx)) (.constU64 v) =>
    .geI64 (bOff + idx.toNat * 8) v.toInt64
  -- Boolean combinators stay entirely in zero-allocation `TGuard` (unboxed `UInt8`)!
  | .andBool a b => .and2 (specializeGuardExpr a) (specializeGuardExpr b)
  | .orBool a b => .or2 (specializeGuardExpr a) (specializeGuardExpr b)
  | .implBool a b => .impl (specializeGuardExpr a) (specializeGuardExpr b)
  | .notBool a => .notG (specializeGuardExpr a)
  -- Recognize O(N) `noPairBytes` for `\A i, j \in D : ~(f[i] = v1 /\ f[j] = v2)` (e.g. Commit.Consistent)!
  | .forallRange l1 n1 (.forallRange l2 n2 (.notBool (.andBool
      (.eqU64 (.readDenseU8 bOff1 d1 (.localVar li1)) (.constU64 v1))
      (.eqU64 (.readDenseU8 bOff2 d2 (.localVar li2)) (.constU64 v2))))) =>
    if bOff1 == bOff2 && d1 == n1 && d2 == n2 && n1 == n2 && li1 == l1 && li2 == l2 && v1 < 256 && v2 < 256 then
      .noPairBytes bOff1 n1 v1.toUInt8 v2.toUInt8
    else .expr e
  | _ => .expr e

/-- Compile an invariant or constraint conjunct directly into a specialized `TGuard`,
    handling high-level `v \in [D -> R]` checks and unrolling small constant `\A` quantifiers! -/
private partial def compileConjunctGuard (ctx : CompileCtx) (e : Expr) : Option TGuard := do
  -- Unroll small constant `\A x1 \in C1, ... : P` (total instances ≤ 36) into zero-allocation `TGuard.allOf`!
  -- (e.g. `Philosophers.NoSharedFork`, `Bakery.MutualExclusion`, etc.!)
  match e with
  | .forallExpr bounds body =>
    if !bounds.isEmpty && bounds.size ≤ 2 then
      -- Estimate product size first so we don't explode on large multi-bound quantifiers (Commit uses `noPairBytes`!)
      let mut domSets : Array (String × Array TlaValue) := #[]
      let mut prodSz : Nat := 1
      let mut canUnroll := true
      for bd in bounds do
        match bd.pattern with
        | .var vName =>
          match tryEvalConst ctx bd.domain with
          | some domVal =>
            match TlaValue.toSetArray domVal 17 with
            | .ok elems =>
              if elems.size > 16 || prodSz * elems.size > 36 then
                canUnroll := false; break
              prodSz := prodSz * elems.size
              domSets := domSets.push (vName, elems)
            | .error _ => canUnroll := false; break
          | none => canUnroll := false; break
        | .tuple _ => canUnroll := false; break
      if canUnroll && domSets.size == bounds.size then
        if bounds.size == 1 then
          let (v1, els1) := domSets[0]!
          let mut subGuards : Array TGuard := Array.mkEmpty els1.size
          let mut allOk := true
          for el in els1 do
            match compileConjunctGuard { ctx with constLocals := ctx.constLocals.insert v1 el } body with
            | some .constTrue => pure ()
            | some g => subGuards := subGuards.push g
            | none => allOk := false; break
          if allOk then
            return if subGuards.isEmpty then .constTrue else .allOf subGuards
        else if bounds.size == 2 then
          let (v1, els1) := domSets[0]!
          let (v2, els2) := domSets[1]!
          let mut subGuards : Array TGuard := Array.mkEmpty (els1.size * els2.size)
          let mut allOk := true
          for e1 in els1 do
            let loc1 := ctx.constLocals.insert v1 e1
            for e2 in els2 do
              let loc2 := loc1.insert v2 e2
              match compileConjunctGuard { ctx with constLocals := loc2 } body with
              | some .constTrue => pure ()
              | some g => subGuards := subGuards.push g
              | none => allOk := false; break
            if !allOk then break
          if allOk then
            return if subGuards.isEmpty then .constTrue else .allOf subGuards
  | _ => pure ()
  -- Special fast pattern: `v \in [D -> R]` where `v` is a dense fixed-domain function variable!
  match e with
  | .binary .mem (.ident vName) rhs =>
    if let some vi := ctx.env.varIndex.get? vName then
      let slot := ctx.varSlotByIdx[vi]!
      if let some (.lazySet (.funcSet dom ran)) := tryEvalConst ctx rhs then
        match slot.kind with
        | .denseU8 domVals _ isBool valAtoms =>
          let domElems ← (TlaValue.toSetArray dom 64).toOption
          if domElems != domVals then none
          if isBool then
            match ran with
            | .lazySet .boolean => return .constTrue
            | _ =>
              let ranElems ← (TlaValue.toSetArray ran 64).toOption
              let mut mask := BitSet64.empty
              for rv in ranElems do
                match rv with
                | .bool b => mask := mask.insertNat (if b then 1 else 0)
                | _ => pure ()
              return .allBytesInMask slot.byteOff domVals.size mask.bits
          else
            let ranElems ← (TlaValue.toSetArray ran 64).toOption
            let mut mask := BitSet64.empty
            for rv in ranElems do
              if let some id := valAtoms.find? rv then
                if h : id < 64 then mask := mask.insert ⟨id, h⟩ else none
              else none
            return .allBytesInMask slot.byteOff domVals.size mask.bits
        | .denseI64 domVals _ =>
          let domElems ← (TlaValue.toSetArray dom 64).toOption
          if domElems != domVals then none
          match ran with
          | .interval lo hi =>
            let loI ← StateLayout.intToI64? lo
            let hiI ← StateLayout.intToI64? hi
            return .allI64InRange slot.byteOff domVals.size loI hiI
          | .lazySet .int => return .constTrue
          | .lazySet .nat => return .allI64InRange slot.byteOff domVals.size 0 9223372036854775807
          | _ =>
            let ranElems ← (TlaValue.toSetArray ran 256).toOption
            -- Check if `ranElems` is a contiguous integer interval `[lo..hi]`!
            if ranElems.isEmpty then none
            let mut lo : Int := 0
            let mut hi : Int := 0
            let mut first := true
            let mut allInt := true
            for rv in ranElems do
              match rv with
              | .int n =>
                if first then lo := n; hi := n; first := false
                else
                  if n < lo then lo := n
                  if n > hi then hi := n
              | _ => allInt := false
            if allInt && (hi - lo + 1).toNat == ranElems.size then
              let loI ← StateLayout.intToI64? lo
              let hiI ← StateLayout.intToI64? hi
              return .allI64InRange slot.byteOff domVals.size loI hiI
            else none
        | .denseBitSet64 domVals _ elemUniv =>
          let domElems ← (TlaValue.toSetArray dom 64).toOption
          if domElems != domVals then none
          match ran with
          | .lazySet (.subset base) =>
            let baseElems ← (TlaValue.toSetArray base 64).toOption
            let mut mask := BitSet64.empty
            for be in baseElems do
              let id ← elemUniv.find? be
              if h : id < 64 then mask := mask.insert ⟨id, h⟩ else none
            -- Check each slot's bitset is a subset of `mask` via direct `TGuard.allOf`!
            let gs := Array.ofFn (n := domVals.size) fun i =>
              TGuard.subsetMask (slot.byteOff + i.val * 8) mask.bits
            return .allOf gs
          | _ => none
        | _ => pure ()
  | _ => pure ()
  let (te, _) ← compileTExpr ctx e (some .bool)
  return specializeGuardExpr te

-- ============================================================================
-- 5. Action Grounding & Compilation (`compileNextActions`)
-- ============================================================================

/-- Intermediate state while accumulating a single grounded action conjunction. -/
private structure ActionBuilder where
  name         : String
  actionIdx    : UInt32
  guards       : Array TGuard := #[]
  updates      : Array TUpdate := #[]
  nonDet       : Option TNonDet := none
  assignedMask : BitSet64 := BitSet64.empty
  writeMask    : BitSet64 := BitSet64.empty
  deriving Inhabited

/-- Compile a single primed variable assignment `v' = rhs` into specialized `TUpdate`(s). -/
private def compileVarAssign (ctx : CompileCtx) (slot : VarSlot) (rhs : Expr) : Option (Array TUpdate) := do
  match slot.kind with
  | .u8Bool =>
    let (te, _) ← compileTExpr ctx rhs (some .bool)
    match te with
    | .constU64 v => return #[.setByteConst slot.byteOff v.toUInt8]
    | _ => return #[.setByteExpr slot.byteOff te]
  | .u8Atom atoms =>
    let (te, _) ← compileTExpr ctx rhs (some (.atom atoms))
    match te with
    | .constU64 v =>
      if v ≥ 256 then none
      return #[.setByteConst slot.byteOff v.toUInt8]
    | _ => return #[.setByteExpr slot.byteOff te]
  | .i64 =>
    let (te, _) ← compileTExpr ctx rhs (some .int)
    match te with
    | .constU64 v => return #[.setU64Const slot.byteOff v]
    | .addI64 (.readU64 off) (.constU64 delta) =>
      if off == slot.byteOff then return #[.addI64Const off delta.toInt64]
      else return #[.setU64Expr slot.byteOff te]
    | _ => return #[.setU64Expr slot.byteOff te]
  | .bitset64 univ =>
    let (te, _) ← compileTExpr ctx rhs (some (.bitset univ))
    match te with
    | .constU64 v => return #[.setU64Const slot.byteOff v]
    | .bsInsert (.readU64 off) (.constU64 bit) =>
      if off == slot.byteOff && bit < 64 then
        return #[.orU64Const off ((1 : UInt64) <<< bit)]
      else return #[.setU64Expr slot.byteOff te]
    | .bsUnion (.readU64 off) (.constU64 mask) | .bsUnion (.constU64 mask) (.readU64 off) =>
      if off == slot.byteOff then return #[.orU64Const off mask]
      else return #[.setU64Expr slot.byteOff te]
    | .bsErase (.readU64 off) (.constU64 bit) =>
      if off == slot.byteOff && bit < 64 then
        return #[.andNotU64Const off ((1 : UInt64) <<< bit)]
      else return #[.setU64Expr slot.byteOff te]
    | .bsDiff (.readU64 off) (.constU64 mask) =>
      if off == slot.byteOff then return #[.andNotU64Const off mask]
      else return #[.setU64Expr slot.byteOff te]
    | _ => return #[.setU64Expr slot.byteOff te]
  | .smallSeq8 atoms =>
    let (te, _) ← compileTExpr ctx rhs (some (.smallSeq atoms))
    match te with
    | .constU64 v => return #[.setU64Const slot.byteOff v]
    | .seqAppend (.readU64 off) (.constU64 elem) =>
      if off == slot.byteOff && elem < 256 then
        return #[.seqAppendConst off elem.toUInt8]
      else return #[.setU64Expr slot.byteOff te]
    | .seqAppend (.readU64 dstOff) (.seqHead (.readU64 srcOff)) =>
      if dstOff == slot.byteOff then
        return #[.seqAppendHead dstOff srcOff]
      else return #[.setU64Expr slot.byteOff te]
    | .seqTail (.readU64 off) =>
      if off == slot.byteOff then return #[.seqTail off]
      else return #[.setU64Expr slot.byteOff te]
    | _ => return #[.setU64Expr slot.byteOff te]
  | .denseU8 domVals domIdx isBool valAtoms =>
    let valTy : ExprType := if isBool then .bool else .atom valAtoms
    match rhs with
    | .except (.ident fnName) updates =>
      if fnName != slot.name then none
      let mut out : Array TUpdate := #[]
      for upd in updates do
        if upd.path.size != 1 then none
        match upd.path[0]! with
        | .index #[idxAst] =>
          -- Constant index fast path!
          if let some cv := tryEvalConst ctx idxAst then
            let idx ← domIdx.get? cv
            let atE := TExpr.readU8 (slot.byteOff + idx)
            let (ve, _) ← compileTExpr { ctx with exceptAt? := some (atE, valTy) } upd.value (some valTy)
            match ve with
            | .constU64 v =>
              if v ≥ 256 then none
              out := out.push (.setByteConst (slot.byteOff + idx) v.toUInt8)
            | _ =>
              out := out.push (.setByteExpr (slot.byteOff + idx) ve)
          else
            -- Dynamic index path (0-based int domain)
            let isZeroBasedInt := (Array.range domVals.size).all fun i => domVals[i]! == .int (Int.ofNat i)
            if !isZeroBasedInt then none
            let (ie, _) ← compileTExpr ctx idxAst (some .int)
            let atE := TExpr.readDenseU8 slot.byteOff domVals.size ie
            let (ve, _) ← compileTExpr { ctx with exceptAt? := some (atE, valTy) } upd.value (some valTy)
            out := out.push (.setDenseU8Expr slot.byteOff domVals.size ie ve)
        | _ => none
      return out
    | .fnConstruct #[bound] body =>
      match bound.pattern with
      | .var bName =>
        let domVal ← tryEvalConst ctx bound.domain
        let domElems ← (TlaValue.toSetArray domVal 64).toOption
        if domElems != domVals then none
        let locIdx := ctx.nextLocalIdx
        let ctx' := {
          ctx with
          rtLocals := ctx.rtLocals.insert bName (locIdx, .domIdx domVals domIdx)
          nextLocalIdx := locIdx + 1
        }
        let (be, _) ← compileTExpr ctx' body (some valTy)
        -- Peephole: `IF f[x] = matchVal THEN replVal ELSE f[x]`!
        match be with
        | .ite (.eqU64 (.readDenseU8 bOff d (.localVar li)) (.constU64 mv))
               (.constU64 rv) (.readDenseU8 bOff2 d2 (.localVar li2)) =>
          if bOff == slot.byteOff && bOff2 == slot.byteOff && d == domVals.size && d2 == domVals.size
             && li == locIdx && li2 == locIdx && mv < 256 && rv < 256 then
            return #[.condReplaceByteRange slot.byteOff domVals.size mv.toUInt8 rv.toUInt8]
        | _ => pure ()
        return #[.setDenseU8All slot.byteOff domVals.size locIdx be]
      | _ => none
    | _ => none
  | .denseI64 domVals domIdx =>
    match rhs with
    | .except (.ident fnName) updates =>
      if fnName != slot.name then none
      let mut out : Array TUpdate := #[]
      for upd in updates do
        if upd.path.size != 1 then none
        match upd.path[0]! with
        | .index #[idxAst] =>
          if let some cv := tryEvalConst ctx idxAst then
            let idx ← domIdx.get? cv
            let elemOff := slot.byteOff + idx * 8
            let atE := TExpr.readU64 elemOff
            let (ve, _) ← compileTExpr { ctx with exceptAt? := some (atE, .int) } upd.value (some .int)
            match ve with
            | .constU64 v => out := out.push (.setU64Const elemOff v)
            | .addI64 (.readU64 o) (.constU64 d) =>
              if o == elemOff then out := out.push (.addI64Const elemOff d.toInt64)
              else out := out.push (.setU64Expr elemOff ve)
            | _ => out := out.push (.setU64Expr elemOff ve)
          else
            let isZeroBasedInt := (Array.range domVals.size).all fun i => domVals[i]! == .int (Int.ofNat i)
            if !isZeroBasedInt then none
            let (ie, _) ← compileTExpr ctx idxAst (some .int)
            let atE := TExpr.readDenseU64 slot.byteOff domVals.size ie
            let (ve, _) ← compileTExpr { ctx with exceptAt? := some (atE, .int) } upd.value (some .int)
            out := out.push (.setDenseI64Expr slot.byteOff domVals.size ie ve)
        | _ => none
      return out
    | .fnConstruct #[bound] body =>
      match bound.pattern with
      | .var bName =>
        let domVal ← tryEvalConst ctx bound.domain
        let domElems ← (TlaValue.toSetArray domVal 64).toOption
        if domElems != domVals then none
        let locIdx := ctx.nextLocalIdx
        let ctx' := {
          ctx with
          rtLocals := ctx.rtLocals.insert bName (locIdx, .domIdx domVals domIdx)
          nextLocalIdx := locIdx + 1
        }
        let (be, _) ← compileTExpr ctx' body (some .int)
        -- Peephole for `Philosophers.Finish`:
        -- `owner' = [fork \in Seats |-> IF owner[fork] = seat THEN Count ELSE owner[fork]]`!
        match be with
        | .ite (.eqU64 (.readDenseU64 bOff d (.localVar li)) (.constU64 mv))
               (.constU64 rv) (.readDenseU64 bOff2 d2 (.localVar li2)) =>
          if bOff == slot.byteOff && bOff2 == slot.byteOff && d == domVals.size && d2 == domVals.size
             && li == locIdx && li2 == locIdx then
            return #[.condReplaceI64Range slot.byteOff domVals.size mv.toInt64 rv.toInt64]
        | _ => pure ()
        return #[.setDenseI64All slot.byteOff domVals.size locIdx be]
      | _ => none
    | _ => none
  | .denseBitSet64 _domVals domIdx elemUniv =>
    match rhs with
    | .except (.ident fnName) updates =>
      if fnName != slot.name then none
      let mut out : Array TUpdate := #[]
      for upd in updates do
        if upd.path.size != 1 then none
        match upd.path[0]! with
        | .index #[idxAst] =>
          if let some cv := tryEvalConst ctx idxAst then
            let idx ← domIdx.get? cv
            let elemOff := slot.byteOff + idx * 8
            let atE := TExpr.readU64 elemOff
            let (ve, _) ← compileTExpr { ctx with exceptAt? := some (atE, .bitset elemUniv) } upd.value (some (.bitset elemUniv))
            match ve with
            | .constU64 v => out := out.push (.setU64Const elemOff v)
            | .bsInsert (.readU64 o) (.constU64 bit) =>
              if o == elemOff && bit < 64 then out := out.push (.orU64Const elemOff ((1 : UInt64) <<< bit))
              else out := out.push (.setU64Expr elemOff ve)
            | .bsUnion (.readU64 o) (.constU64 mask) | .bsUnion (.constU64 mask) (.readU64 o) =>
              if o == elemOff then out := out.push (.orU64Const elemOff mask)
              else out := out.push (.setU64Expr elemOff ve)
            | .bsErase (.readU64 o) (.constU64 bit) =>
              if o == elemOff && bit < 64 then out := out.push (.andNotU64Const elemOff ((1 : UInt64) <<< bit))
              else out := out.push (.setU64Expr elemOff ve)
            | .bsDiff (.readU64 o) (.constU64 mask) =>
              if o == elemOff then out := out.push (.andNotU64Const elemOff mask)
              else out := out.push (.setU64Expr elemOff ve)
            | _ => out := out.push (.setU64Expr elemOff ve)
          else none
        | _ => none
      return out
    | _ => none

/-- Extract variable indices referenced inside `UNCHANGED e` (unfolding 0-arity `vars` aliases). -/
private partial def extractUnchangedIdxs (env : EvalEnv) (e : Expr) (vis : Std.HashSet String := {}) :
    Option (Array Nat) :=
  match e with
  | .ident name =>
    match env.varIndex.get? name with
    | some idx => some #[idx]
    | none =>
      if vis.contains name then none
      else match lookupZeroArityOp env name with
        | some od => extractUnchangedIdxs env od.body (vis.insert name)
        | none => none
  | .tuple xs => Id.run do
    let mut out : Array Nat := #[]
    for x in xs do
      match extractUnchangedIdxs env x vis with
      | some is => out := out ++ is
      | none => return none
    return some out
  | .label _ _ b => extractUnchangedIdxs env b vis
  | _ => none

/-- Compile a `Next` action AST into grounded `ActionBuilder`s, unrolling constant `\E`,
    splitting `\/` branches, and unfolding operator calls. Caps grounded action count at 256. -/
private partial def compileActionAst (ctx : CompileCtx) (e : Expr)
    (builders : Array ActionBuilder) : Option (Array ActionBuilder) := do
  if ctx.inlineDepth > 24 || builders.size > 256 then none
  match e with
  | .boolLit true => return builders
  | .boolLit false => return #[]
  | .label _ _ b => compileActionAst ctx b builders
  | .conj items _ =>
    let mut cur := builders
    for item in items do
      cur ← compileActionAst ctx item cur
      if cur.size > 256 then none
    return cur
  | .disj items _ =>
    let mut out : Array ActionBuilder := #[]
    for item in items do
      let br ← compileActionAst ctx item builders
      out := out ++ br
      if out.size > 256 then none
    return out
  | .existsExpr bounds body =>
    compileExistsAction ctx bounds 0 body builders
  | .ite cond thenBr elseBr =>
    let gThen ← compileConjunctGuard ctx cond
    let gElse ← compileConjunctGuard ctx (.unary .not cond)
    let b1 ← compileActionAst ctx thenBr (builders.map fun b => { b with guards := b.guards.push gThen })
    let b2 ← compileActionAst ctx elseBr (builders.map fun b => { b with guards := b.guards.push gElse })
    if b1.size + b2.size > 256 then none
    return b1 ++ b2
  | .unary .unchanged target =>
    let idxs ← extractUnchangedIdxs ctx.env target
    let mut out : Array ActionBuilder := Array.mkEmpty builders.size
    for b in builders do
      let mut am := b.assignedMask
      for idx in idxs do
        if am.memNat idx then none -- double assignment conflict; fall back safely
        am := am.insertNat idx
      out := out.push { b with assignedMask := am }
    return out
  | .binary .eq (.unary .prime (.ident vName)) rhs =>
    let vi ← ctx.env.varIndex.get? vName
    let slot := ctx.varSlotByIdx[vi]!
    let upds ← compileVarAssign ctx slot rhs
    let mut out : Array ActionBuilder := Array.mkEmpty builders.size
    for b in builders do
      if b.assignedMask.memNat vi then none
      out := out.push {
        b with
        updates := b.updates ++ upds
        assignedMask := b.assignedMask.insertNat vi
        writeMask := b.writeMask.insertNat vi
      }
    return out
  | .binary .mem (.unary .prime (.ident vName)) rhs =>
    let vi ← ctx.env.varIndex.get? vName
    let slot := ctx.varSlotByIdx[vi]!
    let nd ← compileNonDet ctx slot rhs
    let mut out : Array ActionBuilder := Array.mkEmpty builders.size
    for b in builders do
      if b.assignedMask.memNat vi || b.nonDet.isSome then none
      out := out.push {
        b with
        nonDet := some nd
        assignedMask := b.assignedMask.insertNat vi
        writeMask := b.writeMask.insertNat vi
      }
    return out
  | .ident name =>
    if let some od := lookupZeroArityOp ctx.env name then
      compileActionAst { ctx with inlineDepth := ctx.inlineDepth + 1 } od.body builders
    else
      let g ← compileConjunctGuard ctx e
      return builders.map fun b => { b with guards := b.guards.push g }
  | .apply op args =>
    let resolved := ctx.env.opOverrides.getD op op
    match ctx.env.opDefs.get? resolved with
    | some od =>
      if od.params.size != args.size || od.isRecursive || od.isFuncDef then none
      let mut constLocs := ctx.constLocals
      for i in [:args.size] do
        let p := od.params[i]!
        if p.arity > 0 then none
        let cv ← tryEvalConst ctx args[i]!
        constLocs := constLocs.insert p.name cv
      compileActionAst { ctx with constLocals := constLocs, inlineDepth := ctx.inlineDepth + 1 } od.body builders
    | none =>
      let g ← compileConjunctGuard ctx e
      return builders.map fun b => { b with guards := b.guards.push g }
  | _ =>
    let g ← compileConjunctGuard ctx e
    return builders.map fun b => { b with guards := b.guards.push g }
where
  compileExistsAction (ctx : CompileCtx) (bounds : Array Bound) (bi : Nat) (body : Expr)
      (builders : Array ActionBuilder) : Option (Array ActionBuilder) := do
    if h : bi < bounds.size then
      let bd := bounds[bi]
      match bd.pattern with
      | .var vName =>
        match tryEvalConst ctx bd.domain with
        | some domVal =>
          let elems ← (TlaValue.toSetArray domVal 64).toOption
          let mut out : Array ActionBuilder := #[]
          for elem in elems do
            let ctx' := { ctx with constLocals := ctx.constLocals.insert vName elem }
            let br ← compileExistsAction ctx' bounds (bi + 1) body builders
            out := out ++ br
            if out.size > 256 then none
          return out
        | none =>
          -- Dynamic bitset-typed domain `\E j \in unchecked[i] : body(j)`!
          -- Unroll over finite `elemUniv` (≤ 16 elements) guarded by `j \in domTe` (`TGuard.bitSet`)!
          let (domTe, domTy) ← compileTExpr ctx bd.domain none
          match domTy with
          | .bitset elemUniv =>
            if elemUniv.values.size > 16 then none
            let mut out : Array ActionBuilder := #[]
            for bitIdx in [:elemUniv.values.size] do
              let elem := elemUniv.values[bitIdx]!
              let memGuard := specializeGuardExpr (.bsMem (.constU64 bitIdx.toUInt64) domTe)
              let guardedBuilders := builders.map fun b => { b with guards := b.guards.push memGuard }
              let ctx' := { ctx with constLocals := ctx.constLocals.insert vName elem }
              let br ← compileExistsAction ctx' bounds (bi + 1) body guardedBuilders
              out := out ++ br
              if out.size > 256 then none
            return out
          | _ => none
      | .tuple _ => none
    else
      compileActionAst ctx body builders

  compileNonDet (ctx : CompileCtx) (slot : VarSlot) (rhs : Expr) : Option TNonDet := do
    match slot.kind with
    | .u8Bool =>
      let setVal ← tryEvalConst ctx rhs
      let elems ← (TlaValue.toSetArray setVal 16).toOption
      let mut bs : Array UInt8 := #[]
      for el in elems do
        match el with | .bool b => bs := bs.push (if b then 1 else 0) | _ => none
      return .byteChoices slot.byteOff bs
    | .u8Atom atoms =>
      match tryEvalConst ctx rhs with
      | some setVal =>
        let elems ← (TlaValue.toSetArray setVal 256).toOption
        let mut bs : Array UInt8 := #[]
        for el in elems do
          let id ← atoms.find? el
          if id ≥ 256 then none
          bs := bs.push id.toUInt8
        return .byteChoices slot.byteOff bs
      | none =>
        let (se, sty) ← compileTExpr ctx rhs none
        match sty with
        | .bitset univ =>
          if univ.values == atoms.values then return .bitSetChoices slot.byteOff se
          else none
        | _ => none
    | .i64 =>
      let setVal ← tryEvalConst ctx rhs
      let elems ← (TlaValue.toSetArray setVal 256).toOption
      let mut us : Array UInt64 := #[]
      for el in elems do
        match el with
        | .int n => us := us.push (← StateLayout.intToI64? n).toUInt64
        | _ => none
      return .u64Choices slot.byteOff us
    | _ => none

-- ============================================================================
-- 6. Top-Level Entry Point: `compileTypedSpec`
-- ============================================================================

/-- Attempt to compile a resolved TLA+ spec into an unboxed `TypedSpec`.
    Returns `none` cleanly whenever the spec requires the general interpreter engine
    (e.g., `SYMMETRY`, `VIEW`, impure TLC ops, unsupported dynamic types, >64 variables, etc.). -/
def compileTypedSpec (env : EvalEnv) (initExpr nextExpr : Expr)
    (invExprs : Array (String × Expr))
    (constraintExprs : Array Expr)
    (actionConstraintExprs : Array Expr)
    (checkDeadlock : Bool) : Option TypedSpec := do
  -- 1. Reject specs requiring general interpreter features
  if env.varNames.isEmpty || env.varNames.size > 64 then none
  if env.config.symmetry.isSome || env.config.view.isSome then none
  if !env.config.postconditions.isEmpty || !env.config.possible.isEmpty then none
  if env.config.periodic.isSome then none
  if exprHasImpureOp env initExpr {} 32 || exprHasImpureOp env nextExpr {} 32 then none
  for (_, ie) in invExprs do
    if exprHasImpureOp env ie {} 32 then none
  for ce in constraintExprs do
    if exprHasImpureOp env ce {} 32 then none
  for ace in actionConstraintExprs do
    if exprHasImpureOp env ace {} 32 then none

  -- 2. Evaluate initial states once via `evalInit`
  let (initStates, _) ← (evalInit env initExpr).toOption
  if initStates.isEmpty || initStates.size > 4096 then none

  -- 3. Infer fixed-stride unboxed `StateLayout`
  let hints := collectVarHints env invExprs nextExpr
  let layout ← inferStateLayout env initStates hints

  -- 4. Encode all initial states into flat `ByteArray`s
  let mut encodedInits : Array ByteArray := Array.mkEmpty initStates.size
  for st in initStates do
    let enc ← layout.encodeState st
    encodedInits := encodedInits.push enc

  let ctx := mkCompileCtx env layout

  -- 5. Compile split `Next` actions into flat grounded `TAction`s
  let disjuncts := splitNextActions env nextExpr
  let mut compiledActions : Array TAction := #[]
  let mut actionNames : Array String := #[]
  let allVarsMask : BitSet64 := Id.run do
    let mut m := BitSet64.empty
    for i in [:env.varNames.size] do m := m.insertNat i
    return m
  for d in disjuncts do
    actionNames := actionNames.push d.name
    let initBuilder : ActionBuilder := { name := d.name, actionIdx := d.index.toUInt32 }
    let builders ← compileActionAst ctx d.expr #[initBuilder]
    for b in builders do
      -- Every state variable MUST be explicitly assigned or UNCHANGED!
      if b.assignedMask != allVarsMask then none
      compiledActions := compiledActions.push {
        name       := b.name
        actionIdx  := b.actionIdx
        guards     := b.guards
        updates    := b.updates
        nonDet     := b.nonDet
        writeMask  := b.writeMask
        activeInvs := #[]
      }

  -- 6. Compile `INVARIANT`s split per top-level conjunct with exact `readMask : BitSet64`!
  let mut invConjuncts : Array TInvConjunct := #[]
  for (invName, invE) in invExprs do
    for conjE in unfoldConjuncts env invE do
      let g ← compileConjunctGuard ctx conjE
      let readMask := exprDependsOnVars env {} conjE
      invConjuncts := invConjuncts.push { invName, readMask, check := g }

  -- 7. Compile `CONSTRAINT`s and `ACTION_CONSTRAINT`s
  let mut constraints : Array TGuard := #[]
  for ce in constraintExprs do
    for conjE in unfoldConjuncts env ce do
      let g ← compileConjunctGuard ctx conjE
      constraints := constraints.push g

  let mut actionConstraints : Array TExpr := #[]
  for ace in actionConstraintExprs do
    let (ae, _) ← compileTExpr ctx ace (some .bool)
    actionConstraints := actionConstraints.push ae

  let spec : TypedSpec := {
    layout
    inits             := encodedInits
    actions           := compiledActions
    invConjuncts
    constraints
    actionConstraints
    checkDeadlock
    actionNames
    maxLocals         := 8
  }
  return precomputeActiveInvs spec

end Tla.Engine
