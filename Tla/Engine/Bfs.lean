/-
  Tla/Engine/Bfs.lean
  Unified TLA+ model checking engine (`checkModel`) supporting:
  1. **Fast Typed-Tier BFS** (single-threaded `FastFp63Set` and multi-threaded Sharded
     MapReduce `ShardedFp63Set` via `Tla.Engine.TypedIR` + `Tla.Engine.TypedExec`) with
     automatic sound fallback to the general interpreter on deopt or unsupported features.
  2. **General Interpreter BFS** using collision-free `ExactStateTable` + compact parent
     trace recovery (`CompactTraceLog`), full `VIEW`, `SYMMETRY` permutation canonicalization,
     `ALIAS`, `CONSTRAINT`, `ACTION_CONSTRAINT`, `INVARIANT`, `PROPERTY` (initial predicates,
     `[]P`, `[][A]_v`, and full temporal liveness via `Tla.Engine.Liveness`), `ASSUME`,
     `CHECK_DEADLOCK`, `-continue`, `-invlevel`, and `POSTCONDITION`.
  3. **DFID** (`-dfid <maxDepth>`): depth-first iterative deepening.
  4. **Simulation** (`-simulate` / `-generate`): deterministic Java-LCG random trace exploration.

  Pure Lean 4, computable, zero `sorry`, `autoImplicit = false`.
-/

import Std.Data.HashMap
import Std.Data.HashSet
import Tla.Syntax.Ast
import Tla.Core.Value
import Tla.Core.Fingerprint
import Tla.Core.StdModules
import Tla.Core.Env
import Tla.Core.Eval
import Tla.Engine.StateTable
import Tla.Engine.TypedIR
import Tla.Engine.Liveness

namespace Tla.Engine

open Tla.Syntax
open Tla.Core

-- ============================================================================
-- 1. Public Configuration, Trace & Result Types
-- ============================================================================

/-- Execution options for `checkModel`. -/
structure CheckConfig where
  workers            : Nat := 1
  checkDeadlock      : Bool := true
  continueOnError    : Bool := false
  dfidDepth          : Option Nat := none
  simulate           : Bool := false
  simNumTraces       : Nat := 100
  simDepth           : Nat := 100
  seed               : Int := 0
  aril               : Int := 0
  fpIndex            : Nat := 0
  checkLiveness      : Bool := true
  useTypedTier       : Bool := true
  recordGraph        : Bool := false
  maxStates          : Option Nat := none
  invLevel           : Option Nat := none
  extraInvariants    : Array (String × Expr) := #[]
  extraPostCondition : Option String := none
  deriving Inhabited

/-- Final verdict status of a model checking run. -/
inductive CheckStatus where
  | ok
  | assumptionViolated (name : String)
  | invariantViolated (name : String) (onInit : Bool)
  | actionPropViolated (name : String)
  | deadlock
  | livenessViolated (names : Array String)
  | postconditionViolated (name : String)
  | assertFailed (msg : String)
  | evalError (msg : String) (kind : TlaErrorKind)
  deriving Repr, BEq, Inhabited

/-- Single state step in a counterexample trace. -/
structure TraceStep where
  actionName : Option String
  state      : Array TlaValue
  aliasVal   : Option TlaValue := none
  deriving Inhabited

/-- Violation counterexample trace (finite safety/deadlock trace or temporal lasso). -/
structure ViolationInfo where
  name      : String
  trace     : Array TraceStep
  loopStart : Option Nat := none
  stutters  : Bool := false
  deriving Inhabited

/-- Complete result & metrics of a model checking run. -/
structure CheckResult where
  status           : CheckStatus
  violation        : Option ViolationInfo := none
  extraViolations  : Array ViolationInfo := #[]
  generatedStates  : Nat := 0
  distinctStates   : Nat := 0
  queuedStates     : Nat := 0
  initialGenerated : Nat := 0
  initialDistinct  : Nat := 0
  depth            : Nat := 0
  usedTypedTier    : Bool := false
  prints           : Array String := #[]
  graph?           : Option StateGraph := none
  deriving Inhabited

-- ============================================================================
-- 2. State Formatting Helpers (TLC Format + `-difftrace` + `ALIAS`)
-- ============================================================================

/-- Format a concrete TLA+ state in exact TLC format (`x = 0` or `/\ a = 1\n/\ b = 2`),
    supporting `-difftrace` (`prevState?`) and `-terse` (`expandLazy = false`). -/
def formatStateVars (varNames : Array String) (state : Array TlaValue)
    (prevState? : Option (Array TlaValue) := none) (terse : Bool := false) : String := Id.run do
  let fmtVal (v : TlaValue) : String :=
    if terse then TlaValue.formatValue v
    else
      match TlaValue.formatValueExpanded v with
      | .ok s => s
      | .error _ => TlaValue.formatValue v
  let mut entries : Array (String × String) := #[]
  for i in [:varNames.size] do
    let v := state.getD i (.bool false)
    let changed :=
      match prevState? with
      | none => true
      | some prev => prev.getD i (.bool false) != v
    if changed then
      entries := entries.push (varNames[i]!, fmtVal v)
  if entries.isEmpty then
    -- If difftrace hides all vars (stuttering/unchanged), still show full state or empty comment
    for i in [:varNames.size] do
      entries := entries.push (varNames[i]!, fmtVal (state.getD i (.bool false)))
  if entries.size == 1 then
    let (k, v) := entries[0]!
    return s!"{k} = {v}"
  else
    let lines := entries.map fun (k, v) => s!"/\\ {k} = {v}"
    return "\n".intercalate lines.toList

/-- Format a `TraceStep`'s display payload (honoring `ALIAS` record if present). -/
def formatTraceStepState (varNames : Array String) (step : TraceStep)
    (prevStep? : Option TraceStep := none) (diffTrace : Bool := false) (terse : Bool := false) : String :=
  match step.aliasVal with
  | some (.record fields) =>
    let names := fields.map (·.1)
    let vals := fields.map (·.2)
    let prevVals? :=
      if diffTrace then
        match prevStep?.bind (·.aliasVal) with
        | some (.record pf) => if pf.size == fields.size then some (pf.map (·.2)) else none
        | _ => none
      else none
    formatStateVars names vals prevVals? terse
  | some other => TlaValue.formatValue other
  | none =>
    let prevVals? := if diffTrace then prevStep?.map (·.state) else none
    formatStateVars varNames step.state prevVals? terse

-- ============================================================================
-- 3. `SYMMETRY` Group Closure & Value Canonicalization
-- ============================================================================

abbrev ModelPerm := Std.HashMap String TlaValue

private def permKey (p : ModelPerm) : String :=
  let pairs := (p.toList.toArray.qsort (fun a b => a.1 < b.1)).map fun (k, v) =>
    s!"{k}>{TlaValue.formatValue v}"
  ",".intercalate pairs.toList

private def composePerm (p1 p2 : ModelPerm) : ModelPerm := Id.run do
  let mut keys : Array String := #[]
  for (k, _) in p1.toList do keys := keys.push k
  for (k, _) in p2.toList do if !p1.contains k then keys := keys.push k
  let mut out : ModelPerm := {}
  for k in keys do
    let img1 := p1.getD k (.modelVal k)
    let img2 :=
      match img1 with
      | .modelVal name => p2.getD name img1
      | other => other
    if img2 != .modelVal k then
      out := out.insert k img2
  return out

/-- Evaluate `SYMMETRY` operator from `.cfg` into the full closed permutation group. -/
def buildSymmetryGroup (env : EvalEnv) : EvalM (Option (Array ModelPerm)) := do
  match env.config.symmetry with
  | none => return none
  | some symName =>
    let (v, _) ← evalConstExpr env (.ident symName)
    let elems ← TlaValue.toSetArray v env.maxSetSize
    let mut gens : Array ModelPerm := #[]
    let mut groupMap : Std.HashMap String ModelPerm := {}
    for el in elems do
      let entries ← TlaValue.toFnEntries el
      let mut p : ModelPerm := {}
      for (k, img) in entries do
        match k, img with
        | .modelVal kn, .modelVal _ =>
          if .modelVal kn != img then
            p := p.insert kn img
        | _, _ =>
          return ← evalErr "Symmetry permutation must map model values to model values." .typeError
      if !p.isEmpty then
        let pk := permKey p
        if !groupMap.contains pk then
          groupMap := groupMap.insert pk p
          gens := gens.push p
    if gens.isEmpty then return none
    -- Close under composition (BFS over generators, capped at 4096 group elements)
    let mut members : Array ModelPerm := gens
    let mut cursor : Nat := 0
    while cursor < members.size && members.size < 4096 do
      let cur := members[cursor]!
      cursor := cursor + 1
      for g in gens do
        let comp := composePerm g cur
        if !comp.isEmpty then
          let pk := permKey comp
          if !groupMap.contains pk then
            groupMap := groupMap.insert pk comp
            members := members.push comp
    return some members

/-- Apply a model-value permutation recursively to a `TlaValue`, preserving canonical sorting. -/
partial def permuteValue (p : ModelPerm) (v : TlaValue) : TlaValue :=
  match v with
  | .modelVal name => p.getD name v
  | .set elems => TlaValue.mkSet (elems.map (permuteValue p))
  | .tuple elems => .tuple (elems.map (permuteValue p))
  | .record fields => .record (fields.map fun (k, val) => (k, permuteValue p val))
  | .fn entries => TlaValue.mkFn (entries.map fun (k, val) => (permuteValue p k, permuteValue p val))
  | other => other

/-- Compare two state arrays lexicographically under `TlaValue.cmp`. -/
def cmpStateArray (a b : Array TlaValue) : Ordering :=
  if a.size != b.size then compare a.size b.size
  else go 0 a.size
where
  go (i n : Nat) : Ordering :=
    if i < n then
      match TlaValue.cmp a[i]! b[i]! with
      | .eq => go (i + 1) n
      | ord => ord
    else .eq
  termination_by n - i

@[inline] def stateArrayEq (a b : Array TlaValue) : Bool :=
  cmpStateArray a b == .eq

/-- Canonicalize a state under the symmetry group by taking the minimum permuted image. -/
def canonicalizeSymmetry (group : Array ModelPerm) (state : Array TlaValue) : Array TlaValue := Id.run do
  let mut best := state
  for p in group do
    let img := state.map (permuteValue p)
    if cmpStateArray img best == .lt then
      best := img
  return best

/-- Check whether `v` contains any enumerable lazy set that needs canonicalization
    for semantic hashing/equality (`hashValue` / `TlaValue.cmp`). -/
partial def hasEnumerableLazySet : TlaValue → Bool
  | .bool _ | .int _ | .str _ | .modelVal _ | .interval _ _ | .opVal _ _ _ => false
  | .lazySet .nat | .lazySet .int | .lazySet .string | .lazySet .any | .lazySet (.seqSet _) => false
  | .lazySet _ => true
  | .set elems => elems.any hasEnumerableLazySet
  | .tuple elems => elems.any hasEnumerableLazySet
  | .record fields => fields.any (fun p => hasEnumerableLazySet p.2)
  | .fn entries => entries.any (fun p => hasEnumerableLazySet p.1 || hasEnumerableLazySet p.2)

/-- Recursively materialize finite `.lazySet` values (such as `S \ {x}`, `S \cup T`, `SUBSET S`)
    into canonical sorted `.set` arrays so `hashState` and `stateArrayEq` are 100% semantically
    exact and lazy-diff chains never accumulate across BFS depths. -/
partial def normalizeValue (v : TlaValue) (maxSetSize : Nat := 1000000) : TlaValue :=
  if !hasEnumerableLazySet v then v
  else
    match v with
    | .lazySet ls =>
      match ls with
      | .nat | .int | .string | .any | .seqSet _ => v
      | _ =>
        match TlaValue.toSetArray v maxSetSize with
        | .ok elems => TlaValue.mkSet (elems.map (normalizeValue · maxSetSize))
        | .error _ => v
    | .set elems => TlaValue.mkSet (elems.map (normalizeValue · maxSetSize))
    | .tuple elems => .tuple (elems.map (normalizeValue · maxSetSize))
    | .record fields => .record (fields.map fun (k, val) => (k, normalizeValue val maxSetSize))
    | .fn entries => TlaValue.mkFn (entries.map fun (k, val) =>
        (normalizeValue k maxSetSize, normalizeValue val maxSetSize))
    | other => other

/-- Normalize all variable values in a TLA+ state (zero allocations if no lazy sets appear). -/
@[inline] def normalizeState (state : Array TlaValue) (maxSetSize : Nat := 1000000) :
    Array TlaValue :=
  if state.any hasEnumerableLazySet then
    state.map (normalizeValue · maxSetSize)
  else
    state

/-- Compute the visited-table key for `state` (honoring `VIEW` and `SYMMETRY`). -/
private def computeStateKey (env : EvalEnv) (symGroup? : Option (Array ModelPerm))
    (state : Array TlaValue) (rt : TlcRuntime) : EvalM (Array TlaValue × TlcRuntime) := do
  let (baseKey, rt1) ←
    match env.config.view with
    | none => pure (normalizeState state rt.maxSetSize, rt)
    | some viewName =>
      let (v, rt') ← evalStateExpr env (.ident viewName) state rt
      pure (#[normalizeValue v rt'.maxSetSize], rt')
  match symGroup? with
  | none => return (baseKey, rt1)
  | some group => return (canonicalizeSymmetry group baseKey, rt1)

/-- Evaluate optional `ALIAS` expression on a trace step state. -/
private def evalAlias? (env : EvalEnv) (state : Array TlaValue) : Option TlaValue :=
  match env.config.alias with
  | none => none
  | some aliasName =>
    match evalStateExpr env (.ident aliasName) state with
    | .ok (v, _) => some v
    | .error _ => none

-- ============================================================================
-- 4. Assumptions, Invariants, Constraints & Postconditions Helpers
-- ============================================================================

private def checkAssumptions (env : EvalEnv) (rt : TlcRuntime) :
    EvalM (Option String × TlcRuntime) := do
  let mut curRt := rt
  for i in [:env.assumptions.size] do
    let assm := env.assumptions[i]!
    let (v, rt') ← evalConstExpr env assm.expr curRt
    curRt := rt'
    if !(← TlaValue.asBool v) then
      let name := assm.name.getD s!"ASSUME #{i + 1}"
      return (some name, curRt)
  return (none, curRt)

private def checkPostconditions (env : EvalEnv) (extra? : Option String) (rt : TlcRuntime) :
    EvalM (Option String × TlcRuntime) := do
  let mut names := env.config.postconditions
  if let some ep := extra? then names := names.push ep
  let mut curRt := rt
  for name in names do
    let (v, rt') ← evalConstExpr env (.ident name) curRt
    curRt := rt'
    if !(← TlaValue.asBool v) then
      return (some name, curRt)
  return (none, curRt)

private def evalConstraints (env : EvalEnv) (state : Array TlaValue) (rt : TlcRuntime) :
    EvalM (Bool × TlcRuntime) := do
  let mut curRt := rt
  for cname in env.config.constraints do
    let (v, rt') ← evalStateExpr env (.ident cname) state curRt
    curRt := rt'
    if !(← TlaValue.asBool v) then
      return (false, curRt)
  return (true, curRt)

private def evalActionConstraints (env : EvalEnv) (curSt nextSt : Array TlaValue) (rt : TlcRuntime) :
    EvalM (Bool × TlcRuntime) := do
  let mut curRt := rt
  for acName in env.config.actionConstraints do
    let (v, rt') ← evalTransitionExpr env (.ident acName) curSt nextSt curRt
    curRt := rt'
    if !(← TlaValue.asBool v) then
      return (false, curRt)
  return (true, curRt)

private def findViolatedInvariant (env : EvalEnv) (invs : Array (String × Expr))
    (state : Array TlaValue) (rt : TlcRuntime) : EvalM (Option String × TlcRuntime) := do
  let mut curRt := rt
  for (name, expr) in invs do
    let (v, rt') ← evalStateExpr env expr state curRt
    curRt := rt'
    if !(← TlaValue.asBool v) then
      return (some name, curRt)
  return (none, curRt)

private def findAllViolatedInvariants (env : EvalEnv) (invs : Array (String × Expr))
    (state : Array TlaValue) (rt : TlcRuntime) : EvalM (Array String × TlcRuntime) := do
  let mut curRt := rt
  let mut broken : Array String := #[]
  for (name, expr) in invs do
    let (v, rt') ← evalStateExpr env expr state curRt
    curRt := rt'
    if !(← TlaValue.asBool v) then
      broken := broken.push name
  return (broken, curRt)

private def findViolatedActionProp (env : EvalEnv) (actionProps : Array (String × Expr))
    (curSt nextSt : Array TlaValue) (rt : TlcRuntime) : EvalM (Option String × TlcRuntime) := do
  let mut curRt := rt
  for (name, expr) in actionProps do
    let (v, rt') ← evalTransitionExpr env expr curSt nextSt curRt
    curRt := rt'
    if !(← TlaValue.asBool v) then
      return (some name, curRt)
  return (none, curRt)

private def mapErrorToStatus (e : TlaError) : CheckStatus :=
  match e.kind with
  | .assertFailed => .assertFailed e.message
  | _ => .evalError e.message e.kind

-- ============================================================================
-- 5. General Interpreter BFS Engine (Exact, Collision-Free)
-- ============================================================================

private def reconstructBfsTrace (env : EvalEnv) (concreteStates : Array (Array TlaValue))
    (traceLog : CompactTraceLog) (actionNames : Array String)
    (parentIdx : Nat) (extraStep? : Option (String × Array TlaValue)) : Array TraceStep := Id.run do
  let path := traceLog.reconstructPath parentIdx
  let mut out : Array TraceStep := Array.mkEmpty (path.size + 1)
  for (idx, actId) in path do
    let st := concreteStates[idx]!
    let actName? :=
      if actId == noActionIdx then none
      else some (actionNames.getD actId.toNat "Next")
    out := out.push { actionName := actName?, state := st, aliasVal := evalAlias? env st }
  if let some (actName, badSt) := extraStep? then
    out := out.push { actionName := some actName, state := badSt, aliasVal := evalAlias? env badSt }
  return out

/-- Full-featured collision-free interpreter BFS supporting `VIEW`, `SYMMETRY`, `ALIAS`,
    `CONSTRAINT`, `ACTION_CONSTRAINT`, `PROPERTY` (initial, `[]P`, `[][A]_v`, temporal liveness),
    `CHECK_DEADLOCK`, `-continue`, `-invlevel`, `POSTCONDITION`, and optional `StateGraph` capture. -/
private def runGeneralBfs (env : EvalEnv) (cfg : CheckConfig)
    (initExpr nextExpr : Expr) (fairness : Array FairnessClause)
    (classified : ClassifiedProperties) (allInvs : Array (String × Expr))
    (symGroup? : Option (Array ModelPerm)) (rt0 : TlcRuntime) : CheckResult := Id.run do
  let actions := splitNextActions env nextExpr
  let actionNames := actions.map (·.name)
  let doDeadlock := cfg.checkDeadlock && env.config.checkDeadlock
  let needGraph := cfg.recordGraph || (cfg.checkLiveness && !classified.liveness.isEmpty)
  let mut rt := rt0
  let mut seen : ExactStateTable (Array TlaValue) := ExactStateTable.empty 12
  let mut concreteStates : Array (Array TlaValue) := #[]
  let mut traceLog : CompactTraceLog := CompactTraceLog.empty 1024
  let mut depths : Array Nat := #[]
  let mut graphInits : Array Nat := #[]
  let mut graphEdges : Array (Array (Nat × String)) := #[]
  let mut queue : Array Nat := #[]
  let mut generated : Nat := 0
  let mut initGen : Nat := 0
  let mut initDist : Nat := 0
  let mut maxDepth : Nat := 0
  let mut firstStatus : CheckStatus := .ok
  let mut firstViol? : Option ViolationInfo := none
  let mut extraViols : Array ViolationInfo := #[]

  let recordViolation (status : CheckStatus) (vi : ViolationInfo)
      (fSt : CheckStatus) (fV? : Option ViolationInfo) (exVs : Array ViolationInfo) :
      CheckStatus × Option ViolationInfo × Array ViolationInfo :=
    match fV? with
    | none => (status, some vi, exVs)
    | some _ => (fSt, fV?, exVs.push vi)

  -- 1. Evaluate Init
  let initStates ←
    match evalInit env initExpr rt with
    | .ok (sts, rt') =>
      rt := rt'
      sts
    | .error e =>
      return { status := mapErrorToStatus e, prints := rt.prints }

  for rawSt in initStates do
    let st := normalizeState rawSt rt.maxSetSize
    generated := generated + 1
    initGen := initGen + 1
    rt := { rt with level := 1, generated := generated, initialStates := initGen }
    let isInModel ←
      match evalConstraints env st rt with
      | .ok (b, rt') => rt := rt'; b
      | .error e =>
        return { status := mapErrorToStatus e, generatedStates := generated,
                 distinctStates := seen.size, initialGenerated := initGen,
                 initialDistinct := initDist, depth := maxDepth, prints := rt.prints }
    let mut isSeen := false
    let mut key : Array TlaValue := st
    if isInModel then
      match computeStateKey env symGroup? st rt with
      | .ok (k, rt') => key := k; rt := rt'
      | .error e =>
        return { status := mapErrorToStatus e, generatedStates := generated,
                 distinctStates := seen.size, initialGenerated := initGen,
                 initialDistinct := initDist, depth := maxDepth, prints := rt.prints }
      isSeen := (seen.findIdx? stateArrayEq (hashState key) key).isSome
    if !isSeen then
      -- Check invariants on initial state (even if excluded by CONSTRAINT, matching TLC!)
      if cfg.continueOnError then
        match findAllViolatedInvariants env allInvs st rt with
        | .ok (broken, rt') =>
          rt := rt'
          for bName in broken do
            let vi : ViolationInfo := {
              name := bName
              trace := #[{ actionName := none, state := st, aliasVal := evalAlias? env st }]
            }
            let (s', v', ex') := recordViolation (.invariantViolated bName true) vi firstStatus firstViol? extraViols
            firstStatus := s'; firstViol? := v'; extraViols := ex'
        | .error e =>
          return { status := mapErrorToStatus e, generatedStates := generated,
                   distinctStates := seen.size, initialGenerated := initGen,
                   initialDistinct := initDist, depth := maxDepth, prints := rt.prints }
      else
        match findViolatedInvariant env allInvs st rt with
        | .ok (some invName, rt') =>
          rt := rt'
          let vi : ViolationInfo := {
            name := invName
            trace := #[{ actionName := none, state := st, aliasVal := evalAlias? env st }]
          }
          return { status := .invariantViolated invName true, violation := some vi,
                   generatedStates := generated, distinctStates := seen.size + (if isInModel then 1 else 0),
                   queuedStates := queue.size, initialGenerated := initGen,
                   initialDistinct := initDist + (if isInModel then 1 else 0),
                   depth := 1, prints := rt.prints }
        | .ok (none, rt') => rt := rt'
        | .error e =>
          return { status := mapErrorToStatus e, generatedStates := generated,
                   distinctStates := seen.size, initialGenerated := initGen,
                   initialDistinct := initDist, depth := maxDepth, prints := rt.prints }
      -- Check initial-only predicates from `PROPERTY`
      for (pName, pExpr) in classified.initialPreds do
        match evalStateExpr env pExpr st rt with
        | .ok (pv, rt') =>
          rt := rt'
          match TlaValue.asBool pv with
          | .ok true => pure ()
          | .ok false =>
            let vi : ViolationInfo := {
              name := pName
              trace := #[{ actionName := none, state := st, aliasVal := evalAlias? env st }]
            }
            if cfg.continueOnError then
              let (s', v', ex') := recordViolation (.livenessViolated #[pName]) vi firstStatus firstViol? extraViols
              firstStatus := s'; firstViol? := v'; extraViols := ex'
            else
              return { status := .livenessViolated #[pName], violation := some vi,
                       generatedStates := generated, distinctStates := seen.size + (if isInModel then 1 else 0),
                       queuedStates := queue.size, initialGenerated := initGen,
                       initialDistinct := initDist + (if isInModel then 1 else 0),
                       depth := 1, prints := rt.prints }
          | .error e =>
            return { status := mapErrorToStatus e, generatedStates := generated,
                     distinctStates := seen.size, initialGenerated := initGen,
                     initialDistinct := initDist, depth := maxDepth, prints := rt.prints }
        | .error e =>
          return { status := mapErrorToStatus e, generatedStates := generated,
                   distinctStates := seen.size, initialGenerated := initGen,
                   initialDistinct := initDist, depth := maxDepth, prints := rt.prints }
      if isInModel then
        let (seen', idx, _) := seen.insertIfAbsent stateArrayEq (hashState key) key
        seen := seen'
        concreteStates := concreteStates.push st
        traceLog := traceLog.pushInit
        depths := depths.push 1
        initDist := initDist + 1
        maxDepth := max maxDepth 1
        queue := queue.push idx
        if needGraph then
          graphInits := graphInits.push idx
          graphEdges := graphEdges.push #[]

  -- 2. Main BFS loop
  let mut qHead : Nat := 0
  let mut hitLimit := false
  while qHead < queue.size do
    let u := queue[qHead]!
    qHead := qHead + 1
    let curSt := concreteStates[u]!
    let curDepth := depths[u]!
    rt := { rt with level := curDepth, diameter := maxDepth, generated := generated,
                    distinct := seen.size, queueSize := queue.size - qHead }
    -- Check `-invlevel` bound
    if let some maxLvl := cfg.invLevel then
      if curDepth ≥ maxLvl then
        let trace := reconstructBfsTrace env concreteStates traceLog actionNames u none
        let vi : ViolationInfo := { name := s!"invlevel {maxLvl}", trace }
        return { status := .invariantViolated vi.name false, violation := some vi,
                 generatedStates := generated, distinctStates := seen.size,
                 queuedStates := queue.size - qHead, initialGenerated := initGen,
                 initialDistinct := initDist, depth := maxDepth, prints := rt.prints }
    let succs ←
      match evalNext env actions curSt rt with
      | .ok (ss, rt') => rt := rt'; ss
      | .error e =>
        return { status := mapErrorToStatus e, generatedStates := generated,
                 distinctStates := seen.size, queuedStates := queue.size - qHead,
                 initialGenerated := initGen, initialDistinct := initDist,
                 depth := maxDepth, prints := rt.prints }
    if doDeadlock && succs.isEmpty then
      let trace := reconstructBfsTrace env concreteStates traceLog actionNames u none
      let vi : ViolationInfo := { name := "Deadlock", trace }
      if cfg.continueOnError then
        let (s', v', ex') := recordViolation .deadlock vi firstStatus firstViol? extraViols
        firstStatus := s'; firstViol? := v'; extraViols := ex'
      else
        return { status := .deadlock, violation := some vi,
                 generatedStates := generated, distinctStates := seen.size,
                 queuedStates := queue.size - qHead, initialGenerated := initGen,
                 initialDistinct := initDist, depth := maxDepth, prints := rt.prints }
    let mut uEdges : Array (Nat × String) := #[]
    for succ in succs do
      generated := generated + 1
      let nextSt := normalizeState succ.state rt.maxSetSize
      let nextDepth := curDepth + 1
      rt := { rt with level := nextDepth, generated := generated }
      let stOk ←
        match evalConstraints env nextSt rt with
        | .ok (b, rt') => rt := rt'; b
        | .error e =>
          return { status := mapErrorToStatus e, generatedStates := generated,
                   distinctStates := seen.size, queuedStates := queue.size - qHead,
                   initialGenerated := initGen, initialDistinct := initDist,
                   depth := maxDepth, prints := rt.prints }
      let actOk ←
        if stOk then
          match evalActionConstraints env curSt nextSt rt with
          | .ok (b, rt') => rt := rt'; b
          | .error e =>
            return { status := mapErrorToStatus e, generatedStates := generated,
                     distinctStates := seen.size, queuedStates := queue.size - qHead,
                     initialGenerated := initGen, initialDistinct := initDist,
                     depth := maxDepth, prints := rt.prints }
        else false
      let isInModel := stOk && actOk
      let mut key := nextSt
      let mut existing? : Option Nat := none
      if isInModel then
        match computeStateKey env symGroup? nextSt rt with
        | .ok (k, rt') => key := k; rt := rt'
        | .error e =>
          return { status := mapErrorToStatus e, generatedStates := generated,
                   distinctStates := seen.size, queuedStates := queue.size - qHead,
                   initialGenerated := initGen, initialDistinct := initDist,
                   depth := maxDepth, prints := rt.prints }
        existing? := seen.findIdx? stateArrayEq (hashState key) key
      let isSeen := existing?.isSome
      let isNew := isInModel && !isSeen
      -- Check invariants if unseen (matches TLC: checks invariants on constrained-out successors too!)
      if !isSeen then
        if cfg.continueOnError then
          match findAllViolatedInvariants env allInvs nextSt rt with
          | .ok (broken, rt') =>
            rt := rt'
            for bName in broken do
              let trace := reconstructBfsTrace env concreteStates traceLog actionNames u (some (succ.actionName, nextSt))
              let vi : ViolationInfo := { name := bName, trace }
              let (s', v', ex') := recordViolation (.invariantViolated bName false) vi firstStatus firstViol? extraViols
              firstStatus := s'; firstViol? := v'; extraViols := ex'
          | .error e =>
            return { status := mapErrorToStatus e, generatedStates := generated,
                     distinctStates := seen.size, queuedStates := queue.size - qHead,
                     initialGenerated := initGen, initialDistinct := initDist,
                     depth := maxDepth, prints := rt.prints }
        else
          match findViolatedInvariant env allInvs nextSt rt with
          | .ok (some invName, rt') =>
            rt := rt'
            let trace := reconstructBfsTrace env concreteStates traceLog actionNames u (some (succ.actionName, nextSt))
            let vi : ViolationInfo := { name := invName, trace }
            return { status := .invariantViolated invName false, violation := some vi,
                     generatedStates := generated,
                     distinctStates := seen.size + (if isNew then 1 else 0),
                     queuedStates := queue.size - qHead, initialGenerated := initGen,
                     initialDistinct := initDist, depth := max maxDepth nextDepth,
                     prints := rt.prints }
          | .ok (none, rt') => rt := rt'
          | .error e =>
            return { status := mapErrorToStatus e, generatedStates := generated,
                     distinctStates := seen.size, queuedStates := queue.size - qHead,
                     initialGenerated := initGen, initialDistinct := initDist,
                     depth := maxDepth, prints := rt.prints }
      -- Check action properties (`[][A]_v`) on EVERY transition!
      if !classified.actionProps.isEmpty then
        match findViolatedActionProp env classified.actionProps curSt nextSt rt with
        | .ok (some propName, rt') =>
          rt := rt'
          let trace := reconstructBfsTrace env concreteStates traceLog actionNames u (some (succ.actionName, nextSt))
          let vi : ViolationInfo := { name := propName, trace }
          if cfg.continueOnError then
            let (s', v', ex') := recordViolation (.actionPropViolated propName) vi firstStatus firstViol? extraViols
            firstStatus := s'; firstViol? := v'; extraViols := ex'
          else
            return { status := .actionPropViolated propName, violation := some vi,
                     generatedStates := generated,
                     distinctStates := seen.size + (if isNew then 1 else 0),
                     queuedStates := queue.size - qHead, initialGenerated := initGen,
                     initialDistinct := initDist, depth := max maxDepth nextDepth,
                     prints := rt.prints }
        | .ok (none, rt') => rt := rt'
        | .error e =>
          return { status := mapErrorToStatus e, generatedStates := generated,
                   distinctStates := seen.size, queuedStates := queue.size - qHead,
                   initialGenerated := initGen, initialDistinct := initDist,
                   depth := maxDepth, prints := rt.prints }
      if isNew then
        let overCap : Bool := match cfg.maxStates with | some cap => decide (seen.size ≥ cap) | none => false
        if overCap then
          hitLimit := true
        else
          let (seen', newIdx, _) := seen.insertIfAbsent stateArrayEq (hashState key) key
          seen := seen'
          concreteStates := concreteStates.push nextSt
          traceLog := traceLog.pushStep u.toUInt32 succ.actionIdx.toUInt32
          depths := depths.push nextDepth
          maxDepth := max maxDepth nextDepth
          queue := queue.push newIdx
          if needGraph then
            graphEdges := graphEdges.push #[]
            uEdges := uEdges.push (newIdx, succ.actionName)
      else if isInModel && needGraph then
        if let some targetIdx := existing? then
          uEdges := uEdges.push (targetIdx, succ.actionName)
    if needGraph then
      graphEdges := graphEdges.set! u uEdges
    if hitLimit then break

  let graph? : Option StateGraph :=
    if needGraph then
      some { states := concreteStates, inits := graphInits, edges := graphEdges }
    else none

  -- 3. Temporal / liveness checking on complete behavior graph
  if !hitLimit && cfg.checkLiveness && !classified.liveness.isEmpty && firstStatus == .ok then
    if let some g := graph? then
      match checkTemporalProperties env g fairness classified.liveness (!cfg.continueOnError) with
      | .error e =>
        return { status := mapErrorToStatus e, generatedStates := generated,
                 distinctStates := seen.size, queuedStates := 0,
                 initialGenerated := initGen, initialDistinct := initDist,
                 depth := maxDepth, prints := rt.prints, graph? }
      | .ok viols =>
        if !viols.isEmpty then
          let names := viols.map (·.propName)
          let v0 := viols[0]!
          let trace := v0.steps.map fun (act?, sIdx) =>
            let st := g.states[sIdx]!
            { actionName := act?, state := st, aliasVal := evalAlias? env st }
          let vi : ViolationInfo := {
            name := v0.propName
            trace := trace
            loopStart := some v0.loopStart
            stutters := v0.stutters
          }
          return { status := .livenessViolated names, violation := some vi,
                   generatedStates := generated, distinctStates := seen.size,
                   queuedStates := 0, initialGenerated := initGen,
                   initialDistinct := initDist, depth := maxDepth,
                   prints := rt.prints, graph? }

  -- 4. Postconditions (when search completed with no violation)
  if firstStatus == .ok then
    rt := { rt with diameter := maxDepth, generated := generated, distinct := seen.size,
                    initialStates := initDist, queueSize := 0 }
    match checkPostconditions env cfg.extraPostCondition rt with
    | .ok (some pName, rt') =>
      rt := rt'
      return { status := .postconditionViolated pName, generatedStates := generated,
               distinctStates := seen.size, queuedStates := 0,
               initialGenerated := initGen, initialDistinct := initDist,
               depth := maxDepth, prints := rt.prints, graph? }
    | .ok (none, rt') => rt := rt'
    | .error e =>
      return { status := mapErrorToStatus e, generatedStates := generated,
               distinctStates := seen.size, queuedStates := 0,
               initialGenerated := initGen, initialDistinct := initDist,
               depth := maxDepth, prints := rt.prints, graph? }

  return {
    status           := firstStatus
    violation        := firstViol?
    extraViolations  := extraViols
    generatedStates  := generated
    distinctStates   := seen.size
    queuedStates     := queue.size - qHead
    initialGenerated := initGen
    initialDistinct  := initDist
    depth            := maxDepth
    usedTypedTier    := false
    prints           := rt.prints
    graph?           := graph?
  }

-- ============================================================================
-- 6. Depth-First Iterative Deepening (`runDfid`, `-dfid <maxDepth>`)
-- ============================================================================

private def runDfid (env : EvalEnv) (cfg : CheckConfig) (maxDfidDepth : Nat)
    (initExpr nextExpr : Expr) (classified : ClassifiedProperties)
    (allInvs : Array (String × Expr)) (symGroup? : Option (Array ModelPerm))
    (rt0 : TlcRuntime) : CheckResult := Id.run do
  let actions := splitNextActions env nextExpr
  let doDeadlock := cfg.checkDeadlock && env.config.checkDeadlock
  let mut rt := rt0
  let initStates ←
    match evalInit env initExpr rt with
    | .ok (sts, rt') => rt := rt'; sts
    | .error e => return { status := mapErrorToStatus e, prints := rt.prints }
  let mut seen : ExactStateTable (Array TlaValue) := ExactStateTable.empty 12
  let mut generated : Nat := 0
  let mut initGen : Nat := initStates.size
  let mut initDist : Nat := 0
  let mut reachedDepth : Nat := 0
  -- Check initial states
  let mut validInits : Array (Array TlaValue) := #[]
  for rawSt in initStates do
    let st := normalizeState rawSt rt.maxSetSize
    generated := generated + 1
    match evalConstraints env st rt with
    | .ok (isInModel, rt') =>
      rt := rt'
      match findViolatedInvariant env allInvs st rt with
      | .ok (some invName, rt2) =>
        rt := rt2
        let vi : ViolationInfo := { name := invName, trace := #[{ actionName := none, state := st, aliasVal := evalAlias? env st }] }
        return { status := .invariantViolated invName true, violation := some vi,
                 generatedStates := generated, distinctStates := seen.size + (if isInModel then 1 else 0),
                 initialGenerated := initGen, initialDistinct := initDist + (if isInModel then 1 else 0),
                 depth := 1, prints := rt.prints }
      | .ok (none, rt2) => rt := rt2
      | .error e => return { status := mapErrorToStatus e, generatedStates := generated, prints := rt.prints }
      if isInModel then
        match computeStateKey env symGroup? st rt with
        | .ok (key, rt2) =>
          rt := rt2
          let (seen', _, isNew) := seen.insertIfAbsent stateArrayEq (hashState key) key
          seen := seen'
          if isNew then
            initDist := initDist + 1
            reachedDepth := max reachedDepth 1
            validInits := validInits.push st
        | .error e => return { status := mapErrorToStatus e, generatedStates := generated, prints := rt.prints }
    | .error e => return { status := mapErrorToStatus e, generatedStates := generated, prints := rt.prints }

  -- Iterative deepening DFS up to `maxDfidDepth` (1-indexed depth limit)
  let limit := max 1 maxDfidDepth
  for depthCap in [1:limit + 1] do
    -- Explicit DFS stack: `(state, depth, path)`
    let mut visitedDepth : Std.HashMap Nat Nat := {}  -- stateKeyFp63 -> min depth seen in this pass
    for initSt in validInits do
      let mut stack : Array (Array TlaValue × Nat × Array TraceStep) :=
        #[(initSt, 1, #[{ actionName := none, state := initSt, aliasVal := evalAlias? env initSt }])]
      while !stack.isEmpty do
        let (curSt, d, path) := stack.back!
        stack := stack.pop
        reachedDepth := max reachedDepth d
        if d ≥ depthCap then continue
        let succs ←
          match evalNext env actions curSt rt with
          | .ok (ss, rt') => rt := rt'; ss
          | .error e =>
            return { status := mapErrorToStatus e, generatedStates := generated,
                     distinctStates := seen.size, initialGenerated := initGen,
                     initialDistinct := initDist, depth := reachedDepth, prints := rt.prints }
        if doDeadlock && succs.isEmpty then
          return { status := .deadlock, violation := some { name := "Deadlock", trace := path },
                   generatedStates := generated, distinctStates := seen.size,
                   initialGenerated := initGen, initialDistinct := initDist,
                   depth := reachedDepth, prints := rt.prints }
        for succ in succs do
          generated := generated + 1
          let nextSt := normalizeState succ.state rt.maxSetSize
          let nextPath := path.push { actionName := some succ.actionName, state := nextSt, aliasVal := evalAlias? env nextSt }
          match findViolatedInvariant env allInvs nextSt rt with
          | .ok (some invName, rt') =>
            rt := rt'
            return { status := .invariantViolated invName false,
                     violation := some { name := invName, trace := nextPath },
                     generatedStates := generated, distinctStates := seen.size + 1,
                     initialGenerated := initGen, initialDistinct := initDist,
                     depth := max reachedDepth (d + 1), prints := rt.prints }
          | .ok (none, rt') => rt := rt'
          | .error e => return { status := mapErrorToStatus e, generatedStates := generated, prints := rt.prints }
          if !classified.actionProps.isEmpty then
            match findViolatedActionProp env classified.actionProps curSt nextSt rt with
            | .ok (some pName, rt') =>
              rt := rt'
              return { status := .actionPropViolated pName,
                       violation := some { name := pName, trace := nextPath },
                       generatedStates := generated, distinctStates := seen.size,
                       initialGenerated := initGen, initialDistinct := initDist,
                       depth := max reachedDepth (d + 1), prints := rt.prints }
            | .ok (none, rt') => rt := rt'
            | .error e => return { status := mapErrorToStatus e, generatedStates := generated, prints := rt.prints }
          let inModel ←
            match evalConstraints env nextSt rt with
            | .ok (true, rt') =>
              rt := rt'
              match evalActionConstraints env curSt nextSt rt with
              | .ok (b, rt2) => rt := rt2; b
              | .error e => return { status := mapErrorToStatus e, generatedStates := generated, prints := rt.prints }
            | .ok (false, rt') => rt := rt'; false
            | .error e => return { status := mapErrorToStatus e, generatedStates := generated, prints := rt.prints }
          if inModel then
            match computeStateKey env symGroup? nextSt rt with
            | .ok (key, rt') =>
              rt := rt'
              let h := hashState key
              let (seen', _, _) := seen.insertIfAbsent stateArrayEq h key
              seen := seen'
              let fp := fp63 h
              let prevD := visitedDepth.getD fp (limit + 10)
              if d + 1 < prevD then
                visitedDepth := visitedDepth.insert fp (d + 1)
                stack := stack.push (nextSt, d + 1, nextPath)
            | .error e => return { status := mapErrorToStatus e, generatedStates := generated, prints := rt.prints }
  return { status := .ok, generatedStates := generated, distinctStates := seen.size,
           initialGenerated := initGen, initialDistinct := initDist,
           depth := reachedDepth, prints := rt.prints }

-- ============================================================================
-- 7. Deterministic Random Simulation (`runSimulation`, `-simulate`)
-- ============================================================================

private def runSimulation (env : EvalEnv) (cfg : CheckConfig)
    (initExpr nextExpr : Expr) (classified : ClassifiedProperties)
    (allInvs : Array (String × Expr)) (rt0 : TlcRuntime) : CheckResult := Id.run do
  let actions := splitNextActions env nextExpr
  let doDeadlock := cfg.checkDeadlock && env.config.checkDeadlock
  let mut rt := { rt0 with rngState := javaRandomInit (cfg.seed + cfg.aril) }
  let initStates ←
    match evalInit env initExpr rt with
    | .ok (sts, rt') => rt := rt'; sts
    | .error e => return { status := mapErrorToStatus e, prints := rt.prints }
  if initStates.isEmpty then
    return { status := .ok, generatedStates := 0, distinctStates := 0, prints := rt.prints }
  let mut generated : Nat := 0
  let mut maxDepth : Nat := 0
  let numTraces := max 1 cfg.simNumTraces
  let maxLen := max 1 cfg.simDepth
  for _ in [:numTraces] do
    let (initIdx, rng1) := javaRandomNextInt rt.rngState initStates.size
    rt := { rt with rngState := rng1 }
    let mut curSt := initStates[initIdx]!
    generated := generated + 1
    maxDepth := max maxDepth 1
    let mut trace : Array TraceStep := #[{ actionName := none, state := curSt, aliasVal := evalAlias? env curSt }]
    match findViolatedInvariant env allInvs curSt rt with
    | .ok (some invName, rt') =>
      rt := rt'
      return { status := .invariantViolated invName true,
               violation := some { name := invName, trace },
               generatedStates := generated, distinctStates := generated,
               initialGenerated := initStates.size, initialDistinct := initStates.size,
               depth := 1, prints := rt.prints }
    | .ok (none, rt') => rt := rt'
    | .error e => return { status := mapErrorToStatus e, generatedStates := generated, prints := rt.prints }
    for step in [1:maxLen] do
      let succs ←
        match evalNext env actions curSt rt with
        | .ok (ss, rt') => rt := rt'; ss
        | .error e =>
          return { status := mapErrorToStatus e, generatedStates := generated,
                   depth := maxDepth, prints := rt.prints }
      -- Filter by CONSTRAINT / ACTION_CONSTRAINT
      let mut validSuccs : Array ActionSuccessor := #[]
      for s in succs do
        match evalConstraints env s.state rt with
        | .ok (true, rt1) =>
          rt := rt1
          match evalActionConstraints env curSt s.state rt with
          | .ok (true, rt2) => rt := rt2; validSuccs := validSuccs.push s
          | .ok (false, rt2) => rt := rt2
          | .error e => return { status := mapErrorToStatus e, generatedStates := generated, prints := rt.prints }
        | .ok (false, rt1) => rt := rt1
        | .error e => return { status := mapErrorToStatus e, generatedStates := generated, prints := rt.prints }
      if validSuccs.isEmpty then
        if doDeadlock && succs.isEmpty then
          return { status := .deadlock, violation := some { name := "Deadlock", trace },
                   generatedStates := generated, distinctStates := generated,
                   depth := maxDepth, prints := rt.prints }
        else
          break
      let (pickIdx, rng2) := javaRandomNextInt rt.rngState validSuccs.size
      rt := { rt with rngState := rng2 }
      let chosen := validSuccs[pickIdx]!
      generated := generated + 1
      let d := step + 1
      maxDepth := max maxDepth d
      trace := trace.push { actionName := some chosen.actionName, state := chosen.state, aliasVal := evalAlias? env chosen.state }
      match findViolatedInvariant env allInvs chosen.state rt with
      | .ok (some invName, rt') =>
        rt := rt'
        return { status := .invariantViolated invName false,
                 violation := some { name := invName, trace },
                 generatedStates := generated, distinctStates := generated,
                 depth := maxDepth, prints := rt.prints }
      | .ok (none, rt') => rt := rt'
      | .error e => return { status := mapErrorToStatus e, generatedStates := generated, prints := rt.prints }
      if !classified.actionProps.isEmpty then
        match findViolatedActionProp env classified.actionProps curSt chosen.state rt with
        | .ok (some pName, rt') =>
          rt := rt'
          return { status := .actionPropViolated pName,
                   violation := some { name := pName, trace },
                   generatedStates := generated, distinctStates := generated,
                   depth := maxDepth, prints := rt.prints }
        | .ok (none, rt') => rt := rt'
        | .error e => return { status := mapErrorToStatus e, generatedStates := generated, prints := rt.prints }
      curSt := chosen.state
  return { status := .ok, generatedStates := generated, distinctStates := generated,
           initialGenerated := initStates.size, initialDistinct := initStates.size,
           depth := maxDepth, prints := rt.prints }

-- ============================================================================
-- 8. Unified `checkModel` Entry Point
-- ============================================================================

/-- Unified TLA+ model checking entry point.
    Automatically dispatches to the blazing-fast compiled `TypedIR` engine (single-threaded
    or multi-threaded Sharded MapReduce BFS) when safe and eligible, with 100% transparent
    fallback to the full-featured general interpreter BFS, DFID, or Simulation engine. -/
def checkModel (env : EvalEnv) (cfg : CheckConfig := {}) : IO CheckResult := do
  let rt0 : TlcRuntime := {
    maxSetSize := env.maxSetSize
    fpIndex := cfg.fpIndex
    workers := max 1 cfg.workers
    checkDeadlock := cfg.checkDeadlock && env.config.checkDeadlock
    modelRanks := env.modelRanks
    rngState := javaRandomInit (cfg.seed + cfg.aril)
  }
  -- 1. Check module `ASSUME` / `AXIOM` declarations first
  let mut rt := rt0
  match checkAssumptions env rt with
  | .error e => return { status := mapErrorToStatus e, prints := rt.prints }
  | .ok (some badAssm, rt') =>
    return { status := .assumptionViolated badAssm, prints := rt'.prints }
  | .ok (none, rt') => rt := rt'

  -- 2. Resolve Init / Next / Fairness from `.cfg`
  let (initExpr, nextExpr, _, fairness) ←
    match resolveInitNext env with
    | .ok x => pure x
    | .error e => return { status := mapErrorToStatus e, prints := rt.prints }

  -- 3. Classify `.cfg` `PROPERTY` items and assemble all invariants
  let classified := classifyProperties env env.config.properties
  let mut allInvs : Array (String × Expr) := #[]
  for invName in env.config.invariants do
    allInvs := allInvs.push (invName, .ident invName)
  for (n, e) in classified.stateInvs do
    allInvs := allInvs.push (n, e)
  for (n, e) in cfg.extraInvariants do
    allInvs := allInvs.push (n, e)

  -- 4. Build `SYMMETRY` group if configured
  let symGroup? ←
    match buildSymmetryGroup env with
    | .ok g => pure g
    | .error e => return { status := mapErrorToStatus e, prints := rt.prints }

  -- 5. Mode dispatch: Simulation or DFID
  if cfg.simulate then
    return runSimulation env cfg initExpr nextExpr classified allInvs rt
  if let some dfidMax := cfg.dfidDepth then
    return runDfid env cfg dfidMax initExpr nextExpr classified allInvs symGroup? rt

  -- 6. Fast Typed-Tier BFS (when eligible!)
  let typedEligible :=
    cfg.useTypedTier &&
    !cfg.continueOnError &&
    !cfg.recordGraph &&
    classified.liveness.isEmpty &&
    classified.actionProps.isEmpty &&
    classified.initialPreds.isEmpty &&
    symGroup?.isNone &&
    env.config.view.isNone &&
    env.config.postconditions.isEmpty &&
    cfg.extraPostCondition.isNone &&
    cfg.invLevel.isNone &&
    cfg.maxStates.isNone
  if typedEligible then
    let doDeadlock := cfg.checkDeadlock && env.config.checkDeadlock
    let consExprs := env.config.constraints.map Expr.ident
    let aconsExprs := env.config.actionConstraints.map Expr.ident
    if let some typedSpec := compileTypedSpec env initExpr nextExpr allInvs consExprs aconsExprs doDeadlock then
      let tres ←
        if cfg.workers ≤ 1 then
          pure (runTypedBfsSingle typedSpec)
        else
          runTypedBfsParallel typedSpec cfg.workers
      match tres.status with
      | .ok =>
        return {
          status           := .ok
          generatedStates  := tres.generatedStates
          distinctStates   := tres.distinctStates
          queuedStates     := 0
          initialGenerated := tres.initialGenerated
          initialDistinct  := tres.initialDistinct
          depth            := tres.depth
          usedTypedTier    := true
          prints           := rt.prints
        }
      | .invariantViolated invName _ violDepth =>
        let trace := tres.trace.map fun (act?, st) =>
          { actionName := act?, state := st, aliasVal := evalAlias? env st }
        return {
          status           := .invariantViolated invName (violDepth ≤ 1)
          violation        := some { name := invName, trace }
          generatedStates  := tres.generatedStates
          distinctStates   := tres.distinctStates
          queuedStates     := 0
          initialGenerated := tres.initialGenerated
          initialDistinct  := tres.initialDistinct
          depth            := tres.depth
          usedTypedTier    := true
          prints           := rt.prints
        }
      | .deadlock _ _ =>
        let trace := tres.trace.map fun (act?, st) =>
          { actionName := act?, state := st, aliasVal := evalAlias? env st }
        return {
          status           := .deadlock
          violation        := some { name := "Deadlock", trace }
          generatedStates  := tres.generatedStates
          distinctStates   := tres.distinctStates
          queuedStates     := 0
          initialGenerated := tres.initialGenerated
          initialDistinct  := tres.initialDistinct
          depth            := tres.depth
          usedTypedTier    := true
          prints           := rt.prints
        }
      | .deopt _ =>
        -- Transparent sound fallback to general interpreter BFS!
        pure ()

  -- 7. General Interpreter BFS fallback (exact, collision-free, full feature set)
  return runGeneralBfs env cfg initExpr nextExpr fairness classified allInvs symGroup? rt

end Tla.Engine
