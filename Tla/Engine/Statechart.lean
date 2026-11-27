/-
  Tla/Engine/Statechart.lean
  1. Single-pass `--statechart-json` explorer & serializer implementing `docs/STATECHART_JSON_SPEC.md`
     (exact `pstack/skills/statechart` `ir.ts` `CheckResult` v1 schema, typed TLA+ `Value` encoding,
     top-level `Next` disjunct action labels, continue-past-violation all-rules checking,
     `CONSTRAINT`/`ACTION_CONSTRAINT` `past`/`excluded`/`ends` semantics, `VIEW`/`SYMMETRY`,
     500-state over-budget path pruning, and temporal liveness lassos).
  2. TLC-compatible `-dump dot,actionlabels` (`exportDotGraph`) and `-dump` plain (`exportPlainDump`).
  3. Zero-dependency `--emit-veil` skeleton exporter (`emitVeilSkeleton`) for escalating finite
     checks to unbounded Veil SMT verification.

  Pure Lean 4, computable, zero `sorry`, `autoImplicit = false`.
-/

import Std.Data.HashMap
import Std.Data.HashSet
import Tla.Syntax.Ast
import Tla.Core.Value
import Tla.Core.Fingerprint
import Tla.Core.Env
import Tla.Core.Eval
import Tla.Engine.StateTable
import Tla.Engine.Liveness
import Tla.Engine.Bfs

namespace Tla.Engine

open Tla.Syntax
open Tla.Core

-- ============================================================================
-- 1. JSON Escaping Helpers
-- ============================================================================

private def scEscapeJson (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | c =>
      let code := c.toNat
      if code < 0x20 then
        let hex (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
        acc ++ "\\u00" ++ String.singleton (hex (code / 16)) ++ String.singleton (hex (code % 16))
      else acc.push c

private def scJsonStr (s : String) : String :=
  "\"" ++ scEscapeJson s ++ "\""

private def scJsonArr (items : Array String) : String :=
  "[" ++ ",".intercalate items.toList ++ "]"

-- ============================================================================
-- 2. `--statechart-json` Data Model & Single-Pass Explorer
-- ============================================================================

structure RuleRef where
  kind : String  -- "invariant" | "deadlock" | "property"
  name : String
  deriving BEq, Hashable, Repr, Inhabited

private def RuleRef.toJson (r : RuleRef) : String :=
  s!"\{\"kind\":{scJsonStr r.kind},\"name\":{scJsonStr r.name}}"

private structure ScStateEntry where
  id            : Nat
  state         : Array TlaValue
  start         : Bool
  past          : Bool
  excluded      : Bool
  breaks        : Array RuleRef := #[]
  ends          : Array RuleRef := #[]
  parentIdx     : Int := -1
  parentAction  : Option String := none
  deriving Inhabited

private structure ScEdge where
  fromId   : Nat
  toId     : Nat
  action   : String
  excluded : Bool := false
  deriving BEq, Hashable, Inhabited

private structure ScBug where
  rule     : RuleRef
  startId  : Nat
  path     : Array (String × Nat)
  loop     : Option Nat := none
  stutters : Bool := false
  deriving Inhabited

private structure ScVerdict where
  rule        : RuleRef
  outcome     : String   -- "holds" | "broken" | "not checked"
  initialOnly : Bool := false
  proved      : Bool := false
  deriving Inhabited

/-- Structured outcome of `--statechart-json` execution. -/
structure StatechartRunResult where
  exitCode : UInt32
  json     : String
  distinct : Nat
  initial  : Nat
  complete : Bool
  deriving Inhabited

private def collectWrittenSections (cfg : ModelConfig) : Array String := Id.run do
  let mut out : Array String := #[]
  if cfg.specification.isSome then out := out.push "SPECIFICATION"
  if cfg.init.isSome then out := out.push "INIT"
  if cfg.next.isSome then out := out.push "NEXT"
  if !cfg.constants.isEmpty || !cfg.overrides.isEmpty then out := out.push "CONSTANT"
  if !cfg.constraints.isEmpty then out := out.push "CONSTRAINT"
  if !cfg.actionConstraints.isEmpty then out := out.push "ACTION_CONSTRAINT"
  if cfg.view.isSome then out := out.push "VIEW"
  if cfg.symmetry.isSome then out := out.push "SYMMETRY"
  if cfg.alias.isSome then out := out.push "ALIAS"
  if !cfg.postconditions.isEmpty then out := out.push "POSTCONDITION"
  return out

private def reconstructScBug (entries : Array ScStateEntry) (rule : RuleRef)
    (targetId : Nat) : ScBug := Id.run do
  let mut revSteps : Array (String × Nat) := #[]
  let mut cur : Nat := targetId
  let mut fuel := entries.size + 1
  while fuel > 0 do
    fuel := fuel - 1
    let e := entries[cur]!
    if e.parentIdx < 0 then
      return { rule, startId := cur, path := revSteps.reverse, loop := none, stutters := false }
    let act := e.parentAction.getD "Next"
    revSteps := revSteps.push (act, cur)
    cur := e.parentIdx.toNat
  return { rule, startId := cur, path := revSteps.reverse, loop := none, stutters := false }

private def evalAllInvariantsList (env : EvalEnv) (invNames : Array String)
    (state : Array TlaValue) (rt : TlcRuntime) : EvalM (Array RuleRef × TlcRuntime) := do
  let mut curRt := rt
  let mut broken : Array RuleRef := #[]
  for name in invNames do
    let (v, rt') ← evalStateExpr env (.ident name) state curRt
    curRt := rt'
    if !(← TlaValue.asBool v) then
      broken := broken.push { kind := "invariant", name }
  return (broken, curRt)

private def evalConstraintsSc (env : EvalEnv) (state : Array TlaValue) (rt : TlcRuntime) :
    EvalM (Bool × TlcRuntime) := do
  let mut curRt := rt
  for c in env.config.constraints do
    let (v, rt') ← evalStateExpr env (.ident c) state curRt
    curRt := rt'
    if !(← TlaValue.asBool v) then return (false, curRt)
  return (true, curRt)

private def evalActionConstraintsSc (env : EvalEnv) (s s' : Array TlaValue) (rt : TlcRuntime) :
    EvalM (Bool × TlcRuntime) := do
  let mut curRt := rt
  for ac in env.config.actionConstraints do
    let (v, rt') ← evalTransitionExpr env (.ident ac) s s' curRt
    curRt := rt'
    if !(← TlaValue.asBool v) then return (false, curRt)
  return (true, curRt)

private def stateKeySc (env : EvalEnv) (symGroup? : Option (Array ModelPerm))
    (state : Array TlaValue) (rt : TlcRuntime) : EvalM (Array TlaValue × TlcRuntime) := do
  let (base, rt1) ←
    match env.config.view with
    | none => pure (normalizeState state rt.maxSetSize, rt)
    | some viewName =>
      let (v, rt') ← evalStateExpr env (.ident viewName) state rt
      pure (#[normalizeValue v rt'.maxSetSize], rt')
  match symGroup? with
  | none => return (base, rt1)
  | some g => return (canonicalizeSymmetry g base, rt1)

/-- Execute single-pass `pstack/statechart` exploration and serialize the exact v1 JSON payload
    specified in `docs/STATECHART_JSON_SPEC.md`. -/
def runStatechartJson (env : EvalEnv)
    (chartBudget : Nat := 500) (maxStates : Nat := 100000)
    (checkDeadlockOverride : Option Bool := none)
    (provedInvariants : Array String := #[]) : EvalM StatechartRunResult := do
  let mut rt : TlcRuntime := { maxSetSize := env.maxSetSize, modelRanks := env.modelRanks }
  -- Check ASSUME declarations first
  for assm in env.assumptions do
    let (v, rt') ← evalConstExpr env assm.expr rt
    rt := rt'
    if !(← TlaValue.asBool v) then
      return ← evalErr s!"Assumption {assm.name.getD "(unnamed)"} is false." .eval

  let (initExpr, nextExpr, _, fairness, specHyps) ←
    match env.config.specification with
    | some specName =>
      let full ← extractFullSpec env specName
      pure (full.initExpr, full.nextExpr, full.subscriptExpr, full.fairness, full.hypotheses)
    | none =>
      let (ie, ne, se, fa) ← resolveInitNext env
      pure (ie, ne, se, fa, #[])
  let actions := splitNextActions env nextExpr
  let symGroup? ← buildSymmetryGroup env
  let invNames := env.config.invariants
  let propNames := env.config.properties
  let doDeadlock := checkDeadlockOverride.getD env.config.checkDeadlock
  let deadlockName :=
    if invNames.contains "NoDeadlock" || propNames.contains "NoDeadlock" then
      "CHECK_DEADLOCK"
    else
      "NoDeadlock"
  let deadlockRule : RuleRef := { kind := "deadlock", name := deadlockName }
  let classified := classifyProperties env propNames

  let mut table : ExactStateTable (Array TlaValue) := ExactStateTable.empty 12
  let mut entries : Array ScStateEntry := #[]
  let mut edges : Array ScEdge := #[]
  let mut edgeSet : Std.HashSet ScEdge := {}
  let mut queue : Array Nat := #[]
  let mut distinctNonPast : Nat := 0
  let mut initCount : Nat := 0
  let mut totalTransitions : Nat := 0
  let mut cut : Bool := false
  let mut bugMap : Std.HashMap RuleRef ScBug := {}

  -- Helper to record the first (shortest BFS) counterexample for a rule
  let recordBugIfFirst (r : RuleRef) (bug : ScBug) (bm : Std.HashMap RuleRef ScBug) :
      Std.HashMap RuleRef ScBug :=
    if bm.contains r then bm else bm.insert r bug

  -- 1. Explore initial states
  let (initStates, rt1) ← evalInit env initExpr rt
  rt := rt1
  for rawSt in initStates do
    let st := normalizeState rawSt rt.maxSetSize
    let (key, rt2) ← stateKeySc env symGroup? st rt
    rt := rt2
    let (stOk, rt3) ← evalConstraintsSc env st rt
    rt := rt3
    let isPast := !stOk
    match table.findIdx? stateArrayEq (hashState key) key with
    | some idx =>
      let e := entries[idx]!
      let e := { e with start := true }
      if e.past && !isPast then
        if distinctNonPast ≥ maxStates then
          cut := true
        else
          entries := entries.set! idx { e with past := false, excluded := false }
          distinctNonPast := distinctNonPast + 1
          queue := queue.push idx
      else
        entries := entries.set! idx e
    | none =>
      if !isPast && distinctNonPast ≥ maxStates then
        cut := true
        continue
      let (brokenInvs, rt4) ← evalAllInvariantsList env invNames st rt
      rt := rt4
      let (table', id, _) := table.insertIfAbsent stateArrayEq (hashState key) key
      table := table'
      initCount := initCount + 1
      let entry : ScStateEntry := {
        id := id
        state := st
        start := true
        past := isPast
        excluded := false
        breaks := brokenInvs
        ends := #[]
        parentIdx := -1
        parentAction := none
      }
      entries := entries.push entry
      for r in brokenInvs do
        bugMap := recordBugIfFirst r { rule := r, startId := id, path := #[] } bugMap
      -- Check state-level (`initialOnly`) and `[]P` properties on initial state
      for (pName, pExpr) in classified.initialPreds do
        let (pv, rt5) ← evalStateExpr env pExpr st rt
        rt := rt5
        if !(← TlaValue.asBool pv) then
          let r : RuleRef := { kind := "property", name := pName }
          bugMap := recordBugIfFirst r { rule := r, startId := id, path := #[] } bugMap
      for idx in [:classified.stateInvs.size] do
        let (tlcName, pExpr) := classified.stateInvs[idx]!
        let pName := classified.stateInvPropNames.getD idx tlcName
        let (pv, rt5) ← evalStateExpr env pExpr st rt
        rt := rt5
        if !(← TlaValue.asBool pv) then
          let r : RuleRef := { kind := "property", name := pName }
          bugMap := recordBugIfFirst r { rule := r, startId := id, path := #[] } bugMap
      if !isPast then
        distinctNonPast := distinctNonPast + 1
        queue := queue.push id

  -- 2. Single-pass BFS continuing past violations up to `maxStates`
  let mut qHead : Nat := 0
  while qHead < queue.size do
    let u := queue[qHead]!
    qHead := qHead + 1
    let curSt := entries[u]!.state
    let (succs, rt2) ← evalNext env actions curSt rt
    rt := rt2
    let mut nonExcludedCount : Nat := 0
    for succ in succs do
      totalTransitions := totalTransitions + 1
      let nextSt := normalizeState succ.state rt.maxSetSize
      let (actOk, rt3) ← evalActionConstraintsSc env curSt nextSt rt
      rt := rt3
      let (stOk, rt4) ← evalConstraintsSc env nextSt rt
      rt := rt4
      let isExcluded := !actOk
      let isPast := !(actOk && stOk)
      if !isExcluded then
        nonExcludedCount := nonExcludedCount + 1
      let (key, rt5) ← stateKeySc env symGroup? nextSt rt
      rt := rt5
      let mut targetId : Nat := 0
      let mut inserted := true
      match table.findIdx? stateArrayEq (hashState key) key with
      | some existingId =>
        targetId := existingId
        let existing := entries[existingId]!
        -- Promotion: previously `past` state reached via non-past path!
        if existing.past && !isPast then
          if distinctNonPast ≥ maxStates then
            cut := true
          else
            entries := entries.set! existingId {
              existing with
              past := false
              excluded := false
              parentIdx := Int.ofNat u
              parentAction := some succ.actionName
            }
            distinctNonPast := distinctNonPast + 1
            queue := queue.push existingId
      | none =>
        if !isPast && distinctNonPast ≥ maxStates then
          cut := true
          inserted := false
        else
          let (brokenInvs, rt6) ← evalAllInvariantsList env invNames nextSt rt
          rt := rt6
          let (table', newId, _) := table.insertIfAbsent stateArrayEq (hashState key) key
          table := table'
          targetId := newId
          let entry : ScStateEntry := {
            id := newId
            state := nextSt
            start := false
            past := isPast
            excluded := isExcluded
            breaks := brokenInvs
            ends := #[]
            parentIdx := Int.ofNat u
            parentAction := some succ.actionName
          }
          entries := entries.push entry
          for r in brokenInvs do
            let bug := reconstructScBug entries r newId
            bugMap := recordBugIfFirst r bug bugMap
          for idx in [:classified.stateInvs.size] do
            let (tlcName, pExpr) := classified.stateInvs[idx]!
            let pName := classified.stateInvPropNames.getD idx tlcName
            let (pv, rt7) ← evalStateExpr env pExpr nextSt rt
            rt := rt7
            if !(← TlaValue.asBool pv) then
              let r : RuleRef := { kind := "property", name := pName }
              let bug := reconstructScBug entries r newId
              bugMap := recordBugIfFirst r bug bugMap
          if !isPast then
            distinctNonPast := distinctNonPast + 1
            queue := queue.push newId
      if inserted then
        -- Check action properties `[][A]_v` on transition `(curSt, nextSt)`
        for (pName, pExpr) in classified.actionProps do
          let (pv, rt8) ← evalTransitionExpr env pExpr curSt nextSt rt
          rt := rt8
          if !(← TlaValue.asBool pv) then
            let r : RuleRef := { kind := "property", name := pName }
            if !bugMap.contains r then
              let baseBug := reconstructScBug entries r u
              let fullBug := { baseBug with path := baseBug.path.push (succ.actionName, targetId) }
              bugMap := bugMap.insert r fullBug
        let edge : ScEdge := { fromId := u, toId := targetId, action := succ.actionName, excluded := isExcluded }
        if !edgeSet.contains edge then
          edgeSet := edgeSet.insert edge
          edges := edges.push edge
    -- Deadlock check on non-past state `u`
    if doDeadlock && nonExcludedCount == 0 then
      let eu := entries[u]!
      if !eu.past then
        let breaks' := if eu.breaks.contains deadlockRule then eu.breaks else eu.breaks.push deadlockRule
        entries := entries.set! u { eu with breaks := breaks' }
        let bug := reconstructScBug entries deadlockRule u
        bugMap := recordBugIfFirst deadlockRule bug bugMap

  -- 3. Temporal liveness & safety-temporal properties (only when complete graph, i.e., `!cut`!)
  let allTempProps := classified.safetyTemporal ++ classified.liveness
  if !cut && !allTempProps.isEmpty then
    -- Build StateGraph restricted to non-past states
    let mut nonPastIdxOf : Array (Option Nat) := Array.replicate entries.size none
    let mut origIdOf : Array Nat := #[]
    let mut gStates : Array (Array TlaValue) := #[]
    let mut gInits : Array Nat := #[]
    for e in entries do
      if !e.past then
        let gi := gStates.size
        nonPastIdxOf := nonPastIdxOf.set! e.id (some gi)
        origIdOf := origIdOf.push e.id
        gStates := gStates.push e.state
        if e.start then gInits := gInits.push gi
    let mut gEdges : Array (Array (Nat × String)) := Array.replicate gStates.size #[]
    for ed in edges do
      if !ed.excluded then
        match nonPastIdxOf.getD ed.fromId none, nonPastIdxOf.getD ed.toId none with
        | some fu, some tv =>
          gEdges := gEdges.set! fu ((gEdges[fu]!).push (tv, ed.action))
        | _, _ => pure ()
    let sg : StateGraph := { states := gStates, inits := gInits, edges := gEdges }
    let liveViols ← checkTemporalProperties env sg fairness allTempProps false specHyps
    for lv in liveViols do
      let r : RuleRef := { kind := "property", name := lv.propName }
      if !lv.steps.isEmpty then
        let startOrig := origIdOf[lv.steps[0]!.2]!
        let mut path : Array (String × Nat) := #[]
        for i in [1:lv.steps.size] do
          let (act?, gi) := lv.steps[i]!
          path := path.push (act?.getD "Next", origIdOf[gi]!)
        let bug : ScBug := {
          rule := r
          startId := startOrig
          path := path
          loop := some lv.loopStart
          stutters := lv.stutters
        }
        bugMap := recordBugIfFirst r bug bugMap

  -- 4. Populate `ends` on `past` states where any shortest bug path terminates
  let allBugs : Array ScBug := bugMap.toList.toArray.map (·.2)
  for bug in allBugs do
    let endId := if bug.path.isEmpty then bug.startId else bug.path.back!.2
    let e := entries[endId]!
    if e.past && !e.ends.contains bug.rule then
      entries := entries.set! endId { e with ends := e.ends.push bug.rule }

  -- 5. Compute verdicts in exact config order
  let mut verdicts : Array ScVerdict := #[]
  for invName in invNames do
    let r : RuleRef := { kind := "invariant", name := invName }
    let isProved := provedInvariants.contains invName
    let outcome :=
      if bugMap.contains r then "broken"
      else if !cut || isProved then "holds"
      else "not checked"
    verdicts := verdicts.push { rule := r, outcome, initialOnly := false, proved := isProved }
  if doDeadlock then
    let outcome :=
      if bugMap.contains deadlockRule then "broken"
      else if !cut then "holds"
      else "not checked"
    verdicts := verdicts.push { rule := deadlockRule, outcome, initialOnly := false, proved := false }
  for propName in propNames do
    let r : RuleRef := { kind := "property", name := propName }
    let isInitOnly :=
      classified.initialPreds.any (fun (n, _) => n == propName) &&
      !classified.stateInvs.any (fun (n, _) => n == propName) &&
      !classified.actionProps.any (fun (n, _) => n == propName) &&
      !classified.liveness.any (fun (n, _) => n == propName)
    let outcome :=
      if bugMap.contains r then "broken"
      else if !cut || isInitOnly then "holds"
      else "not checked"
    verdicts := verdicts.push { rule := r, outcome, initialOnly := isInitOnly, proved := false }

  let anyBroken := verdicts.any fun v => v.outcome == "broken"
  let exitCode : UInt32 := if anyBroken then 1 else 0
  let overBudget : Bool := distinctNonPast > chartBudget

  -- 6. Filter emitted states & edges (overBudget path pruning OR past/ends filtering)
  let mut emittedIds : Std.HashSet Nat := {}
  let mut emittedEdges : Array ScEdge := #[]
  if overBudget then
    let mut keepEdges : Std.HashSet (Nat × Nat × String) := {}
    for bug in allBugs do
      emittedIds := emittedIds.insert bug.startId
      let mut prev := bug.startId
      for (act, nxt) in bug.path do
        emittedIds := emittedIds.insert nxt
        if !keepEdges.contains (prev, nxt, act) then
          keepEdges := keepEdges.insert (prev, nxt, act)
          emittedEdges := emittedEdges.push { fromId := prev, toId := nxt, action := act }
        prev := nxt
      -- Include lasso closing step if present!
      if let some loopIdx := bug.loop then
        let allSeq := #[bug.startId] ++ bug.path.map (·.2)
        if loopIdx < allSeq.size && !allSeq.isEmpty then
          let loopTarget := allSeq[loopIdx]!
          let lastNode := allSeq.back!
          if lastNode != loopTarget || !bug.stutters then
            let closeAct :=
              match edges.find? (fun ed => ed.fromId == lastNode && ed.toId == loopTarget) with
              | some ed => ed.action
              | none => "Next"
            if !keepEdges.contains (lastNode, loopTarget, closeAct) then
              keepEdges := keepEdges.insert (lastNode, loopTarget, closeAct)
              emittedEdges := emittedEdges.push { fromId := lastNode, toId := loopTarget, action := closeAct }
  else
    for e in entries do
      if !e.past || !e.ends.isEmpty then
        emittedIds := emittedIds.insert e.id
    for ed in edges do
      if emittedIds.contains ed.fromId && emittedIds.contains ed.toId then
        let toEntry := entries[ed.toId]!
        -- Emit non-excluded edges, plus excluded edges terminating at an `ends` state!
        if !ed.excluded || !toEntry.ends.isEmpty then
          emittedEdges := emittedEdges.push ed

  -- 7. Serialize compact v1 JSON payload
  let mut stateJsons : Array String := #[]
  for e in entries do
    if emittedIds.contains e.id then
      let mut varPairs : Array String := Array.mkEmpty env.varNames.size
      for vi in [:env.varNames.size] do
        let vJson ← TlaValue.toStatechartJson (e.state.getD vi (.bool false)) env.maxSetSize
        varPairs := varPairs.push s!"{scJsonStr env.varNames[vi]!}:{vJson}"
      let varsObj := "{" ++ ",".intercalate varPairs.toList ++ "}"
      let breaksJson := scJsonArr (e.breaks.map RuleRef.toJson)
      let endsJson := scJsonArr (e.ends.map RuleRef.toJson)
      stateJsons := stateJsons.push
        s!"\{\"id\":{scJsonStr (toString e.id)},\"vars\":{varsObj},\"start\":{e.start},\"past\":{e.past},\"excluded\":{e.excluded},\"breaks\":{breaksJson},\"ends\":{endsJson}}"

  let stepJsons := emittedEdges.map fun ed =>
    s!"\{\"from\":{scJsonStr (toString ed.fromId)},\"to\":{scJsonStr (toString ed.toId)},\"action\":{scJsonStr ed.action}}"

  let verdictJsons := verdicts.map fun v =>
    s!"\{\"rule\":{v.rule.toJson},\"outcome\":{scJsonStr v.outcome},\"initialOnly\":{v.initialOnly},\"proved\":{v.proved}}"

  -- Emit bugs in exact verdict order
  let mut bugJsons : Array String := #[]
  for v in verdicts do
    if let some bug := bugMap.get? v.rule then
      let pathJson := scJsonArr (bug.path.map fun (act, stId) =>
        s!"\{\"action\":{scJsonStr act},\"state\":{scJsonStr (toString stId)}}")
      let loopPart := match bug.loop with
        | some li => s!",\"loop\":{li}"
        | none => ""
      bugJsons := bugJsons.push
        s!"\{\"rule\":{bug.rule.toJson},\"start\":{scJsonStr (toString bug.startId)},\"path\":{pathJson}{loopPart},\"stutters\":{bug.stutters}}"

  -- Log lines (user Print/PrintT + summary)
  let mut logLines : Array String := rt.prints
  logLines := logLines.push
    s!"tla-lean explored {distinctNonPast} distinct state(s), {initCount} initial state(s), {totalTransitions} transition(s)."
  for v in verdicts do
    let kindUpper := v.rule.kind.toUpper
    logLines := logLines.push s!"{kindUpper} {v.rule.name}: {v.outcome}"

  let writtenSecs := collectWrittenSections env.config
  let complete := !cut
  let statesCountJson :=
    s!"\{\"distinct\":{distinctNonPast},\"initial\":{initCount},\"complete\":{complete},\"cut\":{cut},\"overBudget\":{overBudget},\"chartBudget\":{chartBudget},\"maxStates\":{maxStates}}"

  let json :=
    "{" ++
    s!"\"schemaVersion\":1," ++
    s!"\"module\":{scJsonStr env.rootModuleName}," ++
    s!"\"variables\":{scJsonArr (env.varNames.map scJsonStr)}," ++
    s!"\"invariants\":{scJsonArr (invNames.map scJsonStr)}," ++
    s!"\"properties\":{scJsonArr (propNames.map scJsonStr)}," ++
    s!"\"deadlock\":{doDeadlock}," ++
    s!"\"deadlockName\":{scJsonStr deadlockName}," ++
    s!"\"writtenSections\":{scJsonArr (writtenSecs.map scJsonStr)}," ++
    s!"\"provedInvariants\":{scJsonArr (provedInvariants.map scJsonStr)}," ++
    s!"\"statesCount\":{statesCountJson}," ++
    s!"\"exit\":{exitCode}," ++
    s!"\"states\":{scJsonArr stateJsons}," ++
    s!"\"steps\":{scJsonArr stepJsons}," ++
    s!"\"verdicts\":{scJsonArr verdictJsons}," ++
    s!"\"bugs\":{scJsonArr bugJsons}," ++
    s!"\"log\":{scJsonArr (logLines.map scJsonStr)}" ++
    "}"
  return { exitCode, json, distinct := distinctNonPast, initial := initCount, complete }

-- ============================================================================
-- 3. TLC `-dump dot,actionlabels` & Plain `-dump` Exporters
-- ============================================================================

private def escapeDot (s : String) : String :=
  let s := s.replace "\\" "\\\\"
  let s := s.replace "\"" "\\\""
  let s := s.trimAscii.toString
  s.replace "\n" "\\n"

/-- Export a `StateGraph` in exact TLC `-dump dot,actionlabels` Graphviz DOT format
    (matching `tla-ts/src/state-graph.ts` and `docs/CLI_COMPAT_SPEC.md` Section 5). -/
def exportDotGraph (env : EvalEnv) (graph : StateGraph)
    (actionLabels : Bool := true) (colorize : Bool := false)
    (strict : Bool := false) (stuttering : Bool := false)
    (fpIndex : Nat := 0) : EvalM String := do
  let fpTable := FP64Table.ofIndex fpIndex
  let n := graph.states.size
  let mut fpStrs : Array String := Array.mkEmpty n
  for i in [:n] do
    let fp ← fp64State graph.states[i]! fpTable env.modelRanks env.maxSetSize
    fpStrs := fpStrs.push (fp64ToSignedString fp)
  -- Compute BFS levels for `{rank = same; ...}` grouping
  let adj := graph.edges.map fun es => es.map (·.1)
  let (dists, _) := bfsShortestPaths n adj graph.inits
  let mut lines : Array String := #[
    "strict digraph DiskGraph {\n",
    "node [shape=box,style=rounded]\n"
  ]
  if colorize then
    lines := lines.push "edge [colorscheme=\"paired12\"]\n"
  lines := lines.push "nodesep=0.35;\n"
  lines := lines.push "subgraph cluster_graph {\n"
  lines := lines.push "color=\"white\";\n"
  let mut emittedNodes : Std.HashSet Nat := {}
  let mut seenEdges : Std.HashSet (Nat × Nat) := {}
  let mut actionColors : Std.HashMap String Nat := {}
  let mut nextColor : Nat := 2
  let mut ranks : Std.HashMap Nat (Array String) := {}
  let addRank (lvl : Nat) (fpS : String) (rm : Std.HashMap Nat (Array String)) :
      Std.HashMap Nat (Array String) :=
    let prev := rm.getD lvl #[]
    if prev.contains fpS then rm else rm.insert lvl (prev.push fpS)

  -- Emit initial nodes first
  for u in graph.inits do
    let lbl := escapeDot (formatStateVars env.varNames graph.states[u]!)
    lines := lines.push s!"{fpStrs[u]!} [label=\"{lbl}\",style = filled]\n"
    emittedNodes := emittedNodes.insert u
    ranks := addRank (dists.getD u 1) fpStrs[u]! ranks

  -- Emit edges & non-initial nodes
  for u in [:n] do
    for (v, actName) in graph.edges[u]! do
      if strict && seenEdges.contains (u, v) then continue
      seenEdges := seenEdges.insert (u, v)
      let mut colorStr := "black"
      if colorize then
        match actionColors.get? actName with
        | some c => colorStr := toString c
        | none =>
          let c := nextColor
          actionColors := actionColors.insert actName c
          nextColor := nextColor + 1
          colorStr := toString c
      let lbl := if actionLabels then escapeDot actName else ""
      lines := lines.push
        s!"{fpStrs[u]!} -> {fpStrs[v]!} [label=\"{lbl}\",color=\"{colorStr}\",fontcolor=\"{colorStr}\"];\n"
      if !emittedNodes.contains v then
        emittedNodes := emittedNodes.insert v
        let stLbl := escapeDot (formatStateVars env.varNames graph.states[v]!)
        lines := lines.push s!"{fpStrs[v]!} [label=\"{stLbl}\",tooltip=\"{stLbl}\"];\n"
      ranks := addRank (dists.getD u 1) fpStrs[u]! ranks
      ranks := addRank (dists.getD v 1) fpStrs[v]! ranks
    if stuttering then
      if !(strict && seenEdges.contains (u, u)) then
        lines := lines.push s!"{fpStrs[u]!} -> {fpStrs[u]!} [style=\"dashed\",color=\"lightgray\"];\n"

  -- Emit rank groups sorted by level
  let sortedRanks := ranks.toList.toArray.qsort fun a b => a.1 < b.1
  for (_, fps) in sortedRanks do
    let joined := "".intercalate (fps.map (· ++ ";")).toList
    lines := lines.push s!"\{rank = same; {joined}}\n"
  lines := lines.push "}\n"
  if colorize && actionColors.size > 1 then
    lines := lines.push "subgraph cluster_legend {graph[style=bold];label = \"Next State Actions\" style=\"solid\"\n"
    lines := lines.push "node [ labeljust=\"l\",colorscheme=\"paired12\",style=filled,shape=record ]\n"
    for (name, c) in actionColors.toList do
      lines := lines.push s!"{name.replace "!" ":"} [label=\"{name}\",fillcolor={c}]\n"
    lines := lines.push "}"
  lines := lines.push "}"
  return "".intercalate lines.toList

/-- Export reachable states in TLC plain `-dump <file>` format. -/
def exportPlainDump (env : EvalEnv) (graph : StateGraph) : String := Id.run do
  let mut parts : Array String := Array.mkEmpty graph.states.size
  for i in [:graph.states.size] do
    let body := formatStateVars env.varNames graph.states[i]!
    parts := parts.push s!"State {i + 1}:\n{body}\n"
  return "".intercalate parts.toList

-- ============================================================================
-- 4. Optional `--emit-veil` Skeleton Exporter (Zero Dependency on Veil!)
-- ============================================================================

/-- Generate a clean starter Veil Lean 4 verification skeleton from a parsed TLA+ `Module`
    and `ModelConfig` (zero compile-time dependency on `verse-lab/veil`). -/
def emitVeilSkeleton (mod : Module) (cfg : ModelConfig) (env? : Option EvalEnv := none) : String := Id.run do
  let mut lines : Array String := #[
    s!"-- Auto-generated Veil skeleton from TLA+ module `{mod.name}` by `tla-lean --emit-veil`",
    "import Veil",
    "",
    s!"veil module {mod.name}",
    ""
  ]
  if !mod.constants.isEmpty then
    lines := lines.push "-- Constants / abstract sorts from TLA+ CONSTANTS"
    for c in mod.constants do
      lines := lines.push s!"type {c.name}"
    lines := lines.push ""
  lines := lines.push "-- State variables from TLA+ VARIABLES"
  for v in mod.variables do
    lines := lines.push s!"individual {v.name} : Int  -- refine sort/relation type as needed"
  lines := lines.push ""
  lines := lines.push "after_init {"
  for v in mod.variables do
    lines := lines.push s!"  -- initialize {v.name} (from {cfg.init.getD "Init"})"
  lines := lines.push "  assume True"
  lines := lines.push "}"
  lines := lines.push ""
  -- Emit actions from top-level Next disjuncts if env available, else from opDefs
  let actionNames : Array String :=
    match env? with
    | some env =>
      match resolveInitNext env with
      | .ok (_, nextE, _, _) => (splitNextActions env nextE).map (·.name)
      | .error _ => #["Step"]
    | none =>
      let initN := cfg.init.getD "Init"
      let nextN := cfg.next.getD "Next"
      let specN := cfg.specification.getD "Spec"
      let filtered := mod.opDefs.filter fun od =>
        od.name != initN && od.name != nextN && od.name != specN &&
        !cfg.invariants.contains od.name && !cfg.properties.contains od.name
      if filtered.isEmpty then #["Step"] else filtered.map (·.name)
  let mut seenActs : Std.HashSet String := {}
  for actName in actionNames do
    if !seenActs.contains actName then
      seenActs := seenActs.insert actName
      lines := lines.push s!"action {actName} = \{"
      lines := lines.push s!"  -- translate guards and updates from TLA+ `{actName}`"
      lines := lines.push "  require True"
      lines := lines.push "}"
      lines := lines.push ""
  for invName in cfg.invariants do
    lines := lines.push s!"safety [{invName}] True  -- translate TLA+ invariant `{invName}`"
  if !cfg.invariants.isEmpty then
    lines := lines.push ""
  lines := lines.push "#gen_spec"
  lines := lines.push "#check_invariants"
  lines := lines.push s!"end {mod.name}"
  return "\n".intercalate lines.toList

end Tla.Engine
