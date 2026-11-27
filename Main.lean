import Tla

open Tla.Cli
open Tla.Syntax
open Tla.Core
open Tla.Engine

private def detectAutoWorkers : IO Nat := do
  try
    let out ← IO.Process.output { cmd := "sysctl", args := #["-n", "hw.ncpu"] }
    if out.exitCode == 0 then
      match out.stdout.trimAscii.toString.toNat? with
      | some n => if n >= 1 then return min n 16
      | none => pure ()
  catch _ => pure ()
  try
    let out ← IO.Process.output { cmd := "nproc", args := #[] }
    if out.exitCode == 0 then
      match out.stdout.trimAscii.toString.toNat? with
      | some n => if n >= 1 then return min n 16
      | none => pure ()
  catch _ => pure ()
  return 4

private def parseSpecAndConfig (opts : CliOptions) :
    IO (Except UInt32 (System.FilePath × Module × Option ModelConfig)) := do
  let failErr (tlcCode : UInt32) (msg : String) : IO (Except UInt32 (System.FilePath × Module × Option ModelConfig)) := do
    if opts.statechartJson then
      IO.eprintln msg
      return .error 2
    else
      if tlcCode == ExitCode.parseError then
        IO.println (msgParseError opts.toolMode msg)
      else
        IO.println (msgConfigError opts.toolMode msg)
      return .error tlcCode
  let (specPath, cfgPath?) ← resolveSpecAndConfig opts
  if !(← specPath.pathExists) then
    return ← failErr ExitCode.configError s!"File not found: {specPath}"
  let src ← IO.FS.readFile specPath
  match parseModule src with
  | .error perr =>
    return ← failErr ExitCode.parseError (toString perr)
  | .ok mod =>
    let cfgText? : Option String ← match cfgPath? with
      | some cp =>
        if cp == specPath then
          pure mod.embeddedConfig
        else if ← cp.pathExists then
          pure (some (← IO.FS.readFile cp))
        else if opts.configFile.isSome then
          return ← failErr ExitCode.configError s!"Configuration file not found: {cp}"
        else
          pure mod.embeddedConfig
      | none =>
        pure mod.embeddedConfig
    match cfgText? with
    | none => return .ok (specPath, mod, none)
    | some cfgSrc =>
      match parseConfig cfgSrc with
      | .error cerr =>
        return ← failErr ExitCode.configError (toString cerr)
      | .ok cfg =>
        return .ok (specPath, mod, some cfg)

private def exitCodeOfErrorKind : TlaErrorKind → UInt32
  | .configError => ExitCode.configError
  | .moduleError => ExitCode.parseError
  | .setBound => ExitCode.stateSpaceTooLarge
  | .assertFailed => ExitCode.assertionFailure
  | .eval | .typeError | .domainError | .unsupported => ExitCode.specEvalFailure

private def exitCodeOfStatus : CheckStatus → UInt32
  | .ok => ExitCode.ok
  | .assumptionViolated _ => ExitCode.assumptionViolation
  | .postconditionViolated _ => ExitCode.assumptionViolation
  | .deadlock => ExitCode.deadlock
  | .invariantViolated _ _ => ExitCode.safetyViolation
  | .actionPropViolated _ => ExitCode.livenessViolation
  | .livenessViolated _ => ExitCode.livenessViolation
  | .assertFailed _ => ExitCode.assertionFailure
  | .evalError _ kind => exitCodeOfErrorKind kind

private def statusNameJson : CheckStatus → String
  | .ok => "ok"
  | .assumptionViolated _ => "assumption-violation"
  | .postconditionViolated _ => "assumption-violation"
  | .deadlock => "deadlock"
  | .invariantViolated _ _ => "invariant-violation"
  | .actionPropViolated _ => "action-property-violation"
  | .livenessViolated _ => "liveness-violation"
  | .assertFailed _ => "assertion-failure"
  | .evalError _ .setBound => "state-space-too-large"
  | .evalError _ .configError => "config-error"
  | .evalError _ .moduleError => "parse-error"
  | .evalError _ _ => "evaluation-failure"

private def violationLabel? : CheckStatus → Option String
  | .ok => none
  | .assumptionViolated n => some n
  | .postconditionViolated n => some n
  | .deadlock => some "Deadlock"
  | .invariantViolated n _ => some n
  | .actionPropViolated n => some n
  | .livenessViolated ns => some (", ".intercalate ns.toList)
  | .assertFailed m => some m
  | .evalError m _ => some m

private def formatActionLabel (env : EvalEnv) (actName? : Option String) : String :=
  match actName? with
  | none => "Action"
  | some name =>
    match env.opDefs.get? name with
    | some od =>
      if od.span.start.line > 0 then
        s!"{name} line {od.span.start.line}, col {od.span.start.column} to line {od.span.stop.line}, col {od.span.stop.column} of module {env.rootModuleName}"
      else
        name
    | none => name

private def emitTrace (opts : CliOptions) (env : EvalEnv) (v : ViolationInfo)
    (isLiveness : Bool) : IO Unit := do
  if isLiveness then
    IO.println (msgCounterexampleHeader opts.toolMode)
  else
    IO.println (msgBehaviorHeader opts.toolMode)
  for idx in [:v.trace.size] do
    let step := v.trace[idx]!
    let prev? := if idx > 0 then some v.trace[idx - 1]! else none
    let lbl :=
      if idx == 0 then "Initial predicate"
      else formatActionLabel env step.actionName
    let body := formatTraceStepState env.varNames step prev? opts.diffTrace opts.terse
    IO.println (msgTraceStep opts.toolMode (idx + 1) lbl body)
  if isLiveness then
    if v.stutters then
      IO.println (msgStuttering opts.toolMode (v.trace.size + 1))
    else if let some ls := v.loopStart then
      let loopLbl :=
        if ls == 0 then "Initial predicate"
        else formatActionLabel env (v.trace.getD ls default).actionName
      IO.println (msgBackToState opts.toolMode (ls + 1) loopLbl)

private def computeOutdegreeFromGraph (g : StateGraph) : Option (Nat × Nat × Nat × Nat) :=
  if g.edges.isEmpty then none
  else Id.run do
    let n := g.edges.size
    let mut degs : Array Nat := Array.mkEmpty n
    let mut total : Nat := 0
    for es in g.edges do
      let d := es.size
      degs := degs.push d
      total := total + d
    let sorted := degs.qsort (· < ·)
    let minD := sorted[0]!
    let maxD := sorted[n - 1]!
    let avgD := (total + n / 2) / n
    let p95Idx := min (n - 1) ((n * 95) / 100)
    let p95D := sorted[p95Idx]!
    return some (avgD, minD, maxD, p95D)

private def emitCheckOutput (opts : CliOptions) (env : EvalEnv) (res : CheckResult) : IO Unit := do
  -- Emit Print/PrintT outputs outside TLC STARTMSG framing (or to -userFile)
  if !res.prints.isEmpty then
    match opts.userFile with
    | some uf =>
      let content := "\n".intercalate res.prints.toList ++ "\n"
      IO.FS.writeFile uf content
    | none =>
      if !opts.jsonOutput then
        for line in res.prints do
          IO.println line

  if opts.jsonOutput then
    let traceSteps : Array (String × String) :=
      match res.violation with
      | none => #[]
      | some v =>
        Id.run do
          let mut out : Array (String × String) := Array.mkEmpty v.trace.size
          for idx in [:v.trace.size] do
            let step := v.trace[idx]!
            let lbl := if idx == 0 then "Initial predicate" else step.actionName.getD "Action"
            let body := formatTraceStepState env.varNames step none false opts.terse
            out := out.push (lbl, body)
          return out
    IO.println (formatSummaryJson
      (statusNameJson res.status)
      (violationLabel? res.status)
      res.generatedStates
      res.distinctStates
      res.depth
      res.initialDistinct
      traceSteps)
    return

  -- Standard TLC / -tool formatted output
  let hadInit := res.initialGenerated > 0 || res.initialDistinct > 0 || res.status == .ok
  if hadInit then
    match res.status with
    | .assumptionViolated _ => pure ()
    | _ => IO.println (msgInitStates opts.toolMode res.initialGenerated res.initialDistinct)

  match res.status with
  | .ok =>
    let prob := formatOptimisticProb res.distinctStates res.generatedStates
    IO.println (msgSuccess opts.toolMode prob)
  | .assumptionViolated name =>
    IO.println (msgAssumptionFalse opts.toolMode name)
  | .postconditionViolated name =>
    IO.println (msgAssumptionFalse opts.toolMode name)
  | .deadlock =>
    IO.println (msgDeadlock opts.toolMode)
    if let some v := res.violation then
      emitTrace opts env v false
  | .invariantViolated name onInit =>
    if onInit then
      let stStr := match res.violation with
        | some v =>
          match v.trace[0]? with
          | some step => formatTraceStepState env.varNames step none false opts.terse
          | none => ""
        | none => ""
      IO.println (msgInvariantInit opts.toolMode name stStr)
    else
      IO.println (msgInvariantViolated opts.toolMode name)
      if let some v := res.violation then
        emitTrace opts env v false
  | .actionPropViolated name =>
    IO.println (msgActionPropViolated opts.toolMode name)
    if let some v := res.violation then
      emitTrace opts env v false
  | .livenessViolated names =>
    IO.println (msgTemporalViolated opts.toolMode names)
    if let some v := res.violation then
      emitTrace opts env v true
  | .assertFailed msg =>
    IO.println (msgAssertViolation opts.toolMode msg)
  | .evalError msg kind =>
    match kind with
    | .configError => IO.println (msgConfigError opts.toolMode msg)
    | .moduleError => IO.println (msgParseError opts.toolMode msg)
    | _ => IO.println (formatMessage opts.toolMode 1000 .error msg)

  -- Emit stats, depth, and 2268 outdegree summary (per Section 4 of CLI_COMPAT_SPEC.md)
  match res.status with
  | .evalError _ .configError | .evalError _ .moduleError => pure ()
  | _ =>
    IO.println (msgStats opts.toolMode res.generatedStates res.distinctStates res.queuedStates)
    IO.println (msgDepth opts.toolMode res.depth)
    if res.status == .ok && res.distinctStates > 0 then
      match res.graph?.bind computeOutdegreeFromGraph with
      | some (avgD, minD, maxD, p95D) =>
        IO.println (msgOutdegree opts.toolMode avgD minD maxD p95D)
      | none =>
        let transitions := res.generatedStates - res.initialGenerated
        let avgD := (transitions + res.distinctStates / 2) / res.distinctStates
        IO.println (msgOutdegree opts.toolMode avgD avgD avgD avgD)

private def runCheckCommand (opts : CliOptions) : IO UInt32 := do
  match ← parseSpecAndConfig opts with
  | .error code => return code
  | .ok (specPath, mod, cfg?) =>
    -- `--emit-veil` works even without an external .cfg file
    if opts.emitVeil then
      let cfg := cfg?.getD {}
      let searchPaths : Array System.FilePath :=
        (match specPath.parent with | some p => #[p] | none => #[]) ++
        opts.libraryPaths.map System.FilePath.mk ++ #[System.FilePath.mk "."]
      let parseMod := fun s => (parseModule s).mapError toString
      let env? ← match ← buildEnvIO mod searchPaths parseMod cfg opts.maxSetSize with
        | .ok e => pure (some e)
        | .error _ => pure none
      IO.println (emitVeilSkeleton mod cfg env?)
      return ExitCode.ok

    let cfg ← match cfg? with
      | some c => pure c
      | none =>
        let msg := s!"Configuration file not found for {specPath}"
        if opts.statechartJson then
          IO.eprintln msg
          return 2
        else
          IO.println (msgConfigError opts.toolMode msg)
          return ExitCode.configError

    let searchPaths : Array System.FilePath :=
      (match specPath.parent with | some p => #[p] | none => #[]) ++
      opts.libraryPaths.map System.FilePath.mk ++ #[System.FilePath.mk "."]
    let parseMod := fun s => (parseModule s).mapError toString
    let env ← match ← buildEnvIO mod searchPaths parseMod cfg opts.maxSetSize with
      | .ok e => pure e
      | .error err =>
        if opts.statechartJson then
          IO.eprintln err.message
          return 2
        else
          let code := exitCodeOfErrorKind err.kind
          if code == ExitCode.configError then
            IO.println (msgConfigError opts.toolMode err.message)
          else if code == ExitCode.parseError then
            IO.println (msgParseError opts.toolMode err.message)
          else
            IO.println (formatMessage opts.toolMode 1000 .error err.message)
          return code

    -- `--statechart-json` single-pass statechart mode
    if opts.statechartJson then
      let dlOverride : Option Bool := if opts.deadlockFlagSet then some false else none
      match runStatechartJson env opts.chartBudget opts.maxStates dlOverride with
      | .error err =>
        IO.eprintln err.message
        return 2
      | .ok scRes =>
        IO.println scRes.json
        return scRes.exitCode

    -- Verify `-loadTrace` file exists before running model checker (TLC exits 75 if missing)
    if let some lt := opts.loadTrace then
      let lpath : System.FilePath := lt.file
      if !(← lpath.pathExists) then
        IO.println (formatMessage opts.toolMode 1000 .error s!"Trace file not found: {lt.file}")
        return ExitCode.specEvalFailure

    -- Parse any CLI `-inv <expr>` runtime invariants
    let mut extraInvs : Array (String × Expr) := #[]
    for idx in [:opts.runtimeInvs.size] do
      let raw := opts.runtimeInvs[idx]!
      match parseExpr raw with
      | .ok e => extraInvs := extraInvs.push (s!"-inv[{idx}]", e)
      | .error perr =>
        IO.println (msgParseError opts.toolMode (toString perr))
        return ExitCode.parseError

    let numWorkers ← match opts.workers with
      | .fixed n => pure n
      | .auto => detectAutoWorkers

    let wantDump := opts.dump.isSome
    let checkCfg : CheckConfig := {
      workers := numWorkers
      checkDeadlock := opts.checkDeadlock
      continueOnError := opts.continueOnError
      dfidDepth := opts.dfidDepth
      simulate := opts.simulate.isSome
      simNumTraces := (opts.simulate.bind (·.num)).getD 100
      simDepth := opts.depth
      seed := opts.seed.getD 0
      aril := opts.aril
      fpIndex := opts.fpIndex
      checkLiveness := opts.lncheck != .off
      useTypedTier := !opts.noTyped && !wantDump
      recordGraph := wantDump
      invLevel := opts.invLevel
      extraInvariants := extraInvs
      extraPostCondition := opts.postCondition
    }

    let res ← checkModel env checkCfg

    -- Handle `-dump` export if requested and graph was captured
    if let some dumpOpts := opts.dump then
      if let some graph := res.graph? then
        let dumpPath : System.FilePath := dumpOpts.file
        if let some parent := dumpPath.parent then
          if parent.toString != "" && parent.toString != "." then
            IO.FS.createDirAll parent
        match dumpOpts.format with
        | .plain =>
          IO.FS.writeFile dumpPath (exportPlainDump env graph)
        | .dot dopts =>
          match exportDotGraph env graph dopts.actionLabels dopts.colorize dopts.strict dopts.stuttering opts.fpIndex with
          | .ok dotStr => IO.FS.writeFile dumpPath dotStr
          | .error err =>
            IO.println (formatMessage opts.toolMode 1000 .error err.message)
            return exitCodeOfErrorKind err.kind

    emitCheckOutput opts env res
    return exitCodeOfStatus res.status

def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error err =>
    if args.contains "-tool" then
      IO.println (formatMessage true 2100 .error s!"{err}\nUsage: java tlc2.TLC [-help] [-option] inputfile")
    else
      IO.eprintln s!"Error: {err}\nRun `tla-lean --help` for usage."
    return ExitCode.usageError
  | .ok opts =>
    match opts.command with
    | .version =>
      IO.println s!"{Tla.packageName} {Tla.version}"
      return ExitCode.ok
    | .help =>
      IO.println usageText
      return ExitCode.ok
    | .parse =>
      match ← parseSpecAndConfig opts with
      | .error code => return code
      | .ok (_, mod, cfg?) =>
        if opts.jsonOutput then
          let hasCfg := if cfg?.isSome then "true" else "false"
          IO.println s!"\{\"status\":\"ok\",\"module\":{jsonStr mod.name},\"decls\":{mod.decls.size},\"hasConfig\":{hasCfg}}"
        else
          IO.println (prettyModule mod)
        return ExitCode.ok
    | .prove =>
      match ← parseSpecAndConfig opts with
      | .error code => return code
      | .ok (_, mod, _) =>
        let res := Tla.Proofs.Tlapm.checkModule mod
        if opts.emitCert then
          IO.println (Tla.Proofs.Tlapm.emitLeanCertificate mod res)
        else if opts.jsonOutput then
          let status := if res.failed == 0 then "ok" else "failed"
          IO.println s!"\{\"status\":{jsonStr status},\"module\":{jsonStr res.moduleName},\"proved\":{res.proved},\"omitted\":{res.omitted},\"failed\":{res.failed},\"total\":{res.obligations.size}}"
        else
          IO.println (Tla.Proofs.Tlapm.formatReport res)
        return if res.failed == 0 then ExitCode.ok else ExitCode.tlcError
    | .check =>
      runCheckCommand opts
