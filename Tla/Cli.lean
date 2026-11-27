import Tla.Version

namespace Tla.Cli

/-!
# `tla-lean` CLI Parser, Exit Codes, and TLC-Compatible Message Formatter

Implements `docs/CLI_COMPAT_SPEC.md`:
- All 4 invocation forms (ergonomic subcommands `check`/`prove`/`parse`, direct
  drop-in TLC mode, JVM-wrapped `tlc2.TLC` mode, and `tlapm` alias).
- Exact TLC exit codes (`0, 1, 10, 11, 12, 13, 14, 75, 76, 77, 150, 151, 152, 255`).
- Exact plain & `-tool` (`@!@!@STARTMSG`/`@!@!@ENDMSG`) TLC message framing.
- Compact `--json` output escaping and spec/config path resolution helpers.
-/

-- Exact TLC-compatible process exit codes.
namespace ExitCode
  def ok : UInt32 := 0
  def usageError : UInt32 := 1
  def assumptionViolation : UInt32 := 10
  def deadlock : UInt32 := 11
  def safetyViolation : UInt32 := 12
  def livenessViolation : UInt32 := 13
  def assertionFailure : UInt32 := 14
  def specEvalFailure : UInt32 := 75
  def safetyEvalFailure : UInt32 := 76
  def livenessEvalFailure : UInt32 := 77
  def parseError : UInt32 := 150
  def configError : UInt32 := 151
  def stateSpaceTooLarge : UInt32 := 152
  def tlcError : UInt32 := 255
end ExitCode

inductive Command where
  | check
  | prove
  | parse
  | version
  | help
  deriving BEq, Repr, Inhabited

inductive WorkersSpec where
  | fixed (n : Nat)
  | auto
  deriving BEq, Repr, Inhabited

inductive LnCheckMode where
  | default
  | final
  | off
  deriving BEq, Repr, Inhabited

inductive SimulateStats where
  | none
  | basic
  | full
  deriving BEq, Repr, Inhabited

inductive SimulateSched where
  | random
  | rl
  | rlaction
  deriving BEq, Repr, Inhabited

structure SimulateOptions where
  generate : Bool := false
  num : Option Nat := none
  file : Option String := none
  stats : SimulateStats := .none
  sched : SimulateSched := .random
  deriving BEq, Repr, Inhabited

structure DotDumpOptions where
  actionLabels : Bool := false
  colorize : Bool := false
  constrained : Bool := false
  strict : Bool := false
  snapshot : Bool := false
  stuttering : Bool := false
  deriving BEq, Repr, Inhabited

inductive DumpFormat where
  | plain
  | dot (opts : DotDumpOptions)
  deriving BEq, Repr, Inhabited

structure DumpOptions where
  format : DumpFormat
  file : String
  deriving BEq, Repr, Inhabited

structure TraceIO where
  format : String
  file : String
  deriving BEq, Repr, Inhabited

structure CliOptions where
  command : Command := .check
  specFiles : Array String := #[]
  configFile : Option String := none
  libraryPaths : Array String := #[]
  workers : WorkersSpec := .fixed 1
  checkDeadlock : Bool := true
  deadlockFlagSet : Bool := false
  continueOnError : Bool := false
  dfidDepth : Option Nat := none
  simulate : Option SimulateOptions := none
  depth : Nat := 100
  seed : Option Int := none
  aril : Int := 0
  fpIndex : Nat := 0
  lncheck : LnCheckMode := .default
  dump : Option DumpOptions := none
  diffTrace : Bool := false
  useView : Bool := false
  terse : Bool := false
  toolMode : Bool := false
  maxSetSize : Nat := 1000000
  noWarning : Bool := false
  metaDir : Option String := none
  teSpecOutDir : Option String := none
  fpMem : Option String := none
  fpBits : Option Nat := none
  coverage : Option Nat := none
  checkpoint : Option Nat := none
  recover : Option String := none
  runtimeInvs : Array String := #[]
  invLevel : Option Nat := none
  postCondition : Option String := none
  dumpTrace : Option TraceIO := none
  loadTrace : Option TraceIO := none
  userFile : Option String := none
  suppressMessages : Array Nat := #[]
  messagesAsErrors : Array Nat := #[]
  -- tla-lean extensions
  statechartJson : Bool := false
  chartBudget : Nat := 500
  maxStates : Nat := 100000
  emitVeil : Bool := false
  emitCert : Bool := false
  jsonOutput : Bool := false
  noTyped : Bool := false
  deriving BEq, Repr, Inhabited

def CliOptions.specFile? (opts : CliOptions) : Option String :=
  opts.specFiles[0]?

private def parseNatStrict (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.toNat?

private def parseIntStrict (s : String) : Option Int :=
  if s.isEmpty then none
  else if s.startsWith "-" then
    match (s.drop 1).toString.toNat? with
    | some n => some (-(Int.ofNat n))
    | none => none
  else if s.startsWith "+" then
    match (s.drop 1).toString.toNat? with
    | some n => some (Int.ofNat n)
    | none => none
  else
    match s.toNat? with
    | some n => some (Int.ofNat n)
    | none => none

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def isSimulateOptArg (s : String) : Bool :=
  containsSubstr s "num=" ||
  containsSubstr s "file=" ||
  containsSubstr s "stats=" ||
  containsSubstr s "sched=" ||
  s == "sched"

private def parseSimulateOpts (generate : Bool) (raw : String) : Except String SimulateOptions := do
  let mut res : SimulateOptions := { generate := generate }
  for part in raw.splitOn "," do
    if part.isEmpty then
      continue
    else if part.startsWith "num=" then
      let val := (part.drop 4).toString
      match parseNatStrict val with
      | some n => res := { res with num := some n }
      | none => throw s!"invalid -simulate num value: '{val}'"
    else if part.startsWith "file=" then
      res := { res with file := some (part.drop 5).toString }
    else if part.startsWith "stats=" then
      match (part.drop 6).toString with
      | "basic" => res := { res with stats := .basic }
      | "full" => res := { res with stats := .full }
      | other => throw s!"invalid -simulate stats value: '{other}'"
    else if part.startsWith "sched=" then
      match (part.drop 6).toString with
      | "random" => res := { res with sched := .random }
      | "rl" => res := { res with sched := .rl }
      | "rlaction" => res := { res with sched := .rlaction }
      | other => throw s!"invalid -simulate sched value: '{other}'"
    else if part == "sched" then
      res := { res with sched := .random }
    else
      throw s!"unknown -simulate option: '{part}'"
  return res

private def parseDotFormat (fmt : String) : DotDumpOptions :=
  let parts := fmt.splitOn ","
  {
    actionLabels := parts.contains "actionlabels"
    colorize := parts.contains "colorize"
    constrained := parts.contains "constrained"
    strict := parts.contains "strict"
    snapshot := parts.contains "snapshot"
    stuttering := parts.contains "stuttering"
  }

private def isDotFormatArg (s : String) : Bool :=
  s == "dot" || s.startsWith "dot,"

private def ensureExt (path ext : String) : String :=
  if path.endsWith ext then path else path ++ ext

private def parseCodeList (s : String) : Except String (Array Nat) := do
  let mut out : Array Nat := #[]
  for tok in s.splitOn "," do
    let t := tok.trimAscii.toString
    if t.isEmpty then continue
    match parseNatStrict t with
    | some n => out := out.push n
    | none => throw s!"invalid message code '{t}'"
  return out

private def splitLibraryPaths (s : String) : Array String :=
  (s.splitOn ":").foldl (init := #[]) fun acc p =>
    if p.isEmpty then acc else acc.push p

/-- Strip leading JVM wrapper flags (`-cp`, `-DTLA-Library=...`, `-X...`, etc.)
and optional Java entrypoint class (`tlc2.TLC`, `tla2sany.SANY`). -/
private def stripJvmPrefix (args : List String) : Except String (Option Command × Array String × List String) :=
  go args #[]
where
  go : List String → Array String → Except String (Option Command × Array String × List String)
  | "-cp" :: _ :: rest, libs => go rest libs
  | "-classpath" :: _ :: rest, libs => go rest libs
  | "-cp" :: [], _ => throw "missing argument for -cp"
  | "-classpath" :: [], _ => throw "missing argument for -classpath"
  | "tlc2.TLC" :: rest, libs => return (some .check, libs, rest)
  | "tla2sany.SANY" :: rest, libs => return (some .parse, libs, rest)
  | "tla2sany.xml.XMLExporter" :: rest, libs => return (some .parse, libs, rest)
  | arg :: rest, libs =>
    if arg.startsWith "-DTLA-Library=" then
      let dirs := splitLibraryPaths (arg.drop 14).toString
      go rest (libs ++ dirs)
    else if arg.startsWith "-D" || arg.startsWith "-X" || arg == "-ea" || arg == "-da" || arg == "-server" then
      go rest libs
    else
      return (none, libs, arg :: rest)
  | [], libs => return (none, libs, [])

/-- Parse full CLI arguments into `CliOptions`. -/
def parseArgs (rawArgs : List String) : Except String CliOptions := do
  if rawArgs.isEmpty then
    return { command := .help }
  let (jvmCmd?, jvmLibs, args0) ← stripJvmPrefix rawArgs
  let (cmd, args1) :=
    match jvmCmd?, args0 with
    | some c, rest => (c, rest)
    | none, "check" :: rest => (.check, rest)
    | none, "prove" :: rest => (.prove, rest)
    | none, "tlapm" :: rest => (.prove, rest)
    | none, "parse" :: rest => (.parse, rest)
    | none, "--version" :: _ => (.version, [])
    | none, "-V" :: _ => (.version, [])
    | none, "--help" :: _ => (.help, [])
    | none, "-help" :: _ => (.help, [])
    | none, "-h" :: _ => (.help, [])
    | none, rest => (.check, rest)
  if cmd == .version || cmd == .help then
    return { command := cmd, libraryPaths := jvmLibs }
  let initOpts : CliOptions := { command := cmd, libraryPaths := jvmLibs }
  let opts ← loop args1 initOpts
  if opts.command == .help || opts.command == .version then
    return opts
  if opts.specFiles.isEmpty then
    throw "missing TLA+ specification file"
  return opts
where
  loop (xs : List String) (opts : CliOptions) : Except String CliOptions :=
    match xs with
    | [] => return opts
    | "--help" :: _ => return { opts with command := .help }
    | "-help" :: _ => return { opts with command := .help }
    | "-h" :: _ => return { opts with command := .help }
    | "--version" :: _ => return { opts with command := .version }
    | "-V" :: _ => return { opts with command := .version }
    -- Config & module paths
    | "-config" :: f :: rest | "--config" :: f :: rest =>
      loop rest { opts with configFile := some f }
    | "-config" :: [] | "--config" :: [] =>
      throw "missing argument for -config"
    | "-I" :: dir :: rest =>
      loop rest { opts with libraryPaths := opts.libraryPaths.push dir }
    | "-I" :: [] =>
      throw "missing argument for -I"
    -- Execution mode & workers
    | "-workers" :: w :: rest | "--workers" :: w :: rest =>
      if w == "auto" then
        loop rest { opts with workers := .auto }
      else
        match parseNatStrict w with
        | some n =>
          if n >= 1 then loop rest { opts with workers := .fixed n }
          else throw s!"-workers must be >= 1, got '{w}'"
        | none => throw s!"invalid -workers value: '{w}'"
    | "-workers" :: [] | "--workers" :: [] =>
      throw "missing argument for -workers"
    | "-deadlock" :: rest =>
      loop rest { opts with checkDeadlock := false, deadlockFlagSet := true }
    | "-continue" :: rest =>
      loop rest { opts with continueOnError := true }
    | "-dfid" :: d :: rest =>
      match parseNatStrict d with
      | some n => loop rest { opts with dfidDepth := some n }
      | none => throw s!"invalid -dfid depth: '{d}'"
    | "-dfid" :: [] =>
      throw "missing argument for -dfid"
    | "-simulate" :: nxt :: rest' =>
      if isSimulateOptArg nxt then do
        let sim ← parseSimulateOpts false nxt
        loop rest' { opts with simulate := some sim }
      else
        loop (nxt :: rest') { opts with simulate := some { generate := false } }
    | "-simulate" :: [] =>
      loop [] { opts with simulate := some { generate := false } }
    | "-generate" :: nxt :: rest' =>
      if isSimulateOptArg nxt then do
        let sim ← parseSimulateOpts true nxt
        loop rest' { opts with simulate := some sim }
      else
        loop (nxt :: rest') { opts with simulate := some { generate := true } }
    | "-generate" :: [] =>
      loop [] { opts with simulate := some { generate := true } }
    | "-depth" :: d :: rest =>
      match parseNatStrict d with
      | some n =>
        if n >= 1 then loop rest { opts with depth := n }
        else throw s!"-depth must be >= 1, got '{d}'"
      | none => throw s!"invalid -depth value: '{d}'"
    | "-depth" :: [] =>
      throw "missing argument for -depth"
    | "-seed" :: s :: rest =>
      match parseIntStrict s with
      | some n => loop rest { opts with seed := some n }
      | none => throw s!"invalid -seed value: '{s}'"
    | "-seed" :: [] =>
      throw "missing argument for -seed"
    | "-aril" :: s :: rest =>
      match parseIntStrict s with
      | some n => loop rest { opts with aril := n }
      | none => throw s!"invalid -aril value: '{s}'"
    | "-aril" :: [] =>
      throw "missing argument for -aril"
    | "-fp" :: s :: rest =>
      match parseNatStrict s with
      | some n =>
        if n <= 130 then loop rest { opts with fpIndex := n }
        else throw s!"-fp must be in 0..130, got {n}"
      | none => throw s!"invalid -fp value: '{s}'"
    | "-fp" :: [] =>
      throw "missing argument for -fp"
    | "-lncheck" :: m :: rest =>
      match m with
      | "default" => loop rest { opts with lncheck := .default }
      | "final" => loop rest { opts with lncheck := .final }
      | "off" => loop rest { opts with lncheck := .off }
      | _ => throw s!"invalid -lncheck value: '{m}' (expected default, final, or off)"
    | "-lncheck" :: [] =>
      throw "missing argument for -lncheck"
    -- Dump & output formatting
    | "-dump" :: a :: rest =>
      if isDotFormatArg a then
        match rest with
        | f :: rest' =>
          let dopts := parseDotFormat a
          loop rest' { opts with dump := some { format := .dot dopts, file := ensureExt f ".dot" } }
        | [] => throw "missing file argument for -dump dot"
      else
        loop rest { opts with dump := some { format := .plain, file := ensureExt a ".dump" } }
    | "-dump" :: [] =>
      throw "missing argument for -dump"
    | "-difftrace" :: rest => loop rest { opts with diffTrace := true }
    | "-view" :: rest => loop rest { opts with useView := true }
    | "-terse" :: rest => loop rest { opts with terse := true }
    | "-tool" :: rest => loop rest { opts with toolMode := true }
    | "-nowarning" :: rest => loop rest { opts with noWarning := true }
    | "-maxSetSize" :: s :: rest =>
      match parseNatStrict s with
      | some n =>
        if n >= 1 then loop rest { opts with maxSetSize := n }
        else throw s!"-maxSetSize must be >= 1, got '{s}'"
      | none => throw s!"invalid -maxSetSize value: '{s}'"
    | "-maxSetSize" :: [] =>
      throw "missing argument for -maxSetSize"
    -- TLC compatibility / no-op / metadata flags
    | "-metadir" :: d :: rest => loop rest { opts with metaDir := some d }
    | "-metadir" :: [] => throw "missing argument for -metadir"
    | "-noGenerateSpecTE" :: rest => loop rest opts
    | "-noTE" :: rest => loop rest opts
    | "-noGenerateSpecTEBin" :: rest => loop rest opts
    | "-noTEBin" :: rest => loop rest opts
    | "-teSpecOutDir" :: d :: rest => loop rest { opts with teSpecOutDir := some d }
    | "-teSpecOutDir" :: [] => throw "missing argument for -teSpecOutDir"
    | "-cleanup" :: rest => loop rest opts
    | "-modelcheck" :: rest => loop rest opts
    | "-gzip" :: rest => loop rest opts
    | "-debug" :: rest => loop rest opts
    | "-fpmem" :: v :: rest => loop rest { opts with fpMem := some v }
    | "-fpmem" :: [] => throw "missing argument for -fpmem"
    | "-fpbits" :: v :: rest =>
      match parseNatStrict v with
      | some n => loop rest { opts with fpBits := some n }
      | none => throw s!"invalid -fpbits value: '{v}'"
    | "-fpbits" :: [] => throw "missing argument for -fpbits"
    | "-coverage" :: v :: rest =>
      match parseNatStrict v with
      | some n => loop rest { opts with coverage := some n }
      | none => throw s!"invalid -coverage value: '{v}'"
    | "-coverage" :: [] => throw "missing argument for -coverage"
    | "-checkpoint" :: v :: rest =>
      match parseNatStrict v with
      | some n => loop rest { opts with checkpoint := some n }
      | none => throw s!"invalid -checkpoint value: '{v}'"
    | "-checkpoint" :: [] => throw "missing argument for -checkpoint"
    | "-recover" :: v :: rest => loop rest { opts with recover := some v }
    | "-recover" :: [] => throw "missing argument for -recover"
    | "-inv" :: expr :: rest =>
      loop rest { opts with runtimeInvs := opts.runtimeInvs.push expr }
    | "-inv" :: [] => throw "missing argument for -inv"
    | "-invlevel" :: v :: rest =>
      match parseNatStrict v with
      | some n => loop rest { opts with invLevel := some n }
      | none => throw s!"invalid -invlevel value: '{v}'"
    | "-invlevel" :: [] => throw "missing argument for -invlevel"
    | "-postCondition" :: p :: rest =>
      loop rest { opts with postCondition := some p }
    | "-postCondition" :: [] => throw "missing argument for -postCondition"
    | "-dumpTrace" :: fmt :: f :: rest =>
      loop rest { opts with dumpTrace := some { format := fmt, file := f } }
    | "-dumpTrace" :: _ => throw "missing format/file arguments for -dumpTrace"
    | "-loadTrace" :: fmt :: f :: rest =>
      loop rest { opts with loadTrace := some { format := fmt, file := f } }
    | "-loadTrace" :: _ => throw "missing format/file arguments for -loadTrace"
    | "-userFile" :: f :: rest => loop rest { opts with userFile := some f }
    | "-userFile" :: [] => throw "missing argument for -userFile"
    | "-suppressMessages" :: s :: rest => do
      let codes ← parseCodeList s
      loop rest { opts with suppressMessages := opts.suppressMessages ++ codes }
    | "-suppressMessages" :: [] => throw "missing argument for -suppressMessages"
    | "-messagesAsErrors" :: s :: rest => do
      let codes ← parseCodeList s
      loop rest { opts with messagesAsErrors := opts.messagesAsErrors ++ codes }
    | "-messagesAsErrors" :: [] => throw "missing argument for -messagesAsErrors"
    -- tla-lean extensions
    | "--statechart-json" :: rest => loop rest { opts with statechartJson := true }
    | "--chart-budget" :: n :: rest =>
      match parseNatStrict n with
      | some v => loop rest { opts with chartBudget := v }
      | none => throw s!"invalid --chart-budget value: '{n}'"
    | "--chart-budget" :: [] => throw "missing argument for --chart-budget"
    | "--max-states" :: n :: rest =>
      match parseNatStrict n with
      | some v => loop rest { opts with maxStates := v }
      | none => throw s!"invalid --max-states value: '{n}'"
    | "--max-states" :: [] => throw "missing argument for --max-states"
    | "--emit-veil" :: rest => loop rest { opts with emitVeil := true }
    | "--emit-cert" :: rest => loop rest { opts with emitCert := true }
    | "--json" :: rest => loop rest { opts with jsonOutput := true }
    | "--no-typed" :: rest => loop rest { opts with noTyped := true }
    -- Inline -DTLA-Library anywhere in args
    | arg :: rest =>
      if arg.startsWith "-DTLA-Library=" then
        let dirs := splitLibraryPaths (arg.drop 14).toString
        loop rest { opts with libraryPaths := opts.libraryPaths ++ dirs }
      else if arg.startsWith "-" then
        throw s!"unknown option: '{arg}'"
      else
        loop rest { opts with specFiles := opts.specFiles.push arg }
  termination_by xs.length

/-- Strip `.tla` suffix if present and return the bare module base name. -/
def moduleBaseName (specPath : String) : String :=
  let fp : System.FilePath := specPath
  let fname := fp.fileName.getD specPath
  if fname.endsWith ".tla" then (fname.dropEnd 4).toString else fname

/-- Resolve `<Spec>` path (handling bare `Foo` → `Foo.tla` via CWD or library paths)
and default/explicit `-config` path (auto-appending `.cfg` when appropriate). -/
def resolveSpecAndConfig (opts : CliOptions) : IO (System.FilePath × Option System.FilePath) := do
  let rawSpec := opts.specFile?.getD ""
  let direct : System.FilePath := rawSpec
  let withTla : System.FilePath :=
    if rawSpec.endsWith ".tla" then rawSpec else rawSpec ++ ".tla"
  let mut specPath := withTla
  if ← direct.pathExists then
    specPath := direct
  else if ← withTla.pathExists then
    specPath := withTla
  else
    for dir in opts.libraryPaths do
      let cand := System.FilePath.mk dir / withTla
      if ← cand.pathExists then
        specPath := cand
        break
  let cfgPath? ← match opts.configFile with
    | some c =>
      let normalized :=
        if c.endsWith ".cfg" || c.endsWith ".tla" then c else c ++ ".cfg"
      let p : System.FilePath := normalized
      if ← p.pathExists then
        pure (some p)
      else
        -- Also check relative to spec directory
        match specPath.parent with
        | some parent =>
          let rel := parent / normalized
          if ← rel.pathExists then pure (some rel) else pure (some p)
        | none => pure (some p)
    | none =>
      let base := moduleBaseName specPath.toString
      let defaultCfg := match specPath.parent with
        | some parent => parent / s!"{base}.cfg"
        | none => System.FilePath.mk s!"{base}.cfg"
      if ← defaultCfg.pathExists then
        pure (some defaultCfg)
      else
        pure none
  return (specPath, cfgPath?)

/-- Usage help string for `tla-lean`. -/
def usageText : String :=
  s!"{Tla.packageName} {Tla.version} — Fast, formally verified TLA+ interpreter, model checker, and proof checker in Lean 4\n\n" ++
  "Usage:\n" ++
  "  tla-lean check [options...] <Spec.tla>        Model-check a TLA+ specification\n" ++
  "  tla-lean prove [options...] <Module.tla>      Check TLAPS/Lean proof obligations\n" ++
  "  tla-lean parse [options...] <Module.tla>      Parse and validate a TLA+ module\n" ++
  "  tla-lean [TLC flags...] <Spec.tla|Spec>       Drop-in TLC CLI compatibility mode\n" ++
  "  tla-lean ... tlc2.TLC [TLC flags...] <Spec>   JVM-wrapped drop-in TLC mode\n\n" ++
  "Core TLC Options:\n" ++
  "  -config <file>          Configuration file (default: <Spec>.cfg)\n" ++
  "  -workers <N|auto>       Number of BFS worker threads (default: 1)\n" ++
  "  -deadlock               Disable deadlock checking\n" ++
  "  -continue               Continue exploring after safety violations\n" ++
  "  -dfid <maxDepth>        Depth-first iterative deepening search\n" ++
  "  -simulate [opts]        Random/RL simulation (num=N,file=F,stats=...,sched=...)\n" ++
  "  -depth <N>              Max simulation trace depth (default: 100)\n" ++
  "  -seed <int64>           RNG seed for simulation\n" ++
  "  -fp <0..130>            FP64 irreducible polynomial index (default: 0)\n" ++
  "  -lncheck <mode>         Liveness checking: default | final | off\n" ++
  "  -dump [dot,...] <file>  Dump state space (.dump) or Graphviz graph (.dot)\n" ++
  "  -tool                   Emit machine-readable TLC @!@!@STARTMSG framing\n" ++
  "  -maxSetSize <N>         Maximum enumerable set size (default: 1000000)\n" ++
  "  -I <dir>                Add module search directory\n\n" ++
  "tla-lean Extensions:\n" ++
  "  --statechart-json       Emit pstack/statechart CheckResult JSON\n" ++
  "  --emit-veil             Emit a Veil Lean 4 verification skeleton\n" ++
  "  --json                  Emit compact JSON model-checking summary\n" ++
  "  --no-typed              Force general interpreter BFS (disable TypedIR)\n" ++
  "  --version, -V           Print version and exit\n" ++
  "  --help, -h              Print this help and exit"

/-! ## TLC Message Framing & Templates (Section 4 of `CLI_COMPAT_SPEC.md`) -/

inductive Severity where
  | none      -- 0
  | error     -- 1
  | tlcBug    -- 2
  | warning   -- 3
  | state     -- 4
  deriving BEq, Repr, Inhabited

def Severity.toCode : Severity → Nat
  | .none => 0
  | .error => 1
  | .tlcBug => 2
  | .warning => 3
  | .state => 4

def Severity.plainPrefix : Severity → String
  | .none => ""
  | .error => "Error: "
  | .tlcBug => "TLC Bug: "
  | .warning => "Warning: "
  | .state => "State "

/-- Format a single TLC message in either plain or `-tool` mode. -/
def formatMessage (toolMode : Bool) (code : Nat) (sev : Severity) (text : String) : String :=
  if toolMode then
    s!"@!@!@STARTMSG {code}:{sev.toCode} @!@!@\n{text}\n@!@!@ENDMSG {code} @!@!@"
  else
    s!"{sev.plainPrefix}{text}"

-- Exact TLC message code constants.
namespace MsgCode
  def assumptionFalse : Nat := 2104
  def invariantInit : Nat := 2107
  def invariantViolated : Nat := 2110
  def actionPropViolated : Nat := 2112
  def deadlock : Nat := 2114
  def temporalViolated : Nat := 2116
  def behaviorHeader : Nat := 2121
  def backToState : Nat := 2122
  def assertViolation : Nat := 2132
  def initStatesDistinct : Nat := 2190
  def initStatesWithDups : Nat := 2191
  def livenessStart : Nat := 2192
  def success : Nat := 2193
  def depth : Nat := 2194
  def stats : Nat := 2199
  def livenessBranches : Nat := 2212
  def traceStep : Nat := 2217
  def stuttering : Nat := 2218
  def counterexampleHeader : Nat := 2264
  def livenessDone : Nat := 2267
  def parseError : Nat := 3002
  def configError : Nat := 5001
end MsgCode

def msgInitStates (toolMode : Bool) (generated distinct : Nat) (timestamp : String := "1970-01-01 00:00:00") : String :=
  if generated == distinct then
    let word := if distinct == 1 then "state" else "states"
    formatMessage toolMode MsgCode.initStatesDistinct .none
      s!"Finished computing initial states: {distinct} distinct {word} generated at {timestamp}."
  else
    let word := if generated == 1 then "state" else "states"
    formatMessage toolMode MsgCode.initStatesWithDups .none
      s!"Finished computing initial states: {generated} {word} generated, with {distinct} of them distinct at {timestamp}."

def msgSuccess (toolMode : Bool) (collisionProb : String := "0.0") : String :=
  formatMessage toolMode MsgCode.success .none
    ("Model checking completed. No error has been found.\n" ++
     "  Estimates of the probability that TLC did not check all reachable states\n" ++
     "  because two distinct states had the same fingerprint:\n" ++
     s!"  calculated (optimistic):  val = {collisionProb}")

def msgStats (toolMode : Bool) (generated distinct queued : Nat) : String :=
  formatMessage toolMode MsgCode.stats .none
    s!"{generated} states generated, {distinct} distinct states found, {queued} states left on queue."

def msgDepth (toolMode : Bool) (depth : Nat) : String :=
  formatMessage toolMode MsgCode.depth .none
    s!"The depth of the complete state graph search is {depth}."

def msgAssumptionFalse (toolMode : Bool) (name : String) : String :=
  formatMessage toolMode MsgCode.assumptionFalse .error s!"Assumption {name} is false."

def msgDeadlock (toolMode : Bool) : String :=
  formatMessage toolMode MsgCode.deadlock .error "Deadlock reached."

def msgInvariantInit (toolMode : Bool) (name formattedState : String) : String :=
  formatMessage toolMode MsgCode.invariantInit .error
    s!"Invariant {name} is violated by the initial state:\n{formattedState}"

def msgInvariantViolated (toolMode : Bool) (name : String) : String :=
  formatMessage toolMode MsgCode.invariantViolated .error
    s!"Invariant {name} is violated."

def msgActionPropViolated (toolMode : Bool) (name : String) : String :=
  formatMessage toolMode MsgCode.actionPropViolated .error
    s!"Action property {name} is violated."

def msgTemporalViolated (toolMode : Bool) (names : Array String) : String :=
  let text :=
    match names.toList with
    | [] => "Temporal property was violated.\n"
    | [n] => s!"Temporal property {n} was violated.\n"
    | ns => s!"Temporal properties {" and ".intercalate ns} were violated.\n"
  formatMessage toolMode MsgCode.temporalViolated .error text

def msgBehaviorHeader (toolMode : Bool) : String :=
  formatMessage toolMode MsgCode.behaviorHeader .error "The behavior up to this point is:"

def msgCounterexampleHeader (toolMode : Bool) : String :=
  formatMessage toolMode MsgCode.counterexampleHeader .error
    "The following behavior constitutes a counter-example:\n"

def msgTraceStep (toolMode : Bool) (stepIdx : Nat) (label formattedState : String) : String :=
  formatMessage toolMode MsgCode.traceStep .state
    s!"{stepIdx}: <{label}>\n{formattedState}"

def msgStuttering (toolMode : Bool) (stepIdx : Nat) : String :=
  formatMessage toolMode MsgCode.stuttering .state s!"{stepIdx}: Stuttering"

def msgBackToState (toolMode : Bool) (loopStep : Nat) (label : String) : String :=
  let text :=
    if toolMode then s!"{loopStep}: Back to state: <{label}>\n"
    else s!"Back to state {loopStep}: <{label}>"
  formatMessage toolMode MsgCode.backToState .state text

def msgLivenessBranches (toolMode : Bool) (branches : Nat) : String :=
  formatMessage toolMode MsgCode.livenessBranches .none
    s!"Implied-temporal checking--satisfiability problem has {branches} branches."

def msgLivenessStart (toolMode : Bool) (distinctStates : Nat) (timestamp : String := "1970-01-01 00:00:00") : String :=
  formatMessage toolMode MsgCode.livenessStart .none
    s!"Checking temporal properties for the complete state space with {distinctStates} total distinct states at ({timestamp})"

def msgLivenessDone (toolMode : Bool) (duration : String := "0sec") (timestamp : String := "1970-01-01 00:00:00") : String :=
  formatMessage toolMode MsgCode.livenessDone .none
    s!"Finished checking temporal properties in {duration} at {timestamp}"

def msgParseError (toolMode : Bool) (detail : String := "") : String :=
  let body := if detail.isEmpty then "Parsing or semantic analysis failed."
              else s!"Parsing or semantic analysis failed.\n{detail}"
  formatMessage toolMode MsgCode.parseError .error body

def msgConfigError (toolMode : Bool) (detail : String) : String :=
  formatMessage toolMode MsgCode.configError .error detail

def msgAssertViolation (toolMode : Bool) (val : String) : String :=
  formatMessage toolMode MsgCode.assertViolation .error
    s!"The first argument of Assert evaluated to FALSE; the second argument was:\n{val}"

/-! ## Compact JSON Helpers -/

def escapeJsonString (s : String) : String :=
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
        let hi := code / 16
        let lo := code % 16
        let hexDigit (n : Nat) : Char :=
          if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
        acc ++ "\\u00" ++ String.singleton (hexDigit hi) ++ String.singleton (hexDigit lo)
      else
        acc.push c

def jsonStr (s : String) : String :=
  "\"" ++ escapeJsonString s ++ "\""

/-- Structured JSON summary for `--json` mode. -/
def formatSummaryJson
    (status : String)
    (violation : Option String)
    (generatedStates distinctStates depth initialStates : Nat)
    (traceSteps : Array (String × String) := #[]) : String :=
  let violJson := match violation with
    | none => "null"
    | some v => jsonStr v
  let traceElems := traceSteps.map fun (lbl, st) =>
    s!"\{\"action\":{jsonStr lbl},\"state\":{jsonStr st}}"
  let traceJson := "[" ++ ",".intercalate traceElems.toList ++ "]"
  s!"\{\"status\":{jsonStr status},\"violation\":{violJson},\"generatedStates\":{generatedStates},\"distinctStates\":{distinctStates},\"depth\":{depth},\"initialStates\":{initialStates},\"trace\":{traceJson}}"

end Tla.Cli
