import Tla
import Tests.Suite

open Tla.Cli

private def assertEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Bool := do
  if actual == expected then
    return true
  else
    IO.eprintln s!"FAIL [{label}]:\n  actual:   {repr actual}\n  expected: {repr expected}"
    return false

private def assertOk {α : Type} (label : String) (res : Except String α) (check : α → IO Bool) : IO Bool := do
  match res with
  | .ok v => check v
  | .error e =>
    IO.eprintln s!"FAIL [{label}]: unexpected error: {e}"
    return false

private def assertErr {α : Type} (label : String) (res : Except String α) : IO Bool := do
  match res with
  | .error _ => return true
  | .ok _ =>
    IO.eprintln s!"FAIL [{label}]: expected error, got ok"
    return false

def main : IO UInt32 := do
  let mut ok := true

  -- Version & package smoke tests
  ok := ok && (← assertEq "packageName" Tla.packageName "tla-lean")
  ok := ok && (← assertEq "version" Tla.version "0.1.0")

  -- 1. Ergonomic subcommand `check`
  ok := ok && (← assertOk "ergonomic check"
    (parseArgs ["check", "-config", "Foo.cfg", "-workers", "auto", "-deadlock", "--statechart-json", "Foo.tla"])
    fun o => do
      let a ← assertEq "cmd" o.command .check
      let b ← assertEq "cfg" o.configFile (some "Foo.cfg")
      let c ← assertEq "workers" o.workers .auto
      let d ← assertEq "deadlock" o.checkDeadlock false
      let e ← assertEq "statechartJson" o.statechartJson true
      let f ← assertEq "spec" o.specFile? (some "Foo.tla")
      return a && b && c && d && e && f)

  -- 2. Direct drop-in TLC mode (packages/conformance invocation shape)
  ok := ok && (← assertOk "conformance drop-in TLC"
    (parseArgs ["-tool", "-workers", "1", "-fp", "0", "-seed", "-42", "-lncheck", "final",
                "-noGenerateSpecTE", "-metadir", "/tmp/.meta", "-config", "M.cfg", "M.tla"])
    fun o => do
      let a ← assertEq "cmd" o.command .check
      let b ← assertEq "toolMode" o.toolMode true
      let c ← assertEq "workers" o.workers (.fixed 1)
      let d ← assertEq "fp" o.fpIndex 0
      let e ← assertEq "seed" o.seed (some (-42))
      let f ← assertEq "lncheck" o.lncheck .final
      let g ← assertEq "metaDir" o.metaDir (some "/tmp/.meta")
      let h ← assertEq "spec" o.specFile? (some "M.tla")
      return a && b && c && d && e && f && g && h)

  -- 3. JVM-wrapped drop-in TLC mode
  ok := ok && (← assertOk "JVM-wrapped tlc2.TLC"
    (parseArgs ["-cp", "tla2tools.jar", "-DTLA-Library=/a:/b", "-Xmx4g", "tlc2.TLC",
                "-dump", "dot,colorize,actionlabels", "out", "Counter"])
    fun o => do
      let a ← assertEq "cmd" o.command .check
      let b ← assertEq "libs" o.libraryPaths #["/a", "/b"]
      let c ← assertEq "dump" o.dump (some ({
        format := .dot { actionLabels := true, colorize := true }
        file := "out.dot"
      } : DumpOptions))
      let d ← assertEq "spec" o.specFile? (some "Counter")
      return a && b && c && d)

  -- 4. TLAPM / prove & parse modes
  ok := ok && (← assertOk "tlapm alias"
    (parseArgs ["tlapm", "Spec.tla"])
    fun o => do
      let a ← assertEq "cmd" o.command .prove
      let b ← assertEq "spec" o.specFile? (some "Spec.tla")
      return a && b)

  -- 5. -simulate optional arg heuristic (with and without opts)
  ok := ok && (← assertOk "simulate bare"
    (parseArgs ["-simulate", "Spec.tla"])
    fun o => do
      let a ← assertEq "sim" o.simulate (some ({ generate := false } : SimulateOptions))
      let b ← assertEq "spec" o.specFile? (some "Spec.tla")
      return a && b)
  ok := ok && (← assertOk "simulate with opts"
    (parseArgs ["-simulate", "num=50,stats=full,sched=rl", "-depth", "20", "Spec.tla"])
    fun o => do
      let a ← assertEq "sim" o.simulate (some ({ generate := false, num := some 50, stats := .full, sched := .rl } : SimulateOptions))
      let b ← assertEq "depth" o.depth 20
      let c ← assertEq "spec" o.specFile? (some "Spec.tla")
      return a && b && c)

  -- 6. Validation errors & edge-case CLI flags
  ok := ok && (← assertErr "fp out of range" (parseArgs ["-fp", "131", "Spec.tla"]))
  ok := ok && (← assertErr "fpbits out of range" (parseArgs ["-fpbits", "31", "Spec.tla"]))
  ok := ok && (← assertErr "suppressMessages unknown code" (parseArgs ["-suppressMessages", "999999", "Spec.tla"]))
  ok := ok && (← assertErr "dump unknown format" (parseArgs ["-dump", "bogus,foo", "Spec.tla"]))
  ok := ok && (← assertErr "dump dot bad opt" (parseArgs ["-dump", "dot,bogus", "out", "Spec.tla"]))
  ok := ok && (← assertErr "workers zero" (parseArgs ["-workers", "0", "Spec.tla"]))
  ok := ok && (← assertErr "missing spec" (parseArgs ["-tool", "-workers", "1"]))
  ok := ok && (← assertOk "case-insensitive -DUMPTRACE JSON & metadir dump"
    (parseArgs ["-metadir", "/tmp/m", "-dump", "dot,actionlabels", "${metadir}/g", "-DUMPTRACE", "JSON", "t.json", "Spec.tla"])
    fun o => do
      let a ← assertEq "dump path" (o.dump.map (·.file)) (some "/tmp/m/g.dot")
      let b ← assertEq "dumpTrace" o.dumpTrace (some ({ format := "json", file := "t.json" } : TraceIO))
      return a && b)
  ok := ok && (← assertEq "optimistic prob zero" (formatOptimisticProb 10 10) "0.0")
  ok := ok && (← assertEq "optimistic prob non-zero" (formatOptimisticProb 26 45) "2.7E-17")

  -- 7. Message framing & exact TLC templates
  ok := ok && (← assertEq "tool framing 2199"
    (msgStats true 10 5 0)
    "@!@!@STARTMSG 2199:0 @!@!@\n10 states generated, 5 distinct states found, 0 states left on queue.\n@!@!@ENDMSG 2199 @!@!@")
  ok := ok && (← assertEq "plain singular init 2190"
    (msgInitStates false 1 1 "2026-11-27 00:00:00")
    "Finished computing initial states: 1 distinct state generated at 2026-11-27 00:00:00.")
  ok := ok && (← assertEq "plain plural init 2191"
    (msgInitStates false 3 2 "2026-11-27 00:00:00")
    "Finished computing initial states: 3 states generated, with 2 of them distinct at 2026-11-27 00:00:00.")
  ok := ok && (← assertEq "plain deadlock 2114"
    (msgDeadlock false)
    "Error: Deadlock reached.")
  ok := ok && (← assertEq "tool back-to-state 2122"
    (msgBackToState true 2 "Next")
    "@!@!@STARTMSG 2122:4 @!@!@\n2: Back to state: <Next>\n\n@!@!@ENDMSG 2122 @!@!@")
  ok := ok && (← assertEq "json escaping"
    (escapeJsonString "a\"b\\c\nd")
    "a\\\"b\\\\c\\nd")

  -- 8. Tla.Syntax parser, config parser, and pretty-printer round-trip
  let counterSrc ← IO.FS.readFile "Tests/fixtures/Counter.tla"
  match Tla.Syntax.parseModule counterSrc with
  | .error e =>
    IO.eprintln s!"FAIL [parse Counter.tla]: {e}"
    ok := false
  | .ok m =>
    ok := ok && (← assertEq "Counter module name" m.name "Counter")
    let reprinted := Tla.Syntax.prettyModule m
    match Tla.Syntax.parseModule reprinted with
    | .error e =>
      IO.eprintln s!"FAIL [round-trip Counter.tla]: {e}"
      ok := false
    | .ok m2 =>
      ok := ok && (← assertEq "Counter round-trip name" m2.name "Counter")

  let counterCfgSrc ← IO.FS.readFile "Tests/fixtures/Counter.cfg"
  match Tla.Syntax.parseConfig counterCfgSrc with
  | .error e =>
    IO.eprintln s!"FAIL [parse Counter.cfg]: {e}"
    ok := false
  | .ok cfg =>
    ok := ok && (← assertEq "Counter.cfg init" cfg.init (some "Init"))
    ok := ok && (← assertEq "Counter.cfg next" cfg.next (some "Next"))

  let badSrc ← IO.FS.readFile "Tests/fixtures/ParseError.tla"
  match Tla.Syntax.parseModule badSrc with
  | .error _ => pure ()
  | .ok _ =>
    IO.eprintln "FAIL [ParseError.tla]: expected parse error"
    ok := false

  -- 9. Tla.Core env, evaluator, and 63-bit/64-bit fingerprinting on Counter
  match Tla.Syntax.parseModule counterSrc, Tla.Syntax.parseConfig counterCfgSrc with
  | .ok m, .ok cfg =>
    let parseMod := fun s => (Tla.Syntax.parseModule s).mapError toString
    match ← Tla.Core.buildEnvIO m #["Tests/fixtures"] parseMod cfg with
    | .error e =>
      IO.eprintln s!"FAIL [Core.buildEnvIO Counter]: {e.message}"
      ok := false
    | .ok env =>
      match Tla.Core.resolveInitNext env with
      | .error e =>
        IO.eprintln s!"FAIL [Core.resolveInitNext Counter]: {e.message}"
        ok := false
      | .ok (initExpr, nextExpr, _, _) =>
        match Tla.Core.evalInit env initExpr with
        | .error e =>
          IO.eprintln s!"FAIL [Core.evalInit Counter]: {e.message}"
          ok := false
        | .ok (inits, _) =>
          ok := ok && (← assertEq "Counter init count" inits.size 1)
          if h : 0 < inits.size then
            let s0 := inits[0]
            let fp63 := Tla.Core.fp63State s0
            ok := ok && (← assertEq "fp63 < 2^63" (decide (fp63 < (1 <<< 63))) true)
            let actions := Tla.Core.splitNextActions env nextExpr
            match Tla.Core.evalNext env actions s0 with
            | .error e =>
              IO.eprintln s!"FAIL [Core.evalNext Counter]: {e.message}"
              ok := false
            | .ok (succs, _) =>
              ok := ok && (← assertEq "Counter succ count from init" (decide (succs.size > 0)) true)
  | _, _ => ok := false

  -- 10. Tla.Proofs BitSet64 & Tlapm obligation prover smoke tests
  let bs := ((Tla.Proofs.BitSet64.empty.insertNat 0).insertNat 7).insertNat 63
  ok := ok && (← assertEq "BitSet64 card" bs.card 3)
  ok := ok && (← assertEq "BitSet64 mem 7" (bs.memNat 7) true)
  ok := ok && (← assertEq "BitSet64 mem 8" (bs.memNat 8) false)
  let tlapmSrc :=
    "---- MODULE ProofSmoke ----\n" ++
    "THEOREM T1 == \\A P, Q : (P /\\ Q) => P\n" ++
    "THEOREM T2 == \\A x \\in {1, 2, 3} : x >= 1\n" ++
    "====\n"
  match Tla.Syntax.parseModule tlapmSrc with
  | .error e =>
    IO.eprintln s!"FAIL [Tlapm parse]: {e}"
    ok := false
  | .ok pm =>
    let pres := Tla.Proofs.Tlapm.checkModule pm
    ok := ok && (← assertEq "Tlapm proved" pres.proved 2)
    ok := ok && (← assertEq "Tlapm failed" pres.failed 0)

  -- 11. Tla.Engine end-to-end model checking, liveness, statechart JSON & Veil skeleton
  let runFixture (tlaPath cfgPath : String) (cfg : Tla.Engine.CheckConfig := {}) :
      IO (Except String Tla.Engine.CheckResult) := do
    let mSrc ← IO.FS.readFile tlaPath
    let cSrc ← IO.FS.readFile cfgPath
    match Tla.Syntax.parseModule mSrc, Tla.Syntax.parseConfig cSrc with
    | .ok m, .ok mc =>
      let parseMod := fun s => (Tla.Syntax.parseModule s).mapError toString
      match ← Tla.Core.buildEnvIO m #["Tests/fixtures"] parseMod mc with
      | .ok env => return .ok (← Tla.Engine.checkModel env cfg)
      | .error e => return .error e.message
    | .error e, _ => return .error (toString e)
    | _, .error e => return .error (toString e)

  match ← runFixture "Tests/fixtures/Peterson.tla" "Tests/fixtures/Peterson.cfg" with
  | .error e => IO.eprintln s!"FAIL [Engine Peterson]: {e}"; ok := false
  | .ok r =>
    ok := ok && (← assertEq "Peterson status" r.status .ok)
    ok := ok && (← assertEq "Peterson gen" r.generatedStates 45)
    ok := ok && (← assertEq "Peterson dist" r.distinctStates 26)
    ok := ok && (← assertEq "Peterson depth" r.depth 8)

  match ← runFixture "Tests/fixtures/DieHard.tla" "Tests/fixtures/DieHard.cfg" with
  | .error e => IO.eprintln s!"FAIL [Engine DieHard]: {e}"; ok := false
  | .ok r =>
    ok := ok && (← assertEq "DieHard violation" r.status (.invariantViolated "NotSolved" false))

  match ← runFixture "Tests/fixtures/Deadlock.tla" "Tests/fixtures/Deadlock.cfg" with
  | .error e => IO.eprintln s!"FAIL [Engine Deadlock]: {e}"; ok := false
  | .ok r =>
    ok := ok && (← assertEq "Deadlock detected" r.status .deadlock)

  match ← runFixture "Tests/fixtures/LivenessFairness.tla" "Tests/fixtures/LivenessFairness.cfg" with
  | .error e => IO.eprintln s!"FAIL [Engine LivenessFairness]: {e}"; ok := false
  | .ok r =>
    ok := ok && (← assertEq "LivenessFairness ok" r.status .ok)

  match ← runFixture "Tests/fixtures/LivenessFairness.tla" "Tests/fixtures/LivenessFail.cfg" with
  | .error e => IO.eprintln s!"FAIL [Engine LivenessFail]: {e}"; ok := false
  | .ok r =>
    match r.status with
    | .livenessViolated _ => pure ()
    | other =>
      IO.eprintln s!"FAIL [Engine LivenessFail]: expected livenessViolated, got {repr other}"
      ok := false

  -- 12. Comprehensive unit test suite (`Tests/Suite.lean`)
  ok := ok && (← Tests.Suite.runAll)

  if ok then
    IO.println s!"OK: {Tla.packageName} {Tla.version} full test suite passed"
    return 0
  else
    return 1
