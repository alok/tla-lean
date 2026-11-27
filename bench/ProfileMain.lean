import Tla
import LeanProfiler

open LeanProfiler

/-!
# `tla-lean` Runtime Profiler Runner (`bench/ProfileMain.lean`)

Runs `LeanProfiler` sessions over TLA+ specifications and emits Perfetto traces
(`build/leanprofiler-trace.json`) plus grouped timing/heartbeat summaries
(`build/leanprofiler-summary.json`).

Usage:
```sh
cd bench
LEAN_PROFILE=1 lake exe tla-profile specs/TwoPhaseCommit.tla specs/TwoPhaseCommit.cfg
```

Once `Tla.Syntax`, `Tla.Core`, and `Tla.Engine` are exported by root `Tla.lean`,
wire the phase hooks below (`profileLex`, `profileParse`, `profileEval`, `profileBfs`,
`profileTypedBfs`) directly to the in-process library functions for sub-microsecond
phase attribution alongside Perfetto flame charts.
-/

namespace TlaBench

structure ProfileArgs where
  specPath : String
  cfgPath : Option String := none
  workers : String := "1"
  repeats : Nat := 1
  binPath : String := "../.lake/build/bin/tla-lean"

private def parseArgs : List String → Except String ProfileArgs
  | [] => .error "Usage: tla-profile <SPEC.tla> [SPEC.cfg] [--workers N] [--repeats K] [--bin PATH]"
  | spec :: rest =>
    let rec go (acc : ProfileArgs) : List String → Except String ProfileArgs
      | [] => .ok acc
      | "--workers" :: w :: tl => go { acc with workers := w } tl
      | "--repeats" :: k :: tl =>
        match k.toNat? with
        | some n => go { acc with repeats := if n == 0 then 1 else n } tl
        | none => .error s!"--repeats expects a positive integer, got '{k}'"
      | "--bin" :: b :: tl => go { acc with binPath := b } tl
      | "--config" :: c :: tl => go { acc with cfgPath := some c } tl
      | cfg :: tl =>
        if acc.cfgPath.isNone && !cfg.startsWith "-" then
          go { acc with cfgPath := some cfg } tl
        else
          .error s!"Unexpected argument '{cfg}'"
    go { specPath := spec } rest

/-- Phase hook: read `.tla` and `.cfg` sources from disk. -/
private def profileReadInputs (specPath : String) (cfgPath : Option String) : IO (String × Option String) :=
  span "readInputs" do
    let tlaSrc ← IO.FS.readFile specPath
    let cfgSrc ← match cfgPath with
      | some p => some <$> IO.FS.readFile p
      | none => pure none
    return (tlaSrc, cfgSrc)

/-- Phase hook: lex `.tla` source (wire to `Tla.Syntax.Lexer.tokenize` when exported). -/
private def profileLex (tlaSrc : String) : IO Nat :=
  span "lex" do
    -- Placeholder byte-count touch until `Tla.Syntax.Lexer` is exported in `Tla.lean`.
    return tlaSrc.utf8ByteSize

/-- Phase hook: parse `.tla` + `.cfg` AST (wire to `Tla.Syntax.Parser` + `Config`). -/
private def profileParse (tlaSrc : String) (cfgSrc : Option String) : IO Nat :=
  span "parse" do
    return tlaSrc.length + (cfgSrc.map String.length |>.getD 0)

/-- Phase hook: expression evaluation / init generation (wire to `Tla.Core.Eval`). -/
private def profileEval : IO Unit :=
  span "eval" (pure ())

/-- Phase hook: interpreter BFS exploration (wire to `Tla.Engine.Bfs`). -/
private def profileBfs : IO Unit :=
  span "bfs" (pure ())

/-- Phase hook: typed-tier flat unboxed BFS exploration (wire to `Tla.Engine.TypedIR`). -/
private def profileTypedBfs (args : ProfileArgs) : IO UInt32 :=
  span "typedBfs" do
    let binExists ← System.FilePath.pathExists args.binPath
    if !binExists then
      IO.eprintln s!"[tla-profile] Binary not found at {args.binPath}; skipping subprocess check."
      return 0
    let mut cliArgs : Array String := #["-workers", args.workers]
    if let some cfg := args.cfgPath then
      cliArgs := cliArgs ++ #["-config", cfg]
    cliArgs := cliArgs.push args.specPath
    let out ← IO.Process.output { cmd := args.binPath, args := cliArgs }
    if out.exitCode != 0 then
      IO.eprintln s!"[tla-profile] tla-lean exited {out.exitCode}: {out.stderr.trimAscii}"
    return out.exitCode

end TlaBench

def main (args : List String) : IO UInt32 := do
  match TlaBench.parseArgs args with
  | .error msg =>
    IO.eprintln msg
    return 2
  | .ok cfg =>
    profileFromEnvironment "tla-lean-profile" do
      IO.println s!"tla-profile (tla-lean {Tla.version}) on {cfg.specPath} (repeats={cfg.repeats})"
      let mut lastExit : UInt32 := 0
      for _ in [:cfg.repeats] do
        let (tlaSrc, cfgSrc) ← TlaBench.profileReadInputs cfg.specPath cfg.cfgPath
        let _ ← TlaBench.profileLex tlaSrc
        let _ ← TlaBench.profileParse tlaSrc cfgSrc
        TlaBench.profileEval
        TlaBench.profileBfs
        lastExit ← TlaBench.profileTypedBfs cfg
      return lastExit
