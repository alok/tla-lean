import Tla
import LeanProfiler

open LeanProfiler
open Tla.Syntax
open Tla.Core
open Tla.Engine

/-!
# `tla-lean` In-Process Runtime Profiler (`bench/ProfileMain.lean`)

Profiles every stage of `tla-lean` in-process with `LeanProfiler` spans:
- `readInputs`: reading `.tla` + `.cfg` from disk
- `lex`: `Tla.Syntax.tokenizeModule`
- `parseModule`: `Tla.Syntax.parseModule`
- `parseConfig`: `Tla.Syntax.parseConfig`
- `buildEnv`: `Tla.Core.buildEnvIO` (module loading, constants, overrides)
- `evalInit`: `Tla.Core.evalInit` (interpreter initial-state check)
- `compileTypedSpec`: `Tla.Engine.compileTypedSpec` (flat unboxed typed-tier compiler)
- `typedBfs` / `interpreterBfs`: `Tla.Engine.checkModel` (full exploration)

Emits Perfetto traces (`build/leanprofiler-trace.json`) and grouped JSON summaries
(`build/leanprofiler-summary.json`).

Usage:
```sh
cd bench
LEAN_PROFILE=1 lake exe tla-profile ../bench/specs/Bakery.tla ../bench/specs/Bakery.cfg
LEAN_PROFILE=1 lake exe tla-profile /path/to/Commit.tla /path/to/Commit.cfg --workers 8 --repeats 3
```
-/

namespace TlaBench

structure ProfileArgs where
  specPath : String
  cfgPath : Option String := none
  workers : Nat := 1
  repeats : Nat := 1
  noTyped : Bool := false
  checkDeadlock : Bool := true

private def parseArgs : List String → Except String ProfileArgs
  | [] => .error "Usage: tla-profile <SPEC.tla> [SPEC.cfg] [--workers N] [--repeats K] [--no-typed] [--no-deadlock]"
  | spec :: rest =>
    let rec go (acc : ProfileArgs) : List String → Except String ProfileArgs
      | [] => .ok acc
      | "--workers" :: w :: tl =>
        match w.toNat? with
        | some n => go { acc with workers := max 1 n } tl
        | none => .error s!"--workers expects a positive integer, got '{w}'"
      | "--repeats" :: k :: tl =>
        match k.toNat? with
        | some n => go { acc with repeats := max 1 n } tl
        | none => .error s!"--repeats expects a positive integer, got '{k}'"
      | "--config" :: c :: tl => go { acc with cfgPath := some c } tl
      | "--no-typed" :: tl => go { acc with noTyped := true } tl
      | "--no-deadlock" :: tl => go { acc with checkDeadlock := false } tl
      | cfg :: tl =>
        if acc.cfgPath.isNone && !cfg.startsWith "-" then
          go { acc with cfgPath := some cfg } tl
        else
          .error s!"Unexpected argument '{cfg}'"
    go { specPath := spec } rest

private def defaultCfgPath (specPath : System.FilePath) : System.FilePath :=
  let s := specPath.toString
  if s.endsWith ".tla" then
    System.FilePath.mk ((s.dropEnd 4).toString ++ ".cfg")
  else
    System.FilePath.mk (s ++ ".cfg")

/-- Force evaluation of a pure computation *inside* a `LeanProfiler` span (preventing strict
    call-by-value hoisting before timing starts). -/
@[noinline]
private def spanPure {α : Type} (name : String) (f : Unit → α) : IO α :=
  LeanProfiler.Internal.spanThunk name fun () => pure (f ())

private def runOneIteration (args : ProfileArgs) : IO (UInt32 × CheckResult × Bool) := do
  let specFp := System.FilePath.mk args.specPath
  let cfgFp? : Option System.FilePath ← match args.cfgPath with
    | some p => pure (some (System.FilePath.mk p))
    | none =>
      let cand := defaultCfgPath specFp
      if ← cand.pathExists then pure (some cand) else pure none

  let (tlaSrc, cfgSrc?) ← span "readInputs" do
    let s ← IO.FS.readFile specFp
    let c ← match cfgFp? with
      | some p => some <$> IO.FS.readFile p
      | none => pure none
    return (s, c)

  let _tokCount ← match ← spanPure "lex" (fun () => Tla.Syntax.Lexer.tokenizeModule tlaSrc) with
    | .ok (toks, _) => pure toks.size
    | .error err => throw <| IO.userError s!"lex error: {err}"

  let mod ← match ← spanPure "parseModule" (fun () => parseModule tlaSrc) with
    | .ok m => pure m
    | .error err => throw <| IO.userError s!"parse error: {err}"

  let cfgText? := cfgSrc? <|> mod.embeddedConfig
  let cfg ← match cfgText? with
    | none => pure ({} : ModelConfig)
    | some txt =>
      match ← spanPure "parseConfig" (fun () => parseConfig txt) with
      | .ok c => pure c
      | .error err => throw <| IO.userError s!"config error: {err}"

  let searchPaths : Array System.FilePath :=
    (match specFp.parent with | some p => #[p] | none => #[]) ++ #[System.FilePath.mk "."]
  let parseMod := fun s => (parseModule s).mapError toString
  let env ← span "buildEnv" do
    match ← buildEnvIO mod searchPaths parseMod cfg with
    | .ok e => return e
    | .error err => throw <| IO.userError s!"env error: {err.message}"

  -- Resolve init/next/invariants for standalone `evalInit` and `compileTypedSpec` attribution
  let typedCompiled ← match resolveInitNext env with
    | .error _ => pure false
    | .ok (initE, nextE, _, _) =>
      let _ ← spanPure "evalInit" fun () =>
        match evalInit env initE with
        | .ok (states, _) => states.size
        | .error _ => 0
      if args.noTyped then
        pure false
      else
        spanPure "compileTypedSpec" fun () =>
          let invExprs := env.config.invariants.map fun n => (n, Expr.ident n)
          let cExprs := env.config.constraints.map fun n => Expr.ident n
          let acExprs := env.config.actionConstraints.map fun n => Expr.ident n
          let dl := args.checkDeadlock && env.config.checkDeadlock
          (compileTypedSpec env initE nextE invExprs cExprs acExprs dl).isSome

  let checkCfg : CheckConfig := {
    workers := args.workers
    checkDeadlock := args.checkDeadlock && env.config.checkDeadlock
    useTypedTier := !args.noTyped
    fpIndex := 0
    seed := 0
  }

  let phaseName := if !args.noTyped && typedCompiled then "typedBfs" else "interpreterBfs"
  let res ← span phaseName do
    checkModel env checkCfg

  let code : UInt32 := if res.status == .ok then 0 else 1
  return (code, res, typedCompiled)

end TlaBench

def main (args : List String) : IO UInt32 := do
  match TlaBench.parseArgs args with
  | .error msg =>
    IO.eprintln msg
    return 2
  | .ok cfg =>
    profileFromEnvironment "tla-lean-profile" do
      let mut lastCode : UInt32 := 0
      for iter in [:cfg.repeats] do
        let (code, res, typed) ← TlaBench.runOneIteration cfg
        lastCode := code
        if iter + 1 == cfg.repeats then
          let tier := if !cfg.noTyped && typed then "typed-tier" else "interpreter"
          IO.println s!"tla-profile ({Tla.packageName} {Tla.version}, {tier}, workers={cfg.workers}) {cfg.specPath}: generated={res.generatedStates} distinct={res.distinctStates} depth={res.depth} status={repr res.status}"
      return lastCode
