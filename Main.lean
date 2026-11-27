import Tla

open Tla.Cli
open Tla.Syntax

private def parseSpecAndConfig (opts : CliOptions) :
    IO (Except UInt32 (System.FilePath × Module × Option ModelConfig)) := do
  let (specPath, cfgPath?) ← resolveSpecAndConfig opts
  if !(← specPath.pathExists) then
    IO.println (msgConfigError opts.toolMode s!"File not found: {specPath}")
    return .error ExitCode.configError
  let src ← IO.FS.readFile specPath
  match parseModule src with
  | .error perr =>
    IO.println (msgParseError opts.toolMode (toString perr))
    return .error ExitCode.parseError
  | .ok mod =>
    -- Resolve config text: explicit -config, auto-discovered .cfg, or embedded CONFIG
    let cfgText? : Option String ← match cfgPath? with
      | some cp =>
        if cp == specPath then
          pure mod.embeddedConfig
        else if ← cp.pathExists then
          pure (some (← IO.FS.readFile cp))
        else if opts.configFile.isSome then
          IO.println (msgConfigError opts.toolMode s!"Configuration file not found: {cp}")
          return .error ExitCode.configError
        else
          pure mod.embeddedConfig
      | none =>
        pure mod.embeddedConfig
    match cfgText? with
    | none => return .ok (specPath, mod, none)
    | some cfgSrc =>
      match parseConfig cfgSrc with
      | .error cerr =>
        IO.println (msgConfigError opts.toolMode (toString cerr))
        return .error ExitCode.configError
      | .ok cfg =>
        return .ok (specPath, mod, some cfg)

def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error err =>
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
    | .check | .prove =>
      match ← parseSpecAndConfig opts with
      | .error code => return code
      | .ok (specPath, mod, _) =>
        IO.eprintln s!"{Tla.packageName} {Tla.version}: parsed module {mod.name} ({specPath}); engine/prover integration pending"
        return ExitCode.tlcError
