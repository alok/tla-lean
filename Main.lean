import Tla

open Tla.Cli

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
    | .check | .prove | .parse =>
      let (specPath, _) ← resolveSpecAndConfig opts
      if !(← specPath.pathExists) then
        IO.println (msgConfigError opts.toolMode s!"File not found: {specPath}")
        return ExitCode.configError
      IO.eprintln s!"{Tla.packageName} {Tla.version}: parsed CLI for {specPath} (engine integration pending)"
      return ExitCode.tlcError
