import Tla

private def usage : String :=
  s!"{Tla.packageName} {Tla.version} — Fast, formally verified TLA+ model checker in Lean 4\n" ++
  "Usage: tla-lean [--version | --help]"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--version"] | ["-V"] =>
    IO.println s!"{Tla.packageName} {Tla.version}"
    return 0
  | ["--help"] | ["-h"] | [] =>
    IO.println usage
    return 0
  | _ =>
    IO.eprintln s!"Unknown arguments: {" ".intercalate args}\n{usage}"
    return 2
