import Tla

def main : IO UInt32 := do
  if Tla.packageName != "tla-lean" then
    IO.eprintln s!"FAIL: unexpected packageName: {Tla.packageName}"
    return 1
  if Tla.version.isEmpty then
    IO.eprintln "FAIL: empty version string"
    return 1
  IO.println s!"OK: {Tla.packageName} {Tla.version} smoke test passed"
  return 0
