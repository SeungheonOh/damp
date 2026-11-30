/-
`Zkir.IrSource.checkInCircuit` on circuits Damp did not emit: every `.zkir`
file under the given directories is read with Damp's reader and checked. One
line per file, `ok <path>` or `FAIL <path>: <reason>`; exits 1 if any failed.

usage: lake env lean --run test/InCircuit.lean DIR...
-/
import Damp.Zkir.Json
import Damp.Zkir.Checks

open Damp.Zkir

def main (args : List String) : IO UInt32 := do
  let mut fail := false
  for d in args do
    let ps ← System.FilePath.walkDir d
    for p in (ps.filter (·.extension == some "zkir")).qsort (·.toString < ·.toString) do
      match IrSource.parse (← IO.FS.readFile p) >>= fun s => s.checkInCircuit with
      | .ok () => IO.println s!"ok {p}"
      | .error e => IO.println s!"FAIL {p}: {e}"; fail := true
  return if fail then 1 else 0
