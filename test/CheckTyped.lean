/-
Damp's producer-side type check (`Zkir.IrSource.checkTyped`) on each `.zkir`
file given, for test/keygen-types.sh: one line `<path>\taccepted` or
`<path>\trejected\t<reason>` per file (`rejected` too when Damp cannot read it).

usage: lake env lean --run test/CheckTyped.lean FILE...
-/
import Damp.Zkir.Json
import Damp.Zkir.Checks

open Damp.Zkir

def main (args : List String) : IO UInt32 := do
  for p in args do
    match IrSource.parse (← IO.FS.readFile p) with
    | .error e => IO.println s!"{p}\trejected\tcannot read: {e}"
    | .ok s =>
        match s.checkTyped with
        | .ok () => IO.println s!"{p}\taccepted"
        | .error e => IO.println s!"{p}\trejected\t{e}"
  return 0
