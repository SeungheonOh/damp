import Damp
open Damp

/-! Contracts whose calls fail, for `executor/test/fail-calls.mjs` (run by `test/opt.sh`).
Usage: lake env lean --run test/FailCalls.lean OUT_DIR
writes each contract at every level under OUT_DIR/<level>/<name>. -/

namespace FailCalls.Asked
ledger
  c : Cell (Bytes 32)
  n : Cell Field
witness w1 : Uint 255
witness w2 (x : Field) : Field
witness w3 (x : Uint 255) : Field
/-- A checked cast refuses 1000 before `w3` is asked; at `--O3` a later
    persistent hash of the same value implies the check (`hashRanges`), which
    must still not let `w3` be asked on 1000. -/
circuit h (a : Field) : Unit := do
  const u ← a.toUint 255
  const y ← w3 u
  n.write (disclose y)
  c.write (disclose (persistentHash #v[u]))
/-- The same with the witness taking the value as a field element. -/
circuit g (a : Field) : Unit := do
  const u ← a.toUint 255
  const y ← w2 u.toField
  n.write (disclose y)
  c.write (disclose (persistentHash #v[u]))
/-- A witness result out of its range: refused when it arrives, before `w2`. -/
circuit f : Unit := do
  const x ← w1
  const y ← w2 x.toField
  n.write (disclose y)
  c.write (disclose (persistentHash #v[x]))
/-- A witness under a guard that a later assertion requires. -/
circuit k (b : Boolean) (x : Field) : Unit := do
  if% disclose b then do
    const y ← w2 x
    n.write (disclose y)
  require b "b must hold"
contract fail_asked
end FailCalls.Asked

namespace FailCalls.Msg
ledger
  total : Cell Field
witness w2 (x : Field) : Field
/-- The same condition required in both branches, with different messages. -/
circuit two (b c : Boolean) : Unit := do
  if% b then require c "message of the THEN branch" else require c "message of the ELSE branch"
  total.write 1
/-- Two requirements. -/
circuit order (x y : Uint 255) : Unit := do
  require (x <. 10) "x too big"
  require (y <. 10) "y too big"
  total.write 2
/-- Complementary witness calls with a check between them. -/
circuit pick (b : Boolean) (x y : Field) : Field := do
  const r ← if% b then w2 x else pure 0
  require (x ==. y) "x is not y"
  const s ← if% !.b then w2 y else pure 0
  return disclose (r + s)
contract fail_msg
end FailCalls.Msg

open Damp.IR in
def levels : List (String × OptLevel × Bool) :=
  [("noopt", .none, false), ("default", .default, false), ("o2", .full, false), ("o3", .max, false),
   ("lo", .default, true), ("o2lo", .full, true), ("o3lo", .max, true)]

def main (args : List String) : IO UInt32 := do
  let out := System.FilePath.mk (args.headD "build")
  for c in [FailCalls.Asked.contract, FailCalls.Msg.contract] do
    for (name, lvl, lo) in levels do
      match c.buildCore lvl lo with
      | .ok (shipped, srcs) => shipped.writeFiles (out / name / c.name) srcs
      | .error e => IO.eprintln s!"{c.name} {name}: {e}"; return 1
  return 0
