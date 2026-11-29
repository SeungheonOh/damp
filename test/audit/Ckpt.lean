import Damp
open Damp

/-! Audit (docs/audit.md, finding C1): `kernel.checkpoint()` (`ckpt`) is where Midnight may cut a
call's public transcript into a guaranteed part (before it) and a fallible part (after it): what the
guaranteed part did stands even if the fallible part fails, and the effects claimed before the
checkpoint belong to the guaranteed part. `--O3 --ledger-opt` (`ledgerSink`) shipped `ckpt; write;
claim` for `claim; ckpt; write`: the coin claim had moved to the fallible part, with every theorem
true, because the VM model's `ckpt` did nothing and a completed call looks the same either way.

This builds the reproducer at the seven configurations and compares each shipped circuit with the
one `--no-opt` ships, part by part (the instructions between two `ckpt`s): the same number of parts,
in each part the same number of claims (`pushNull`, which only the claims of these circuits emit),
and writes of the contract state (the other `ins`) in exactly the parts that have some at `--no-opt`
(their number may drop: `--O3 --ledger-opt` batches the map inserts of `big`). Reads (`popeq`): never
more than at `--no-opt` in any part (`--ledger-opt` answers one from another in the same part,
`within`), and `after`'s read, written after the checkpoint, stays there.
Prints one line per circuit and level, and fails if any differs. -/
namespace AuditCkpt

ledger
  owner : Cell ContractAddress
  n : Cell Field
  m : Cell Field
  book : Map Field Field

/-- Guaranteed: record the owner. Fallible: a block-time check. -/
circuit stamp (t : Uint64) : Boolean := do
  owner.write (← Kernel.self)
  Kernel.checkpoint
  const a ← blockTimeLt (disclose t)
  return a

/-- Guaranteed: claim a received coin. Fallible: a state write. -/
circuit claim (cm : Bytes 32) : Unit := do
  Kernel.claimZswapCoinReceive (disclose cm)
  Kernel.checkpoint
  n.write 1

/-- Guaranteed: a state write. Fallible: claim a nullifier. -/
circuit late (nf : Bytes 32) : Unit := do
  n.write 2
  Kernel.checkpoint
  Kernel.claimZswapNullifier (disclose nf)

/-- A guaranteed write that the fallible part overwrites. -/
circuit twice : Unit := do
  n.write 1
  Kernel.checkpoint
  n.write 2

/-- A guaranteed write read back in the fallible part: the read stays there. -/
circuit after : Field := do
  n.write 1
  Kernel.checkpoint
  const x ← n.read
  m.write x
  return x

/-- Reads answered inside one part, on each side of the checkpoint. -/
circuit within (v : Field) : Field := do
  n.write (disclose v)
  const x ← n.read
  Kernel.checkpoint
  m.write x
  const y ← m.read
  return y

/-- As `claim`, with a longer fallible part: several map inserts. -/
circuit big (cm : Bytes 32) (v : Field) : Unit := do
  Kernel.claimZswapCoinReceive (disclose cm)
  Kernel.checkpoint
  for i in [0:8] do
    book.insert (Field.ofNat i) (disclose v)

contract audit_ckpt
end AuditCkpt

def levels : List (String × OptLevel × Bool) :=
  [("noopt", .none, false), ("default", .default, false), ("o2", .full, false), ("o3", .max, false),
   ("default+lo", .default, true), ("o2+lo", .full, true), ("o3+lo", .max, true)]

/-- The instruction names of a circuit's ledger statements in order, cut at each `ckpt`. -/
def parts (c : Damp.IR.Circuit) : List (List String) :=
  let name (o : Damp.Impact.Op Damp.IR.Expr) : String :=
    match (Damp.Export.op o).getObjVal? "kind" with
    | .ok (.str s) => s
    | _ => "?"
  let ops := c.body.toList.flatMap fun
    | .ledger _ _ ops => ops.map name
    | _ => []
  ops.foldr (fun o acc => if o == "ckpt" then [] :: acc else match acc with
    | p :: rest => (o :: p) :: rest
    | [] => [[o]]) [[]]

/-- Per part: claims, writes of the contract state, reads. -/
def summary (c : Damp.IR.Circuit) : List (Nat × Nat × Nat) :=
  (parts c).map fun p =>
    let claims := (p.filter (· == "pushNull")).length
    (claims, (p.filter (· == "ins")).length - claims, (p.filter (· == "popeq")).length)

def main : IO UInt32 := do
  let c := AuditCkpt.contract
  let mut bad := 0
  let .ok (ref, _) := c.buildCore .none false | throw (IO.userError "--no-opt does not build")
  for (level, lvl, lo) in levels do
    match c.buildCore lvl lo with
    | .error e => IO.println s!"FAIL {level}: {e}"; bad := bad + 1
    | .ok (shipped, _) =>
      for k in shipped.circuits do
        let some k0 := ref.circuits.find? (·.name == k.name) | throw (IO.userError "circuit lost")
        let s := summary k
        let s0 := summary k0
        -- claims as at --no-opt, part by part; state writes in the same parts
        let same := s.map (fun x => (x.1, x.2.1 == 0)) == s0.map (fun x => (x.1, x.2.1 == 0))
        -- reads: never more than at --no-opt; `after`'s read stays after the checkpoint
        let reads := s.length == s0.length && (s.zip s0).all (fun (x, y) => x.2.2 ≤ y.2.2) &&
          (k.name != "after" || s.map (·.2.2) == s0.map (·.2.2))
        let ok := same && reads
        unless ok do bad := bad + 1
        IO.println s!"{if ok then "ok  " else "FAIL"} {level} {k.name}: {" | ckpt | ".intercalate ((parts k).map " ".intercalate)}"
  IO.println (if bad == 0 then "ckpt: every part as at --no-opt" else s!"ckpt: {bad} circuits differ from --no-opt")
  return (if bad == 0 then 0 else 1)
