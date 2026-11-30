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

/-! The auditor's programs (third audit, F3-1..F3-4): a ledger statement the
ledger refuses, or a check that fails, before a user's witness or a
cross-contract call, which `--O3 --ledger-opt` used to move past the question. -/

namespace FailCalls.Callee
ledger
  total : Cell Field
/-- The callee of the cross-contract calls below: its runs are the questions. -/
circuit addTo (x : Field) : Field := do
  total.write (disclose ((← total.read) + x))
  total.read
contract fail_callee
end FailCalls.Callee

namespace FailCalls.Via
interface Adder where
  addTo (x : Field) : Field
ledger
  hops : Counter
  last : Cell Field
  total : Cell Field
witness peek (x : Field) : Field
/-- F3-1: a decrement the ledger refuses at 0, then a cross-contract call. -/
circuit via (a : Adder) (x : Field) : Field := do
  hops.decrement 1
  (disclose a).addTo (disclose x)
/-- The same decrement under a guard. -/
circuit viaIf (b : Boolean) (a : Adder) (x : Field) : Field := do
  if% disclose b then hops.decrement 1
  (disclose a).addTo (disclose x)
/-- A decrement, a requirement that holds, then the call (`ledgerSink` moves the
    decrement past the requirement, not past the call). -/
circuit viaReq (a : Adder) (x : Field) : Field := do
  hops.decrement 1
  require (disclose (x ==. (3 : Field))) "x must be 3"
  (disclose a).addTo (disclose x)
/-- A failing checked cast, then the call. -/
circuit viaCast (a : Adder) (x : Field) : Field := do
  const u ← x.toUint 255
  last.write (disclose u.toField)
  (disclose a).addTo (disclose x)
/-- A failing requirement, then the call. -/
circuit viaRequire (a : Adder) (x : Field) : Field := do
  require (disclose (x ==. (0 : Field))) "x must be zero"
  (disclose a).addTo (disclose x)
/-- A cell write, the call, a decrement (`ledgerMerge` moves the decrement up,
    which fails earlier and asks less), a write the dead-store pass may drop. -/
circuit viaMerge (a : Adder) (x : Field) : Field := do
  total.write 1
  const r ← (disclose a).addTo (disclose x)
  hops.decrement 1
  total.write 2
  return r
/-- A write, the call, a write of the same cell (`ledgerDeadStore` would drop the
    first across the call). -/
circuit viaStore (a : Adder) (x : Field) : Field := do
  last.write 5
  const r ← (disclose a).addTo (disclose x)
  last.write 6
  hops.decrement 1
  return r
/-- F3-1 with a user witness. -/
circuit usr (x : Field) : Field := do
  hops.decrement 1
  const y ← peek x
  last.write (disclose y)
  return disclose y
/-- The same under a guard, and a requirement between. -/
circuit usrIf (b : Boolean) (x : Field) : Field := do
  if% disclose b then hops.decrement 1
  require (disclose (x ==. (3 : Field))) "x must be 3"
  const y ← peek x
  last.write (disclose y)
  return disclose y
/-- Complementary decrements around a user witness (`ledgerIfMerge`,
    `ledgerCompMerge`). -/
circuit both (b : Boolean) (x : Field) : Field := do
  if% disclose b then hops.decrement 1
  const y ← peek x
  if% disclose (!.b) then hops.decrement 1
  last.write (disclose y)
  return disclose y
/-- Two reads of a cell, a refused decrement, a user witness (`ledgerQueryReuse`,
    `ledgerReuse`, `ledgerDupRead`). -/
circuit reads (x : Field) : Field := do
  const t1 ← total.read
  const t2 ← total.read
  hops.decrement 1
  const y ← peek (disclose (t1 + t2 + x))
  last.write (disclose y)
  return disclose y
/-- Complementary calls of the callee with a refused decrement between
    (`witnessIfMergeLedger` may move the second call up only past statements
    that certainly succeed where the first guard is 0, `midSafe`). -/
circuit pick (b : Boolean) (a : Adder) (x : Field) : Field := do
  const nb := disclose (!.b)
  const r ← if% disclose b then (disclose a).addTo (disclose x) else pure 0
  hops.decrement 1
  const s ← if% nb then (disclose a).addTo (disclose x) else pure 0
  return r + s
contract fail_via
end FailCalls.Via

namespace FailCalls.IL2
ledger
  c : Cell (Bytes 32)
  d : Cell (Bytes 32)
  n : Cell Field
witness wA (x : Field) : Uint 255
witness wB (x : Field) : Uint 255
/-- F3-2: complementary branches with a hash each; the first also compares an
    unchecked value (an expression that fails on 1000 whatever the branch). -/
circuit h1 (b : Boolean) (x : Field) : Unit := do
  if% disclose b then do
    const y ← wA x
    c.write (disclose (persistentHash #v[y]))
    const u := Field.unsafeToUint x 255
    const v := u <. 10
    n.write (disclose (if v then (1 : Field) else 0))
  else do
    const z ← wB x
    d.write (disclose (persistentHash #v[z]))
/-- F3-2: the negated guard named first, a requirement between the two branches. -/
circuit h2 (b : Boolean) (x : Field) : Unit := do
  const nb := disclose (!.b)
  if% disclose b then do
    const y ← wA x
    c.write (disclose (persistentHash #v[y]))
  require (disclose (x ==. (0 : Field))) "x must be zero"
  if% nb then do
    const z ← wB x
    d.write (disclose (persistentHash #v[z]))
/-- F3-2: the same with the requirement on a second argument. -/
circuit h3 (b : Boolean) (x k : Field) : Unit := do
  const nb := disclose (!.b)
  if% disclose b then do
    const y ← wA x
    c.write (disclose (persistentHash #v[y]))
  require (disclose (k ==. (0 : Field))) "k must be zero"
  if% nb then do
    const z ← wB x
    d.write (disclose (persistentHash #v[z]))
/-- Complementary branches where nothing can fail: `ledgerInterleave` still
    interleaves them. -/
circuit ok (b : Boolean) (x : Field) : Unit := do
  if% disclose b then do
    const y ← wA x
    c.write (disclose (persistentHash #v[y]))
  else do
    const z ← wB x
    d.write (disclose (persistentHash #v[z]))
contract fail_il2
end FailCalls.IL2

namespace FailCalls.IL3
ledger
  c : Cell (Bytes 32)
  d : Cell (Bytes 32)
  e : Cell (Bytes 32)
witness wA (x : Field) : Uint 255
witness wB (x : Field) : Uint 255
witness wC (x : Field) : Uint 255
/-- Complementary branches with a hash each; the first hashes the difference of
    two results of its witnesses, which a branch holds masked by its guard
    (`select g (y - y2) 0`). Where the branch is not taken the results are 0,
    so is either branch of the mask, and the hash of 0 has a value:
    `ledgerInterleave` interleaves them. -/
circuit sub (b : Boolean) (x : Field) : Unit := do
  if% disclose b then do
    const y ← wA x
    const y2 ← wC x
    const u ← y.sub y2
    c.write (disclose (persistentHash #v[u]))
  else do
    const z ← wB x
    d.write (disclose (persistentHash #v[z]))
/-- The same with a hash before the difference: the difference and its hash
    stand after the second branch's witness once interleaved. -/
circuit subTwo (b : Boolean) (x : Field) : Unit := do
  if% disclose b then do
    const y ← wA x
    c.write (disclose (persistentHash #v[y]))
    const y2 ← wC x
    const u ← y.sub y2
    e.write (disclose (persistentHash #v[u]))
  else do
    const z ← wB x
    d.write (disclose (persistentHash #v[z]))
/-- A conditional on another condition, both branches 0 where the first branch
    is not taken (a result, and the masked difference): still interleaved. -/
circuit either (b : Boolean) (x : Field) : Unit := do
  if% disclose b then do
    const y ← wA x
    const y2 ← wC x
    const u ← y.sub y2
    const v := if y ==. y2 then y else u
    c.write (disclose (persistentHash #v[v]))
  else do
    const z ← wB x
    d.write (disclose (persistentHash #v[z]))
/-- Near miss: one branch of the conditional is the argument, unchecked. Where
    the first branch is not taken the results are equal (both 0), the
    conditional is the argument, and the hash fails on 1000 before the second
    branch's witness is asked: not interleaved. -/
circuit mix (b : Boolean) (x : Field) : Unit := do
  if% disclose b then do
    const y ← wA x
    const y2 ← wC x
    const u ← y.sub y2
    const t := Field.unsafeToUint x 255
    const v := if y ==. y2 then t else u
    c.write (disclose (persistentHash #v[v]))
  else do
    const z ← wB x
    d.write (disclose (persistentHash #v[z]))
/-- Near miss: the shape of the mask, on the branch's own guard, with the
    unchecked argument where the mask has 0: not interleaved. -/
circuit alt (b : Boolean) (x : Field) : Unit := do
  if% disclose b then do
    const y ← wA x
    const y2 ← wC x
    const u ← y.sub y2
    const t := Field.unsafeToUint x 255
    const v := if b then u else t
    c.write (disclose (persistentHash #v[v]))
  else do
    const z ← wB x
    d.write (disclose (persistentHash #v[z]))
contract fail_il3
end FailCalls.IL3

namespace FailCalls.Mint
ledger
  last : Cell Field
  hops : Counter
witness peek (x : Field) : Field
/-- F3-3: two mints of one token type (the ledger refuses the second when the
    sum passes 2^64), then a user witness. -/
circuit m (a : Uint64) (x : Field) : Field := do
  Kernel.mintShielded (Bytes.pad 32 "f3:dom") (disclose a)
  Kernel.mintShielded (Bytes.pad 32 "f3:dom") (disclose a)
  const y ← peek x
  last.write (disclose y)
  return disclose y
/-- F3-4: a guarded decrement and a requirement of the guard. -/
circuit bw (b : Boolean) : Unit := do
  if% disclose b then hops.decrement 1
  require (disclose b) "b must hold"
/-- A decrement, a requirement, a user witness. -/
circuit dr (x : Field) : Field := do
  hops.decrement 1
  require (disclose (x ==. (0 : Field))) "x must be zero"
  const y ← peek x
  last.write (disclose y)
  return disclose y
contract fail_mint
end FailCalls.Mint

/-! Programs aimed at the other ledger passes, each with a statement that
fails (a refused decrement, a failing requirement) next to what the pass
rewrites and before a user's witness. -/

namespace FailCalls.More
ledger
  hops : Counter
  cnt : Counter
  total : Cell Field
  last : Cell Field
  m : Map Field Field
  mc : Map Field Counter
witness peek (x : Field) : Field
/-- A reset and an increment of one counter (`ledgerNormPushCell`,
    `ledgerIntraDeadStore`), a refused decrement, a user witness. -/
circuit reset (x : Field) : Field := do
  cnt.resetToDefault
  cnt.increment 1
  hops.decrement 1
  const y ← peek x
  last.write (disclose y)
  return disclose y
/-- A write overwritten after a requirement (`ledgerDeadStore`), then a user witness. -/
circuit store (x : Field) : Field := do
  total.write 0
  require (disclose (x ==. (3 : Field))) "x must be 3"
  total.write (disclose x)
  const y ← peek x
  last.write (disclose y)
  return disclose y
/-- Two inserts into one map (`ledgerBatchPath`), a lookup (`ledgerIdxFuse`), a
    refused decrement, a user witness. -/
circuit maps (x : Field) : Field := do
  m.insert 1 (disclose x)
  m.insert 2 (disclose x)
  const v ← m.lookup 1
  hops.decrement 1
  const y ← peek (disclose v)
  last.write (disclose y)
  return disclose y
/-- A counter of a map incremented under complementary guards
    (`ledgerCompMerge`), a requirement, a user witness. -/
circuit comp (b : Boolean) (x : Field) : Field := do
  if% disclose b then cnt.increment 1
  if% disclose (!.b) then cnt.increment 1
  require (disclose (x ==. (3 : Field))) "x must be 3"
  const y ← peek x
  last.write (disclose y)
  return disclose y
/-- A write under a guard that is never 1 (`deadZeroLedger`), a refused
    decrement, a user witness. -/
circuit never (b : Boolean) (x : Field) : Field := do
  if% disclose b &&. disclose (!.b) then total.write 1
  hops.decrement 1
  const y ← peek x
  last.write (disclose y)
  return disclose y
/-- A read of the call context after a user witness (`ledgerHoist` moves it up
    to the earlier ledger statement), a refused decrement. -/
circuit self (x : Field) : Field := do
  total.write 1
  const y ← peek x
  const me ← Kernel.self
  hops.decrement 1
  last.write (disclose y)
  return disclose (if me ==. me then y else 0)
/-- Two reads of one map entry in one statement (`ledgerDupRead`), a refused
    decrement, a user witness. -/
circuit dup (x : Field) : Field := do
  const a ← m.lookup 1
  const b ← m.lookup 1
  hops.decrement 1
  const y ← peek (disclose (a + b + x))
  last.write (disclose y)
  return disclose y
/-- A counter in a map incremented twice (`ledgerEffectsBatch`, `ledgerPeephole`),
    a requirement, a user witness. -/
circuit mapc (x : Field) : Field := do
  (← mc.lookup 1).increment 1
  (← mc.lookup 2).increment 1
  require (disclose (x ==. (3 : Field))) "x must be 3"
  const y ← peek x
  last.write (disclose y)
  return disclose y
/-- Mints of two kinds, adjacent effects-only statements of disjoint slots
    (`ledgerEffectsMerge`); the shielded mint is refused past 2^64; then a
    user witness. -/
circuit mints (a : Uint64) (x : Field) : Field := do
  Kernel.mintUnshielded (Bytes.pad 32 "f3:u") (disclose a)
  Kernel.mintShielded (Bytes.pad 32 "f3:s") (disclose a)
  Kernel.mintShielded (Bytes.pad 32 "f3:s") (disclose a)
  const y ← peek x
  last.write (disclose y)
  return disclose y
/-- Two claims of received coins (set inserts into one effects slot,
    `ledgerEffectsBatch`), a refused decrement, a user witness. -/
circuit claims (x : Field) : Field := do
  Kernel.claimZswapCoinReceive (Bytes.pad 32 "f3:c1")
  Kernel.claimZswapCoinReceive (Bytes.pad 32 "f3:c2")
  hops.decrement 1
  const y ← peek x
  last.write (disclose y)
  return disclose y
contract fail_more
end FailCalls.More

open Damp.IR in
def levels : List (String × OptLevel × Bool) :=
  [("noopt", .none, false), ("default", .default, false), ("o2", .full, false), ("o3", .max, false),
   ("lo", .default, true), ("o2lo", .full, true), ("o3lo", .max, true)]

def contracts : List Contract :=
  [FailCalls.Asked.contract, FailCalls.Msg.contract, FailCalls.Callee.contract, FailCalls.Via.contract,
   FailCalls.IL2.contract, FailCalls.IL3.contract, FailCalls.Mint.contract, FailCalls.More.contract]

open Damp.IR in
/-- The passes of `ledgerMaxPasses`, by name, in order. -/
def ledgerMaxNames : List String :=
  ["ledgerNormPushCell", "ledgerQueryReuse", "ledgerReuseMax", "witnessIfMergeLedger", "ledgerInterleave",
   "optimizeMax", "ledgerQueryReuse", "deadZeroLedger", "ledgerReuseMax", "simplify", "ledgerDeadStore",
   "ledgerSink", "ledgerEffectsMerge", "ledgerHoist", "ledgerMerge", "ledgerEffectsMerge", "ledgerCompMerge",
   "witnessIfMergeLedger", "ledgerIfMerge", "ledgerSink", "ledgerMerge", "ledgerEffectsMerge", "ledgerPeephole",
   "ledgerEffectsBatch", "ledgerIntraDeadStore", "ledgerBatchPath", "ledgerDupRead", "ledgerPeephole",
   "ledgerIdxFuse", "witnessIfMergeLedger", "optimizeMax", "simpGuardedEq", "simplify"]

open Damp.IR in
/-- For each pass of `ledgerMaxPasses`, the circuits of `contracts` on which it
    changes something at `--O3 --ledger-opt` (the pass applied where the
    pipeline applies it). -/
def coverage : List (String × List String) := Id.run do
  let mut hits : Array (List String) := Array.replicate ledgerMaxPasses.length []
  for k in contracts do
    for c in k.allCircuits do
      let mut cur := OptLevel.max.pass c
      for i in [0:ledgerMaxPasses.length] do
        let next := ledgerMaxPasses[i]! cur
        if (Export.circuit next).compress != (Export.circuit cur).compress then
          hits := hits.set! i (hits[i]! ++ [s!"{k.name}.{c.name}"])
        cur := next
  return ledgerMaxNames.zip hits.toList

/-- Passes of `ledgerMaxPasses` that no program here makes change anything, and
    why: none of them moves a statement past another, and no benchmark circuit
    exercises them at `--O3 --ledger-opt` either.
    * `witnessIfMergeLedger`: `optimizeMax` has already merged, before the ledger
      passes run, every pair of calls it could merge (with the same `midSafe`
      condition); `fail_via.pick` is the case it refuses.
    * `deadZeroLedger`, `simplify`, `simpGuardedEq`: clean-ups whose surface
      patterns `optimizeMax` removes first.
    * `ledgerDupRead`: `ledgerQueryReuse` removes a repeated read first. -/
def notExercised : List String :=
  ["witnessIfMergeLedger", "deadZeroLedger", "simplify", "simpGuardedEq", "ledgerDupRead"]

/-- The circuits `ledgerInterleave` changes, all of them: those whose first
    block certainly succeeds where its guard is 0
    (`LedgerInterleave.blockSafe`). The others with complementary hashing
    blocks, `fail_il2.h1`, `h2`, `h3` and the near misses `fail_il3.mix` and
    `alt`, have a statement that can fail there and must be left alone. -/
def interleaved : List String :=
  ["fail_il2.ok", "fail_il3.sub", "fail_il3.subTwo", "fail_il3.either"]

def main (args : List String) : IO UInt32 := do
  if ledgerMaxNames.length != Damp.IR.ledgerMaxPasses.length then
    IO.eprintln "ledgerMaxNames is out of date"; return 1
  -- every pass of `ledgerMaxPasses` changes some circuit here
  let cov := coverage
  if args.contains "--coverage" then
    for (n, cs) in cov do IO.println s!"{n}: {cs}"
  let got := (cov.filter (·.1 == "ledgerInterleave")).flatMap (·.2)
  if got != interleaved then
    IO.eprintln s!"ledgerInterleave changes {got}, expected {interleaved}"; return 1
  -- a pass that runs at several places is exercised if it changes something at one of them
  let missing := (ledgerMaxNames.eraseDups.filter fun n =>
    !notExercised.contains n && cov.all fun (m, cs) => m != n || cs.isEmpty)
  if !missing.isEmpty then
    IO.eprintln s!"no circuit of test/FailCalls.lean exercises {missing}"; return 1
  let out := System.FilePath.mk (args.headD "build")
  for c in contracts do
    for (name, lvl, lo) in levels do
      match c.buildCore lvl lo with
      | .ok (shipped, srcs) => shipped.writeFiles (out / name / c.name) srcs
      | .error e => IO.eprintln s!"{c.name} {name}: {e}"; return 1
  return 0
