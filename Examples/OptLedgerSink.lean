import Damp
import Damp.Optimize.LedgerSink
import Damp.Ledger.Merkle

/-! Checks on `Circuit.ledgerSink`, run by the build. -/
namespace Examples.OptLedgerSink
open Damp Damp.IR Damp.Impact Damp.Ledger

private def c : Circuit where
  name := "t"
  args := []
  inputs := [{ name := "a", var := 0, range := none }]
  body := #[
    .bind 1 "x" (.add (.var 0) (.const 1)),
    .ledger (.const 1) [] [.idx false true [⟨[.bytes 1], [.const 2]⟩], .push true ⟨[.field], [.var 1]⟩, .ins true 1],
    .bind 2 "y" (.add (.var 0) (.const 2)),
    .ledger (.const 1) [] [.idx false true [⟨[.bytes 1], [.const 2]⟩], .push true ⟨[.field], [.var 2]⟩, .ins true 1]
  ]
  result := .tuple []
  outputs := []

#guard match c.ledgerSink.body.toList with
  | [.bind 1 .., .bind 2 .., .ledger .., .ledger ..] => true
  | _ => false

private def cAssertWitness : Circuit where
  name := "aw"
  args := []
  inputs := [{ name := "a", var := 0, range := none }]
  body := #[
    .ledger (.const 1) [] [
      .swap 0, .idx true true [⟨[.bytes 1], [.const 2]⟩],
      .push false ⟨[.bytes 32], [.const 0, .var 0]⟩, .pushNull false, .ins true 2, .swap 0
    ],
    .assert (.eq (.var 0) (.const 5)) "ok",
    .witness (.const 1) "createZswapOutput" [.var 0] [(1, none)] (.prim .field),
    .ledger (.const 1) [] [
      .swap 0, .idx true true [⟨[.bytes 1], [.const 1]⟩],
      .push false ⟨[.bytes 32], [.const 0, .var 1]⟩, .pushNull false, .ins true 2, .swap 0
    ]
  ]
  result := .tuple []
  outputs := []

#guard match cAssertWitness.ledgerSink.body.toList with
  | [.assert .., .witness .., .ledger _ [] _, .ledger _ [] _] => true
  | _ => false

-- Sink an effects-only ledger op past a state-read (`isNonEffects`) ledger op.
private def cEffOverNonEff : Circuit where
  name := "eon"
  args := []
  inputs := [{ name := "a", var := 0, range := none }]
  body := #[
    .ledger (.const 1) [] [
      .swap 0, .idx true true [⟨[.bytes 1], [.const 2]⟩],
      .push false ⟨[.bytes 32], [.const 0, .var 0]⟩, .pushNull false, .ins true 2, .swap 0
    ],
    .ledger (.const 1) [1] [
      .dup 0,
      .idx true false [⟨[.bytes 1], [.const 0]⟩],
      .popeq false [.field] [.var 1]
    ],
    .ledger (.const 1) [] [
      .swap 0, .idx true true [⟨[.bytes 1], [.const 1]⟩],
      .push false ⟨[.bytes 32], [.const 0, .var 0]⟩, .pushNull false, .ins true 2, .swap 0
    ]
  ]
  result := .tuple []
  outputs := []

#guard match cEffOverNonEff.ledgerSink.body.toList with
  | [.ledger _ [1] _, .ledger _ [] _, .ledger _ [] _] => true
  | _ => false

/-! ### Checkpoints

A `ckpt` is where Midnight may cut the call's transcript into its guaranteed and its
fallible part, so nothing that changes the contract state or the effects may move to
its other side. The VM model records the stack at every `ckpt`
(`LedgerState.ckpts`), `Pass.SoundLedger` compares that log, and `ledgerSink` treats
a program with a `ckpt` neither as effects-only nor as leaving the effects alone
(`noCkpt` in `effectsSlots` and `isNonEffects`). -/

/-- The claim of a coin commitment (an effects-only statement). -/
private def claim : Stmt :=
  .ledger (.const 1) [] [
    .swap 0, .idx true true [⟨[.bytes 1], [.const 2]⟩],
    .push false ⟨[.bytes 32], [.const 0, .var 0]⟩, .pushNull false, .ins true 2, .swap 0]
/-- `Kernel.checkpoint`. -/
private def ckpt : Stmt := .ledger (.const 1) [] [.ckpt]
/-- A cell write (it leaves the effects alone). -/
private def write (v : Int) : Stmt :=
  .ledger (.const 1) [] [.push false ⟨[.bytes 1], [.const 1]⟩, .push true ⟨[.field], [.const v]⟩, .ins false 1]

private def mk (body : List Stmt) : Circuit where
  name := "k"
  args := []
  inputs := [{ name := "a", var := 0, range := none }]
  body := body.toArray
  result := .tuple []
  outputs := []

/-- The first instruction of each ledger statement: `s` a claim, `k` a checkpoint, `w` a write. -/
private def shape (c : Circuit) : String :=
  String.ofList (c.body.toList.map fun
    | .ledger _ _ (.swap 0 :: _) => 's'
    | .ledger _ _ (.ckpt :: _) => 'k'
    | .ledger _ _ (.push .. :: _) => 'w'
    | _ => '?')

-- without a checkpoint the claim sinks below the write
#guard shape (mk [claim, write 1]).ledgerSink == "ws"
-- a claim written before a checkpoint stays before it (in the guaranteed part, not the fallible one)
#guard shape (mk [claim, ckpt, write 1]).ledgerSink == "skw"
-- and one written after it stays after it; it still sinks within its own part
#guard shape (mk [write 1, ckpt, claim, write 2]).ledgerSink == "wkws"
-- a checkpoint in the same request as the write (after a merge) is the same barrier
#guard shape (mk [claim, .ledger (.const 1) [] [.ckpt, .push false ⟨[.bytes 1], [.const 1]⟩,
  .push true ⟨[.field], [.const 1]⟩, .ins false 1]]).ledgerSink == "sk"
-- the analyses themselves: a program with a `ckpt` is neither effects-only nor effects-free
#guard LedgerSink.isNonEffects [.push false ⟨[.bytes 1], [.const 1]⟩, .push true ⟨[.field], [.const 1]⟩, .ins false 1]
#guard !LedgerSink.isNonEffects [.ckpt]
#guard !LedgerSink.isNonEffects [.ckpt, .push false ⟨[.bytes 1], [.const 1]⟩, .push true ⟨[.field], [.const 1]⟩, .ins false 1]
#guard !LedgerSink.isEffectsOnly [.ckpt, .swap 0, .idx true true [⟨[.bytes 1], [.const 2]⟩],
  .push false ⟨[.bytes 32], [.const 0, .var 0]⟩, .pushNull false, .ins true 2, .swap 0]
-- even one no run reaches
#guard !LedgerSink.isNonEffects [.jmp 1, .ckpt]

/-! The model sees where a checkpoint stands: the runs below leave the same contract state and
the same effects whether the claim is before or after the checkpoint, and another log. -/

private def σ₀ : LedgerState where
  context := .array [.cell ⟨[.bytes 32], [12345]⟩, .null, .cell (AV.ofU64 7)]
  effects := .array (List.replicate 9 (.map []))
  state := .array [.null, .cell ⟨[.field], [3]⟩]

private def noWitness : String → List Fr → Unit → Option (List Fr × Unit) := fun _ _ _ => none

private def ran (c : Circuit) : Option LedgerState :=
  (Exec.run Crypto.prims (oracles merkleHooks (Exec.liftWitness noWitness)) c [Fr.ofNat 5] () σ₀).map (·.ledger)
/-- The contract state and the effects a run leaves. -/
private def final (c : Circuit) : String := reprStr ((ran c).map fun l => (l.state, l.effects))
/-- The checkpoint log a run leaves: at each `ckpt`, the contract state and the effects there. -/
private def log (c : Circuit) : String :=
  reprStr ((ran c).map fun l => l.ckpts.map fun st => st.take 2)

#guard final (mk [claim, ckpt, write 1]) != "none"
-- the claim on the other side of the checkpoint: nothing a completed call leaves tells, but the log
#guard final (mk [claim, ckpt, write 1]) == final (mk [ckpt, write 1, claim])
#guard log (mk [claim, ckpt, write 1]) != log (mk [ckpt, write 1, claim])
-- a write before the checkpoint that one after it overwrites: the same end, another log without it
#guard final (mk [write 1, ckpt, write 2]) == final (mk [ckpt, write 2])
#guard log (mk [write 1, ckpt, write 2]) != log (mk [ckpt, write 2])
-- how many checkpoints: one, none, two
#guard ((ran (mk [write 1, ckpt, write 2])).map (·.ckpts.length)) == some 1
#guard ((ran (mk [write 1, write 2])).map (·.ckpts.length)) == some 0
#guard ((ran (mk [ckpt, write 1, ckpt])).map (·.ckpts.length)) == some 2
-- what a checkpoint records: the contract state (strong), the effects and the call context there
#guard reprStr ((ran (mk [write 1, ckpt, write 2])).map (·.ckpts)) ==
  reprStr (some [[((.array [.null, .cell ⟨[.field], [1]⟩] : SV), true), (σ₀.effects, false), (σ₀.context, false)]])
-- the pass keeps the log (and everything else) on each of these
private def all (c : Circuit) : String :=
  reprStr ((ran c).map fun l => (l.state, l.effects, l.context, l.ckpts))
private def same (c : Circuit) : Bool := all c == all c.ledgerSink
#guard same (mk [claim, ckpt, write 1])
#guard same (mk [write 1, ckpt, claim, write 2])
#guard same (mk [claim, write 1])

/-! A call that fails: the checkpoint log it reaches (`Exec.runCkpts`, `Pass.CkptsSameLedger`;
audit 3, N4). `ledgerSink` moves a ledger statement that records a checkpoint below a statement
that asks no witness (here a requirement; also an isolated witness such as a cross-contract call),
so a requirement that fails after the checkpoint fails before it once optimized: the pass is not
`Pass.CkptsSameLedger`. A requirement is checked in the circuit, not on chain: a call that fails
one sends no transaction, so nothing on chain sees the move. The pass keeps `Pass.SoundLedger` and
`Pass.AsksSameLedger`. -/
private def reached (c : Circuit) (a : Nat) : Nat :=
  (Exec.runCkpts Crypto.prims merkleHooks (Exec.liftWitness noWitness) c [Fr.ofNat a] () σ₀).length
private def reqAfter : Circuit := mk [write 1, ckpt, .assert (.eq (.var 0) (.const 0)) "a must be 0"]
#guard shape reqAfter.ledgerSink == "?wk"
-- the requirement holds: one checkpoint either way
#guard reached reqAfter 0 == 1 && reached reqAfter.ledgerSink 0 == 1
-- it fails: after the checkpoint in the original, before it once optimized
#guard reached reqAfter 5 == 1 && reached reqAfter.ledgerSink 5 == 0

end Examples.OptLedgerSink
