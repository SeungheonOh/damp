import DampBlaster.Spec

/-!
# Sequences of circuit calls

Threads ledger state across a list of circuit calls, analogous to `EvmBlaster/Trace.lean`.
Each call sees the ledger state produced by the previous successful call, while `world`'s
prover transcripts (`privInput`, `pubInput`) and hash oracle may vary per transaction
(with consistent hash functions when assumed).
-/

namespace DampBlaster

/-- Snapshot of a contract's on-chain ledger state between calls. -/
structure ChainState where
  cell : Nat → Nat → Nat
  mHas : Nat → Nat → Bool
  mVal : Nat → Nat → Nat → Nat
  mSize : Nat → Nat

namespace ChainState

def applyOverlay (st : ChainState) (ow : LedgerOverlay) (world : Query → Nat) : ChainState where
  cell s i :=
    if i = 0 then ow.cell world s
    else (ow.readCellAtoms world s (i + 1)).getD i (st.cell s i)
  mHas s k := ow.mapHas world s k
  mVal s k i :=
    if i = 0 then ow.mapVal world s k
    else (ow.readMapAtoms world s k (i + 1)).getD i (st.mVal s k i)
  mSize s := ow.mapSize world s

end ChainState

/-- Override `world`'s initial ledger queries with `st`, preserving hash and input queries. -/
def withLedger (world : Query → Nat) (st : ChainState) : Query → Nat
  | .cellAtom s i => st.cell s i
  | .mapHas s k => if st.mHas s k then 1 else 0
  | .mapAtom s k i => st.mVal s k i
  | .mapSize s => st.mSize s
  | q => world q

theorem withLedger_WF {world : Query → Nat} {st : ChainState} :
    World.WF world → World.WF (withLedger world st) := by
  intro hw q
  cases q with
  | cellAtom _ _ | mapHas _ _ | mapAtom _ _ _ | mapSize _ => trivial
  | thash xs => exact hw (.thash xs)
  | phashLo c xs => exact hw (.phashLo c xs)
  | phashHi c xs => exact hw (.phashHi c xs)
  | privInput i => exact hw (.privInput i)
  | pubInput i => exact hw (.pubInput i)
  | free r => exact hw (.free r)

/-- Run a sequence of circuit calls against `schema`, updating `st` on each `.success`. -/
def runCalls (schema : List FieldKind) (st : ChainState)
    (txs : List (ZkirCircuit × List Nat × (Query → Nat))) : ChainState :=
  match txs with
  | [] => st
  | (circ, inputs, world) :: rest =>
      let w := withLedger world st
      match execute schema circ inputs w with
      | .success ow _ => runCalls schema (ChainState.applyOverlay st ow w) rest
      | .fail | .unsupported => runCalls schema st rest

end DampBlaster
