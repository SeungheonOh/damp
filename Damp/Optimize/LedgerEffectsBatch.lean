/-
Group disjoint constant-slot effects set-inserts and batch consecutive same-slot
effects set-inserts inside `.ledger` statements (`--O3 --ledger-opt`, `Pass.SoundLedger`).

Inside a straight-line `.ledger` program (`noJumps ops = true`), immediately after a
prefix passing `mcheck false mboundary` followed by `.swap 0` (which places the weak,
fully cached `effects` map on top of the stack), peels a maximal sequence of
constant-slot effects set-insert atoms:
  `[.idx true true [slot], .push false key, .pushNull false, .ins true 2]`
groups atoms with equal constant slot `slotAV` together whenever intermediate atoms have
disjoint slot keys (`LedgerPeephole.disjointKey`), and batches each run of `m ≥ 2`
same-slot writes into:
  `idx true true [slot] ; (push false kᵢ ; pushNull false ; ins true 1)* ; push false kₘ ; pushNull false ; ins true 2`
eliminating redundant `idx true true [slot]` instructions and public inputs.
-/
import Damp.Optimize.LedgerMerge
import Damp.Optimize.LedgerPeephole
import Damp.Optimize.LedgerBatchPath

namespace Damp.IR
open Damp.Impact Damp.Ledger

namespace LedgerEffectsBatch

/-- One constant-slot effects set-insert atom `[idx true true [slot], push false key, pushNull false, ins true 2]`. -/
structure SetInsAtom where
  slot : Aligned Expr
  slotAV : AV
  key : Aligned Expr
  deriving Inhabited

/-- The 4 Impact instructions implementing one `SetInsAtom`. -/
def SetInsAtom.ops (a : SetInsAtom) : List (Op Expr) :=
  [.idx true true [a.slot], .push false a.key, .pushNull false, .ins true 2]

/-- Peel a maximal prefix of constant-slot effects set-insert atoms. -/
def peelSetIns : List (Op Expr) → List SetInsAtom × List (Op Expr)
  | .idx true true [slot] :: .push false key :: .pushNull false :: .ins true 2 :: rest =>
      if LedgerBatchPath.isConstKey slot then
        match constAV slot with
        | some av =>
            let (more, tail) := peelSetIns rest
            ({ slot, slotAV := av, key } :: more, tail)
        | none => ([], .idx true true [slot] :: .push false key :: .pushNull false :: .ins true 2 :: rest)
      else ([], .idx true true [slot] :: .push false key :: .pushNull false :: .ins true 2 :: rest)
  | ops => ([], ops)

/-- Bubble `a` rightwards in `acc` (leftwards in `acc` = reversed prefix) to sit
    immediately after the last atom sharing `a.slotAV`, crossing only disjoint slots. -/
def insertAfterSameRev (a : SetInsAtom) : List SetInsAtom → Option (List SetInsAtom)
  | [] => none
  | b :: rest =>
      if b.slotAV == a.slotAV then some (a :: b :: rest)
      else if LedgerPeephole.disjointKey a.slotAV b.slotAV then
        (insertAfterSameRev a rest).map (b :: ·)
      else none

/-- Accumulate grouped atoms in reverse order. -/
def groupAtomsRev (acc : List SetInsAtom) : List SetInsAtom → List SetInsAtom
  | [] => acc.reverse
  | a :: rest =>
      let acc' := (insertAfterSameRev a acc).getD (a :: acc)
      groupAtomsRev acc' rest

/-- Group same-slot atoms together while preserving relative order within each slot. -/
def groupAtoms (xs : List SetInsAtom) : List SetInsAtom :=
  groupAtomsRev [] xs

/-- Emit keys of a batched same-slot run after the leading `idx true true [slot]`. -/
def emitRunKeys : List (Aligned Expr) → List (Op Expr)
  | [] => []
  | [k] => [.push false k, .pushNull false, .ins true 2]
  | k :: ks => .push false k :: .pushNull false :: .ins true 1 :: emitRunKeys ks

/-- Take all leading atoms whose `slotAV` equals `av`. -/
def takeSameSlot (av : AV) : List SetInsAtom → List (Aligned Expr) × List SetInsAtom
  | [] => ([], [])
  | a :: rest =>
      if a.slotAV == av then
        let (ks, rem) := takeSameSlot av rest
        (a.key :: ks, rem)
      else ([], a :: rest)

/-- Emit grouped `SetInsAtom`s with consecutive same-slot runs batched under one `idx`. -/
def emitBatched : Nat → List SetInsAtom → List (Op Expr)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, a :: rest =>
      let (ks, rem) := takeSameSlot a.slotAV rest
      .idx true true [a.slot] :: emitRunKeys (a.key :: ks) ++ emitBatched fuel rem

/-- Scan straight-line `ops` for a `.swap 0` effects block after a `mboundary` prefix and batch it. -/
def scanOps (revPre : List (Op Expr)) : List (Op Expr) → List (Op Expr)
  | [] => revPre.reverse
  | .swap 0 :: rest =>
      let (atoms, after) := peelSetIns rest
      if 2 ≤ atoms.length && mcheck false mboundary (revPre.length + 1) revPre.reverse minit then
        let grouped := groupAtoms atoms
        let batched := emitBatched grouped.length grouped
        if batched.length < 4 * atoms.length then
          revPre.reverse ++ .swap 0 :: batched ++ after
        else
          scanOps (.swap 0 :: revPre) rest
      else
        scanOps (.swap 0 :: revPre) rest
  | op :: rest => scanOps (op :: revPre) rest

/-- Rewrite one `.ledger` program if it is straight-line and bounded. -/
def batchOps (ops : List (Op Expr)) : List (Op Expr) :=
  if ops.length ≤ 10000 && LedgerBatchPath.noJumps ops then
    scanOps [] ops
  else ops

/-- Rewrite one statement. -/
def batchStmt : Stmt → Stmt
  | .ledger g rs ops => .ledger g rs (batchOps ops)
  | s => s

end LedgerEffectsBatch

/-- Group disjoint effects set-inserts and batch repeated same-slot effects writes
    inside `.ledger` statements (`--O3 --ledger-opt`). -/
def Circuit.ledgerEffectsBatch (c : Circuit) : Circuit :=
  { c with body := (c.body.toList.map LedgerEffectsBatch.batchStmt).toArray }

end Damp.IR
