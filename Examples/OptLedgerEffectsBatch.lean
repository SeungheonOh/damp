/-
Tests for `Circuit.ledgerEffectsBatch` (`Damp/Optimize/LedgerEffectsBatch.lean`).
-/
import Damp.Optimize.LedgerEffectsBatch
import Damp.IR.LedgerCheck

namespace Examples.OptLedgerEffectsBatch

open Damp.IR Damp.Impact Damp.Ledger

private def mk (stmts : List Stmt) : Circuit where
  name := "t"
  args := []
  inputs := []
  body := stmts.toArray
  result := .tuple []
  outputs := []

private def alU8 (n : Int) : Aligned Expr :=
  { align := [.bytes 1], vals := [.const n] }

private def alK (n : Int) : Aligned Expr :=
  { align := [.bytes 32], vals := [.const n] }

private def setAtom (slot : Int) (key : Int) : List (Op Expr) :=
  [.idx true true [alU8 slot], .push false (alK key), .pushNull false, .ins true 2]

/-- Consecutive same-slot effects set-inserts batch to `ins true 1 ; ... ; ins true 2`. -/
def sameSlotCircuit : Circuit :=
  mk [ .ledger (.const 1) []
        (.swap 0 :: setAtom 1 10 ++ setAtom 1 20 ++ [.swap 0]) ]

#guard match (Circuit.ledgerEffectsBatch sameSlotCircuit).body.toList with
  | [ .ledger (.const 1) []
        [ .swap 0
        , .idx true true [s1], .push false k1, .pushNull false, .ins true 1
        , .push false k2, .pushNull false, .ins true 2
        , .swap 0 ] ] =>
      alignedSame s1 (alU8 1) && alignedSame k1 (alK 10) && alignedSame k2 (alK 20)
  | _ => false

/-- Interleaved disjoint-slot effects set-inserts group by slot and batch each run. -/
def interleavedSlotsCircuit : Circuit :=
  mk [ .ledger (.const 1) []
        (.swap 0 :: setAtom 0 11 ++ setAtom 2 21 ++ setAtom 0 12 ++ setAtom 2 22 ++ [.swap 0]) ]

#guard match (Circuit.ledgerEffectsBatch interleavedSlotsCircuit).body.toList with
  | [ .ledger (.const 1) []
        [ .swap 0
        , .idx true true [s0], .push false k01, .pushNull false, .ins true 1
        , .push false k02, .pushNull false, .ins true 2
        , .idx true true [s2], .push false k21, .pushNull false, .ins true 1
        , .push false k22, .pushNull false, .ins true 2
        , .swap 0 ] ] =>
      alignedSame s0 (alU8 0) && alignedSame s2 (alU8 2) &&
      alignedSame k01 (alK 11) && alignedSame k02 (alK 12) &&
      alignedSame k21 (alK 21) && alignedSame k22 (alK 22)
  | _ => false

/-- Preceded by state writes leaving `[st(strong), eff(dec,fc), ctx(fc)]` (`mboundary`),
    `swap 0` puts `eff` on top and batches its repeated slot inserts. -/
def withStatePrefixCircuit : Circuit :=
  mk [ .ledger (.const 1) []
        ([ .push false (alU8 0), .push true (alK 99), .ins false 1 ] ++
         [ .swap 0 ] ++ setAtom 1 5 ++ setAtom 1 6 ++ [ .swap 0 ]) ]

#guard match (Circuit.ledgerEffectsBatch withStatePrefixCircuit).body.toList with
  | [ .ledger (.const 1) [] ops ] => ops.length == 12
  | _ => false

#guard (Circuit.ledgerEffectsBatch sameSlotCircuit).checkLedger.toBool == true
#guard (Circuit.ledgerEffectsBatch interleavedSlotsCircuit).checkLedger.toBool == true
#guard (Circuit.ledgerEffectsBatch withStatePrefixCircuit).checkLedger.toBool == true

end Examples.OptLedgerEffectsBatch
