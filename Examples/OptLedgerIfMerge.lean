/-
Tests for `Circuit.ledgerIfMerge` (`Damp/Optimize/LedgerIfMerge.lean`).
-/
import Damp.Optimize.LedgerIfMerge
import Damp.IR.LedgerCheck

namespace Examples.OptLedgerIfMerge

open Damp.IR Damp.Impact

private def mk (ins : List Input) (outs : List Expr) (stmts : List Stmt) : Circuit where
  name := "t"
  args := []
  inputs := ins
  body := stmts.toArray
  result := .tuple []
  outputs := outs.map (·, .native)

private def bitGuard : List Stmt :=
  [ .constrain (.var 0) .bool
  , .bind 1 "ng" (.select (.var 0) (.const 0) (.const 1)) ]

private def alF (e : Expr) : Aligned Expr :=
  { align := [.field], vals := [e] }

/-- Complementary cell writes to differing slots/values merge into one unconditional ledger block. -/
def emptyReadIfCircuit : Circuit :=
  mk [{ name := "g", var := 0, range := none }, { name := "x", var := 2, range := none },
      { name := "y", var := 3, range := none }]
    []
    (bitGuard ++
      [ .ledger (.var 0) [] [.dup 2, .push false (alF (.const 0)), .push true (alF (.var 2)), .ins false 1, .pop]
      , .bind 4 "a" (.add (.var 2) (.const 1))
      , .ledger (.var 1) [] [.dup 2, .push false (alF (.const 1)), .push true (alF (.var 3)), .ins false 1, .pop]
      ])

#guard ((Circuit.ledgerIfMerge emptyReadIfCircuit).body.toList.filter Stmt.isLedger).length == 1
#guard (Circuit.ledgerIfMerge emptyReadIfCircuit).checkLedger.toBool == true

/-- Complementary guarded ledger reads separated by a matching-guard witness and local bind merge cleanly. -/
def readIfCircuit : Circuit :=
  mk [{ name := "g", var := 0, range := none }]
    [.var 3, .var 4]
    (bitGuard ++
      [ .ledger (.var 0) [2] [.dup 2, .idx false false [alF (.const 0)], .popeq false [.field] [.var 2], .pop]
      , .witness (.var 0) "userAux" [.const 7] [(5, none)] (.prim .field)
      , .bind 6 "b" (.add (.var 2) (.const 1))
      , .ledger (.var 1) [7] [.dup 2, .idx false false [alF (.const 1)], .popeq false [.field] [.var 7], .pop]
      , .bind 3 "o1" (.select (.var 0) (.var 6) (.const 0))
      , .bind 4 "o2" (.select (.var 0) (.const 0) (.var 7))
      ])

#guard ((Circuit.ledgerIfMerge readIfCircuit).body.toList.filter Stmt.isLedger).length == 1
#guard (Circuit.ledgerIfMerge readIfCircuit).checkLedger.toBool == true

/-- `popeq`-only complementary ledgers with 0 operand muxes merge (1 < `ops₁.length` fails only when `newMuxes ≥ ops₁.length`). -/
def readOnlyIfCircuit : Circuit :=
  mk [{ name := "g", var := 0, range := none }]
    [.var 2, .var 7]
    (bitGuard ++
      [ .ledger (.var 0) [2] [.popeq false [.field] [.var 2]]
      , .ledger (.var 1) [7] [.popeq false [.field] [.var 7]]
      ])

#guard ((Circuit.ledgerIfMerge readOnlyIfCircuit).body.toList.filter Stmt.isLedger).length == 1

/-- Single-op complementary ledgers needing an operand mux (`newMuxes ≥ ops₁.length`) stay unmerged. -/
def unprofitableReadIfCircuit : Circuit :=
  mk [{ name := "g", var := 0, range := none }, { name := "x", var := 2, range := none },
      { name := "y", var := 3, range := none }]
    []
    (bitGuard ++
      [ .ledger (.var 0) [] [.push false (alF (.var 2))]
      , .ledger (.var 1) [] [.push false (alF (.var 3))]
      ])

#guard ((Circuit.ledgerIfMerge unprofitableReadIfCircuit).body.toList.filter Stmt.isLedger).length == 2

/-- Right-commutation merges complementary ledger writes even when the second write uses a pure
    binding computed in `mid` between the two writes. -/
def rightCommuteIfCircuit : Circuit :=
  mk [{ name := "g", var := 0, range := none }, { name := "x", var := 2, range := none }]
    []
    (bitGuard ++
      [ .ledger (.var 1) [] [.dup 2, .push false (alF (.const 0)), .push true (alF (.var 2)), .ins false 1, .pop]
      , .bind 3 "y" (.add (.var 2) (.const 1))
      , .constrain (.add (.var 3) (.neg (.add (.var 2) (.const 1)))) .zero
      , .ledger (.var 0) [] [.dup 2, .push false (alF (.const 0)), .push true (alF (.var 3)), .ins false 1, .pop]
      ])

#guard match (Circuit.ledgerIfMerge rightCommuteIfCircuit).body.toList with
  | [ .constrain (.var 0) .bool
    , .bind 1 "ng" _
    , .bind 3 "y" _
    , .constrain _ .zero
    , .ledger (.const 1) [] _ ] => true
  | _ => false

#guard (Circuit.ledgerIfMerge rightCommuteIfCircuit).checkLedger.toBool == true

/-- Right-commutation skips past isolated witnesses and witnesses matching the second ledger's guard. -/
def rightCommuteWitnessIfCircuit : Circuit :=
  mk [{ name := "g", var := 0, range := none }, { name := "x", var := 2, range := none }]
    [.var 4]
    (bitGuard ++
      [ .ledger (.var 1) [] [.dup 2, .push false (alF (.const 0)), .push true (alF (.var 2)), .ins false 1, .pop]
      , .witness (.var 0) "local_set_board" [.var 2] [] (.tuple [])
      , .witness (.const 1) "ownPublicKey" [] [(4, none)] (.prim .field)
      , .bind 3 "y" (.add (.var 2) (.var 4))
      , .ledger (.var 0) [] [.dup 2, .push false (alF (.const 0)), .push true (alF (.var 3)), .ins false 1, .pop]
      ])

#guard ((Circuit.ledgerIfMerge rightCommuteWitnessIfCircuit).body.toList.filter Stmt.isLedger).length == 1
#guard match (Circuit.ledgerIfMerge rightCommuteWitnessIfCircuit).body.toList with
  | [ .constrain (.var 0) .bool
    , .bind 1 "ng" _
    , .witness (.var 0) "local_set_board" _ _ _
    , .witness (.const 1) "ownPublicKey" _ _ _
    , .bind 3 "y" _
    , .ledger (.const 1) [] _ ] => true
  | _ => false
#guard (Circuit.ledgerIfMerge rightCommuteWitnessIfCircuit).checkLedger.toBool == true

end Examples.OptLedgerIfMerge
