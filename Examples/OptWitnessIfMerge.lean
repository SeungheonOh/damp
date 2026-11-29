import Damp
import Damp.Optimize.WitnessIfMerge

namespace Examples.OptWitnessIfMerge
open Damp.IR

private def mkC (name : String) (ins : List Input) (stmts : List Stmt) (outs : List Expr) : Circuit :=
  { name, args := [], inputs := ins, body := stmts.toArray, result := .tuple [], outputs := outs.map (·, .native) }

/- Complementary guarded `.witness` calls of the same name/shape merge into one
   unconditional `.witness (.const 1)` call with multiplexed result bindings. -/
private def witMergeCircuit : Circuit :=
  mkC "witMerge"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none },
     { name := "y", var := 2, range := none }]
    [ .constrain (.var 0) .bool
    , .bind 3 "nb" (.select (.var 0) (.const 0) (.const 1))
    , .witness (.var 0) "oracle_w" [.var 1, .const 7] [(4, none), (5, some .bool)] (.tuple [.prim .field, .prim .bool])
    , .assert (.const 1) "ok"
    , .witness (.var 3) "oracle_w" [.var 2, .const 7] [(6, none), (7, some .bool)] (.tuple [.prim .field, .prim .bool]) ]
    [ .select (.var 0) (.var 4) (.var 6), .select (.var 0) (.var 5) (.var 7) ]

#guard match witMergeCircuit.witnessIfMerge.body.toList with
  | [ .constrain (.var 0) .bool
    , .bind 3 "nb" _
    , .witness (.const 1) "oracle_w" [.select (.var 0) (.var 1) (.var 2), .const 7] [(8, none), (9, some .bool)] _
    , .bind 4 _ (.select (.var 0) (.var 8) (.const 0))
    , .bind 5 _ (.select (.var 0) (.var 9) (.const 0))
    , .bind 6 _ (.select (.var 0) (.const 0) (.var 8))
    , .bind 7 _ (.select (.var 0) (.const 0) (.var 9))
    , .assert (.const 1) "ok" ] => true
  | _ => false

#guard witMergeCircuit.witnessIfMerge.checkLedger.toBool

/- Check observable agreement on `Circuit.run` in both guard polarities. -/
#guard
  let opt := witMergeCircuit.witnessIfMerge
  (opt.run Damp.Crypto.prims [1, 10, 20] [42, 1] [] |>.map Damp.Zkir.Outcome.observable) ==
    (witMergeCircuit.run Damp.Crypto.prims [1, 10, 20] [42, 1] [] |>.map Damp.Zkir.Outcome.observable)

#guard
  let opt := witMergeCircuit.witnessIfMerge
  (opt.run Damp.Crypto.prims [0, 10, 20] [99, 0] [] |>.map Damp.Zkir.Outcome.observable) ==
    (witMergeCircuit.run Damp.Crypto.prims [0, 10, 20] [99, 0] [] |>.map Damp.Zkir.Outcome.observable)

/- When too many args differ (`countMuxExprs ≥ outs.length`), `witnessIfMerge` does not merge. -/
private def witSkipCostCircuit : Circuit :=
  mkC "witSkipCost"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none },
     { name := "y", var := 2, range := none }]
    [ .constrain (.var 0) .bool
    , .bind 3 "nb" (.select (.var 0) (.const 0) (.const 1))
    , .witness (.var 0) "oracle_w" [.var 1] [(4, none)] (.prim .field)
    , .witness (.var 3) "oracle_w" [.var 2] [(5, none)] (.prim .field) ]
    [ .var 4 ]

#guard match witSkipCostCircuit.witnessIfMerge.body.toList with
  | [ .constrain (.var 0) .bool
    , .bind 3 "nb" _
    , .witness (.var 0) "oracle_w" [.var 1] [(4, none)] _
    , .witness (.var 3) "oracle_w" [.var 2] [(5, none)] _ ] => true
  | _ => false

/- Commutes past a conjunction-guarded ledger statement (`v = select flag 0 g₁`). -/
private def witConjGuardCircuit : Circuit :=
  mkC "witConjGuard"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none },
     { name := "y", var := 2, range := none }]
    [ .constrain (.var 0) .bool
    , .bind 3 "nb" (.select (.var 0) (.const 0) (.const 1))
    , .witness (.var 0) "oracle_w" [.var 1, .const 7] [(4, none), (5, none)] (.tuple [.prim .field, .prim .field])
    , .bind 6 "c" (.select (.eq (.var 1) (.const 0)) (.const 0) (.var 0))
    , .ledger (.var 6) [] []
    , .witness (.var 3) "oracle_w" [.var 2, .const 7] [(7, none), (8, none)] (.tuple [.prim .field, .prim .field]) ]
    [ .var 4 ]

#guard match witConjGuardCircuit.witnessIfMerge.body.toList with
  | [ .constrain (.var 0) .bool
    , .bind 3 "nb" _
    , .witness (.const 1) "oracle_w" [.select (.var 0) (.var 1) (.var 2), .const 7] [(9, none), (10, none)] _
    , .bind 4 _ _
    , .bind 5 _ _
    , .bind 7 _ _
    , .bind 8 _ _
    , .bind 6 "c" _
    , .ledger (.var 6) [] [] ] => true
  | _ => false

/- Zero-output complementary witnesses merge iff their arguments are identical. -/
private def witZeroOutSameCircuit : Circuit :=
  mkC "witZeroOutSame"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none }]
    [ .constrain (.var 0) .bool
    , .bind 2 "nb" (.select (.var 0) (.const 0) (.const 1))
    , .witness (.var 0) "effect_w" [.var 1] [] (.tuple [])
    , .witness (.var 2) "effect_w" [.var 1] [] (.tuple []) ]
    [ .var 1 ]

#guard match witZeroOutSameCircuit.witnessIfMerge.body.toList with
  | [ .constrain (.var 0) .bool
    , .bind 2 "nb" _
    , .witness (.const 1) "effect_w" [.var 1] [] (.tuple []) ] => true
  | _ => false

private def witZeroOutDiffCircuit : Circuit :=
  mkC "witZeroOutDiff"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none },
     { name := "y", var := 2, range := none }]
    [ .constrain (.var 0) .bool
    , .bind 3 "nb" (.select (.var 0) (.const 0) (.const 1))
    , .witness (.var 0) "effect_w" [.var 1] [] (.tuple [])
    , .witness (.var 3) "effect_w" [.var 2] [] (.tuple []) ]
    [ .var 1 ]

#guard match witZeroOutDiffCircuit.witnessIfMerge.body.toList with
  | [ .constrain (.var 0) .bool
    , .bind 3 "nb" _
    , .witness (.var 0) "effect_w" [.var 1] [] (.tuple [])
    , .witness (.var 3) "effect_w" [.var 2] [] (.tuple []) ] => true
  | _ => false

/- In ledger mode, an isolated witness (`ownPublicKey`) commutes past an active `.ledger` op,
   while `witnessIfMerge` leaves them separate. -/
private def witLedgerIsoCircuit : Circuit :=
  mkC "witLedgerIso"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none },
     { name := "y", var := 2, range := none }]
    [ .constrain (.var 0) .bool
    , .bind 3 "nb" (.select (.var 0) (.const 0) (.const 1))
    , .witness (.var 0) "ownPublicKey" [.var 1, .const 7] [(4, none), (5, none)] (.tuple [.prim .field, .prim .field])
    , .ledger (.const 1) [] [.addi (.var 1)]
    , .witness (.var 3) "ownPublicKey" [.var 2, .const 7] [(6, none), (7, none)] (.tuple [.prim .field, .prim .field]) ]
    [ .var 4 ]

#guard witLedgerIsoCircuit.witnessIfMerge.body.size == 5
#guard match witLedgerIsoCircuit.witnessIfMergeLedger.body.toList with
  | [ .constrain (.var 0) .bool
    , .bind 3 "nb" _
    , .witness (.const 1) "ownPublicKey" [.select (.var 0) (.var 1) (.var 2), .const 7] [(8, none), (9, none)] _
    , .bind 4 _ _
    , .bind 5 _ _
    , .bind 6 _ _
    , .bind 7 _ _
    , .ledger (.const 1) [] [.addi (.var 1)] ] => true
  | _ => false
#guard witLedgerIsoCircuit.witnessIfMergeLedger.checkLedger.toBool

/- Zero-output complementary witnesses right-commute when the second partner follows an
   intervening ledger statement guarded by the partner's own guard (`rightOpt`). -/
private def witZeroOutRightCircuit : Circuit :=
  mkC "witZeroOutRight"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none }]
    [ .constrain (.var 0) .bool
    , .bind 2 "nb" (.select (.var 0) (.const 0) (.const 1))
    , .witness (.var 0) "effect_w" [.var 1] [] (.tuple [])
    , .ledger (.var 2) [] [.dup 2, .pop]
    , .witness (.var 2) "effect_w" [.var 1] [] (.tuple []) ]
    [ .var 1 ]

#guard match witZeroOutRightCircuit.witnessIfMerge.body.toList with
  | [ .constrain (.var 0) .bool
    , .bind 2 "nb" _
    , .ledger (.var 2) [] _
    , .witness (.const 1) "effect_w" [.var 1] [] (.tuple []) ] => true
  | _ => false

#guard witZeroOutRightCircuit.witnessIfMerge.checkLedger.toBool

end Examples.OptWitnessIfMerge
