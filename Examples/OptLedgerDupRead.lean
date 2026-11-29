import Damp.Optimize.LedgerDupRead

namespace Examples.OptLedgerDupRead
open Damp.IR Damp.Impact Damp.Zkir

private def one : Expr := .const 1

private def keyExpr (i : Nat) : Aligned Expr :=
  { align := [.bytes 1], vals := [.const i] }

private def mkC (name : String) (stmts : List Stmt) (outs : List Expr) : Circuit :=
  { name, args := [], inputs := [], body := stmts.toArray, result := .tuple [], outputs := outs.map (·, .native) }

/-- Two consecutive simple cell reads collapse into one read plus a copy bind. -/
private def dupCellCircuit : Circuit :=
  mkC "dupCell"
    [ .ledger one [0, 1]
        [ .dup 0, .idx false false [keyExpr 0], .popeq false [.field] [.var 0]
        , .dup 0, .idx false false [keyExpr 0], .popeq true [.field] [.var 1] ]
    , .bind 2 "" (.add (.var 0) (.var 1)) ]
    [ .var 2 ]

#guard match dupCellCircuit.ledgerDupRead.body.toList with
  | [.ledger _ [0] ops1, .bind 1 "" (.var 0), .bind 2 "" _] => ops1.length == 3
  | _ => false

/-- Three consecutive branch/jmp structured reads (`List.head` pattern) all collapse to one. -/
private def branchedHeadBody : List (Op Expr) :=
  [ .idx false false [keyExpr 0]
  , .dup 0
  , .type
  , .branch 3
  , .pop
  , .pushNull false
  , .jmp 1
  , .idx false false [keyExpr 1] ]

private def dupBranchCircuit : Circuit :=
  mkC "dupBranch"
    [ .ledger one [0, 1, 2]
        ( [.dup 0] ++ branchedHeadBody ++ [.popeq false [.field] [.var 0]]
       ++ [.dup 0] ++ branchedHeadBody ++ [.popeq false [.field] [.var 1]]
       ++ [.dup 0] ++ branchedHeadBody ++ [.popeq false [.field] [.var 2]] ) ]
    [ .var 0, .var 1, .var 2 ]

#guard match dupBranchCircuit.ledgerDupRead.body.toList with
  | [.ledger _ [0] ops1, .bind 1 "" (.var 0), .bind 2 "" (.var 0)] => ops1.length == 10
  | _ => false

/-- Different read bodies are left unchanged. -/
private def diffReadCircuit : Circuit :=
  mkC "diffRead"
    [ .ledger one [0, 1]
        [ .dup 0, .idx false false [keyExpr 0], .popeq false [.field] [.var 0]
        , .dup 0, .idx false false [keyExpr 1], .popeq false [.field] [.var 1] ] ]
    [ .var 0, .var 1 ]

#guard match diffReadCircuit.ledgerDupRead.body.toList with
  | [.ledger _ [0, 1] ops] => ops.length == 6
  | _ => false

/-- Duplicate block targeted by an earlier forward branch (`remSkip > 0`) is NOT touched. -/
private def branchTargetCircuit : Circuit :=
  mkC "branchTarget"
    [ .ledger one [0, 1]
        [ .branch 3
        , .dup 0, .idx false false [keyExpr 0], .popeq false [.field] [.var 0]
        , .dup 0, .idx false false [keyExpr 0], .popeq false [.field] [.var 1] ] ]
    [ .var 0, .var 1 ]

#guard match branchTargetCircuit.ledgerDupRead.body.toList with
  | [.ledger _ [0, 1] ops] => ops.length == 7
  | _ => false

#guard dupCellCircuit.ledgerDupRead.checkLedger.toBool
#guard dupBranchCircuit.ledgerDupRead.checkLedger.toBool

/-- The same read on each side of a `ckpt` (a merged `read; checkpoint; read`): both stay. The second
    is what checks the cell in the part after the checkpoint. -/
private def dupAcrossCkpt : Circuit :=
  mkC "dupAcrossCkpt"
    [ .ledger one [0, 1]
        [ .dup 0, .idx false false [keyExpr 0], .popeq false [.field] [.var 0]
        , .ckpt
        , .dup 0, .idx false false [keyExpr 0], .popeq false [.field] [.var 1] ] ]
    [ .var 0, .var 1 ]

#guard match dupAcrossCkpt.ledgerDupRead.body.toList with
  | [.ledger _ [0, 1] ops] => ops.length == 7
  | _ => false

/-- Two reads after the `ckpt` still collapse into one; the one before it stays. -/
private def dupAfterCkpt : Circuit :=
  mkC "dupAfterCkpt"
    [ .ledger one [0, 1, 2]
        [ .dup 0, .idx false false [keyExpr 0], .popeq false [.field] [.var 0]
        , .ckpt
        , .dup 0, .idx false false [keyExpr 0], .popeq false [.field] [.var 1]
        , .dup 0, .idx false false [keyExpr 0], .popeq false [.field] [.var 2] ] ]
    [ .var 0, .var 1, .var 2 ]

#guard match dupAfterCkpt.ledgerDupRead.body.toList with
  | [.ledger _ [0, 1] ops, .bind 2 "" (.var 1)] => ops.length == 7
  | _ => false

/-- A read block with a `ckpt` no run reaches is not collapsed (`noCkpt`). -/
private def dupDeadCkpt : Circuit :=
  mkC "dupDeadCkpt"
    [ .ledger one [0, 1]
        [ .dup 0, .jmp 1, .ckpt, .idx false false [keyExpr 0], .popeq false [.field] [.var 0]
        , .dup 0, .jmp 1, .ckpt, .idx false false [keyExpr 0], .popeq false [.field] [.var 1] ] ]
    [ .var 0, .var 1 ]

#guard match dupDeadCkpt.ledgerDupRead.body.toList with
  | [.ledger _ [0, 1] ops] => ops.length == 10
  | _ => false

end Examples.OptLedgerDupRead
