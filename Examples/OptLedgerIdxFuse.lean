import Damp.Optimize.LedgerIdxFuse
import Damp.IR.LedgerCheck

namespace Examples.OptLedgerIdxFuse
open Damp.IR Damp.Impact Damp.Zkir

private def one : Expr := .const 1

private def keyExpr (i : Nat) : Aligned Expr :=
  { align := [.bytes 1], vals := [.const i] }

private def mkC (name : String) (stmts : List Stmt) (outs : List Expr) : Circuit :=
  { name, args := [], inputs := [], body := stmts.toArray, result := .tuple [], outputs := outs.map (·, .native) }

/-- Consecutive uncached/cached `idx _ false` instructions fuse into a single multi-hop `idx`. -/
private def fuseCircuit : Circuit :=
  mkC "fuse"
    [ .ledger one [0, 1]
        [ .dup 0, .idx false false [keyExpr 0], .idx false false [keyExpr 1], .popeq false [.field] [.var 0]
        , .dup 0, .idx true false [keyExpr 2], .idx true false [keyExpr 3], .popeq true [.field] [.var 1] ] ]
    [ .var 0, .var 1 ]

#guard match fuseCircuit.ledgerIdxFuse.body.toList with
  | [.ledger _ [0, 1]
      [ .dup 0, .idx false false [k0, k1], .popeq false _ _
      , .dup 0, .idx true false [k2, k3], .popeq true _ _ ]] =>
      k0.vals == [.const 0] && k1.vals == [.const 1] &&
      k2.vals == [.const 2] && k3.vals == [.const 3]
  | _ => false

/-- Consecutive `idx` with different `cached` flags or pushPath = true stay separate. -/
private def noFuseCircuit : Circuit :=
  mkC "noFuse"
    [ .ledger one [0]
        [ .dup 0, .idx false false [keyExpr 0], .idx true false [keyExpr 1]
        , .idx false true [keyExpr 2], .idx false false [keyExpr 3]
        , .popeq false [.field] [.var 0] ] ]
    [ .var 0 ]

#guard match noFuseCircuit.ledgerIdxFuse.body.toList with
  | [.ledger _ [0] ops] => ops.length == 6
  | _ => false

/-- Second `idx` targeted by an earlier forward branch (`remSkip > 0`) is NOT fused. -/
private def jumpTargetCircuit : Circuit :=
  mkC "jumpTarget"
    [ .ledger one [0]
        [ .branch 1, .idx false false [keyExpr 0], .idx false false [keyExpr 1]
        , .popeq false [.field] [.var 0] ] ]
    [ .var 0 ]

#guard match jumpTargetCircuit.ledgerIdxFuse.body.toList with
  | [.ledger _ [0] ops] => ops.length == 4
  | _ => false

#guard fuseCircuit.ledgerIdxFuse.checkLedger.toBool
#guard noFuseCircuit.ledgerIdxFuse.checkLedger.toBool

end Examples.OptLedgerIdxFuse