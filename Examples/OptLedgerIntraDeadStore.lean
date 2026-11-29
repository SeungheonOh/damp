import Damp.Optimize.LedgerIntraDeadStore
import Damp.IR.LedgerCheck

namespace Examples.OptLedgerIntraDeadStore

open Damp.IR Damp.Impact Damp.Zkir

private def u8Expr (n : Int) : Aligned Expr :=
  { align := [.bytes 1], vals := [.const n] }

private def u64Expr (n : Int) : Aligned Expr :=
  { align := [.bytes 8], vals := [.const n] }

private def writeOp (k v : Aligned Expr) : List (Op Expr) :=
  [.push false k, .push true v, .ins false 1]

private def childAddOp (k : Aligned Expr) (n : Nat) : List (Op Expr) :=
  [.idx false true [k], .addi (.const n), .ins true 1]

private def one : Expr := .const 1

private def runOn (ops : List (Op Expr)) : List (Op Expr) :=
  match LedgerIntraDeadStore.hoistDeadStmt (.ledger one [] ops) with
  | .ledger _ _ ops' => ops'
  | _ => []

private def checkAligned (a : Aligned Expr) (n : Int) : Bool :=
  a.vals == [.const n]

-- 1. Direct adjacent overwrite on key 0 (`u64`): `W(0, 1); W(0, 2) → W(0, 2)`
#guard
  match runOn (writeOp (u64Expr 0) (u64Expr 1) ++ writeOp (u64Expr 0) (u64Expr 2)) with
  | [.push false k, .push true v, .ins false 1] => checkAligned k 0 && checkAligned v 2
  | _ => false

-- 2. Separated by disjoint write (`u64` keys 0 vs 1): hoists value 2 into W1 and keeps W(1, 9)
#guard
  match runOn (writeOp (u64Expr 0) (u64Expr 1) ++ writeOp (u64Expr 1) (u64Expr 9) ++ writeOp (u64Expr 0) (u64Expr 2)) with
  | [.push false k1, .push true v1, .ins false 1, .push false k2, .push true v2, .ins false 1] =>
      checkAligned k1 0 && checkAligned v1 2 && checkAligned k2 1 && checkAligned v2 9
  | _ => false

-- 3. Separated by disjoint simple child update: hoists value 2 into W1 and keeps child update on key 1
#guard
  match runOn (writeOp (u64Expr 0) (u64Expr 1) ++ childAddOp (u64Expr 1) 5 ++ writeOp (u64Expr 0) (u64Expr 2)) with
  | [.push false k1, .push true v1, .ins false 1, .idx false true [k2], .addi _, .ins true 1] =>
      checkAligned k1 0 && checkAligned v1 2 && checkAligned k2 1
  | _ => false

-- 4. Three-write chain collapses iteratively: `W(0, 1); W(1, 7); W(0, 2); W(0, 3) → W(0, 3); W(1, 7)`
#guard
  match runOn (writeOp (u64Expr 0) (u64Expr 1) ++ writeOp (u64Expr 1) (u64Expr 7) ++
      writeOp (u64Expr 0) (u64Expr 2) ++ writeOp (u64Expr 0) (u64Expr 3)) with
  | [.push false k1, .push true v1, .ins false 1, .push false k2, .push true v2, .ins false 1] =>
      checkAligned k1 0 && checkAligned v1 3 && checkAligned k2 1 && checkAligned v2 7
  | _ => false

-- 5. Negative: intervening non-foldable child update on the SAME key `0` must NOT be hoisted over
#guard
  (runOn (writeOp (u64Expr 0) (u64Expr 1) ++ [.idx false true [u64Expr 0], .addi (.var 0), .ins true 1] ++
      writeOp (u64Expr 0) (u64Expr 2))).length == 9

-- 5b. Constant counter update on key `0` followed by overwrite on `0` folds and then collapses to `W(0, 2)`
#guard
  match runOn (writeOp (u64Expr 0) (u64Expr 1) ++ childAddOp (u64Expr 0) 5 ++ writeOp (u64Expr 0) (u64Expr 2)) with
  | [.push false k, .push true v, .ins false 1] => checkAligned k 0 && checkAligned v 2
  | _ => false

-- 6. Negative: cache-unsafe tail (`rem true`) blocks rewrite
#guard
  (runOn (writeOp (u64Expr 0) (u64Expr 1) ++ writeOp (u64Expr 0) (u64Expr 2) ++ [.rem true])).length == 7

-- 7. Negative: non-constant value blocks overwrite
#guard
  (runOn (writeOp (u8Expr 0) { align := [.bytes 8], vals := [.var 0] } ++ writeOp (u8Expr 0) (u64Expr 2))).length == 6

-- 8. Fold counter `addi` on same constant key: `W(0, u64 10); [idx 0, addi 5, ins 1] → W(0, u64 15)`
#guard
  match runOn (writeOp (u64Expr 0) (u64Expr 10) ++ childAddOp (u64Expr 0) 5) with
  | [.push false k, .push true v, .ins false 1] => checkAligned k 0 && checkAligned v 15
  | _ => false

-- 9. Fold counter `subi` across disjoint write and chained `addi`/`subi`:
-- `W(0, u64 10); W(1, u64 9); [idx 0, addi 5, ins true 1]; [idx 0, subi 2, ins false 1]`
-- `→ W(0, u64 13); W(1, u64 9)`
#guard
  match runOn (writeOp (u64Expr 0) (u64Expr 10) ++ writeOp (u64Expr 1) (u64Expr 9) ++
      childAddOp (u64Expr 0) 5 ++ [.idx false true [u64Expr 0], .subi (.const 2), .ins false 1]) with
  | [.push false k1, .push true v1, .ins false 1, .push false k2, .push true v2, .ins false 1] =>
      checkAligned k1 0 && checkAligned v1 13 && checkAligned k2 1 && checkAligned v2 9
  | _ => false

-- 10. Negative: underflow (`2 - 5`) must NOT fold
#guard
  (runOn (writeOp (u64Expr 0) (u64Expr 2) ++ [.idx false true [u64Expr 0], .subi (.const 5), .ins true 1])).length == 6

-- 11. Negative: a `ckpt` between the two writes (a merged `write; checkpoint; write`): the first
-- write is what the checkpoint records, and stays
#guard
  (runOn (writeOp (u64Expr 0) (u64Expr 1) ++ [.ckpt] ++ writeOp (u64Expr 0) (u64Expr 2))).length == 7

-- 12. A `ckpt` after the pair is no obstacle: `W(0, 1); W(0, 2); ckpt → W(0, 2); ckpt`
#guard
  match runOn (writeOp (u64Expr 0) (u64Expr 1) ++ writeOp (u64Expr 0) (u64Expr 2) ++ [.ckpt]) with
  | [.push false k, .push true v, .ins false 1, .ckpt] => checkAligned k 0 && checkAligned v 2
  | _ => false

-- 13. Nor is one before it: `ckpt; W(0, 1); W(0, 2) → ckpt; W(0, 2)`
#guard
  match runOn ([.ckpt] ++ writeOp (u64Expr 0) (u64Expr 1) ++ writeOp (u64Expr 0) (u64Expr 2)) with
  | [.ckpt, .push false k, .push true v, .ins false 1] => checkAligned k 0 && checkAligned v 2
  | _ => false

end Examples.OptLedgerIntraDeadStore
