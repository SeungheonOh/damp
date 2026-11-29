import Damp
import Damp.Optimize.ShareBranchOp
import Damp.IR.LedgerCheck

/-! Checks on `Circuit.shareBranchOp` (`Damp/Optimize/ShareBranchOp.lean`). -/
namespace Examples.OptShareBranchOp
open Damp.IR Damp.Impact

private def mk (ins : List Input) (stmts : List Stmt) : Circuit where
  name := "t"
  args := []
  inputs := ins
  body := stmts.toArray
  result := .tuple []
  outputs := []

private def countThashes : List Stmt → Nat
  | [] => 0
  | s :: rest => countStmt s + countThashes rest
where
  countExpr : Expr → Nat
    | .hash xs => 1 + xs.foldl (fun n x => n + countExpr x) 0
    | .add a b | .mul a b | .eq a b | .lt _ a b => countExpr a + countExpr b
    | .select c a b => countExpr c + countExpr a + countExpr b
    | .neg a | .disclose a | .divmod _ _ a => countExpr a
    | _ => 0
  countStmt : Stmt → Nat
    | .bind _ _ e | .assert e _ | .constrain e _ => countExpr e
    | .witness g _ args _ _ => countExpr g + args.foldl (fun n x => n + countExpr x) 0
    | .ledger g _ ops =>
        countExpr g + ops.foldl (fun n op => (op.encode .const).foldl (fun m e => m + countExpr e) n) 0
    | _ => 0

-- 1. Complementary guarded `.hash`es share into the exact same `.hash (zipSel ...)`.
private def guardedThashes := mk
  [{ name := "g", var := 0, range := some .bool },
   { name := "x", var := 1, range := none },
   { name := "y", var := 2, range := none },
   { name := "z", var := 3, range := none }]
  [
    .constrain (.var 0) .bool,
    .bind 4 "ng" (.select (.var 0) (.const 0) (.const 1)),
    .constrain (.mul (.var 0) (.add (.hash [.var 1, .const 1]) (.neg (.var 3)))) .zero,
    .constrain (.mul (.var 4) (.add (.hash [.var 2, .const 1]) (.neg (.var 3)))) .zero
  ]

#guard match (ShareBranchOp.shareBranchThash guardedThashes).body.toList with
  | [_, _, .constrain (.mul _ (.add e1 _)) .zero, .constrain (.mul _ (.add e2 _)) .zero] => e1 == e2
  | _ => false
#guard countThashes guardedThashes.shareBranchOp.body.toList == 2

-- 2. Complementary guarded value checks merge into one check.
private def guardedChecks := mk
  [{ name := "g", var := 0, range := some .bool },
   { name := "x", var := 1, range := none },
   { name := "y", var := 2, range := none }]
  [
    .constrain (.var 0) .bool,
    .bind 3 "ng" (.select (.var 0) (.const 0) (.const 1)),
    .constrain (.select (.var 0) (.var 1) (.const 0)) (.bits 8),
    .constrain (.select (.var 3) (.var 2) (.const 0)) (.bits 8)
  ]

#guard match guardedChecks.shareBranchOp.body.toList with
  | [.constrain (.var 0) .bool,
     .bind 3 "ng" _,
     .constrain (.select (.var 0) (.var 1) (.var 2)) (.bits 8)] => true
  | _ => false

-- 3. Negative: non-zero-accepting range (.below 1 8 accepts 0, .bits 8 accepts 0; .eq-1 or neg range does not)
-- Wait: unguarded non-bit condition must NOT merge.
private def unguardedCheck := mk
  [{ name := "g", var := 0, range := none },
   { name := "x", var := 1, range := none },
   { name := "y", var := 2, range := none }]
  [
    .constrain (.select (.var 0) (.var 1) (.const 0)) (.bits 8),
    .constrain (.select (.var 0) (.const 0) (.var 2)) (.bits 8)
  ]

#guard unguardedCheck.shareBranchOp.body.size == 2

#guard guardedThashes.shareBranchOp.checkLedger.toBool
#guard guardedChecks.shareBranchOp.checkLedger.toBool

-- 4. Complementary guarded `.lt` assertions merge into one `.lt` assertion.
private def guardedLts := mk
  [{ name := "g", var := 0, range := some .bool },
   { name := "x", var := 1, range := some (.bits 4) },
   { name := "y", var := 2, range := some (.bits 4) }]
  [
    .constrain (.var 0) .bool,
    .bind 3 "ng" (.select (.var 0) (.const 0) (.const 1)),
    .assert (.lt 4 (.select (.var 0) (.var 1) (.const 0)) (.const 10)) "lt1",
    .assert (.lt 4 (.select (.var 3) (.var 2) (.const 0)) (.const 10)) "lt2"
  ]

#guard match guardedLts.shareBranchOp.body.toList with
  | [.constrain (.var 0) .bool,
     .bind 3 "ng" _,
     .assert (.lt 4 (.select (.var 0) (.var 1) (.var 2)) (.const 10)) _] => true
  | _ => false
#guard guardedLts.shareBranchOp.checkLedger.toBool

-- 5. Negative: `.lt` against `0` must NOT merge (inactive arm evaluates `0 < 0` to false).
private def guardedLtsZero := mk
  [{ name := "g", var := 0, range := some .bool },
   { name := "x", var := 1, range := some (.bits 4) },
   { name := "y", var := 2, range := some (.bits 4) }]
  [
    .constrain (.var 0) .bool,
    .bind 3 "ng" (.select (.var 0) (.const 0) (.const 1)),
    .assert (.lt 4 (.select (.var 0) (.var 1) (.const 0)) (.const 0)) "lt1",
    .assert (.lt 4 (.select (.var 3) (.var 2) (.const 0)) (.const 0)) "lt2"
  ]

#guard guardedLtsZero.shareBranchOp.body.size == 4

-- 6. Complementary guarded `.lt` with identical arms and intervening wrapper bindings merges to unconditional `.lt`.
private def guardedLtsWrappedSame := mk
  [{ name := "g", var := 0, range := some .bool },
   { name := "x", var := 1, range := some (.bits 4) }]
  [
    .constrain (.var 0) .bool,
    .bind 2 "xm1" (.add (.var 1) (.const (-1))),
    .bind 3 "s1" (.select (.var 0) (.var 2) (.const 0)),
    .bind 4 "c1" (.lt 4 (.var 3) (.const 9)),
    .assert (.var 4) "lt1",
    .bind 5 "s2" (.select (.var 0) (.const 0) (.var 2)),
    .bind 6 "c2" (.lt 4 (.var 5) (.const 9)),
    .assert (.var 6) "lt2"
  ]

#guard match guardedLtsWrappedSame.shareBranchOp.body.toList with
  | [.constrain (.var 0) .bool,
     .bind 2 "xm1" _,
     .bind 3 "s1" _,
     .bind 4 "c1" _,
     .assert (.lt 4 (.var 2) (.const 9)) _,
     .bind 5 "s2" _,
     .bind 6 "c2" _] => true
  | _ => false
#guard guardedLtsWrappedSame.shareBranchOp.checkLedger.toBool

end Examples.OptShareBranchOp
