import Damp
import Damp.Optimize.ShareBranchPhash

/-! Checks on `Circuit.shareBranchPhash` (`Damp/Optimize/ShareBranchPhash.lean`), run by the build. -/
namespace Examples.OptShareBranchPhash
open Damp Damp.IR Damp.Impact Damp.Zkir

private def al : List AlignAtom := [.bytes 32, .bytes 32]
private def dom1 : Expr := .const 1
private def dom2 : Expr := .const 2

private def mk (ins : List Input) (body : List Stmt) : Circuit where
  name := "t"
  args := []
  inputs := ins
  body := body.toArray
  result := .tuple []
  outputs := []

private def countPhashes : List Stmt → Nat
  | [] => 0
  | s :: rest => countStmt s + countPhashes rest
where
  countExpr : Expr → Nat
    | .phash .. => 1
    | .add a b | .mul a b | .eq a b | .lt _ a b => countExpr a + countExpr b
    | .select c a b => countExpr c + countExpr a + countExpr b
    | .neg a | .disclose a | .divmod _ _ a => countExpr a
    | .hash xs => xs.foldl (fun n x => n + countExpr x) 0
    | _ => 0
  countStmt : Stmt → Nat
    | .bind _ _ e => countExpr e
    | .assert c _ => countExpr c
    | .constrain e _ => countExpr e
    | .witness g _ args _ _ => countExpr g + args.foldl (fun n x => n + countExpr x) 0
    | .ledger g _ ops =>
        countExpr g + ops.foldl (fun n op => (op.encode .const).foldl (fun m e => m + countExpr e) n) 0
    | _ => 0

-- 1. Complementary `.ledger` phashes using `GuardZero` ledger reads (no static `Bounds.UB` on reads).
private def ledgerGuardZero := mk
  [{ name := "g", var := 0, range := some .bool }]
  [
    .constrain (.var 0) .bool,
    .bind 1 "ng" (.select (.var 0) (.const 0) (.const 1)),
    .ledger (.var 0) [2] [.ins false 1],
    .ledger (.var 1) [3] [.ins false 1],
    .ledger (.var 0) [] [.push true ⟨[.bytes 32], [.phash false al [.var 2, dom1]]⟩],
    .ledger (.var 1) [] [.push true ⟨[.bytes 32], [.phash false al [.var 3, dom2]]⟩]
  ]
#guard countPhashes ledgerGuardZero.body.toList == 2
#guard countPhashes ledgerGuardZero.shareBranchPhash.body.toList == 2
#guard match ledgerGuardZero.shareBranchPhash.body[4]!, ledgerGuardZero.shareBranchPhash.body[5]! with
  | .ledger _ _ [.push true ⟨_, [e1]⟩], .ledger _ _ [.push true ⟨_, [e2]⟩] => e1 == e2
  | _, _ => false

-- 2. Complementary guarded equality constraints (`constrain (mul g ...)`).
private def guardedCheck := mk
  [{ name := "g", var := 0, range := some .bool },
   { name := "pk", var := 1, range := none }]
  [
    .constrain (.var 0) .bool,
    .bind 2 "ng" (.select (.var 0) (.const 0) (.const 1)),
    .witness (.var 0) "sk_r" [] [(3, some (.bits 248))] (.prim (.bytes 31)),
    .witness (.var 2) "sk_b" [] [(4, some (.bits 248))] (.prim (.bytes 31)),
    .constrain (.mul (.var 0) (.add (.phash false al [.var 3, dom1]) (.neg (.var 1)))) .zero,
    .constrain (.mul (.var 2) (.add (.phash false al [.var 4, dom2]) (.neg (.var 1)))) .zero
  ]
#guard match guardedCheck.shareBranchPhash.body[4]!, guardedCheck.shareBranchPhash.body[5]! with
  | .constrain (.mul _ (.add e1 _)) .zero, .constrain (.mul _ (.add e2 _)) .zero => e1 == e2
  | _, _ => false

-- 3. 1-to-1 pairing of two pairs of `phash`es (`false` and `true`).
private def twoPairs := mk
  [{ name := "g", var := 0, range := some .bool }]
  [
    .constrain (.var 0) .bool,
    .bind 1 "ng" (.select (.var 0) (.const 0) (.const 1)),
    .witness (.var 0) "w_r" [] [(2, some (.bits 248)), (3, some (.bits 248))] (.prim (.bytes 31)),
    .witness (.var 1) "w_b" [] [(4, some (.bits 248)), (5, some (.bits 248))] (.prim (.bytes 31)),
    .ledger (.var 0) [] [.push true ⟨[.bytes 32], [.phash false al [.var 2, dom1], .phash true al [.var 2, dom1]]⟩],
    .ledger (.var 0) [] [.push true ⟨[.bytes 32], [.phash false al [.var 3, dom1]]⟩],
    .ledger (.var 1) [] [.push true ⟨[.bytes 32], [.phash false al [.var 4, dom2], .phash true al [.var 4, dom2]]⟩],
    .ledger (.var 1) [] [.push true ⟨[.bytes 32], [.phash false al [.var 5, dom2]]⟩]
  ]
#guard match twoPairs.shareBranchPhash.body[4]!, twoPairs.shareBranchPhash.body[6]!,
             twoPairs.shareBranchPhash.body[5]!, twoPairs.shareBranchPhash.body[7]! with
  | .ledger _ _ [.push true ⟨_, [a0, a1]⟩], .ledger _ _ [.push true ⟨_, [b0, b1]⟩],
    .ledger _ _ [.push true ⟨_, [a2]⟩], .ledger _ _ [.push true ⟨_, [b2]⟩] =>
      a0 == b0 && a1 == b1 && a2 == b2 && !(a0 == a2)
  | _, _, _, _ => false

-- 4. Negative check: an unbounded non-`GuardZero` input variable must NOT be shared.
private def unguardedInput := mk
  [{ name := "g", var := 0, range := some .bool },
   { name := "x", var := 1, range := none },
   { name := "y", var := 2, range := none }]
  [
    .constrain (.var 0) .bool,
    .bind 3 "ng" (.select (.var 0) (.const 0) (.const 1)),
    .ledger (.var 0) [] [.push true ⟨[.bytes 32], [.phash false al [.var 1, dom1]]⟩],
    .ledger (.var 3) [] [.push true ⟨[.bytes 32], [.phash false al [.var 2, dom2]]⟩]
  ]
#guard match unguardedInput.shareBranchPhash.body.toList with
  | [.constrain (.var 0) .bool, .bind 3 _ _,
     .ledger _ [] [.push true ⟨_, [.phash false _ [a0, _]]⟩],
     .ledger _ [] [.push true ⟨_, [.phash false _ [b0, _]]⟩]] =>
      a0 == .var 1 && b0 == .var 2
  | _ => false

-- 5. Positive guarded `.mul` constraint paired with negated-guard `.select c (.const 0) ...`.
private def negSelConstrained := mk
  [{ name := "g", var := 0, range := some .bool },
   { name := "pk", var := 1, range := none }]
  [
    .constrain (.var 0) .bool,
    .witness (.var 0) "sk_r" [] [(2, some (.bits 248))] (.prim (.bytes 31)),
    .bind 3 "ng" (.select (.var 0) (.const 0) (.const 1)),
    .witness (.var 3) "sk_b" [] [(4, some (.bits 248))] (.prim (.bytes 31)),
    .constrain (.mul (.var 0) (.add (.phash false al [.var 2, dom1]) (.neg (.var 1)))) .zero,
    .constrain (.select (.var 0) (.const 0) (.add (.phash false al [.var 4, dom2]) (.neg (.var 1)))) .zero
  ]
#guard match negSelConstrained.shareBranchPhash.body[4]!, negSelConstrained.shareBranchPhash.body[5]! with
  | .constrain (.mul _ (.add e1 _)) .zero, .constrain (.select _ (.const 0) (.add e2 _)) .zero =>
      e1 == e2
  | _, _ => false

-- 6. Guarded inputs coming from `WitnessIfMerge`: `bind v "" (select g fv 0)` and `bind w "" (select g 0 fv)`.
private def witnessIfMergedGuardZero := mk
  [{ name := "g", var := 0, range := some .bool },
   { name := "x", var := 1, range := none }]
  [
    .constrain (.var 0) .bool,
    .bind 2 "ng" (.select (.var 0) (.const 0) (.const 1)),
    .bind 3 "" (.select (.var 0) (.var 1) (.const 0)),
    .bind 4 "" (.select (.var 0) (.const 0) (.var 1)),
    .ledger (.var 0) [] [.push true ⟨[.bytes 32], [.phash false al [.var 3, dom1]]⟩],
    .ledger (.var 2) [] [.push true ⟨[.bytes 32], [.phash false al [.var 4, dom2]]⟩]
  ]
#guard match witnessIfMergedGuardZero.shareBranchPhash.body[4]!, witnessIfMergedGuardZero.shareBranchPhash.body[5]! with
  | .ledger _ _ [.push true ⟨_, [e1]⟩], .ledger _ _ [.push true ⟨_, [e2]⟩] => e1 == e2
  | _, _ => false

-- 7. Complementary `constrain (add (select g phash 0) (neg v)) zero` (post-WitnessIfMerge / simpGuardedEqNoHash pattern).
private def addSelLeftPattern := mk
  [{ name := "g", var := 0, range := some .bool },
   { name := "x", var := 1, range := none },
   { name := "v5", var := 5, range := none },
   { name := "v6", var := 6, range := none }]
  [
    .constrain (.var 0) .bool,
    .bind 2 "ng" (.select (.var 0) (.const 0) (.const 1)),
    .bind 3 "" (.select (.var 0) (.var 1) (.const 0)),
    .bind 4 "" (.select (.var 0) (.const 0) (.var 1)),
    .constrain (.add (.select (.var 0) (.phash false al [.var 3, dom1]) (.const 0)) (.neg (.var 5))) .zero,
    .constrain (.add (.select (.var 0) (.const 0) (.phash false al [.var 4, dom2])) (.neg (.var 6))) .zero
  ]
#guard match addSelLeftPattern.shareBranchPhash.body[4]!, addSelLeftPattern.shareBranchPhash.body[5]! with
  | .constrain (.add (.select _ e1 _) _) .zero, .constrain (.add (.select _ _ e2) _) .zero =>
      e1 == e2
  | _, _ => false

-- 8. Right-hand orientation `constrain (add other (select g phash 0)) zero`, even when `other` is `.select`.
private def addSelRightPattern := mk
  [{ name := "g", var := 0, range := some .bool },
   { name := "x", var := 1, range := none },
   { name := "v5", var := 5, range := none },
   { name := "v6", var := 6, range := none }]
  [
    .constrain (.var 0) .bool,
    .bind 2 "ng" (.select (.var 0) (.const 0) (.const 1)),
    .bind 3 "" (.select (.var 0) (.var 1) (.const 0)),
    .bind 4 "" (.select (.var 0) (.const 0) (.var 1)),
    .constrain (.add (.select (.var 0) (.neg (.var 5)) (.const 0))
                     (.select (.var 0) (.phash false al [.var 3, dom1]) (.const 0))) .zero,
    .constrain (.add (.neg (.var 6))
                     (.select (.var 0) (.const 0) (.phash false al [.var 4, dom2]))) .zero
  ]
#guard match addSelRightPattern.shareBranchPhash.body[4]!, addSelRightPattern.shareBranchPhash.body[5]! with
  | .constrain (.add _ (.select _ e1 _)) .zero, .constrain (.add _ (.select _ _ e2)) .zero =>
      e1 == e2
  | _, _ => false

end Examples.OptShareBranchPhash
