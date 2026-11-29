import Damp
import Damp.Optimize.LedgerInterleave
import Damp.Optimize.ShareBranchPhash

/-! Checks on `Circuit.ledgerInterleave` (`Damp/Optimize/LedgerInterleave.lean`), run by the build. -/
namespace Examples.OptLedgerInterleave
open Damp Damp.IR Damp.Impact Damp.Zkir

private def al : List AlignAtom := [.bytes 32, .bytes 32]
private def dom1 : Expr := .const 1
private def dom2 : Expr := .const 2

private def redBlue : Circuit where
  name := "interleave_test"
  args := []
  inputs := [{ name := "g", var := 0, range := some .bool }]
  body := #[
    .constrain (.var 0) .bool,
    .bind 1 "ng" (.select (.var 0) (.const 0) (.const 1)),
    -- Branch A (guard = var 0)
    .witness (.var 0) "w_r" [] [(2, some (.bits 248))] (.prim (.bytes 31)),
    .ledger (.var 0) [3] [.ins false 1],
    .ledger (.var 0) [] [.push true ⟨[.bytes 32], [.phash false al [.var 2, dom1]]⟩],
    .ledger (.var 0) [] [.push true ⟨[.bytes 32], [.phash false al [.var 3, dom1]]⟩],
    -- Branch B (guard = var 1 = !var 0)
    .witness (.var 1) "w_b" [] [(4, some (.bits 248))] (.prim (.bytes 31)),
    .ledger (.var 1) [5] [.ins false 1],
    .ledger (.var 1) [] [.push true ⟨[.bytes 32], [.phash false al [.var 4, dom2]]⟩],
    .ledger (.var 1) [] [.push true ⟨[.bytes 32], [.phash false al [.var 5, dom2]]⟩],
    -- Trailing post-branch return merge referencing A's bind (must stay outside B!)
    .bind 6 "ret" (.select (.var 0) (.var 3) (.var 5))
  ]
  result := .prim .field
  outputs := [(.var 6, .native)]

-- Both witnesses/reads are interleaved before the phash writes, and return merge stays last.
#guard redBlue.ledgerInterleave.body.size == redBlue.body.size
#guard match redBlue.ledgerInterleave.body.back? with
  | some (.bind 6 "ret" e) => e == .select (.var 0) (.var 3) (.var 5)
  | _ => false

-- Without interleaving, `shareBranchPhash` cannot see B's witness/read at A's phashes;
-- after interleaving, both phash pairs share identical zipSel phash expressions.
#guard match redBlue.ledgerInterleave.shareBranchPhash.body with
  | #[_, _, _, _, _, _, .ledger _ _ [.push _ ⟨_, [a0]⟩], .ledger _ _ [.push _ ⟨_, [b0]⟩],
      .ledger _ _ [.push _ ⟨_, [a1]⟩], .ledger _ _ [.push _ ⟨_, [b1]⟩], _] =>
      a0 == b0 && a1 == b1 && !(a0 == a1)
  | _ => false

-- Inner conditional sub-guard inside branch A (`bind 10 := select (eq var2 0) 0 (var 0)`) and branch B
-- must NOT prevent interleaving and pairing of the outer complementary phashes.
private def subGuardedBranches : Circuit where
  name := "interleave_subguard_test"
  args := []
  inputs := [{ name := "g", var := 0, range := some .bool }]
  body := #[
    .constrain (.var 0) .bool,
    .bind 1 "ng" (.select (.var 0) (.const 0) (.const 1)),
    -- Branch A (guard = var 0) with inner sub-guard `var 10`
    .witness (.var 0) "w_r" [] [(2, some (.bits 248))] (.prim (.bytes 31)),
    .bind 10 "subA" (.select (.eq (.var 2) (.const 0)) (.const 0) (.var 0)),
    .ledger (.var 10) [] [.ins false 1],
    .ledger (.var 0) [] [.push true ⟨[.bytes 32], [.phash false al [.var 2, dom1]]⟩],
    -- Branch B (guard = var 1 = !var 0) with inner sub-guard `var 11`
    .witness (.var 1) "w_b" [] [(4, some (.bits 248))] (.prim (.bytes 31)),
    .bind 11 "subB" (.select (.eq (.var 4) (.const 0)) (.const 0) (.var 1)),
    .ledger (.var 11) [] [.ins false 1],
    .ledger (.var 1) [] [.push true ⟨[.bytes 32], [.phash false al [.var 4, dom2]]⟩]
  ]
  result := .prim .field
  outputs := []

#guard subGuardedBranches.ledgerInterleave.body.size == subGuardedBranches.body.size
#guard match subGuardedBranches.ledgerInterleave.shareBranchPhash.body.toList with
  | [_, _, _, _, _, _, _, _, .ledger _ _ [.push _ ⟨_, [a0]⟩], .ledger _ _ [.push _ ⟨_, [b0]⟩]] => a0 == b0
  | _ => false

end Examples.OptLedgerInterleave
