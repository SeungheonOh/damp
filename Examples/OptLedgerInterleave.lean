import Damp
import Damp.Optimize.LedgerInterleave
import Damp.Optimize.ShareBranchPhash

/-! Checks on `Circuit.ledgerInterleave` (`Damp/Optimize/LedgerInterleave.lean`), run by the build. -/
namespace Examples.OptLedgerInterleave
open Damp Damp.IR Damp.Impact Damp.Zkir

-- A 32-byte value as two field elements, the first holding one byte: the hashes
-- below certainly evaluate where their branch is not taken (the witness results
-- are range checked to fit), so `ledgerInterleave` may move them past the other
-- branch's witness (`LedgerInterleave.interleaveSafe`).
private def al : List AlignAtom := [.bytes 32]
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
    .witness (.var 0) "w_r" [] [(2, some (.bits 8))] (.prim (.bytes 31)),
    .ledger (.var 0) [3] [.ins false 1],
    .ledger (.var 0) [] [.push true ⟨[.bytes 32], [.phash false al [.var 2, dom1]]⟩],
    .ledger (.var 0) [] [.push true ⟨[.bytes 32], [.phash false al [.var 2, .const 3]]⟩],
    -- Branch B (guard = var 1 = !var 0)
    .witness (.var 1) "w_b" [] [(4, some (.bits 8))] (.prim (.bytes 31)),
    .ledger (.var 1) [5] [.ins false 1],
    .ledger (.var 1) [] [.push true ⟨[.bytes 32], [.phash false al [.var 4, dom2]]⟩],
    .ledger (.var 1) [] [.push true ⟨[.bytes 32], [.phash false al [.var 4, .const 4]]⟩],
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
    .witness (.var 0) "w_r" [] [(2, some (.bits 8))] (.prim (.bytes 31)),
    .bind 10 "subA" (.select (.eq (.var 2) (.const 0)) (.const 0) (.var 0)),
    .ledger (.var 10) [] [.ins false 1],
    .ledger (.var 0) [] [.push true ⟨[.bytes 32], [.phash false al [.var 2, dom1]]⟩],
    -- Branch B (guard = var 1 = !var 0) with inner sub-guard `var 11`
    .witness (.var 1) "w_b" [] [(4, some (.bits 8))] (.prim (.bytes 31)),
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

/-! ### Failing calls: what a block may compute where its guard is 0

`w_b` is a user's witness, so the blocks are interleaved only if every
statement of the first certainly succeeds where its guard is 0
(`LedgerInterleave.blockSafe`). The first block hashes, in a one-byte slot, a
value `d` it computes from its witness results. -/

/-- Whether `ledgerInterleave` moved `w_b` before the first hashing statement. -/
private def askedFirst (c : Circuit) : Bool :=
  (c.ledgerInterleave.body.toList.takeWhile fun s => !LedgerInterleave.stmtHasPhash s).any fun
    | .witness _ "w_b" .. => true
    | _ => false

/-- Two complementary blocks, the first binding `d` (variable 7) to `e` after
    its witness (results 2 and 3, a byte each) and hashing it; 9 is an
    argument, any field element. -/
private def hashOf (e : Expr) : Circuit where
  name := "interleave_zero_test"
  args := []
  inputs := [{ name := "g", var := 0, range := some .bool }, { name := "x", var := 9, range := none }]
  body := #[
    .constrain (.var 0) .bool,
    .bind 1 "ng" (.select (.var 0) (.const 0) (.const 1)),
    .witness (.var 0) "w_r" [] [(2, some (.bits 8)), (3, some (.bits 8))] (.prim (.bytes 31)),
    .constrain (.mul (.var 0) (.lt 8 (.var 2) (.var 3))) .zero,
    .bind 7 "d" e,
    .ledger (.var 0) [] [.push true ⟨[.bytes 32], [.phash false al [.var 7, dom1]]⟩],
    .witness (.var 1) "w_b" [] [(4, some (.bits 8))] (.prim (.bytes 31)),
    .ledger (.var 1) [] [.push true ⟨[.bytes 32], [.phash false al [.var 4, dom2]]⟩]
  ]
  result := .prim .field
  outputs := []

private def diff : Expr := .add (.var 2) (.neg (.var 3))

-- The difference of the two results is 0 where the witness is not asked: the hash has a value.
#guard askedFirst (hashOf diff)
-- The same masked by the guard, as a checked subtraction in a branch is built
-- (`select g (a - b) 0`): both branches are 0 there.
#guard askedFirst (hashOf (.select (.var 0) diff (.const 0)))
-- A conditional on another bit, both branches 0 there.
#guard askedFirst (hashOf (.select (.eq (.var 2) (.var 3)) (.var 2) diff))
-- Near misses: a branch that is the argument. Where the guard is 0 the
-- conditional is the argument (the results are equal, both 0), which need not
-- fit the byte: the hash can fail, and must fail before `w_b` is asked.
#guard !askedFirst (hashOf (.select (.var 0) diff (.var 9)))
#guard !askedFirst (hashOf (.select (.eq (.var 2) (.var 3)) (.var 9) diff))
#guard !askedFirst (hashOf (.var 9))
-- A condition that is not known to be a bit: the binding itself can fail.
#guard !askedFirst (hashOf (.select (.var 9) diff (.const 0)))

end Examples.OptLedgerInterleave
