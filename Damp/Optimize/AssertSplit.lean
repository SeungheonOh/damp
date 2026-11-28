/-
Split compound `assert` statements (`--O2`, `--O3`).

An `assert` passes exactly when its condition evaluates to 1:

* `assert (select a b 0)` passes if and only if both `assert a` and `assert b`
  pass (including failing when either `a` or `b` fails, because `select`
  evaluates both arms eagerly). Splitting turns compound conjunctions like
  `assert (a == b && c == d)` into separate assertions so `assertZero` can
  eliminate the equality tests with zero-row `constrain_eq` constraints.
* `assert (select a 0 b)` passes if and only if `a` evaluates to 0 (`constrain a
  .zero`, zero rows) and `assert b` passes (omitted when `b` is `.const 1`,
  which is `!a`).

Resolving variables through `Defs` (`Damp/Optimize/MergeChecks.lean`) splits
conjunctions and negations that were bound to intermediate variables as well.
No ledger statement is changed, so `checkLedger` is preserved
(`Circuit.assertSplit_checkLedger`). Proved unconditionally `Pass.Sound` in
`Damp/Proofs/Optimize/AssertSplit.lean`.
-/
import Damp.Optimize.AssertZero
import Damp.Optimize.Bounds
import Damp.Optimize.MergeChecks

namespace Damp.IR

/-- Maximum nesting depth expanded from a single `assert`. -/
def splitAssertFuel : Nat := 16

/-- Whether an expression is a variable or constant that can be safely duplicated. -/
def isSimpleAtom : Expr → Bool
  | .var _ | .const _ => true
  | _ => false

/-- Guard expressions allowed to duplicate when splitting a guarded conjunction;
    `allowEq = true` (`--O3`) additionally permits simple `.eq a b` guards. -/
def isSplitGuard (allowEq : Bool) : Expr → Bool
  | .eq a b => allowEq && isSimpleAtom a && isSimpleAtom b
  | e => isSimpleAtom e

/-- Difference expression for a guarded equality `g => (a == b)` to constrain to zero. -/
def guardedEqDiff (f : Bounds.UB) (g a b : Expr) : Expr :=
  if Bounds.isBit f g then .mul g (eqDiff a b) else .select g (eqDiff a b) (.const 0)

/-- Body kinds handled under a guard `select g body 1`. -/
inductive GuardedBody where
  | eq (a b : Expr)
  | and (a b : Expr)
  | not (a : Expr)

/-- Decompose `select a b 0` (`true`) or `select a 0 b` (`false`). -/
def asAssertSplit : Expr → Option (Bool × Expr × Expr)
  | .select c a b =>
      if b == .const 0 then some (true, c, a)
      else if a == .const 0 then some (false, c, b)
      else none
  | _ => none

/-- Non-conjunction/negation assertion forms handled directly by `splitAssert`. -/
inductive AssertLower where
  | eq (a b : Expr)
  | guarded (g body : Expr)
  | negGuarded (g body : Expr)

/-- Decompose `eq a b`, `select g body 1`, or `select g 1 body`. -/
def asAssertLower : Expr → Option AssertLower
  | .eq a b => some (.eq a b)
  | .select g body (.const 1) => some (.guarded g body)
  | .select g (.const 1) body => some (.negGuarded g body)
  | _ => none

/-- Classify the guarded body of an implication assertion. -/
def asGuardedBody : Expr → Option GuardedBody
  | .eq a b => some (.eq a b)
  | .select a b (.const 0) => some (.and a b)
  | .select a (.const 0) (.const 1) => some (.not a)
  | _ => none

/-- Split an assertion of `c` recursively using known bindings `D` and bounds `f`. -/
def splitAssertWith (allowEq : Bool) (D : Defs) (f : Bounds.UB) (msg : String) :
    Nat → Expr → List Stmt
  | 0, c => [.assert c msg]
  | fuel + 1, c =>
      match asAssertSplit (D.resolve c) with
      | some (true, a, b) =>
          splitAssertWith allowEq D f msg fuel a ++ splitAssertWith allowEq D f msg fuel b
      | some (false, a, b) =>
          .constrain a .zero ::
            (if b == .const 1 then [] else splitAssertWith allowEq D f msg fuel b)
      | none =>
          match asAssertLower (D.resolve c) with
          | some (.eq a b) => [.constrain (eqDiff a b) .zero]
          | some (.guarded g body) =>
              match asGuardedBody (D.resolve body) with
              | some (.eq a b) => [.constrain (guardedEqDiff f g a b) .zero]
              | some (.and a b) =>
                  if isSplitGuard allowEq g && Bounds.isBit f a then
                    splitAssertWith allowEq D f msg fuel (.select g a (.const 1)) ++
                      splitAssertWith allowEq D f msg fuel (.select g b (.const 1))
                  else [.assert c msg]
              | some (.not a) =>
                  if Bounds.isBit f a then
                    [.constrain (if Bounds.isBit f g then .mul g a else .select g a (.const 0)) .zero]
                  else [.assert c msg]
              | none => [.assert c msg]
          | some (.negGuarded g body) =>
              match asGuardedBody (D.resolve body) with
              | some (.eq a b) => [.constrain (.select g (.const 0) (eqDiff a b)) .zero]
              | some (.and a b) =>
                  if isSplitGuard allowEq g && Bounds.isBit f a then
                    splitAssertWith allowEq D f msg fuel (.select g (.const 1) a) ++
                      splitAssertWith allowEq D f msg fuel (.select g (.const 1) b)
                  else [.assert c msg]
              | some (.not a) =>
                  if Bounds.isBit f a then [.constrain (.select g (.const 0) a) .zero]
                  else [.assert c msg]
              | none => [.assert c msg]
          | none => [.assert c msg]

/-- Split an assertion without duplicating `.eq` guards (`--O2` compatibility). -/
abbrev splitAssert := splitAssertWith false

/-- Walk statements forward, splitting `assert` statements under `D` and `f`. -/
def assertSplitGoWith (allowEq : Bool) (D : Defs) (f : Bounds.UB) : List Stmt → List Stmt
  | [] => []
  | .assert c msg :: rest =>
      let f' := (Bounds.stmt f (.assert c msg)).2
      splitAssertWith allowEq D f msg splitAssertFuel c ++ assertSplitGoWith allowEq D f' rest
  | s :: rest => s :: assertSplitGoWith allowEq (D.after s) (Bounds.stmt f s).2 rest

/-- Walk statements forward with `allowEq = false` (`--O2` compatibility). -/
abbrev assertSplitGo := assertSplitGoWith false

/-- Split compound conjunction and negation assertions (`--O2`, `--O3`). -/
def Circuit.assertSplit (c : Circuit) : Circuit :=
  { c with body := (assertSplitGoWith false [] [] c.body.toList).toArray }

/-- `--O3` assert splitter that also splits conjunctions under simple `.eq` guards. -/
def Circuit.assertSplitMax (c : Circuit) : Circuit :=
  { c with body := (assertSplitGoWith true [] [] c.body.toList).toArray }

end Damp.IR
