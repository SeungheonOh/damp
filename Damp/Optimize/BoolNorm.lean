/-
Boolean-negation normalization (`--O2`, `--O3`).

In Damp's IR, `!c` is `select c 0 1`. When a boolean expression `c` is known to
be 0 or 1 (`Bounds.isBit f c`), negations inside conditionals and equalities
cancel or fold into the surrounding operator:

* `select (select c 0 1) 0 1 ↦ c`
* `select (select c 0 1) a b ↦ select c b a`
* `eq (select a 0 1) (select b 0 1) ↦ eq a b`
* `eq (select c 0 1) k ↦ eq c 0` (when `k = 1`) or `eq c 1` (when `k = 0`)
* `eq k (select c 0 1) ↦ eq c 0` (when `k = 1`) or `eq c 1` (when `k = 0`)

Each rule evaluates the exact same subexpressions as the left-hand side, so
failure behavior is identical (`BoolNorm.rw_eval`), and keeping witness,
ledger and typed statements (and typed outputs) untouched preserves `checkLedger` (`Circuit.boolNorm_checkLedger`).
Proved `Pass.Sound` in `Damp/Proofs/Optimize/BoolNorm.lean`.
-/
import Damp.Optimize.Bounds
import Damp.Optimize.MergeChecks

namespace Damp.IR

namespace BoolNorm

/-- Normalize a conditional whose condition is a boolean negation (resolving defs). -/
def rwSelect (D : Defs) (f : Bounds.UB) (c a b : Expr) : Expr :=
  match D.resolve c with
  | .select c0 (.const 0) (.const 1) =>
      if Bounds.isBit f c0 then
        match a, b with
        | .const 0, .const 1 => c0
        | _, _ => .select c0 b a
      else .select c a b
  | _ => .select c a b

/-- Normalize an equality whose operands are boolean negations (resolving defs). -/
def rwEq (D : Defs) (f : Bounds.UB) (a b : Expr) : Expr :=
  match D.resolve a, D.resolve b with
  | .select a0 (.const 0) (.const 1), .select b0 (.const 0) (.const 1) =>
      if Bounds.isBit f a0 && Bounds.isBit f b0 then .eq a0 b0 else .eq a b
  | .select c0 (.const 0) (.const 1), .const k =>
      if Bounds.isBit f c0 then
        if Fr.ofInt k = 1 then .eq c0 (.const 0)
        else if Fr.ofInt k = 0 then .eq c0 (.const 1)
        else .eq a b
      else .eq a b
  | .const k, .select c0 (.const 0) (.const 1) =>
      if Bounds.isBit f c0 then
        if Fr.ofInt k = 1 then .eq c0 (.const 0)
        else if Fr.ofInt k = 0 then .eq c0 (.const 1)
        else .eq a b
      else .eq a b
  | _, _ => .eq a b

mutual
/-- Normalize boolean negations bottom-up inside an expression. -/
def rw (D : Defs) (f : Bounds.UB) : Expr → Expr
  | .add a b => .add (rw D f a) (rw D f b)
  | .mul a b => .mul (rw D f a) (rw D f b)
  | .neg a => .neg (rw D f a)
  | .lt bits a b => .lt bits (rw D f a) (rw D f b)
  | .eq a b => rwEq D f (rw D f a) (rw D f b)
  | .select c a b => rwSelect D f (rw D f c) (rw D f a) (rw D f b)
  | .hash xs => .hash (rwList D f xs)
  | .phash h al xs => .phash h al (rwList D f xs)
  | .divmod q bits a => .divmod q bits (rw D f a)
  | .disclose a => .disclose (rw D f a)
  | e => e
def rwList (D : Defs) (f : Bounds.UB) : List Expr → List Expr
  | [] => []
  | x :: xs => rw D f x :: rwList D f xs
end

/-- Rewrite expressions in `bind`, `assert` and `constrain`, tracking `Defs` and
    `Bounds.UB` after each statement (leaving witness and ledger statements untouched). -/
def stmt (D : Defs) (f : Bounds.UB) (st : Stmt) : Stmt × Defs × Bounds.UB :=
  let D' := D.after st
  let f' := (Bounds.stmt f st).2
  match st with
  | .bind v hint e => (.bind v hint (rw D f e), D', f')
  | .assert c msg => (.assert (rw D f c) msg, D', f')
  | .constrain e r => (.constrain (rw D f e) r, D', f')
  | s => (s, D', f')

/-- Rewrite a list of statements in order, returning the defs and bounds at the end. -/
def stmts (D : Defs) (f : Bounds.UB) : List Stmt → List Stmt × Defs × Bounds.UB
  | [] => ([], D, f)
  | s :: rest =>
      let (s', D', f') := stmt D f s
      let (rest', Dend, fend) := stmts D' f' rest
      (s' :: rest', Dend, fend)

end BoolNorm

/-- Normalize boolean negations in a circuit (`--O2`, `--O3`). -/
def Circuit.boolNorm (c : Circuit) : Circuit :=
  let (body', Dend, fend) := BoolNorm.stmts [] (Bounds.init c.inputs []) c.body.toList
  { c with body := body'.toArray, outputs := c.mapNativeOutputs (BoolNorm.rw Dend fend) }

end Damp.IR
