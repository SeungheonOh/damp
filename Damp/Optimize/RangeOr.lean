/-
Replace disjunctive equality chains (`x == lo || x == lo+1 || ... || x == hi`)
with a single `constrain (x - lo) (.below len w)` (`--O3`, `Pass.Sound`).

Also supports guarded assertions (`select g body 1` or `select g 1 body` under
a bit guard `g`), turning e.g. `assert (g ? 1 : (x == 1 || ... || x == 9))` into
`constrain (select g 0 (x - 1)) (.below 9 4)`.
-/
import Damp.Optimize.Pass
import Damp.Optimize.Bounds
import Damp.Optimize.MergeChecks

namespace Damp.IR

namespace RangeOr

/-- Collect `(x, ks)` from an expression representing `x == k₁ || ... || x == kₙ`. -/
def extractEqOrs (D : Defs) : Nat → Expr → Option (Expr × List Nat)
  | 0, _ => none
  | fuel + 1, e =>
      match D.resolve e with
      | .eq a (.const k) => if 0 ≤ k then some (a, [k.toNat]) else none
      | .eq (.const k) a => if 0 ≤ k then some (a, [k.toNat]) else none
      | .select a (.const 1) b =>
          match extractEqOrs D fuel a, extractEqOrs D fuel b with
          | some (x1, ks1), some (x2, ks2) =>
              if x1 == x2 then some (x1, ks1 ++ ks2) else none
          | _, _ => none
      | _ => none

/-- Check whether `ks` covers a contiguous range `[lo, lo + len)` of length at least 4
    fitting within `w < Zkir.frBits` bits. -/
def contiguousRange? (ks : List Nat) : Option (Nat × Nat × Nat) :=
  match ks with
  | [] => none
  | k0 :: ks' =>
      let lo := ks'.foldl min k0
      let hi := ks'.foldl max k0
      let len := hi - lo + 1
      let w := len.log2 + 1
      if 4 ≤ len && len ≤ 256 && lo + len ≤ Fr.modulus &&
          w < Zkir.frBits && len < 2 ^ w && 2 ^ w < Fr.modulus &&
          (List.range len).all (fun i => ks.contains (lo + i)) &&
          ks.all (fun k => decide (lo ≤ k ∧ k < lo + len)) then
        some (lo, len, w)
      else none

/-- Unwrap a guard-implied `select` (`select c a b` where `c` is equivalent or
    complementary to `g`) to its active arm (`pos` means `g = 1`). -/
def unwrapUnderGuard (D : Defs) (f : Bounds.UB) (g : Expr) (pos : Bool) (e : Expr) : Expr :=
  match D.resolve e with
  | .select c a b =>
      if Bounds.totalB f a && Bounds.totalB f b then
        if D.resolve c == D.resolve g then (if pos then a else b)
        else if D.isNot c g || D.isNot g c then (if pos then b else a)
        else e
      else e
  | _ => e

/-- Collect `(x, ks)` from `x == k₁ || ... || x == kₙ` under guard `g` (`pos` means `g = 1`),
    unwrapping guard-implied `select` expressions at `.eq` leaves. -/
def extractEqOrsGuarded (D : Defs) (f : Bounds.UB) (g : Expr) (pos : Bool) :
    Nat → Expr → Option (Expr × List Nat)
  | 0, _ => none
  | fuel + 1, e =>
      match D.resolve e with
      | .eq a (.const k) => if 0 ≤ k then some (unwrapUnderGuard D f g pos a, [k.toNat]) else none
      | .eq (.const k) a => if 0 ≤ k then some (unwrapUnderGuard D f g pos a, [k.toNat]) else none
      | .select a (.const 1) b =>
          match extractEqOrsGuarded D f g pos fuel a, extractEqOrsGuarded D f g pos fuel b with
          | some (x1, ks1), some (x2, ks2) =>
              if x1 == x2 then some (x1, ks1 ++ ks2) else none
          | _, _ => none
      | _ => none

/-- Rewrite a guarded assertion body when `pos = true` (`select g body 1`) or
    `pos = false` (`select g 1 body`). -/
def rewriteGuarded (D : Defs) (f : Bounds.UB) (st : Stmt) (pos : Bool) (g body : Expr) : Stmt :=
  if Bounds.isBit f g && Bounds.totalB f g then
    match extractEqOrsGuarded D f g pos 32 body with
    | some (x, ks) =>
        if Bounds.totalB f x then
          match contiguousRange? ks with
          | some (lo, len, w) =>
              let shifted : Expr := .add x (.const (-(lo : Int)))
              .constrain (if pos then .select g shifted (.const 0) else .select g (.const 0) shifted)
                (.below len w)
          | none => st
        else st
    | none => st
  else st

/-- Extract `(pos, g, body)` from a guarded assertion expression (`select g body 1` or `select g 1 body`). -/
def guardedPat? : Expr → Option (Bool × Expr × Expr)
  | .select g b c =>
      if c == .const 1 then some (true, g, b)
      else if b == .const 1 then some (false, g, c)
      else none
  | _ => none

/-- Match an integer constant `k` encoding `-n` modulo `Fr.modulus`, returning `n`. -/
def matchConstNegNat (k : Int) : Option Nat :=
  if k ≤ 0 then
    if (-k).toNat < Fr.modulus then some (-k).toNat else none
  else
    if k.toNat < Fr.modulus then some (Fr.modulus - k.toNat) else none

/-- Match an expression equal to zero iff `x = k`, i.e., `x - k`, `k - x`, or negations thereof. -/
def matchSubConst (D : Defs) : Nat → Expr → Expr → Option Nat
  | 0, _, _ => none
  | fuel + 1, e, x =>
      match D.resolve e with
      | .neg a => matchSubConst D fuel a x
      | .add a (.const k) =>
          if a == x then matchConstNegNat k
          else match D.resolve a with
            | .neg a' => if a' == x && 0 ≤ k && k.toNat < Fr.modulus then some k.toNat else none
            | _ => none
      | .add (.const k) a =>
          if a == x then matchConstNegNat k
          else match D.resolve a with
            | .neg a' => if a' == x && 0 ≤ k && k.toNat < Fr.modulus then some k.toNat else none
            | _ => none
      | _ => none

/-- Match `select cond 0 diff` where `cond` is `(x == k₁ || ...)` and `diff = 0 ↔ x = k`. -/
def extractZeroOr? (D : Defs) (f : Bounds.UB) (e : Expr) : Option (Expr × List Nat) :=
  match D.resolve e with
  | .select cond (.const 0) diff =>
      match extractEqOrs D 32 cond with
      | some (x, ks) =>
          if Bounds.totalB f x then
            (matchSubConst D 8 diff x).map fun k => (x, k :: ks)
          else none
      | none => none
  | _ => none

/-- Rewrite one `.assert` or `.constrain _ .zero` if it checks membership of a total expression `x` in `[lo, lo+len)`. -/
def rewriteStmt (D : Defs) (f : Bounds.UB) (st : Stmt) : Stmt :=
  match st with
  | .assert cond _ =>
      match extractEqOrs D 32 cond with
      | some (x, ks) =>
          if Bounds.totalB f x then
            match contiguousRange? ks with
            | some (lo, len, w) =>
                .constrain (.add x (.const (-(lo : Int)))) (.below len w)
            | none => st
          else st
      | none =>
          match guardedPat? (D.resolve cond) with
          | some (pos, g, body) => rewriteGuarded D f st pos g body
          | none => st
  | .constrain e .zero =>
      match extractZeroOr? D f e with
      | some (x, ks) =>
          match contiguousRange? ks with
          | some (lo, len, w) =>
              .constrain (.add x (.const (-(lo : Int)))) (.below len w)
          | none => st
      | none =>
          match D.resolve e with
          | .select g b c =>
              let (pos, inner, ok) := if c == .const 0 then (true, b, true)
                else if b == .const 0 then (false, c, true)
                else (true, e, false)
              if ok && Bounds.isBit f g && Bounds.totalB f g then
                match extractZeroOr? D f inner with
                | some (x, ks) =>
                    match contiguousRange? ks with
                    | some (lo, len, w) =>
                        let shifted : Expr := .add x (.const (-(lo : Int)))
                        .constrain (if pos then .select g shifted (.const 0) else .select g (.const 0) shifted)
                          (.below len w)
                    | none => st
                | none => st
              else st
          | _ => st
  | _ => st

/-- Walk statements tracking `Defs` and `Bounds.UB`. -/
def stmts (D : Defs) (f : Bounds.UB) : List Stmt → List Stmt
  | [] => []
  | st :: rest =>
      rewriteStmt D f st :: stmts (D.after st) (Bounds.stmt f st).2 rest

end RangeOr

/-- Collapse disjunctive equality range checks (`x == lo || ... || x == hi`) into
    a single `.constrain` (`.below len w`) (`Pass.Sound`). -/
def Circuit.rangeOr (c : Circuit) : Circuit :=
  { c with body := (RangeOr.stmts ([] : Defs) (Bounds.init c.inputs []) c.body.toList).toArray }

end Damp.IR
