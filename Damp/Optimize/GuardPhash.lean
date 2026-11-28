/-
Unwrap guard-selected inputs inside persistent hashes when an earlier hash already
proved the raw input fits its byte slot (`--O3`).

After `Circuit.ledgerReuse` forwards an unguarded read (for example `Kernel.self`,
a 32-byte value `[hi, lo]`) into a guarded branch, the branch's `phash`
operands see `select g hi 0, select g lo 0` (under guard `g`, or `select g 0 hi,
select g 0 lo` under `!g`). If an earlier unconditional statement already hashed
`hi` and `lo` at the same (or narrower) byte-slot widths, those `select`s can
be unwrapped back to `hi, lo` inside a `.ledger g` operand:
* when `g = 1`, `select g a 0 = a` (`select g 0 a = a` under `!g`), so the
  operands evaluate identically;
* when `g = 0`, the original `select` evaluates to `0` (`0 < 2 ^ w`), while
  the unwrapped `a` was already hashed at width `w' ≤ w` so `a < 2 ^ w` under
  `Damp.Crypto.prims` (`AlignChecked`), meaning both `phash`es succeed/fail
  together. Since `.ledger g` ignores operand values when `g = 0`, the step
  is identical (`Pass.SoundFor Crypto.prims`).
-/
import Damp.Optimize.MergeChecks
import Damp.Optimize.HashRanges

namespace Damp.IR
open Damp.Zkir (AlignAtom)

/-- Pair each input expression of a `phash` with the byte width it is read at
    (`some w` for byte slots, `none` for fields / compressed tails / shortfall).
    Always preserves the length and order of `xs`. -/
def alignWidths : List AlignAtom → List Expr → List (Expr × Option Nat)
  | [], xs => xs.map (·, none)
  | .compress :: _, xs => xs.map (·, none)
  | .field :: _, [] => []
  | .field :: al, x :: xs => (x, none) :: alignWidths al xs
  | .bytes n :: al, xs =>
      if xs.length < n / 31 + (if n % 31 ≠ 0 then 1 else 0) then xs.map (·, none)
      else if n % 31 = 0 then (xs.take (n / 31)).map (·, some 248) ++ alignWidths al (xs.drop (n / 31))
      else match xs with
        | [] => []
        | x :: rest =>
            (x, some (8 * (n % 31))) ::
              ((rest.take (n / 31)).map (·, some 248) ++ alignWidths al (rest.drop (n / 31)))

/-- Extract `(isPos, cond, arm)` when `e` is `select c a 0` or `select c 0 a`. -/
def asGuardSel : Expr → Option (Bool × Expr × Expr)
  | .select c a b =>
      if b == .const 0 then some (true, c, a)
      else if a == .const 0 then some (false, c, b)
      else none
  | _ => none

/-- Unwrap `x` if it is known to be `select c a 0` (matching guard `g`) or
    `select c 0 a` (matching `!g`), `a` was previously hashed at width `w' ≤ w`,
    and neither `x`, `c`, nor `a` mentions `reads`. -/
def unwrapArg (D : Defs) (S : List (Expr × Nat)) (g : Expr) (reads : List Var)
    (x : Expr) : Option Nat → Expr
  | none => x
  | some w =>
      match asGuardSel (D.resolve x) with
      | some (true, c, a) =>
          if (D.resolve g == c || D.resolve g == D.resolve c) &&
              S.any (fun (e, w') => e == a && decide (w' ≤ w)) &&
              (x.vars ++ c.vars ++ a.vars).all (fun v => !reads.contains v)
          then a else x
      | some (false, c, a) =>
          if (D.isNot g c || D.isNot g (D.resolve c)) &&
              S.any (fun (e, w') => e == a && decide (w' ≤ w)) &&
              (x.vars ++ c.vars ++ a.vars).all (fun v => !reads.contains v)
          then a else x
      | none => x

/-- Unwrap guarded `select` inputs of a top-level `phash` inside a ledger operand. -/
def guardPhashExpr (D : Defs) (S : List (Expr × Nat)) (g : Expr) (reads : List Var) : Expr → Expr
  | .phash h al xs => .phash h al ((alignWidths al xs).map fun p => unwrapArg D S g reads p.1 p.2)
  | e => e

/-- Rewrite a single statement using known definitions `D` and already-hashed
    byte slots `S`. Preserves `ledgerProblem`. -/
def guardPhashStmt (D : Defs) (S : List (Expr × Nat)) : Stmt → Stmt
  | .ledger g reads ops =>
      let ops' := ops.map (·.map (guardPhashExpr D S g reads))
      if (IR.ledgerProblem reads ops').isNone then .ledger g reads ops' else .ledger g reads ops
  | s => s

/-- Known byte slots after executing `s`. -/
def nextSlots (S : List (Expr × Nat)) (s : Stmt) : List (Expr × Nat) :=
  (s.hashSlots ++ S).filter fun (e, _) => e.vars.all fun v => !s.binds.contains v

/-- Forward scan unwrapping guarded `phash` inputs inside ledger statements. -/
def guardPhashGo (D : Defs) (S : List (Expr × Nat)) : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
      guardPhashStmt D S s :: guardPhashGo (D.after s) (nextSlots S s) rest

/-- Unwrap guard-selected `phash` operands already range-checked by prior hashes (`--O3`). -/
def Circuit.guardPhash (c : Circuit) : Circuit :=
  { c with body := (guardPhashGo [] [] c.body.toList).toArray }

end Damp.IR
