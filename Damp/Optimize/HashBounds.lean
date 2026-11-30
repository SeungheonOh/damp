/-
Value-range analysis enriched with byte-slot bounds from persistent hashes (`--O3`).

`Circuit.bounds` (`Damp/Optimize/Bounds.lean`) tracks upper bounds of variables
from range checks, bindings, witness results and assertions, while
`Circuit.hashRanges` (`Damp/Optimize/HashRanges.lean`) eliminates range checks
that precede a persistent hash. However, when a `persistent_hash` precedes a
derived expression—for example `DeadPhash` emitting `constrain (select c 0 v)
(.bits w)` after `v` was already hashed, or `ShareBranchPhash` merging two
complementary arms into `phash _ al (zipSel c as bs)`, or self-comparisons
`lt bits a a` on already-bounded variables—learning `(v, 2 ^ w - 1)` from
`Stmt.hashSlots` (including `GuardZero`-selected arms of `.select` slots, with
facts only from bindings of `select`s, `GuardZero.afterSelects`: the circuit
does not force a guarded-off read to 0) lets
standard value-range analysis drop those later checks and fold `lt bits a a` to 0.

Like `Circuit.hashRanges`, this relies on `AlignChecked` (that persistent
hashes fail on inputs exceeding their byte alignment, proved for
`Damp.Crypto.prims`), so it runs at `--O3` (`Pass.SoundFor Crypto.prims`).
Proved in `Damp/Proofs/Optimize/HashBounds.lean`.
-/
import Damp.Optimize.Bounds
import Damp.Optimize.HashRanges
import Damp.Optimize.ShareBranchPhash

namespace Damp.IR
namespace HashBounds
open Bounds

/-- Upper bounds on variables read as byte slots in `s` (either directly or inside
    a `GuardZero`-guarded `.select` arm), when not bound by `s` itself. -/
def hashFacts (D : Defs) (GZ : GuardZero) (s : Stmt) : UB :=
  s.hashSlots.flatMap fun
    | (.var v, w) => if !s.binds.contains v then [(v, 2 ^ w - 1)] else []
    | (.select c a b, w) =>
        let l := match a with
          | .var u =>
              if !s.binds.contains u && ShareBranchPhash.isGuardZero D GZ c true (.var u)
              then [(u, 2 ^ w - 1)] else []
          | _ => []
        let r := match b with
          | .var v =>
              if !s.binds.contains v && ShareBranchPhash.isGuardZero D GZ c false (.var v)
              then [(v, 2 ^ w - 1)] else []
          | _ => []
        l ++ r
    | _ => []

/-- `Bounds.decideLt` extended with `lt bits a a = 0` when `a` fits `bits` and
    cannot fail. -/
def decideLt (f : UB) (bits : Nat) (a b : Expr) : Option Bool :=
  if decide (bits < 255) && fits f bits a && fits f bits b && totalB f a && totalB f b then
    if a == b then some false else Bounds.decideLt f bits a b
  else none

/-- Rewrite an expression with what the bounds decide, including `lt bits a a = 0`. -/
def tighten (f : UB) : Expr → Expr
  | .add a b => .add (tighten f a) (tighten f b)
  | .mul a b => .mul (tighten f a) (tighten f b)
  | .neg a => .neg (tighten f a)
  | .eq a b => .eq (tighten f a) (tighten f b)
  | .select c a b => .select (tighten f c) (tighten f a) (tighten f b)
  | .disclose e => .disclose (tighten f e)
  | .lt bits a b =>
      match decideLt f bits a b with
      | some true => .const 1
      | some false => .const 0
      | none => .lt bits (tighten f a) (tighten f b)
  | .divmod quot bits a =>
      if decide (bits ≤ 248) && fits f bits a then
        if quot then
          if totalB f a then .const 0 else .divmod quot bits (tighten f a)
        else tighten f a
      else .divmod quot bits (tighten f a)
  | e => e

/-- Rewrite one statement: same checks and updates as `Bounds.stmt`, plus
    `hashFacts D GZ s` and `HashBounds.tighten`. -/
def stmt (D : Defs) (GZ : GuardZero) (f : UB) (s : Stmt) : List Stmt × Defs × GuardZero × UB :=
  let (_, f₁) := Bounds.stmt f s
  let out := match s with
    | .bind v hint e => [.bind v hint (tighten f e)]
    | .assert c msg => [.assert (tighten f c) msg]
    | .constrain e r => if implied f e r then [] else [.constrain (tighten f e) r]
    | .witness .. | .ledger .. | .bindVal .. | .constrainEq .. | .unpack .. | .witnessTyped ..
    | .ledgerTyped .. => [s]
  (out, D.after s, ShareBranchPhash.GuardZero.afterSelects GZ s, hashFacts D GZ s ++ f₁)

/-- Rewrite a list of statements in order, returning `(stmts, endD, endGZ, endF)`. -/
def stmts (D : Defs) (GZ : GuardZero) (f : UB) : List Stmt → List Stmt × Defs × GuardZero × UB
  | [] => ([], D, GZ, f)
  | s :: rest =>
      let (out, D', GZ', f') := stmt D GZ f s
      let (rest', D'', GZ'', f'') := stmts D' GZ' f' rest
      (out ++ rest', D'', GZ'', f'')

end HashBounds

/-- Value-range analysis enriched with byte-slot bounds from persistent hashes (`--O3`). -/
def Circuit.hashBounds (c : Circuit) : Circuit :=
  let r := HashBounds.stmts [] [] (Bounds.init c.inputs []) c.body.toList
  { c with body := r.1.toArray, outputs := c.mapNativeOutputs (HashBounds.tighten r.2.2.2) }

end Damp.IR
