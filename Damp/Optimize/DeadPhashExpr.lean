/-
Eliminate dead bindings whose expressions contain `persistent_hash`
subexpressions (`--O3`, `Pass.SoundFor Crypto.prims`).

Generalizes `Circuit.deadPhash`: for any unused `.bind v _ e` where
`e.hasPhash` and every part of `e` has a known domain (`exprTotalWithPhash f e`),
drops the binding and emits `deadPhashChecks f al xs` for each `phash`
subexpression inside `e`. Subsequent `bounds2` / `simplify` / `hashRanges`
passes deduplicate or drop redundant range checks.
-/
import Damp.Optimize.DeadPhash

namespace Damp.IR
open Damp.Zkir (AlignAtom)

namespace DeadPhashExpr

mutual
/-- Whether `e` contains any `phash` subexpression. -/
def exprHasPhash : Expr → Bool
  | .var _ | .const _ | .invalid _ => false
  | .add a b | .mul a b | .lt _ a b | .eq a b => exprHasPhash a || exprHasPhash b
  | .neg a | .disclose a | .divmod _ _ a => exprHasPhash a
  | .select c a b => exprHasPhash c || exprHasPhash a || exprHasPhash b
  | .hash xs => exprHasPhashList xs
  | .phash .. => true
  | .zop _ args => exprHasPhashList args
def exprHasPhashList : List Expr → Bool
  | [] => false
  | x :: xs => exprHasPhash x || exprHasPhashList xs
end

mutual
/-- Whether `e` can fail only at `phash` byte-alignment checks given `f`. -/
def exprTotalWithPhash (f : Bounds.UB) : Expr → Bool
  | .var v => (f.lookup v).isSome
  | .const _ => true
  | .add a b | .mul a b | .eq a b => exprTotalWithPhash f a && exprTotalWithPhash f b
  | .neg a | .disclose a => exprTotalWithPhash f a
  | .divmod _ bits a => decide (bits ≤ 248) && exprTotalWithPhash f a
  | .select c a b =>
      Bounds.isBit f c && exprTotalWithPhash f c && exprTotalWithPhash f a && exprTotalWithPhash f b
  | .lt bits a b =>
      decide (bits < 255) && Bounds.fits f bits a && Bounds.fits f bits b &&
        exprTotalWithPhash f a && exprTotalWithPhash f b
  | .hash xs => exprTotalWithPhashList f xs
  | .phash _ al xs => alignShapeOk al xs && Bounds.totalBList f xs
  | .invalid _ | .zop .. => false
def exprTotalWithPhashList (f : Bounds.UB) : List Expr → Bool
  | [] => true
  | x :: xs => exprTotalWithPhash f x && exprTotalWithPhashList f xs
end

mutual
/-- Byte-slot range checks for every `phash` inside `e` not already implied by `f`. -/
def exprPhashChecks (f : Bounds.UB) : Expr → List Stmt
  | .var _ | .const _ | .invalid _ | .zop .. => []
  | .add a b | .mul a b | .lt _ a b | .eq a b => exprPhashChecks f a ++ exprPhashChecks f b
  | .neg a | .disclose a | .divmod _ _ a => exprPhashChecks f a
  | .select c a b => exprPhashChecks f c ++ exprPhashChecks f a ++ exprPhashChecks f b
  | .hash xs => exprPhashChecksList f xs
  | .phash _ al xs => deadPhashChecks f al xs
def exprPhashChecksList (f : Bounds.UB) : List Expr → List Stmt
  | [] => []
  | x :: xs => exprPhashChecks f x ++ exprPhashChecksList f xs
end

/-- Step of the backward dead-`phash`-expression elimination pass. -/
def step (sf : Stmt × Bounds.UB) (acc : DeadPhashAcc) : DeadPhashAcc :=
  match sf.1 with
  | .bind v _ e =>
      if !acc.live.contains v && exprHasPhash e && exprTotalWithPhash sf.2 e then
        let checks := exprPhashChecks sf.2 e
        { kept := checks ++ acc.kept, live := checks.flatMap Emit.uses ++ acc.live }
      else acc.keep sf.1
  | _ => acc.keep sf.1

/-- Fold `step` backward over annotated statements. -/
def foldGo (ss : List (Stmt × Bounds.UB)) (out : List Var) : DeadPhashAcc :=
  ss.foldr step { kept := [], live := out }

end DeadPhashExpr

/-- Eliminate dead bindings whose expressions contain `phash` subexpressions
    and replace them with their alignment checks (`--O3`, `Pass.SoundFor Crypto.prims`). -/
def Circuit.deadPhashExpr (c : Circuit) : Circuit :=
  let out := c.outputs.flatMap (·.1.vars)
  { c with
    body := (DeadPhashExpr.foldGo (Emit.annotate (Bounds.init c.inputs []) c.body.toList) out).kept.toArray }

end Damp.IR
