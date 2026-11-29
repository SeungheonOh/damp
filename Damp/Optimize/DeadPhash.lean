/-
Eliminate dead `persistent_hash` bindings (`--O3`).

`Emit.pruneDeadBinds` drops an unused `bind` only when its expression certainly
has a value (`Bounds.totalB`), because `Circuit.run` and the executor fail on a
failing expression even if its variable is never used. Since `Bounds.totalB` is
`false` for every `phash`, dead persistent hashes left behind by earlier passes
(especially `--ledger-opt` forwarding reads/writes) are kept by the emitter and
cost ~1,900–3,700 rows each.

With `Damp.Crypto.prims`, a `phash _ al xs` fails if and only if:
1. some argument expression in `xs` fails to evaluate,
2. the alignment `al` has `.compress` or `xs` has too few elements (`!alignShapeOk al xs`), or
3. some element of `xs` read as bytes under `al` fails to fit its byte-slot width
   (`alignSlots al xs`).

Therefore, when a `.bind v _ (.phash _ al xs)` has `v` dead (`!live.contains v`),
`alignShapeOk al xs`, and every input expression certainly evaluates
(`Bounds.totalBList ub xs`), the binding can be replaced by `.constrain e (.bits w)`
for each `(e, w) ∈ alignSlots al xs` not already known to fit `Bounds.fits ub w e`.
The subsequent `bounds2` / `simplify` / `hashRanges` passes in `--O3` then
deduplicate those range checks or eliminate them when a later live hash implies them.

Proved `Pass.SoundFor Crypto.prims` (`Circuit.deadPhash_soundFor`) and
`Pass.KeepsLedger` (`Circuit.deadPhash_checkLedger`) in
`Damp/Proofs/Optimize/DeadPhash.lean`.
-/
import Damp.Compile.Emit
import Damp.Optimize.HashRanges

namespace Damp.IR
open Damp.Zkir (AlignAtom)

/-- Whether `Crypto.binaryRepr al xs` has a valid alignment shape and enough
    elements in `xs` (all that can fail besides an element not fitting its
    byte width). -/
def alignShapeOk {α : Type} : List AlignAtom → List α → Bool
  | [], _ => true
  | .compress :: _, _ => false
  | .field :: al, _ :: xs => alignShapeOk al xs
  | .field :: _, [] => false
  | .bytes n :: al, xs =>
      let need := n / 31 + (if n % 31 ≠ 0 then 1 else 0)
      decide (need ≤ xs.length) && alignShapeOk al (xs.drop need)

/-- Range checks that replace a dead `phash` under `al` on `xs`, omitting slots
    already known to fit from `f`. -/
def deadPhashChecks (f : Bounds.UB) (al : List AlignAtom) (xs : List Expr) : List Stmt :=
  ((alignSlots al xs).filter fun (e, w) => !Bounds.fits f w e).map fun (e, w) => .constrain e (.bits w)

/-- State of the backward scan for `deadPhash`. -/
structure DeadPhashAcc where
  kept : List Stmt
  live : List Var

/-- Keep a statement in the backward scan. -/
def DeadPhashAcc.keep (s : Stmt) (acc : DeadPhashAcc) : DeadPhashAcc :=
  { kept := s :: acc.kept, live := Emit.uses s ++ acc.live }

/-- One step of the backward scan: replace a dead `phash` binding whose shape
    is valid and whose inputs are total with the byte-slot range checks not
    already implied by `s.2`. -/
def deadPhashStep (s : Stmt × Bounds.UB) (acc : DeadPhashAcc) : DeadPhashAcc :=
  match s.1 with
  | .bind v _ (.phash _ al xs) =>
      if !acc.live.contains v && alignShapeOk al xs && Bounds.totalBList s.2 xs then
        let cs := deadPhashChecks s.2 al xs
        { kept := cs ++ acc.kept, live := cs.flatMap Emit.uses ++ acc.live }
      else acc.keep s.1
  | _ => acc.keep s.1

/-- The backward scan over annotated statements. -/
def deadPhashList (ss : List (Stmt × Bounds.UB)) (out : List Var) : DeadPhashAcc :=
  ss.foldr deadPhashStep { kept := [], live := out }

/-- Replace dead `persistent_hash` bindings with their alignment range checks (`--O3`). -/
def Circuit.deadPhash (c : Circuit) : Circuit :=
  { c with body := (deadPhashList (Emit.annotate (Bounds.init c.inputs []) c.body.toList)
    (c.outputs.flatMap (·.1.vars))).kept.toArray }

end Damp.IR
