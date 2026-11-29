/-
Soundness of `Circuit.foldDivmod` and `Circuit.foldHashes p`
(`Damp/Optimize/FoldHashes.lean`).

`Expr.foldK q hashes` preserves `Expr.evalVal p`, and so `Expr.eval p`, exactly
whenever it folds no hash or folds them with `q = p` (`Expr.foldK_evalVal`,
`Expr.foldK_eval`). Hence:

* `Circuit.foldDivmod_sound : Pass.Sound Circuit.foldDivmod` (it folds no
  hash, so it preserves evaluation at every `p`);
* `Circuit.foldHashes_soundFor (p) : Pass.SoundFor p (Circuit.foldHashes p)`:
  sound when the hash functions the circuit is run with are the ones the pass
  computed with. It is *not* `Pass.Sound`: run with other hash functions, a
  folded constant is not what the hash would give.

Both keep `checkLedger` (any `Circuit.mapExprs` does).
-/
import Damp.Optimize.FoldHashes
import Damp.Proofs.Optimize.SoundFor

namespace Damp.IR
open Damp.Zkir (Prims Value bytesToNatives)

theorem constsOf_eq : ∀ {xs : List Expr} {ks : List Int}, constsOf xs = some ks → xs = ks.map .const
  | [], ks, h => by simp [constsOf] at h; subst h; rfl
  | .const k :: xs, ks, h => by
      simp only [constsOf, Option.map_eq_some_iff] at h
      obtain ⟨ks', h', rfl⟩ := h
      simp [constsOf_eq h']
  | .var _ :: _, _, h | .add .. :: _, _, h | .mul .. :: _, _, h | .neg _ :: _, _, h
  | .lt .. :: _, _, h | .eq .. :: _, _, h | .select .. :: _, _, h | .hash _ :: _, _, h
  | .phash .. :: _, _, h | .divmod .. :: _, _, h | .invalid _ :: _, _, h
  | .disclose _ :: _, _, h | .zop .. :: _, _, h => by simp [constsOf] at h

theorem evalList_consts (p : Prims) (env : Env) :
    ∀ ks : List Int, Expr.evalList p env (ks.map .const) = some (ks.map Fr.ofInt)
  | [] => rfl
  | k :: ks => by simp [Expr.evalList, evalList_consts p env ks]

section
variable (p : Prims) (env : Env)

/-- Expressions with the same typed value have the same native value. -/
theorem Expr.eval_of_evalVal {p : Prims} {env : Env} {a b : Expr} (h : a.evalVal p env = b.evalVal p env) :
    a.eval p env = b.eval p env := by
  simp only [Expr.eval, h]

/-- The typed value of a canonical constant is the field element it was made from. -/
theorem canon_evalVal (x : Fr) : (canon x).evalVal p env = some (.native x) := by
  show some (Value.native (Fr.ofInt (Int.ofNat x.val))) = some (.native x)
  rw [Fr.ofInt_ofNat_val]

/-- The typed value of a transient hash, from the native values of its inputs. -/
theorem Expr.evalVal_hash (xs : List Expr) :
    (Expr.hash xs).evalVal p env = (Expr.evalList p env xs).map fun ys => .native (p.transientHash ys) := by
  rw [Expr.evalVal, ← Expr.evalValList_asNatives]
  cases Expr.evalValList p env xs with
  | none => rfl
  | some vs => cases has : asNatives vs <;> simp [has]

/-- The typed value of a persistent hash, from the native values of its inputs. -/
theorem Expr.evalVal_phash (high : Bool) (align : List Zkir.AlignAtom) (xs : List Expr) :
    (Expr.phash high align xs).evalVal p env =
      (Expr.evalList p env xs).bind fun ys => (p.persistentHash align ys).bind fun digest =>
        match bytesToNatives digest with
        | [lo, hi] => some (.native (if high then hi else lo))
        | _ => none := by
  rw [Expr.evalVal, ← Expr.evalValList_asNatives]
  cases Expr.evalValList p env xs with
  | none => rfl
  | some vs =>
      cases has : asNatives vs <;> simp [has]
      rfl

theorem foldDivmodConst_evalVal (quot : Bool) (bits : Nat) (a : Expr) :
    (foldDivmodConst quot bits a).evalVal p env = (Expr.divmod quot bits a).evalVal p env := by
  unfold foldDivmodConst
  split
  · split
    · rename_i k h
      rw [canon_evalVal]
      simp [Expr.evalVal, h]
    · rfl
  · rfl

theorem foldHashConst_evalVal (xs : List Expr) :
    (foldHashConst p xs).evalVal p env = (Expr.hash xs).evalVal p env := by
  unfold foldHashConst
  split
  · rename_i ks h
    rw [canon_evalVal, constsOf_eq h, Expr.evalVal_hash, evalList_consts]
    rfl
  · rfl

theorem foldPHashConst_evalVal (high : Bool) (align : List Zkir.AlignAtom) (xs : List Expr) :
    (foldPHashConst p high align xs).evalVal p env = (Expr.phash high align xs).evalVal p env := by
  unfold foldPHashConst
  split
  · rename_i ks h
    split
    · rename_i d hd
      split
      · rename_i lo hi hb
        rw [canon_evalVal, constsOf_eq h, Expr.evalVal_phash, evalList_consts]
        simp [hd, hb]
      · rfl
    · rfl
  · rfl

theorem foldDivmodConst_eval (quot : Bool) (bits : Nat) (a : Expr) :
    (foldDivmodConst quot bits a).eval p env = (Expr.divmod quot bits a).eval p env :=
  Expr.eval_of_evalVal (foldDivmodConst_evalVal p env quot bits a)

theorem foldHashConst_eval (xs : List Expr) :
    (foldHashConst p xs).eval p env = (Expr.hash xs).eval p env :=
  Expr.eval_of_evalVal (foldHashConst_evalVal p env xs)

theorem foldPHashConst_eval (high : Bool) (align : List Zkir.AlignAtom) (xs : List Expr) :
    (foldPHashConst p high align xs).eval p env = (Expr.phash high align xs).eval p env :=
  Expr.eval_of_evalVal (foldPHashConst_evalVal p env high align xs)

end

mutual
/-- Folding preserves the typed value at `p` exactly, when it folds no hash or
    folds them with `p` itself. -/
theorem Expr.foldK_evalVal (q : Prims) (hashes : Bool) (p : Prims) (hp : hashes = true → q = p) (env : Env) :
    ∀ e : Expr, (e.foldK q hashes).evalVal p env = e.evalVal p env
  | .add a b | .mul a b | .lt _ a b | .eq a b => by
      simp only [Expr.foldK, Expr.evalVal, Expr.foldK_evalVal q hashes p hp env a,
        Expr.foldK_evalVal q hashes p hp env b]
  | .neg a | .disclose a => by
      simp only [Expr.foldK, Expr.evalVal, Expr.foldK_evalVal q hashes p hp env a]
  | .select c a b => by
      simp only [Expr.foldK, Expr.evalVal, Expr.foldK_evalVal q hashes p hp env c,
        Expr.foldK_evalVal q hashes p hp env a, Expr.foldK_evalVal q hashes p hp env b]
  | .divmod quot bits a => by
      simp only [Expr.foldK, foldDivmodConst_evalVal, Expr.evalVal, Expr.foldK_evalVal q hashes p hp env a]
  | .hash xs => by
      simp only [Expr.foldK]
      cases hashes with
      | true =>
          cases hp rfl
          simp only [ite_true, foldHashConst_evalVal, Expr.evalVal, Expr.foldKList_evalVal q true q hp env xs]
      | false =>
          simp only [Bool.false_eq_true, ite_false, Expr.evalVal, Expr.foldKList_evalVal q false p hp env xs]
  | .phash high align xs => by
      simp only [Expr.foldK]
      cases hashes with
      | true =>
          cases hp rfl
          simp only [ite_true, foldPHashConst_evalVal, Expr.evalVal, Expr.foldKList_evalVal q true q hp env xs]
      | false =>
          simp only [Bool.false_eq_true, ite_false, Expr.evalVal, Expr.foldKList_evalVal q false p hp env xs]
  | .zop op args => by
      simp only [Expr.foldK, Expr.evalVal, Expr.foldKList_evalVal q hashes p hp env args]
  | .var _ => rfl
  | .const _ => rfl
  | .invalid _ => rfl
theorem Expr.foldKList_evalVal (q : Prims) (hashes : Bool) (p : Prims) (hp : hashes = true → q = p) (env : Env) :
    ∀ xs : List Expr, Expr.evalValList p env (Expr.foldKList q hashes xs) = Expr.evalValList p env xs
  | [] => rfl
  | x :: xs => by
      simp only [Expr.foldKList, Expr.evalValList, Expr.foldK_evalVal q hashes p hp env x,
        Expr.foldKList_evalVal q hashes p hp env xs]
end

/-- Folding preserves evaluation at `p` exactly, when it folds no hash or
    folds them with `p` itself. -/
theorem Expr.foldK_eval (q : Prims) (hashes : Bool) (p : Prims) (hp : hashes = true → q = p) (env : Env)
    (e : Expr) : (e.foldK q hashes).eval p env = e.eval p env :=
  Expr.eval_of_evalVal (Expr.foldK_evalVal q hashes p hp env e)

theorem Expr.foldKList_eval (q : Prims) (hashes : Bool) (p : Prims) (hp : hashes = true → q = p) (env : Env)
    (xs : List Expr) : Expr.evalList p env (Expr.foldKList q hashes xs) = Expr.evalList p env xs := by
  rw [← Expr.evalValList_asNatives, ← Expr.evalValList_asNatives, Expr.foldKList_evalVal q hashes p hp env xs]

/-- Folding `divmod` of constants is a sound pass. -/
theorem Circuit.foldDivmod_sound : Pass.Sound Circuit.foldDivmod :=
  Circuit.mapExprs_sound fun p env e => Expr.foldK_eval noPrims false p (fun h => nomatch h) env e

/-- Folding hashes of constants with `p` is sound when the hash functions are `p`. -/
theorem Circuit.foldHashes_soundFor (p : Prims) : Pass.SoundFor p (Circuit.foldHashes p) :=
  Circuit.mapExprs_soundFor fun env e => Expr.foldK_eval p true p (fun _ => rfl) env e

theorem Circuit.foldDivmod_checkLedger (c : Circuit) (h : c.checkLedger = .ok ()) :
    (Circuit.foldDivmod c).checkLedger = .ok () :=
  Circuit.mapExprs_checkLedger _ c h

theorem Circuit.foldHashes_checkLedger (p : Prims) (c : Circuit) (h : c.checkLedger = .ok ()) :
    (Circuit.foldHashes p c).checkLedger = .ok () :=
  Circuit.mapExprs_checkLedger _ c h

end Damp.IR
