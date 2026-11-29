/-
Soundness and ledger well-formedness of `Circuit.deadPhashExpr`
(`Damp/Optimize/DeadPhashExpr.lean`, `Pass.SoundFor Crypto.prims`).
-/
import Damp.Optimize.DeadPhashExpr
import Damp.Proofs.Optimize.DeadPhash

namespace Damp.IR
namespace DeadPhashExpr
open Damp.Zkir (Prims Group AlignAtom)
open Damp.Emit

mutual
theorem exprPhashChecks_all_lt_255 (f : Bounds.UB) :
    ∀ (e : Expr) (st : Stmt),
      st ∈ exprPhashChecks f e → ∃ a w, st = .constrain a (.bits w) ∧ w < 255
  | .var _, _, h | .const _, _, h | .invalid _, _, h | .zop .., _, h => by simp [exprPhashChecks] at h
  | .add a b, st, h | .mul a b, st, h | .lt _ a b, st, h | .eq a b, st, h => by
      simp only [exprPhashChecks, List.mem_append] at h
      rcases h with h | h
      · exact exprPhashChecks_all_lt_255 f a st h
      · exact exprPhashChecks_all_lt_255 f b st h
  | .neg a, st, h | .disclose a, st, h | .divmod _ _ a, st, h => exprPhashChecks_all_lt_255 f a st h
  | .select c a b, st, h => by
      simp only [exprPhashChecks, List.mem_append] at h
      rcases h with (h | h) | h
      · exact exprPhashChecks_all_lt_255 f c st h
      · exact exprPhashChecks_all_lt_255 f a st h
      · exact exprPhashChecks_all_lt_255 f b st h
  | .hash xs, st, h => exprPhashChecksList_all_lt_255 f xs st h
  | .phash _ al xs, st, h => deadPhashChecks_all_lt_255 f al xs st h
theorem exprPhashChecksList_all_lt_255 (f : Bounds.UB) :
    ∀ (xs : List Expr) (st : Stmt),
      st ∈ exprPhashChecksList f xs → ∃ a w, st = .constrain a (.bits w) ∧ w < 255
  | [], _, h => by simp [exprPhashChecksList] at h
  | x :: xs, st, h => by
      simp only [exprPhashChecksList, List.mem_append] at h
      rcases h with h | h
      · exact exprPhashChecks_all_lt_255 f x st h
      · exact exprPhashChecksList_all_lt_255 f xs st h
end

theorem exprPhashChecks_local (f : Bounds.UB) (e : Expr) :
    ∀ st ∈ exprPhashChecks f e, Exec.Stmt.isLocal st = true := fun st h => by
  obtain ⟨a, w, rfl, _⟩ := exprPhashChecks_all_lt_255 f e st h
  rfl

private theorem execAll_app (p : Prims) : ∀ (a b : List Stmt) (s : RunState),
    execAll p (a ++ b) s = (execAll p a s).bind (execAll p b)
  | [], _, _ => rfl
  | st :: a, b, s => by
      simp only [List.cons_append, execAll, Option.bind_eq_bind]
      cases st.exec p s with
      | none => rfl
      | some mid => exact execAll_app p a b mid

private theorem deadPhashChecks_uses_sub (f : Bounds.UB) (al : List AlignAtom) (xs : List Expr) :
    ∀ u ∈ (deadPhashChecks f al xs).flatMap Emit.uses, u ∈ Expr.varsList xs := by
  intro u hu
  simp only [List.mem_flatMap] at hu
  obtain ⟨st, hst, hu⟩ := hu
  simp only [deadPhashChecks, List.mem_map, List.mem_filter, Prod.exists] at hst
  obtain ⟨e, w, ⟨hslot, _⟩, rfl⟩ := hst
  simp only [Emit.uses] at hu
  exact Damp.Emit.varsList_eq_flatMap (xs := xs) ▸
    List.mem_flatMap.mpr ⟨e, alignSlots_mem al xs (e, w) hslot, hu⟩

private theorem agree_append_left {A B : List Stmt} {e₁ e₂ : Env}
    (h : Agree ((A ++ B).flatMap Emit.uses) e₁ e₂) : Agree (A.flatMap Emit.uses) e₁ e₂ :=
  fun u hu => h u (by simp only [List.flatMap_append, List.mem_append]; exact Or.inl hu)

private theorem agree_append_right {A B : List Stmt} {e₁ e₂ : Env}
    (h : Agree ((A ++ B).flatMap Emit.uses) e₁ e₂) : Agree (B.flatMap Emit.uses) e₁ e₂ :=
  fun u hu => h u (by simp only [List.flatMap_append, List.mem_append]; exact Or.inr hu)

private theorem agree_symm {L : List Var} {e₁ e₂ : Env} (h : Agree L e₁ e₂) : Agree L e₂ e₁ :=
  fun u hu => (h u hu).symm

mutual
theorem execAll_exprPhashChecks_fwd {f : Bounds.UB} {e₁ e₂ : Env}
    {priv pub : List Fr} {groups : List Group} :
    ∀ (e : Expr) {x : Fr},
      Agree ((exprPhashChecks f e).flatMap Emit.uses) e₁ e₂ →
      e.eval Crypto.prims e₁ = some x →
      execAll Crypto.prims (exprPhashChecks f e) { env := e₂, priv, pub, groups } =
        some { env := e₂, priv, pub, groups }
  | .var _, _, _, _ | .const _, _, _, _ | .zop .., _, _, _ => rfl
  | .invalid _, _, _, he => by simp at he
  | .neg a, x, hag, he => by
      simp only [Expr.eval_neg, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨va, ha, _⟩ := he
      exact execAll_exprPhashChecks_fwd a hag ha
  | .disclose a, x, hag, he => by
      simp only [Expr.eval_disclose] at he
      exact execAll_exprPhashChecks_fwd a hag he
  | .divmod quot bits a, x, hag, he => by
      simp only [Expr.eval_divmod, Option.bind_eq_bind] at he
      by_cases hb : bits ≤ 248
      · simp only [hb, ↓reduceIte, Option.bind_eq_some_iff] at he
        obtain ⟨va, ha, _⟩ := he
        exact execAll_exprPhashChecks_fwd a hag ha
      · simp [hb] at he
  | .add a b, x, hag, he | .mul a b, x, hag, he | .eq a b, x, hag, he => by
      simp only [Expr.eval_add, Expr.eval_mul, Expr.eval_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨va, ha, vb, hb, _⟩ := he
      simp only [exprPhashChecks, execAll_app]
      rw [execAll_exprPhashChecks_fwd a (agree_append_left hag) ha, Option.bind_some]
      exact execAll_exprPhashChecks_fwd b (agree_append_right hag) hb
  | .lt bits a b, x, hag, he => by
      simp only [Expr.eval_lt, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨va, ha, vb, hb, _⟩ := he
      simp only [exprPhashChecks, execAll_app]
      rw [execAll_exprPhashChecks_fwd a (agree_append_left hag) ha, Option.bind_some]
      exact execAll_exprPhashChecks_fwd b (agree_append_right hag) hb
  | .select c a b, x, hag, he => by
      simp only [Expr.eval_select, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨vc, hc, va, ha, vb, hb, _⟩ := he
      simp only [exprPhashChecks, execAll_app]
      rw [execAll_exprPhashChecks_fwd c (agree_append_left (agree_append_left hag)) hc, Option.bind_some]
      rw [execAll_exprPhashChecks_fwd a (agree_append_right (agree_append_left hag)) ha, Option.bind_some]
      exact execAll_exprPhashChecks_fwd b (agree_append_right hag) hb
  | .hash xs, x, hag, he => by
      simp only [Expr.eval_hash, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨ys, hys, _⟩ := he
      exact execAll_exprPhashChecksList_fwd xs hag hys
  | .phash h al xs, x, hag, he => by
      obtain ⟨vals, hxs, hbin⟩ := eval_phash_some he
      exact execAll_deadPhashChecks_fwd hag hxs hbin
theorem execAll_exprPhashChecksList_fwd {f : Bounds.UB} {e₁ e₂ : Env}
    {priv pub : List Fr} {groups : List Group} :
    ∀ (xs : List Expr) {ys : List Fr},
      Agree ((exprPhashChecksList f xs).flatMap Emit.uses) e₁ e₂ →
      Expr.evalList Crypto.prims e₁ xs = some ys →
      execAll Crypto.prims (exprPhashChecksList f xs) { env := e₂, priv, pub, groups } =
        some { env := e₂, priv, pub, groups }
  | [], _, _, _ => rfl
  | x :: xs, ys, hag, hxs => by
      simp only [Expr.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff] at hxs
      obtain ⟨vy, hy, vys, hys, _⟩ := hxs
      simp only [exprPhashChecksList, execAll_app]
      rw [execAll_exprPhashChecks_fwd x (agree_append_left hag) hy, Option.bind_some]
      exact execAll_exprPhashChecksList_fwd xs (agree_append_right hag) hys
end

private theorem checks_rev_left {s₁ s₂ : RunState}
    {A B : List Stmt} (hA : ∀ st ∈ A, ∃ a w, st = .constrain a (.bits w) ∧ w < 255) :
    execAll Crypto.prims (A ++ B) s₁ = some s₂ →
    execAll Crypto.prims A s₁ = some s₁ ∧ execAll Crypto.prims B s₁ = some s₂ := by
  intro h
  rw [execAll_app] at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨mid, h1, h2⟩ := h
  obtain ⟨rfl, _⟩ := execAll_deadPhashChecks_rev hA h1
  exact ⟨h1, h2⟩

mutual
theorem eval_exprPhash_of_checks {f : Bounds.UB} {e₁ e₂ : Env}
    {priv pub : List Fr} {groups : List Group} (hf : Bounds.Holds e₁ f) :
    ∀ (e : Expr) {s₂ : RunState},
      exprTotalWithPhash f e = true →
      Agree ((exprPhashChecks f e).flatMap Emit.uses) e₁ e₂ →
      execAll Crypto.prims (exprPhashChecks f e) { env := e₂, priv, pub, groups } = some s₂ →
      s₂ = { env := e₂, priv, pub, groups } ∧ ∃ x, e.eval Crypto.prims e₁ = some x
  | .var v, s₂, ht, _, hr => by
      simp only [exprPhashChecks, execAll, Option.some.injEq] at hr
      exact ⟨hr.symm, Bounds.totalB_eval Crypto.prims hf (.var v) (by simpa [Bounds.totalB, exprTotalWithPhash] using ht)⟩
  | .const k, s₂, _, _, hr => by
      simp only [exprPhashChecks, execAll, Option.some.injEq] at hr
      exact ⟨hr.symm, _, rfl⟩
  | .invalid _, _, ht, _, _ | .zop .., _, ht, _, _ => by simp [exprTotalWithPhash] at ht
  | .add a b, s₂, ht, hag, hr => by
      simp only [exprTotalWithPhash, Bool.and_eq_true] at ht
      obtain ⟨hr1, hr2⟩ := checks_rev_left (exprPhashChecks_all_lt_255 f a) hr
      obtain ⟨_, va, ha⟩ := eval_exprPhash_of_checks hf a ht.1 (agree_append_left hag) hr1
      obtain ⟨hs2, vb, hb⟩ := eval_exprPhash_of_checks hf b ht.2 (agree_append_right hag) hr2
      exact ⟨hs2, va + vb, by simp [Option.bind_eq_bind, Option.pure_def, ha, hb]⟩
  | .mul a b, s₂, ht, hag, hr => by
      simp only [exprTotalWithPhash, Bool.and_eq_true] at ht
      obtain ⟨hr1, hr2⟩ := checks_rev_left (exprPhashChecks_all_lt_255 f a) hr
      obtain ⟨_, va, ha⟩ := eval_exprPhash_of_checks hf a ht.1 (agree_append_left hag) hr1
      obtain ⟨hs2, vb, hb⟩ := eval_exprPhash_of_checks hf b ht.2 (agree_append_right hag) hr2
      exact ⟨hs2, va * vb, by simp [Option.bind_eq_bind, Option.pure_def, ha, hb]⟩
  | .eq a b, s₂, ht, hag, hr => by
      simp only [exprTotalWithPhash, Bool.and_eq_true] at ht
      obtain ⟨hr1, hr2⟩ := checks_rev_left (exprPhashChecks_all_lt_255 f a) hr
      obtain ⟨_, va, ha⟩ := eval_exprPhash_of_checks hf a ht.1 (agree_append_left hag) hr1
      obtain ⟨hs2, vb, hb⟩ := eval_exprPhash_of_checks hf b ht.2 (agree_append_right hag) hr2
      exact ⟨hs2, Fr.ofBool (decide (va = vb)), by simp [Option.bind_eq_bind, Option.pure_def, ha, hb]⟩
  | .neg a, s₂, ht, hag, hr => by
      obtain ⟨hs2, va, ha⟩ := eval_exprPhash_of_checks hf a ht hag hr
      exact ⟨hs2, -va, by simp [Option.bind_eq_bind, Option.pure_def, ha]⟩
  | .disclose a, s₂, ht, hag, hr => by
      obtain ⟨hs2, va, ha⟩ := eval_exprPhash_of_checks hf a ht hag hr
      exact ⟨hs2, va, by simp [ha]⟩
  | .divmod quot bits a, s₂, ht, hag, hr => by
      simp only [exprTotalWithPhash, Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨hs2, va, ha⟩ := eval_exprPhash_of_checks hf a ht.2 hag hr
      exact ⟨hs2, Fr.ofNat (if quot then va.val / 2 ^ bits else va.val % 2 ^ bits),
        by simp [Option.bind_eq_bind, Option.pure_def, ha, ht.1]⟩
  | .lt bits a b, s₂, ht, hag, hr => by
      simp only [exprTotalWithPhash, Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨⟨⟨⟨hbits, hfa⟩, hfb⟩, hta⟩, htb⟩ := ht
      obtain ⟨hr1, hr2⟩ := checks_rev_left (exprPhashChecks_all_lt_255 f a) hr
      obtain ⟨_, va, ha⟩ := eval_exprPhash_of_checks hf a hta (agree_append_left hag) hr1
      obtain ⟨hs2, vb, hb⟩ := eval_exprPhash_of_checks hf b htb (agree_append_right hag) hr2
      have h1 := Bounds.fits_spec Crypto.prims hf hfa ha
      have h2 := Bounds.fits_spec Crypto.prims hf hfb hb
      refine ⟨hs2, Fr.ofBool (decide (va.val < vb.val)), ?_⟩
      simp [Option.bind_eq_bind, Option.pure_def, ha, hb, Zkir.fitsBits, Zkir.frBits, hbits, h1, h2]
  | .select c a b, s₂, ht, hag, hr => by
      simp only [exprTotalWithPhash, Bool.and_eq_true] at ht
      obtain ⟨⟨⟨hbit, htc⟩, hta⟩, htb⟩ := ht
      simp only [exprPhashChecks, List.append_assoc] at hr
      obtain ⟨hr1c, hr2⟩ := checks_rev_left (exprPhashChecks_all_lt_255 f c) hr
      obtain ⟨hr1a, hr1b⟩ := checks_rev_left (exprPhashChecks_all_lt_255 f a) hr2
      obtain ⟨_, vc, hc⟩ := eval_exprPhash_of_checks hf c htc (agree_append_left (agree_append_left hag)) hr1c
      obtain ⟨_, va, ha⟩ := eval_exprPhash_of_checks hf a hta (agree_append_right (agree_append_left hag)) hr1a
      obtain ⟨hs2, vb, hb⟩ := eval_exprPhash_of_checks hf b htb (agree_append_right hag) hr1b
      obtain ⟨bc, hbc, _⟩ := asBool_of_zero_or_one (Bounds.isBit_spec Crypto.prims hf hbit hc)
      exact ⟨hs2, if bc then va else vb,
        by simp [Option.bind_eq_bind, Option.pure_def, hc, ha, hb, hbc]⟩
  | .hash xs, s₂, ht, hag, hr => by
      obtain ⟨hs2, ys, hys⟩ := evalList_exprPhash_of_checks hf xs ht hag hr
      exact ⟨hs2, Crypto.prims.transientHash ys,
        by simp [Option.bind_eq_bind, Option.pure_def, hys]⟩
  | .phash h al xs, s₂, ht, hag, hr => by
      simp only [exprTotalWithPhash, Bool.and_eq_true] at ht
      obtain ⟨hs2, hck⟩ := execAll_deadPhashChecks_rev (deadPhashChecks_all_lt_255 f al xs) hr
      refine ⟨hs2, eval_phash_of_checks (h := h) hf ht.1 ht.2 hag hck⟩
theorem evalList_exprPhash_of_checks {f : Bounds.UB} {e₁ e₂ : Env}
    {priv pub : List Fr} {groups : List Group} (hf : Bounds.Holds e₁ f) :
    ∀ (xs : List Expr) {s₂ : RunState},
      exprTotalWithPhashList f xs = true →
      Agree ((exprPhashChecksList f xs).flatMap Emit.uses) e₁ e₂ →
      execAll Crypto.prims (exprPhashChecksList f xs) { env := e₂, priv, pub, groups } = some s₂ →
      s₂ = { env := e₂, priv, pub, groups } ∧ ∃ ys, Expr.evalList Crypto.prims e₁ xs = some ys
  | [], s₂, _, _, hr => by
      simp only [exprPhashChecksList, execAll, Option.some.injEq] at hr
      exact ⟨hr.symm, [], rfl⟩
  | x :: xs, s₂, ht, hag, hr => by
      simp only [exprTotalWithPhashList, Bool.and_eq_true] at ht
      obtain ⟨hr1, hr2⟩ := checks_rev_left (exprPhashChecks_all_lt_255 f x) hr
      obtain ⟨_, y, hy⟩ := eval_exprPhash_of_checks hf x ht.1 (agree_append_left hag) hr1
      obtain ⟨hs2, ys, hys⟩ := evalList_exprPhash_of_checks hf xs ht.2 (agree_append_right hag) hr2
      exact ⟨hs2, y :: ys, by simp [Expr.evalList, Option.bind_eq_bind, Option.pure_def, hy, hys]⟩
end

theorem step_cases (sf : Stmt × Bounds.UB) (acc : DeadPhashAcc) :
    step sf acc = acc.keep sf.1 ∨
      ∃ v hint e, sf.1 = .bind v hint e ∧
        acc.live.contains v = false ∧ exprHasPhash e = true ∧
        exprTotalWithPhash sf.2 e = true ∧
        step sf acc = { kept := exprPhashChecks sf.2 e ++ acc.kept,
                        live := (exprPhashChecks sf.2 e).flatMap Emit.uses ++ acc.live } := by
  unfold step
  cases sf.1 with
  | bind v hint e =>
      by_cases hc : (!acc.live.contains v && exprHasPhash e && exprTotalWithPhash sf.2 e) = true
      · simp only [hc, ite_true]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact Or.inr ⟨v, hint, e, rfl, hc.1.1, hc.1.2, hc.2, rfl⟩
      · have hcf : (!acc.live.contains v && exprHasPhash e && exprTotalWithPhash sf.2 e) = false :=
          Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ite_false]; exact Or.inl trivial
  | assert _ _ | constrain _ _ | witness _ _ _ _ _ | ledger _ _ _ | bindVal _ _ _
  | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ => exact Or.inl rfl

theorem foldGo_run_fwd (out : List Var) :
    ∀ (ss : List (Stmt × Bounds.UB)) (e₁ e₂ : Env) (priv pub : List Fr) (groups : List Group) (s₁ : RunState),
      Agree (foldGo ss out).live e₁ e₂ →
      execAll Crypto.prims (ss.map (·.1)) { env := e₁, priv, pub, groups } = some s₁ →
      ∃ e₂', execAll Crypto.prims (foldGo ss out).kept { env := e₂, priv, pub, groups }
          = some { env := e₂', priv := s₁.priv, pub := s₁.pub, groups := s₁.groups } ∧
        Agree out s₁.env e₂'
  | [], e₁, e₂, priv, pub, groups, s₁, h, hrun => by
      simp only [List.map_nil, execAll, Option.some.injEq] at hrun
      subst hrun; exact ⟨e₂, rfl, h⟩
  | (st, f) :: rest, e₁, e₂, priv, pub, groups, s₁, h, hrun => by
      simp only [List.map_cons, execAll] at hrun
      cases hst : st.exec Crypto.prims { env := e₁, priv, pub, groups } with
      | none => simp [hst] at hrun
      | some mid =>
          simp only [hst, Option.bind_eq_bind, Option.bind_some] at hrun
          have hfold : foldGo ((st, f) :: rest) out = step (st, f) (foldGo rest out) := rfl
          rw [hfold] at h ⊢
          rcases step_cases (st, f) (foldGo rest out) with
            hkeep | ⟨v, hint, e, hst', hv, _, _, hdrop⟩
          · rw [hkeep] at h ⊢
            obtain ⟨e₂m, hst₂, hag⟩ := stmt_congr Crypto.prims st e₁ e₂ priv pub groups mid h hst
            simp only [DeadPhashAcc.keep, execAll, hst₂, Option.bind_eq_bind, Option.bind_some]
            exact foldGo_run_fwd out rest mid.env e₂m mid.priv mid.pub mid.groups s₁ hag.right hrun
          · simp only at hst'
            subst hst'
            rw [hdrop] at h ⊢
            simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.pure_def, Option.some.injEq] at hst
            obtain ⟨x, hx, rfl⟩ := hst
            have hcs := execAll_exprPhashChecks_fwd (f := f) (priv := priv) (pub := pub) (groups := groups)
              e h.left hx
            rw [execAll_app, hcs, Option.bind_some]
            have hnot : v ∉ (foldGo rest out).live := fun hmem => by
              have : (foldGo rest out).live.contains v = true := by simpa using hmem
              rw [hv] at this; exact absurd this (by simp)
            exact foldGo_run_fwd out rest (e₁.set v x) e₂ priv pub groups s₁
              (h.right.set_left v x hnot) hrun

theorem foldGo_run_rev (out : List Var) :
    ∀ (f : Bounds.UB) (ss : List Stmt) (e₁ e₂ : Env) (priv pub : List Fr) (groups : List Group) (s₂ : RunState),
      Bounds.Holds e₁ f →
      Agree (foldGo (annotate f ss) out).live e₁ e₂ →
      execAll Crypto.prims (foldGo (annotate f ss) out).kept { env := e₂, priv, pub, groups } = some s₂ →
      ∃ e₁', execAll Crypto.prims ss { env := e₁, priv, pub, groups }
          = some { env := e₁', priv := s₂.priv, pub := s₂.pub, groups := s₂.groups } ∧
        Agree out e₁' s₂.env
  | _, [], e₁, e₂, priv, pub, groups, s₂, _, h, hrun => by
      simp only [annotate, foldGo, List.foldr_nil, execAll, Option.some.injEq] at hrun h ⊢
      subst hrun; exact ⟨e₁, rfl, h⟩
  | f, st :: rest, e₁, e₂, priv, pub, groups, s₂, hf, h, hrun => by
      have hfold : foldGo (annotate f (st :: rest)) out =
          step (st, f) (foldGo (annotate (Bounds.stmt f st).2 rest) out) := rfl
      rw [hfold] at h hrun
      rcases step_cases (st, f) (foldGo (annotate (Bounds.stmt f st).2 rest) out) with
        hkeep | ⟨v, hint, e, hst', hv, _, htot, hdrop⟩
      · rw [hkeep] at h hrun
        simp only [DeadPhashAcc.keep, execAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun h
        obtain ⟨mid, hst₂, hrest⟩ := hrun
        obtain ⟨e₁m, hst₁, hag⟩ := stmt_congr Crypto.prims st e₂ e₁ priv pub groups mid (agree_symm h) hst₂
        have hf' := (Bounds.stmt_exec Crypto.prims hf st).2 _ hst₁
        obtain ⟨e₁', hrun₁, hag'⟩ := foldGo_run_rev out _ rest e₁m mid.env mid.priv mid.pub mid.groups s₂
          hf' (agree_symm hag.right) hrest
        refine ⟨e₁', ?_, hag'⟩
        simp only [execAll, hst₁, Option.bind_eq_bind, Option.bind_some]
        exact hrun₁
      · simp only at hst'
        subst hst'
        rw [hdrop] at h hrun
        rw [execAll_app] at hrun
        simp only [Option.bind_eq_some_iff] at hrun
        obtain ⟨mid, hcs, hrest⟩ := hrun
        obtain ⟨rfl, x, hx⟩ := eval_exprPhash_of_checks hf e htot h.left hcs
        have hst₁ : (Stmt.bind v hint e).exec Crypto.prims { env := e₁, priv, pub, groups } =
            some { env := e₁.set v x, priv, pub, groups } := by
          simp [Stmt.exec, hx]
        have hf' := (Bounds.stmt_exec Crypto.prims hf (.bind v hint e)).2 _ hst₁
        have hnot : v ∉ (foldGo (annotate (Bounds.stmt f (.bind v hint e)).2 rest) out).live := fun hmem => by
          have : (foldGo (annotate (Bounds.stmt f (.bind v hint e)).2 rest) out).live.contains v = true := by
            simpa using hmem
          rw [hv] at this; exact absurd this (by simp)
        obtain ⟨e₁', hrun₁, hag'⟩ := foldGo_run_rev out _ rest (e₁.set v x) e₂ priv pub groups s₂
          hf' (h.right.set_left v x hnot) hrest
        refine ⟨e₁', ?_, hag'⟩
        simp only [execAll, hst₁, Option.bind_eq_bind, Option.bind_some]
        exact hrun₁

theorem foldGo_steps_fwd {ω σ : Type} (O : Exec.Oracles ω σ) (out : List Var) :
    ∀ (ss : List (Stmt × Bounds.UB)) (e₁ e₂ : Env) (priv pub : List Fr) (groups : List Group)
      (private_ : ω) (ledger : σ) (s₁ : Exec.State ω σ),
      Agree (foldGo ss out).live e₁ e₂ →
      Exec.steps Crypto.prims O (ss.map (·.1)) { env := e₁, priv, pub, groups, private_, ledger } = some s₁ →
      ∃ e₂', Exec.steps Crypto.prims O (foldGo ss out).kept
          { env := e₂, priv, pub, groups, private_, ledger } = some { s₁ with env := e₂' } ∧
        Agree out s₁.env e₂'
  | [], e₁, e₂, priv, pub, groups, private_, ledger, s₁, h, hrun => by
      simp only [List.map_nil, Exec.steps, Option.some.injEq] at hrun
      subst hrun; exact ⟨e₂, rfl, h⟩
  | (st, f) :: rest, e₁, e₂, priv, pub, groups, private_, ledger, s₁, h, hrun => by
      simp only [List.map_cons, Exec.steps] at hrun
      cases hst : Exec.step Crypto.prims O { env := e₁, priv, pub, groups, private_, ledger } st with
      | none => simp [hst] at hrun
      | some mid =>
          simp only [hst, Option.bind_eq_bind, Option.bind_some] at hrun
          have hfold : foldGo ((st, f) :: rest) out = step (st, f) (foldGo rest out) := rfl
          rw [hfold] at h ⊢
          rcases step_cases (st, f) (foldGo rest out) with
            hkeep | ⟨v, hint, e, hst', hv, _, _, hdrop⟩
          · rw [hkeep] at h ⊢
            obtain ⟨e₂m, hst₂, hag⟩ := step_congr Crypto.prims O st e₁ e₂ priv pub groups private_ ledger mid h hst
            simp only [DeadPhashAcc.keep, Exec.steps, hst₂, Option.bind_eq_bind, Option.bind_some]
            exact foldGo_steps_fwd O out rest mid.env e₂m mid.priv mid.pub mid.groups
              mid.private_ mid.ledger s₁ hag.right hrun
          · simp only at hst'
            subst hst'
            rw [hdrop] at h ⊢
            simp only [Exec.step, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.pure_def, Option.some.injEq] at hst
            obtain ⟨x, hx, rfl⟩ := hst
            have hcs := execAll_exprPhashChecks_fwd (f := f) (priv := []) (pub := []) (groups := [])
              e h.left hx
            rw [Exec.steps_append, Exec.steps_local Crypto.prims O _ (exprPhashChecks_local f e)]
            simp only [Exec.State.toRun]
            rw [hcs]
            simp only [Option.map_some, Option.bind_some]
            have hnot : v ∉ (foldGo rest out).live := fun hmem => by
              have : (foldGo rest out).live.contains v = true := by simpa using hmem
              rw [hv] at this; exact absurd this (by simp)
            exact foldGo_steps_fwd O out rest (e₁.set v x) e₂ priv pub groups private_ ledger s₁
              (h.right.set_left v x hnot) hrun

theorem foldGo_steps_rev {ω σ : Type} (O : Exec.Oracles ω σ) (out : List Var) :
    ∀ (f : Bounds.UB) (ss : List Stmt) (e₁ e₂ : Env) (priv pub : List Fr) (groups : List Group)
      (private_ : ω) (ledger : σ) (s₂ : Exec.State ω σ),
      Bounds.Holds e₁ f →
      Agree (foldGo (annotate f ss) out).live e₁ e₂ →
      Exec.steps Crypto.prims O (foldGo (annotate f ss) out).kept
          { env := e₂, priv, pub, groups, private_, ledger } = some s₂ →
      ∃ e₁', Exec.steps Crypto.prims O ss { env := e₁, priv, pub, groups, private_, ledger }
          = some { s₂ with env := e₁' } ∧
        Agree out e₁' s₂.env
  | _, [], e₁, e₂, priv, pub, groups, private_, ledger, s₂, _, h, hrun => by
      simp only [annotate, foldGo, List.foldr_nil, Exec.steps, Option.some.injEq] at hrun h ⊢
      subst hrun; exact ⟨e₁, rfl, h⟩
  | f, st :: rest, e₁, e₂, priv, pub, groups, private_, ledger, s₂, hf, h, hrun => by
      have hfold : foldGo (annotate f (st :: rest)) out =
          step (st, f) (foldGo (annotate (Bounds.stmt f st).2 rest) out) := rfl
      rw [hfold] at h hrun
      rcases step_cases (st, f) (foldGo (annotate (Bounds.stmt f st).2 rest) out) with
        hkeep | ⟨v, hint, e, hst', hv, _, htot, hdrop⟩
      · rw [hkeep] at h hrun
        simp only [DeadPhashAcc.keep, Exec.steps, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun h
        obtain ⟨mid, hst₂, hrest⟩ := hrun
        obtain ⟨e₁m, hst₁, hag⟩ := step_congr Crypto.prims O st e₂ e₁ priv pub groups private_ ledger mid
          (agree_symm h) hst₂
        have hf' := (Bounds.stmt_step Crypto.prims O hf st).2 _ hst₁
        obtain ⟨e₁', hrun₁, hag'⟩ := foldGo_steps_rev O out _ rest e₁m mid.env mid.priv mid.pub mid.groups
          mid.private_ mid.ledger s₂ hf' (agree_symm hag.right) hrest
        refine ⟨e₁', ?_, hag'⟩
        simp only [Exec.steps, hst₁, Option.bind_eq_bind, Option.bind_some]
        exact hrun₁
      · simp only at hst'
        subst hst'
        rw [hdrop] at h hrun
        rw [Exec.steps_append, Exec.steps_local Crypto.prims O _ (exprPhashChecks_local f e)] at hrun
        simp only [Exec.State.toRun, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrun
        obtain ⟨mid, ⟨r, hcs, rfl⟩, hrest⟩ := hrun
        obtain ⟨hr, x, hx⟩ := eval_exprPhash_of_checks hf e htot h.left hcs
        rw [hr] at hrest
        have hst₁ : Exec.step Crypto.prims O { env := e₁, priv, pub, groups, private_, ledger }
            (.bind v hint e) =
            some { env := e₁.set v x, priv, pub, groups, private_, ledger } := by
          simp [Exec.step, hx]
        have hf' := (Bounds.stmt_step Crypto.prims O hf (.bind v hint e)).2 _ hst₁
        have hnot : v ∉ (foldGo (annotate (Bounds.stmt f (.bind v hint e)).2 rest) out).live := fun hmem => by
          have : (foldGo (annotate (Bounds.stmt f (.bind v hint e)).2 rest) out).live.contains v = true := by
            simpa using hmem
          rw [hv] at this; exact absurd this (by simp)
        obtain ⟨e₁', hrun₁, hag'⟩ := foldGo_steps_rev O out _ rest (e₁.set v x) e₂ priv pub groups
          private_ ledger s₂ hf' (h.right.set_left v x hnot) hrest
        refine ⟨e₁', ?_, hag'⟩
        simp only [Exec.steps, hst₁, Option.bind_eq_bind, Option.bind_some]
        exact hrun₁

theorem foldGo_ledgerProblem (out : List Var) :
    ∀ (ss : List (Stmt × Bounds.UB)), (∀ s ∈ ss, s.1.ledgerProblem = none) →
      ∀ s ∈ (foldGo ss out).kept, s.ledgerProblem = none
  | [], _ => by simp [foldGo]
  | (st, f) :: rest, h => by
      have ih := foldGo_ledgerProblem out rest (fun s hs => h s (List.mem_cons_of_mem _ hs))
      have hs := h (st, f) (List.mem_cons_self ..)
      have hfold : foldGo ((st, f) :: rest) out = step (st, f) (foldGo rest out) := rfl
      rw [hfold]
      rcases step_cases (st, f) (foldGo rest out) with
        hkeep | ⟨_, _, e, _, _, _, _, hdrop⟩
      · rw [hkeep]
        intro s hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hs
        · exact ih s hm
      · rw [hdrop]
        intro s hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨a, w, rfl, _⟩ := exprPhashChecks_all_lt_255 f e s hm
          rfl
        · exact ih s hm

end DeadPhashExpr

open Damp.Zkir (Prims Group)

theorem Circuit.deadPhashExpr_run_eq (c : Circuit) (inputs priv pub : List Fr) :
    c.deadPhashExpr.run Crypto.prims inputs priv pub = c.run Crypto.prims inputs priv pub := by
  have hin : c.deadPhashExpr.inputs = c.inputs := rfl
  have hout : c.deadPhashExpr.outputs = c.outputs := rfl
  have hbody : c.deadPhashExpr.body.toList =
      (DeadPhashExpr.foldGo (Damp.Emit.annotate (Bounds.init c.inputs []) c.body.toList) (c.outputs.flatMap (·.1.vars))).kept := by
    simp [Circuit.deadPhashExpr]
  cases hc : c.run Crypto.prims inputs priv pub with
  | none =>
      cases hd : c.deadPhashExpr.run Crypto.prims inputs priv pub with
      | none => rfl
      | some o =>
          exfalso
          simp only [Circuit.run, hin, hout, hbody, Option.bind_eq_bind] at hc hd
          cases henv : bindInputs Crypto.prims (fun _ => .native 0) c.inputs inputs with
          | none => simp [henv] at hd
          | some env =>
              simp only [henv, Option.bind_some] at hc hd
              cases hrun : execAll Crypto.prims
                  (DeadPhashExpr.foldGo (Damp.Emit.annotate (Bounds.init c.inputs []) c.body.toList) (c.outputs.flatMap (·.1.vars))).kept
                  { env, priv, pub } with
              | none => simp [hrun] at hd
              | some s₂ =>
                  simp only [hrun, Option.bind_some] at hd
                  obtain ⟨e₁', hrun₁, hag⟩ := DeadPhashExpr.foldGo_run_rev (c.outputs.flatMap (·.1.vars))
                    _ c.body.toList env env priv pub [] s₂
                    (Bounds.init_holds _ c.inputs [] _ inputs (Bounds.holds_nil _) henv) (fun _ _ => rfl) hrun
                  have hgroups : ({ env, priv, pub } : RunState) = { env, priv, pub, groups := [] } := rfl
                  rw [hgroups, hrun₁] at hc
                  simp only [Option.bind_some] at hc
                  have houts := Damp.Emit.evalOutputs_congr Crypto.prims c.outputs hag
                  rw [houts, hd] at hc
                  cases hc
  | some o =>
      simp only [Circuit.run, hin, hout, hbody, Option.bind_eq_bind] at hc ⊢
      cases henv : bindInputs Crypto.prims (fun _ => .native 0) c.inputs inputs with
      | none => simp [henv] at hc
      | some env =>
          simp only [henv, Option.bind_some] at hc ⊢
          cases hrun : execAll Crypto.prims c.body.toList { env, priv, pub } with
          | none => simp [hrun] at hc
          | some s₁ =>
              simp only [hrun, Option.bind_some] at hc
              obtain ⟨e₂', hrun₂, hag⟩ := DeadPhashExpr.foldGo_run_fwd (c.outputs.flatMap (·.1.vars))
                (Damp.Emit.annotate (Bounds.init c.inputs []) c.body.toList) env env priv pub [] s₁ (fun _ _ => rfl)
                (by rw [Damp.Emit.annotate_map]; exact hrun)
              have hgroups : ({ env, priv, pub } : RunState) = { env, priv, pub, groups := [] } := rfl
              rw [hgroups, hrun₂]
              simp only [Option.bind_some]
              have houts := Damp.Emit.evalOutputs_congr Crypto.prims c.outputs hag
              rw [← houts]
              exact hc

theorem Circuit.deadPhashExpr_exec_eq {ω σ : Type} (O : Exec.Oracles ω σ) (c : Circuit)
    (inputs : List Fr) (private_ : ω) (ledger : σ) :
    Exec.run Crypto.prims O c.deadPhashExpr inputs private_ ledger =
      Exec.run Crypto.prims O c inputs private_ ledger := by
  have hin : c.deadPhashExpr.inputs = c.inputs := rfl
  have hout : c.deadPhashExpr.outputs = c.outputs := rfl
  have hbody : c.deadPhashExpr.body.toList =
      (DeadPhashExpr.foldGo (Damp.Emit.annotate (Bounds.init c.inputs []) c.body.toList) (c.outputs.flatMap (·.1.vars))).kept := by
    simp [Circuit.deadPhashExpr]
  cases hc : Exec.run Crypto.prims O c inputs private_ ledger with
  | none =>
      cases hd : Exec.run Crypto.prims O c.deadPhashExpr inputs private_ ledger with
      | none => rfl
      | some o =>
          exfalso
          simp only [Exec.run, hin, hout, hbody, Option.bind_eq_bind] at hc hd
          cases henv : bindInputs Crypto.prims (fun _ => .native 0) c.inputs inputs with
          | none => simp [henv] at hd
          | some env =>
              simp only [henv, Option.bind_some] at hc hd
              cases hrun : Exec.steps Crypto.prims O
                  (DeadPhashExpr.foldGo (Damp.Emit.annotate (Bounds.init c.inputs []) c.body.toList) (c.outputs.flatMap (·.1.vars))).kept
                  { env, private_, ledger } with
              | none => simp [hrun] at hd
              | some s₂ =>
                  simp only [hrun, Option.bind_some] at hd
                  obtain ⟨e₁', hrun₁, hag⟩ := DeadPhashExpr.foldGo_steps_rev O (c.outputs.flatMap (·.1.vars))
                    _ c.body.toList env env [] [] [] private_ ledger s₂
                    (Bounds.init_holds _ c.inputs [] _ inputs (Bounds.holds_nil _) henv)
                    (fun _ _ => rfl) hrun
                  have hst0 : ({ env, private_, ledger } : Exec.State ω σ) =
                      { env, priv := [], pub := [], groups := [], private_, ledger } := rfl
                  rw [hst0, hrun₁] at hc
                  simp only [Option.bind_some] at hc
                  have houts := Damp.Emit.evalOutputs_congr Crypto.prims c.outputs hag
                  rw [houts] at hc
                  cases hc' : evalOutputs Crypto.prims s₂.env c.outputs with
                  | none => simp [hc'] at hd
                  | some outs => simp [hc'] at hc hd
  | some o =>
      simp only [Exec.run, hin, hout, hbody, Option.bind_eq_bind] at hc ⊢
      cases henv : bindInputs Crypto.prims (fun _ => .native 0) c.inputs inputs with
      | none => simp [henv] at hc
      | some env =>
          simp only [henv, Option.bind_some] at hc ⊢
          cases hrun : Exec.steps Crypto.prims O c.body.toList { env, private_, ledger } with
          | none => simp [hrun] at hc
          | some s₁ =>
              simp only [hrun, Option.bind_some] at hc
              obtain ⟨e₂', hrun₂, hag⟩ := DeadPhashExpr.foldGo_steps_fwd O (c.outputs.flatMap (·.1.vars))
                (Damp.Emit.annotate (Bounds.init c.inputs []) c.body.toList) env env [] [] [] private_ ledger s₁ (fun _ _ => rfl)
                (by rw [Damp.Emit.annotate_map]; exact hrun)
              have hst0 : ({ env, private_, ledger } : Exec.State ω σ) =
                  { env, priv := [], pub := [], groups := [], private_, ledger } := rfl
              rw [hst0, hrun₂]
              simp only [Option.bind_some]
              have houts := Damp.Emit.evalOutputs_congr Crypto.prims c.outputs hag
              rw [← houts]
              exact hc

/-- `Circuit.deadPhashExpr` is sound for `Damp.Crypto.prims`. -/
theorem Circuit.deadPhashExpr_soundFor : Pass.SoundFor Crypto.prims Circuit.deadPhashExpr :=
  ⟨fun c i pr pu => by rw [Circuit.deadPhashExpr_run_eq],
   fun O c i pr l => by rw [Circuit.deadPhashExpr_exec_eq]⟩

/-- `Circuit.deadPhashExpr` keeps ledger statements well formed. -/
theorem Circuit.deadPhashExpr_checkLedger (c : Circuit) (h : c.checkLedger = .ok ()) :
    c.deadPhashExpr.checkLedger = .ok () := by
  simp only [Circuit.checkLedger, Circuit.deadPhashExpr, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  apply DeadPhashExpr.foldGo_ledgerProblem
  intro s hs
  have hm : s.1 ∈ (Damp.Emit.annotate (Bounds.init c.inputs []) c.body.toList).map (·.1) := List.mem_map_of_mem hs
  rw [Damp.Emit.annotate_map] at hm
  exact h s.1 hm

end Damp.IR
