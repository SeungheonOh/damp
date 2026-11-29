/-
Soundness and ledger well-formedness of `Circuit.backwardCheck`
(`Damp/Optimize/BackwardCheck.lean`, `Pass.Sound`).
-/
import Damp.Optimize.BackwardCheck
import Damp.Proofs.Optimize.Bounds
import Damp.Proofs.Optimize.HashRanges
import Damp.Proofs.Optimize.Algebra
import Damp.Proofs.Optimize.MergeChecks

namespace Damp.IR
namespace BackwardCheck
open Damp.Zkir (Prims fitsBits)

private theorem range_beq_eq : ∀ {r₁ r₂ : Range}, (r₁ == r₂) = true → r₁ = r₂
  | .zero, .zero, _ | .bool, .bool, _ => rfl
  | .bits n, .bits m, h => by
      have : (n == m) = true := h
      rw [beq_iff_eq.mp this]
  | .below b₁ w₁, .below b₂ w₂, h => by
      have : (b₁ == b₂ && w₁ == w₂) = true := h
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      rw [this.1, this.2]

private theorem fr_add_sum_cases {a b : Fr} (h : a + b = 0) :
    a.val + b.val = 0 ∨ a.val + b.val = Fr.modulus := by
  have hv : (a.val + b.val) % Fr.modulus = 0 := (congrArg Fr.val h).trans Fr.val_zero
  have ha := a.isLt
  have hb := b.isLt
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hv
  rcases k with _ | _ | k
  · left; omega
  · right; omega
  · exfalso
    have hge : Fr.modulus * 2 ≤ Fr.modulus * (k + 1 + 1) :=
      Nat.mul_le_mul_left Fr.modulus (by omega)
    omega

private theorem fr_add_eq_zero_left {a b : Fr} (h : a + b = 0) : a = -b := by
  apply Fr.ext
  show a.val = (Fr.modulus - b.val) % Fr.modulus
  have ha := a.isLt
  rcases fr_add_sum_cases h with hs | hs
  · have hb0 : b.val = 0 := by omega
    have ha0 : a.val = 0 := by omega
    rw [hb0, ha0, Nat.sub_zero, Nat.mod_self]
  · rw [show Fr.modulus - b.val = a.val by omega, Nat.mod_eq_of_lt ha]

private theorem fr_add_eq_zero_right {a b : Fr} (h : a + b = 0) : b = -a := by
  apply Fr.ext
  show b.val = (Fr.modulus - a.val) % Fr.modulus
  have hb := b.isLt
  rcases fr_add_sum_cases h with hs | hs
  · have ha0 : a.val = 0 := by omega
    have hb0 : b.val = 0 := by omega
    rw [ha0, hb0, Nat.sub_zero, Nat.mod_self]
  · rw [show Fr.modulus - a.val = b.val by omega, Nat.mod_eq_of_lt hb]

private theorem asBool_eq_true_iff {v : Fr} : asBool v = some true ↔ v = 1 := by
  unfold asBool
  by_cases h0 : v = 0
  · subst h0; simp [Fr.zero_ne_one]
  · by_cases h1 : v = 1
    · subst h1; simp [(by decide : (1 : Fr) ≠ 0)]
    · simp [h0, h1]

theorem rangeImplies_spec : ∀ {r₁ r₂ : Range} {x : Fr},
    rangeImplies r₁ r₂ = true → r₁.holds x = true → r₂.holds x = true
  | r₁, r₂, x, h, hx => by
      unfold rangeImplies at h
      by_cases heq : r₁ == r₂
      · rw [range_beq_eq heq] at hx; exact hx
      · simp only [heq, Bool.false_eq_true, ite_false] at h
        match r₁, r₂ with
        | .zero, r =>
            simp only [Range.holds, decide_eq_true_eq] at hx
            subst hx; exact h
        | .bool, .bits w =>
            simp only [Range.holds, fitsBits, Bool.or_eq_true, Bool.and_eq_true,
              decide_eq_true_eq] at hx h ⊢
            rcases hx with rfl | rfl
            · exact ⟨h.2, by rw [Fr.val_zero]; exact Nat.two_pow_pos _⟩
            · refine ⟨h.2, ?_⟩
              rw [Fr.val_one]
              cases w with
              | zero => omega
              | succ w' => exact Nat.one_lt_two_pow (Nat.succ_ne_zero w')
        | .bits w₁, .bits w₂ =>
            simp only [Range.holds, fitsBits, Bool.and_eq_true, decide_eq_true_eq] at hx h ⊢
            exact ⟨h.2, Nat.lt_of_lt_of_le hx.2 (Nat.pow_le_pow_right (by omega) h.1)⟩
        | .below b₁ w₁, .bits w₂ =>
            simp only [Range.holds, fitsBits, Bool.and_eq_true, decide_eq_true_eq] at hx h ⊢
            exact ⟨h.2, Nat.lt_of_lt_of_le hx.1.1.2 (Nat.pow_le_pow_right (by omega) h.1)⟩
        | .bool, .zero | .bool, .bool | .bool, .below _ _ => simp at h
        | .bits _, .zero | .bits _, .bool | .bits _, .below _ _ => simp at h
        | .below _ _, .zero | .below _ _, .bool | .below _ _, .below _ _ => simp at h

private theorem assert_eval_one (p : Prims) {cond : Expr} {msg : String} {st st' : RunState}
    (ha : (Stmt.assert cond msg).exec p st = some st') : cond.eval p st.env = some 1 := by
  simp only [Stmt.exec, Option.bind_eq_bind] at ha
  cases hc : cond.eval p st.env with
  | none => simp [hc] at ha
  | some cv =>
      simp only [hc, Option.bind_some] at ha
      cases hb : asBool cv with
      | none => simp [hb] at ha
      | some b =>
          cases b
          · simp [hb] at ha
          · rw [asBool_eq_true_iff.mp hb]

private theorem constrain_eval (p : Prims) {e : Expr} {r : Range} {st st' : RunState}
    (h : (Stmt.constrain e r).exec p st = some st') :
    ∃ x, e.eval p st.env = some x ∧ r.holds x = true := by
  simp only [Stmt.exec, Option.bind_eq_bind] at h
  cases he : e.eval p st.env with
  | none => simp [he] at h
  | some x =>
      simp only [he, Option.bind_some] at h
      split at h
      · next hh => exact ⟨x, rfl, hh⟩
      · cases h

private theorem eq_eval_one_spec {p : Prims} {env : Env} {x y : Expr}
    (h : (Expr.eq x y).eval p env = some 1) :
    ∃ v, x.eval p env = some v ∧ y.eval p env = some v := by
  simp only [Expr.eval_eq, Option.bind_eq_bind, Option.pure_def] at h
  cases hx : x.eval p env with
  | none => simp [hx] at h
  | some vx =>
      simp only [hx, Option.bind_some] at h
      cases hy : y.eval p env with
      | none => simp [hy] at h
      | some vy =>
          simp only [hy, Option.bind_some, Option.some.injEq] at h
          by_cases heq : vx = vy
          · exact ⟨vx, rfl, heq ▸ rfl⟩
          · exfalso; simp [Fr.ofBool, heq] at h; exact (by decide : (1 : Fr) ≠ 0) h.symm

/-- A later check implied by `checkImpliesVar v r` succeeds only when `v` holds a
    native value satisfying `r`. -/
theorem checkImpliesVar_spec_exec (p : Prims) {v : Var} {r : Range} {t : Stmt} {st st' : RunState}
    (h : checkImpliesVar v r t = true) (hex : t.exec p st = some st') :
    ∃ x, (Expr.var v).eval p st.env = some x ∧ r.holds x = true := by
  cases t with
  | assert c msg =>
      have hc1 := assert_eval_one p hex
      cases c with
      | eq a b =>
          obtain ⟨w, hwa, hwb⟩ := eq_eval_one_spec hc1
          cases a <;> cases b <;> simp [checkImpliesVar] at h
          · obtain ⟨rfl, hr⟩ := h
            rw [Expr.eval_const, Option.some.injEq] at hwb
            exact ⟨w, hwa, hwb ▸ hr⟩
          · obtain ⟨rfl, hr⟩ := h
            rw [Expr.eval_const, Option.some.injEq] at hwa
            exact ⟨w, hwb, hwa ▸ hr⟩
      | _ => simp [checkImpliesVar] at h
  | constrain e r' =>
      obtain ⟨x, hx, hh⟩ := constrain_eval p hex
      cases e with
      | var u =>
          simp only [checkImpliesVar, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, himp⟩ := h
          exact ⟨x, hx, rangeImplies_spec himp hh⟩
      | add a b =>
          cases r' with
          | zero =>
              simp only [Range.holds, decide_eq_true_eq] at hh
              simp only [Expr.eval_add, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
                Option.some.injEq] at hx
              obtain ⟨xa, hxa, xb, hxb, rfl⟩ := hx
              cases a <;> cases b <;> simp [checkImpliesVar] at h
              · obtain ⟨rfl, hr⟩ := h
                rw [Expr.eval_const, Option.some.injEq] at hxb
                subst hxb
                exact ⟨xa, hxa, by rw [fr_add_eq_zero_left hh]; exact hr⟩
              · obtain ⟨rfl, hr⟩ := h
                rw [Expr.eval_const, Option.some.injEq] at hxa
                subst hxa
                exact ⟨xb, hxb, by rw [fr_add_eq_zero_right hh]; exact hr⟩
          | _ => simp [checkImpliesVar] at h
      | _ => simp [checkImpliesVar] at h
  | _ => simp [checkImpliesVar] at h

private theorem fr_add_neg_one_eq_one {v : Fr} (h : v + -(1 : Fr) = 0) : v = 1 := by
  have h1 : (v + -(1 : Fr)) + 1 = 0 + 1 := congrArg (· + 1) h
  rw [Algebra.fr_add_assoc, Algebra.fr_neg_add, Fr.add_zero, Fr.zero_add] at h1
  exact h1

private theorem fr_neg_one_add_eq_one {v : Fr} (h : -(1 : Fr) + v = 0) : v = 1 :=
  fr_add_neg_one_eq_one (by rw [Algebra.fr_add_comm]; exact h)

private theorem eq_const_one_spec (p : Prims) (env : Env) {g : Expr} {k : Int}
    (hk : Fr.ofInt k = 1) (h : (Expr.eq g (.const k)).eval p env = some 1) :
    g.eval p env = some 1 := by
  simp only [Expr.eval_eq, Expr.eval_const, Option.pure_def, hk, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
  cases hg : g.eval p env with
  | none => simp [hg] at h
  | some gv =>
      simp only [hg, Option.bind_some, Option.some.injEq] at h
      by_cases hgv : gv = 1
      · rw [hgv]
      · have hf0 : Fr.ofBool (decide (gv = 1)) = 0 := by simp [hgv]; rfl
        rw [hf0] at h; exact absurd h (by decide)

private theorem const_eq_one_spec (p : Prims) (env : Env) {g : Expr} {k : Int}
    (hk : Fr.ofInt k = 1) (h : (Expr.eq (.const k) g).eval p env = some 1) :
    g.eval p env = some 1 := by
  simp only [Expr.eval_eq, Expr.eval_const, Option.pure_def, hk, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
  cases hg : g.eval p env with
  | none => simp [hg] at h
  | some gv =>
      simp only [hg, Option.bind_some, Option.some.injEq] at h
      by_cases hgv : (1 : Fr) = gv
      · rw [← hgv]
      · have hf0 : Fr.ofBool (decide ((1 : Fr) = gv)) = 0 := by simp [hgv]; rfl
        rw [hf0] at h; exact absurd h (by decide)

private theorem range_zero_holds_eq {w : Fr} (h : Range.zero.holds w = true) : w = 0 := by
  simpa [Range.holds] using h

private theorem add_const_zero_spec (p : Prims) {st st' : RunState} {g : Expr} {c : Int}
    (hex : (Stmt.constrain (.add g (.const c)) .zero).exec p st = some st') :
    ∃ gv, g.eval p st.env = some gv ∧ gv + Fr.ofInt c = 0 := by
  simp only [Stmt.exec, Expr.eval_add, Expr.eval_const, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hex
  cases hg : g.eval p st.env with
  | none => simp [hg] at hex
  | some gv =>
      simp only [hg, Option.bind_some] at hex
      split at hex
      · next hholds => exact ⟨gv, rfl, range_zero_holds_eq hholds⟩
      · cases hex

private theorem const_add_zero_spec (p : Prims) {st st' : RunState} {g : Expr} {c : Int}
    (hex : (Stmt.constrain (.add (.const c) g) .zero).exec p st = some st') :
    ∃ gv, g.eval p st.env = some gv ∧ Fr.ofInt c + gv = 0 := by
  simp only [Stmt.exec, Expr.eval_add, Expr.eval_const, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hex
  cases hg : g.eval p st.env with
  | none => simp [hg] at hex
  | some gv =>
      simp only [hg, Option.bind_some] at hex
      split at hex
      · next hholds => exact ⟨gv, rfl, range_zero_holds_eq hholds⟩
      · cases hex

private theorem add_neg_one_spec (p : Prims) {st st' : RunState} {g : Expr} {c : Int}
    (hc : Fr.ofInt c = -(1 : Fr)) (hex : (Stmt.constrain (.add g (.const c)) .zero).exec p st = some st') :
    g.eval p st.env = some 1 := by
  obtain ⟨gv, hg, h0⟩ := add_const_zero_spec p hex
  rw [hc] at h0; rw [hg, fr_add_neg_one_eq_one h0]

private theorem neg_one_add_spec (p : Prims) {st st' : RunState} {g : Expr} {c : Int}
    (hc : Fr.ofInt c = -(1 : Fr)) (hex : (Stmt.constrain (.add (.const c) g) .zero).exec p st = some st') :
    g.eval p st.env = some 1 := by
  obtain ⟨gv, hg, h0⟩ := const_add_zero_spec p hex
  rw [hc] at h0; rw [hg, fr_neg_one_add_eq_one h0]

theorem checkImpliesGuard1_spec_exec (p : Prims) {g : Expr} {t : Stmt} {st st' : RunState}
    (h : checkImpliesGuard1 g t = true) (hex : t.exec p st = some st') :
    g.eval p st.env = some 1 := by
  have assert_eq1 : ∀ {cond : Expr} {msg : String},
      (Stmt.assert cond msg).exec p st = some st' → cond.eval p st.env = some 1 := by
    intro cond msg ha
    simp only [Stmt.exec, Option.bind_eq_bind] at ha
    cases hc : cond.eval p st.env with
    | none => simp [hc] at ha
    | some cv =>
        simp only [hc, Option.bind_some] at ha
        cases hb : asBool cv with
        | none => simp [hb] at ha
        | some b =>
            cases b
            · simp [hb] at ha
            · have hcv := asBool_eq_true_iff.mp hb; subst hcv; rfl
  cases t with
  | assert cond msg =>
      have hc1 := assert_eq1 hex
      simp only [checkImpliesGuard1, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | hm
      · exact hc1
      · cases cond with
        | eq a b =>
            cases b with
            | const k =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hm
                obtain ⟨hge, hk⟩ := hm
                rw [hge] at hc1
                exact eq_const_one_spec p st.env hk hc1
            | _ =>
                cases a with
                | const k =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hm
                    obtain ⟨hge, hk⟩ := hm
                    rw [hge] at hc1
                    exact const_eq_one_spec p st.env hk hc1
                | _ => simp at hm
        | _ => simp at hm
  | constrain e r =>
      cases r with
      | zero =>
          cases e with
          | add a b =>
              cases b with
              | const c =>
                  simp only [checkImpliesGuard1, Bool.and_eq_true, beq_iff_eq] at h
                  obtain ⟨hge, hc⟩ := h
                  rw [hge] at hex
                  exact add_neg_one_spec p hc hex
              | _ =>
                  cases a with
                  | const c =>
                      simp only [checkImpliesGuard1, Bool.and_eq_true, beq_iff_eq] at h
                      obtain ⟨hge, hc⟩ := h
                      rw [hge] at hex
                      exact neg_one_add_spec p hc hex
                  | _ => simp [checkImpliesGuard1] at h
          | _ => simp [checkImpliesGuard1] at h
      | _ => simp [checkImpliesGuard1] at h
  | _ => simp [checkImpliesGuard1] at h

theorem laterImpliesGuard1_none_exec (p : Prims) (g : Expr) :
    ∀ (rest : List Stmt) (st : RunState),
      laterImpliesGuard1 g rest = true → g.eval p st.env ≠ some 1 →
      execAll p rest st = none
  | [], _, h, _ => by simp [laterImpliesGuard1] at h
  | t :: rest, st, h, hg1 => by
      simp only [laterImpliesGuard1] at h
      split at h
      · cases h
      · split at h
        · next himp =>
          simp only [execAll, Option.bind_eq_bind]
          cases ht : t.exec p st with
          | none => rfl
          | some _ => exact absurd (checkImpliesGuard1_spec_exec p himp ht) hg1
        · split at h
          · cases h
          · next hnb =>
            simp only [execAll, Option.bind_eq_bind]
            cases ht : t.exec p st with
            | none => rfl
            | some st' =>
                have hkeep : ∀ u ∈ g.vars, st'.env u = st.env u := fun u hu =>
                  Stmt.exec_keeps t ht u (by
                    intro hm
                    apply hnb
                    exact List.any_eq_true.mpr ⟨u, hu, by simp [hm]⟩)
                have hge : g.eval p st'.env = g.eval p st.env :=
                  Expr.eval_congr_vars p g hkeep
                exact laterImpliesGuard1_none_exec p g rest st' h (by rw [hge]; exact hg1)

theorem laterImpliesGuard1_none_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) (g : Expr) :
    ∀ (rest : List Stmt) (st : Exec.State ω σ),
      laterImpliesGuard1 g rest = true → g.eval p st.env ≠ some 1 →
      Exec.steps p O rest st = none
  | [], _, h, _ => by simp [laterImpliesGuard1] at h
  | t :: rest, st, h, hg1 => by
      simp only [laterImpliesGuard1] at h
      split at h
      · cases h
      · next hloc =>
        have hloc' : Exec.Stmt.isLocal t = true := by
          cases t <;> simp [isLocalStmt, Exec.Stmt.isLocal] at hloc ⊢
        split at h
        · next himp =>
          simp only [Exec.steps, Exec.step_local p O hloc', Option.bind_eq_bind]
          cases ht : t.exec p st.toRun with
          | none => rfl
          | some _ =>
              have htrue := checkImpliesGuard1_spec_exec p himp ht
              exact absurd htrue hg1
        · split at h
          · cases h
          · next hnb =>
            simp only [Exec.steps, Option.bind_eq_bind]
            cases ht : Exec.step p O st t with
            | none => rfl
            | some st' =>
                have hkeep : ∀ u ∈ g.vars, st'.env u = st.env u := fun u hu =>
                  Stmt.step_keeps t ht u (by
                    intro hm
                    apply hnb
                    exact List.any_eq_true.mpr ⟨u, hu, by simp [hm]⟩)
                have hge : g.eval p st'.env = g.eval p st.env :=
                  Expr.eval_congr_vars p g hkeep
                exact laterImpliesGuard1_none_steps p O g rest st' h (by rw [hge]; exact hg1)

theorem laterImplies_none_exec (p : Prims) (v : Var) (r : Range) :
    ∀ (rest : List Stmt) (st : RunState),
      laterImplies v r rest = true → (∀ x, (Expr.var v).eval p st.env = some x → r.holds x = false) →
      execAll p rest st = none
  | [], _, h, _ => by simp [laterImplies] at h
  | t :: rest, st, h, hf => by
      simp only [laterImplies] at h
      split at h
      · cases h
      · next hloc =>
        split at h
        · next himp =>
          simp only [execAll, Option.bind_eq_bind]
          cases ht : t.exec p st with
          | none => rfl
          | some st' =>
              exfalso
              obtain ⟨x, hx, htrue⟩ := checkImpliesVar_spec_exec p himp ht
              rw [hf x hx] at htrue; cases htrue
        · split at h
          · cases h
          · next hnb =>
            simp only [execAll, Option.bind_eq_bind]
            cases ht : t.exec p st with
            | none => rfl
            | some st' =>
                have hkeep : st'.env v = st.env v :=
                  Stmt.exec_keeps t ht v (by simpa using hnb)
                exact laterImplies_none_exec p v r rest st' h (by rw [Expr.eval_var, hkeep]; exact hf)

theorem laterImplies_none_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) (v : Var) (r : Range) :
    ∀ (rest : List Stmt) (st : Exec.State ω σ),
      laterImplies v r rest = true → (∀ x, (Expr.var v).eval p st.env = some x → r.holds x = false) →
      Exec.steps p O rest st = none
  | [], _, h, _ => by simp [laterImplies] at h
  | t :: rest, st, h, hf => by
      simp only [laterImplies] at h
      split at h
      · cases h
      · next hloc =>
        have hloc' : Exec.Stmt.isLocal t = true := by
          cases t <;> simp [isLocalStmt, Exec.Stmt.isLocal] at hloc ⊢
        split at h
        · next himp =>
          simp only [Exec.steps, Exec.step_local p O hloc', Option.bind_eq_bind]
          cases ht : t.exec p st.toRun with
          | none => rfl
          | some r' =>
              exfalso
              obtain ⟨x, hx, htrue⟩ := checkImpliesVar_spec_exec p himp ht
              rw [hf x hx] at htrue; cases htrue
        · split at h
          · cases h
          · next hnb =>
            simp only [Exec.steps, Option.bind_eq_bind]
            cases ht : Exec.step p O st t with
            | none => rfl
            | some st' =>
                have hkeep : st'.env v = st.env v :=
                  Stmt.step_keeps t ht v (by simpa using hnb)
                exact laterImplies_none_steps p O v r rest st' h (by rw [Expr.eval_var, hkeep]; exact hf)

private theorem dropWitnessRanges_isEmpty (rest : List Stmt) :
    ∀ outs : List (Var × Option Range), (dropWitnessRanges rest outs).isEmpty = outs.isEmpty
  | [] => rfl
  | (_, some _) :: _ => rfl
  | (_, none) :: _ => rfl

private theorem dropWitnessRanges_map_fst (rest : List Stmt) :
    ∀ outs : List (Var × Option Range),
      (dropWitnessRanges rest outs).map Prod.fst = outs.map Prod.fst
  | [] => rfl
  | (_, some _) :: tail => by
      simp only [dropWitnessRanges, List.map_cons, dropWitnessRanges_map_fst rest tail]
  | (_, none) :: tail => by
      simp only [dropWitnessRanges, List.map_cons, dropWitnessRanges_map_fst rest tail]

private theorem dropWitnessRanges_map_zero (rest : List Stmt) :
    ∀ outs : List (Var × Option Range),
      (dropWitnessRanges rest outs).map (fun _ => (0 : Fr)) = outs.map (fun _ => (0 : Fr))
  | [] => rfl
  | (_, some _) :: tail => by
      simp only [dropWitnessRanges, List.map_cons, dropWitnessRanges_map_zero rest tail]
  | (_, none) :: tail => by
      simp only [dropWitnessRanges, List.map_cons, dropWitnessRanges_map_zero rest tail]

private theorem any_dropWitnessRanges (rest : List Stmt) (v : Var) :
    ∀ tail : List (Var × Option Range),
      tail.any (fun q => q.1 == v) = false →
      (dropWitnessRanges rest tail).any (fun q => q.1 == v) = false
  | [], _ => rfl
  | (_, some _) :: tl, h => by
      simp only [dropWitnessRanges, List.any_cons, Bool.or_eq_false_iff] at h ⊢
      exact ⟨h.1, any_dropWitnessRanges rest v tl h.2⟩
  | (_, none) :: tl, h => by
      simp only [dropWitnessRanges, List.any_cons, Bool.or_eq_false_iff] at h ⊢
      exact ⟨h.1, any_dropWitnessRanges rest v tl h.2⟩

private theorem readAll_preserves_env (active : Bool) :
    ∀ (outs : List (Var × Option Range)) (env env' : Env) (stream stream' : List Fr) (v : Var),
      outs.any (fun p => p.1 == v) = false →
      readAll active env outs stream = some (env', stream') →
      env' v = env v
  | [], env, env', _, _, _, _, h => by cases h; rfl
  | (w, mr) :: tail, env, env', stream, stream', v, hnot, h => by
      simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hnot
      simp only [readAll, Option.bind_eq_bind] at h
      cases hro : Zkir.readOne active stream with
      | none => simp [hro] at h
      | some p =>
          simp only [hro, Option.bind_some] at h
          have hset : (env.set w p.1) v = env v := by
            have hne : v ≠ w := fun heq => hnot.1 heq.symm
            simp [Env.set, hne]
          cases mr with
          | none =>
              simpa [hset] using
                readAll_preserves_env active tail (env.set w p.1) env' p.2 stream' v hnot.2 h
          | some r =>
              by_cases hr : r.holds p.1 = true
              · simp only [hr, ite_true] at h
                simpa [hset] using
                  readAll_preserves_env active tail (env.set w p.1) env' p.2 stream' v hnot.2 h
              · simp [hr] at h

private theorem assign_preserves_env :
    ∀ (outs : List (Var × Option Range)) (vals : List Fr) (env env' : Env) (v : Var),
      outs.any (fun p => p.1 == v) = false →
      Exec.assign env outs vals = some env' →
      env' v = env v
  | [], [], env, env', _, _, h => by cases h; rfl
  | [], _ :: _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, _, h => by cases h
  | (w, mr) :: tail, x :: xs, env, env', v, hnot, h => by
      simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hnot
      have hset : (env.set w x) v = env v := by
        have hne : v ≠ w := fun heq => hnot.1 heq.symm
        simp [Env.set, hne]
      cases mr with
      | none =>
          simpa [hset] using assign_preserves_env tail xs (env.set w x) env' v hnot.2 h
      | some r =>
          simp only [Exec.assign] at h
          split at h
          · simpa [hset] using assign_preserves_env tail xs (env.set w x) env' v hnot.2 h
          · cases h

private theorem readAll_false_drop (rest : List Stmt) :
    ∀ (outs : List (Var × Option Range)) (env : Env) (stream : List Fr),
      readAll false env (dropWitnessRanges rest outs) stream = readAll false env outs stream
  | [], _, _ => rfl
  | (v, some r) :: tail, env, stream => by
      simp only [dropWitnessRanges, readAll, Option.bind_eq_bind]
      cases hro : Zkir.readOne false stream with
      | none => rfl
      | some p =>
          rcases p with ⟨x, stream'⟩
          have hx : x = 0 := by simp [Zkir.readOne] at hro; exact hro.1.symm
          subst hx
          simp only [Option.bind_some]
          by_cases hok : ((r.holds 0 && !tail.any fun p => p.1 == v) && laterImplies v r rest) = true
          · simp only [hok, ite_true]
            have hr0 : r.holds 0 = true := by simp only [Bool.and_eq_true] at hok; exact hok.1.1
            simp only [hr0, ite_true]
            exact readAll_false_drop rest tail _ stream'
          · simp only [hok, Bool.false_eq_true, ite_false]
            by_cases hr0 : r.holds 0 = true
            · simp only [hr0, ite_true]
              exact readAll_false_drop rest tail _ stream'
            · simp [hr0]
  | (v, none) :: tail, env, stream => by
      simp only [dropWitnessRanges, readAll, Option.bind_eq_bind]
      cases hro : Zkir.readOne false stream with
      | none => rfl
      | some p => simp only [Option.bind_some]; exact readAll_false_drop rest tail _ p.2

private theorem readAll_true_drop_some (rest : List Stmt) :
    ∀ (outs : List (Var × Option Range)) (env env' : Env) (stream stream' : List Fr),
      readAll true env outs stream = some (env', stream') →
      readAll true env (dropWitnessRanges rest outs) stream = some (env', stream')
  | [], env, env', stream, stream', h => h
  | (v, some r) :: tail, env, env', stream, stream', h => by
      simp only [readAll, Option.bind_eq_bind] at h
      simp only [dropWitnessRanges, readAll, Option.bind_eq_bind]
      cases hro : Zkir.readOne true stream with
      | none => simp [hro] at h
      | some p =>
          simp only [hro, Option.bind_some] at h ⊢
          by_cases hr : r.holds p.1 = true
          · simp only [hr, ite_true] at h
            by_cases hok : ((r.holds 0 && !tail.any fun p => p.1 == v) && laterImplies v r rest) = true
            · simp only [hok, ite_true]
              exact readAll_true_drop_some rest tail _ _ _ _ h
            · simp only [hok, Bool.false_eq_true, ite_false, hr, ite_true]
              exact readAll_true_drop_some rest tail _ _ _ _ h
          · simp [hr] at h
  | (v, none) :: tail, env, env', stream, stream', h => by
      simp only [readAll, Option.bind_eq_bind] at h
      simp only [dropWitnessRanges, readAll, Option.bind_eq_bind]
      cases hro : Zkir.readOne true stream with
      | none => simp [hro] at h
      | some p =>
          simp only [hro, Option.bind_some] at h ⊢
          exact readAll_true_drop_some rest tail _ _ _ _ h

private theorem readAll_true_drop_back (rest : List Stmt) :
    ∀ (outs : List (Var × Option Range)) (env env' : Env) (stream stream' : List Fr),
      readAll true env (dropWitnessRanges rest outs) stream = some (env', stream') →
      readAll true env outs stream = some (env', stream') ∨
        (readAll true env outs stream = none ∧
          ∃ v r, laterImplies v r rest = true ∧ ∃ x, env' v = .native x ∧ r.holds x = false)
  | [], env, env', stream, stream', h => Or.inl h
  | (v, some r) :: tail, env, env', stream, stream', h => by
      simp only [dropWitnessRanges, readAll, Option.bind_eq_bind] at h
      cases hro : Zkir.readOne true stream with
      | none => simp [hro] at h
      | some p =>
          simp only [hro, Option.bind_some] at h
          by_cases hok : ((r.holds 0 && !tail.any fun p => p.1 == v) && laterImplies v r rest) = true
          · simp only [hok, ite_true] at h
            by_cases hr : r.holds p.1 = true
            · rcases readAll_true_drop_back rest tail (env.set v p.1) env' p.2 stream' h with
                hok2 | ⟨hnone, hbad⟩
              · left; simp [readAll, hro, hr, hok2]
              · right; exact ⟨by simp [readAll, hro, hr, hnone], hbad⟩
            · have hrfalse : r.holds p.1 = false := Bool.eq_false_iff.mpr hr
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
              have hnotDrop := any_dropWitnessRanges rest v tail hok.1.2
              have henv : env' v = (env.set v p.1) v :=
                readAll_preserves_env true (dropWitnessRanges rest tail) (env.set v p.1) env' p.2
                  stream' v hnotDrop h
              have hself : (env.set v p.1) v = .native p.1 := by simp [Env.set, Env.setVal]
              rw [hself] at henv
              right
              exact ⟨by simp [readAll, hro, hrfalse], v, r, hok.2, p.1, henv, hrfalse⟩
          · simp only [hok, Bool.false_eq_true, ite_false] at h
            by_cases hr : r.holds p.1 = true
            · simp only [hr, ite_true] at h
              rcases readAll_true_drop_back rest tail (env.set v p.1) env' p.2 stream' h with
                hok2 | ⟨hnone, hbad⟩
              · left; simp [readAll, hro, hr, hok2]
              · right; exact ⟨by simp [readAll, hro, hr, hnone], hbad⟩
            · simp [hr] at h
  | (v, none) :: tail, env, env', stream, stream', h => by
      simp only [dropWitnessRanges, readAll, Option.bind_eq_bind] at h
      cases hro : Zkir.readOne true stream with
      | none => simp [hro] at h
      | some p =>
          simp only [hro, Option.bind_some] at h
          rcases readAll_true_drop_back rest tail (env.set v p.1) env' p.2 stream' h with
            hok | ⟨hnone, hbad⟩
          · left; simp [readAll, hro, hok]
          · right; exact ⟨by simp [readAll, hro, hnone], hbad⟩

private theorem assign_zero_drop (rest : List Stmt) :
    ∀ (outs : List (Var × Option Range)) (env : Env),
      Exec.assign env (dropWitnessRanges rest outs) ((dropWitnessRanges rest outs).map fun _ => 0) =
        Exec.assign env outs (outs.map fun _ => 0)
  | [], _ => rfl
  | (v, some r) :: tail, env => by
      simp only [dropWitnessRanges, List.map_cons, dropWitnessRanges_map_zero]
      by_cases hok : ((r.holds 0 && !tail.any fun p => p.1 == v) && laterImplies v r rest) = true
      · simp only [hok, ite_true]
        have hr0 : r.holds 0 = true := by simp only [Bool.and_eq_true] at hok; exact hok.1.1
        simp only [Exec.assign, hr0, ite_true]
        simpa [dropWitnessRanges_map_zero] using assign_zero_drop rest tail (env.set v 0)
      · simp only [hok, Bool.false_eq_true, ite_false, Exec.assign]
        by_cases hr0 : r.holds 0 = true
        · simp only [hr0, ite_true]
          simpa [dropWitnessRanges_map_zero] using assign_zero_drop rest tail (env.set v 0)
        · simp [hr0]
  | (v, none) :: tail, env => by
      simp only [dropWitnessRanges, List.map_cons, Exec.assign]
      simpa [dropWitnessRanges_map_zero] using assign_zero_drop rest tail (env.set v 0)

private theorem assign_drop_some (rest : List Stmt) :
    ∀ (outs : List (Var × Option Range)) (vals : List Fr) (env env' : Env),
      Exec.assign env outs vals = some env' →
      Exec.assign env (dropWitnessRanges rest outs) vals = some env'
  | [], [], env, env', h => h
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | (v, some r) :: tail, x :: xs, env, env', h => by
      simp only [Exec.assign] at h
      simp only [dropWitnessRanges]
      split at h
      · next hr =>
        by_cases hok : ((r.holds 0 && !tail.any fun p => p.1 == v) && laterImplies v r rest) = true
        · simp only [hok, ite_true, Exec.assign]
          exact assign_drop_some rest tail xs _ _ h
        · simp only [hok, Bool.false_eq_true, ite_false, Exec.assign, hr, ite_true]
          exact assign_drop_some rest tail xs _ _ h
      · cases h
  | (v, none) :: tail, x :: xs, env, env', h => by
      simp only [Exec.assign] at h
      simp only [dropWitnessRanges, Exec.assign]
      exact assign_drop_some rest tail xs _ _ h

private theorem assign_drop_back (rest : List Stmt) :
    ∀ (outs : List (Var × Option Range)) (vals : List Fr) (env env' : Env),
      Exec.assign env (dropWitnessRanges rest outs) vals = some env' →
      Exec.assign env outs vals = some env' ∨
        (Exec.assign env outs vals = none ∧
          ∃ v r, laterImplies v r rest = true ∧ ∃ x, env' v = .native x ∧ r.holds x = false)
  | [], [], env, env', h => Or.inl h
  | [], _ :: _, _, _, h => by cases h
  | (_, some _) :: _, [], _, _, h => by simp [dropWitnessRanges] at h; split at h <;> cases h
  | (_, none) :: _, [], _, _, h => by simp [dropWitnessRanges, Exec.assign] at h
  | (v, some r) :: tail, x :: xs, env, env', h => by
      simp only [dropWitnessRanges] at h
      by_cases hok : ((r.holds 0 && !tail.any fun p => p.1 == v) && laterImplies v r rest) = true
      · simp only [hok, ite_true, Exec.assign] at h
        by_cases hr : r.holds x = true
        · rcases assign_drop_back rest tail xs (env.set v x) env' h with hok2 | ⟨hnone, hbad⟩
          · left; simp [Exec.assign, hr, hok2]
          · right; exact ⟨by simp [Exec.assign, hr, hnone], hbad⟩
        · have hrfalse : r.holds x = false := Bool.eq_false_iff.mpr hr
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
          have hnotDrop := any_dropWitnessRanges rest v tail hok.1.2
          have henv : env' v = (env.set v x) v :=
            assign_preserves_env (dropWitnessRanges rest tail) xs (env.set v x) env' v hnotDrop h
          have hself : (env.set v x) v = .native x := by simp [Env.set, Env.setVal]
          rw [hself] at henv
          right; exact ⟨by simp [Exec.assign, hrfalse], v, r, hok.2, x, henv, hrfalse⟩
      · simp only [hok, Bool.false_eq_true, ite_false, Exec.assign] at h
        split at h
        · next hr =>
          rcases assign_drop_back rest tail xs (env.set v x) env' h with hok2 | ⟨hnone, hbad⟩
          · left; simp [Exec.assign, hr, hok2]
          · right; exact ⟨by simp [Exec.assign, hr, hnone], hbad⟩
        · cases h
  | (v, none) :: tail, x :: xs, env, env', h => by
      simp only [dropWitnessRanges, Exec.assign] at h
      rcases assign_drop_back rest tail xs (env.set v x) env' h with hok | ⟨hnone, hbad⟩
      · left; exact hok
      · right; exact ⟨by simp [Exec.assign, hnone], hbad⟩

private theorem witness_exec_guard_congr (p : Prims) {g₁ g₂ : Expr} {st : RunState}
    (hg : g₁.eval p st.env = g₂.eval p st.env)
    (name : String) (args : List Expr) (outs : List (Var × Option Range)) (hint : Shape) :
    (Stmt.witness g₁ name args outs hint).exec p st =
      (Stmt.witness g₂ name args outs hint).exec p st := by
  simp only [Stmt.exec, hg]

private theorem witness_step_guard_congr {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {g₁ g₂ : Expr} {st : Exec.State ω σ} (hg : g₁.eval p st.env = g₂.eval p st.env)
    (name : String) (args : List Expr) (outs : List (Var × Option Range)) (hint : Shape) :
    Exec.step p O st (.witness g₁ name args outs hint) =
      Exec.step p O st (.witness g₂ name args outs hint) := by
  simp only [Exec.step, hg]

private theorem ledger_exec_guard_congr (p : Prims) {g₁ g₂ : Expr} {st : RunState}
    (hg : g₁.eval p st.env = g₂.eval p st.env) (rs : List Var) (ops : List (Impact.Op Expr)) :
    (Stmt.ledger g₁ rs ops).exec p st = (Stmt.ledger g₂ rs ops).exec p st := by
  simp only [Stmt.exec, hg]

private theorem ledger_step_guard_congr {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {g₁ g₂ : Expr} {st : Exec.State ω σ} (hg : g₁.eval p st.env = g₂.eval p st.env)
    (rs : List Var) (ops : List (Impact.Op Expr)) :
    Exec.step p O st (.ledger g₁ rs ops) = Exec.step p O st (.ledger g₂ rs ops) := by
  simp only [Exec.step, hg]

private theorem witness_strengthen_exec (p : Prims) {g : Expr} {name : String}
    {args : List Expr} {outs' : List (Var × Option Range)} {hint : Shape}
    {rest : List Stmt} {st : RunState}
    (hdisj : g.vars.all (fun u => !outs'.any (fun p => p.1 == u)) = true)
    (hlat : laterImpliesGuard1 g rest = true) :
    (do let st1 ← (Stmt.witness (.const 1) name args outs' hint).exec p st; execAll p rest st1) =
      (do let st1 ← (Stmt.witness g name args outs' hint).exec p st; execAll p rest st1) := by
  by_cases hg1 : g.eval p st.env = some 1
  · have hg : (Expr.const 1).eval p st.env = g.eval p st.env := by
      simp only [Expr.eval_const, Fr.ofInt_one, hg1]
    rw [witness_exec_guard_congr p hg]
  · have hkeep_vars : ∀ g' st1, (Stmt.witness g' name args outs' hint).exec p st = some st1 →
        ∀ u ∈ g.vars, st1.env u = st.env u := fun g' st1 hst u hu => by
      apply Stmt.exec_keeps (.witness g' name args outs' hint) hst u
      have hall := List.all_eq_true.mp hdisj u hu
      simp only [Bool.not_eq_true', List.any_eq_false] at hall
      intro hm
      rcases List.mem_map.mp hm with ⟨⟨v, r⟩, hmem, rfl⟩
      exact absurd (by simp : (v == v) = true) (by simpa using hall (v, r) hmem)
    have hnone_side : ∀ g', (do let st1 ← (Stmt.witness g' name args outs' hint).exec p st; execAll p rest st1) = none := by
      intro g'
      simp only [Option.bind_eq_bind]
      cases hs1 : (Stmt.witness g' name args outs' hint).exec p st with
      | none => rfl
      | some st1 =>
          simp only [Option.bind_some]
          have hge : g.eval p st1.env = g.eval p st.env :=
            Expr.eval_congr_vars p g (hkeep_vars g' st1 hs1)
          exact laterImpliesGuard1_none_exec p g rest st1 hlat (by rw [hge]; exact hg1)
    rw [hnone_side (.const 1), hnone_side g]

private theorem witness_strengthen_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {g : Expr} {name : String} {args : List Expr} {outs' : List (Var × Option Range)} {hint : Shape}
    {rest : List Stmt} {st : Exec.State ω σ}
    (hdisj : g.vars.all (fun u => !outs'.any (fun p => p.1 == u)) = true)
    (hlat : laterImpliesGuard1 g rest = true) :
    (do let st1 ← Exec.step p O st (.witness (.const 1) name args outs' hint); Exec.steps p O rest st1) =
      (do let st1 ← Exec.step p O st (.witness g name args outs' hint); Exec.steps p O rest st1) := by
  by_cases hg1 : g.eval p st.env = some 1
  · have hg : (Expr.const 1).eval p st.env = g.eval p st.env := by
      simp only [Expr.eval_const, Fr.ofInt_one, hg1]
    rw [witness_step_guard_congr p O hg]
  · have hkeep_vars : ∀ g' st1, Exec.step p O st (.witness g' name args outs' hint) = some st1 →
        ∀ u ∈ g.vars, st1.env u = st.env u := fun g' st1 hst u hu => by
      apply Stmt.step_keeps (.witness g' name args outs' hint) hst u
      have hall := List.all_eq_true.mp hdisj u hu
      simp only [Bool.not_eq_true', List.any_eq_false] at hall
      intro hm
      rcases List.mem_map.mp hm with ⟨⟨v, r⟩, hmem, rfl⟩
      exact absurd (by simp : (v == v) = true) (by simpa using hall (v, r) hmem)
    have hnone_side : ∀ g', (do let st1 ← Exec.step p O st (.witness g' name args outs' hint); Exec.steps p O rest st1) = none := by
      intro g'
      simp only [Option.bind_eq_bind]
      cases hs1 : Exec.step p O st (.witness g' name args outs' hint) with
      | none => rfl
      | some st1 =>
          simp only [Option.bind_some]
          have hge : g.eval p st1.env = g.eval p st.env :=
            Expr.eval_congr_vars p g (hkeep_vars g' st1 hs1)
          exact laterImpliesGuard1_none_steps p O g rest st1 hlat (by rw [hge]; exact hg1)
    rw [hnone_side (.const 1), hnone_side g]

private theorem ledger_strengthen_exec (p : Prims) {g : Expr} {rs : List Var}
    {ops : List (Impact.Op Expr)} {rest : List Stmt} {st : RunState}
    (hdisj : g.vars.all (fun u => !rs.contains u) = true)
    (hlat : laterImpliesGuard1 g rest = true) :
    (do let st1 ← (Stmt.ledger (.const 1) rs ops).exec p st; execAll p rest st1) =
      (do let st1 ← (Stmt.ledger g rs ops).exec p st; execAll p rest st1) := by
  by_cases hg1 : g.eval p st.env = some 1
  · have hg : (Expr.const 1).eval p st.env = g.eval p st.env := by
      simp only [Expr.eval_const, Fr.ofInt_one, hg1]
    rw [ledger_exec_guard_congr p hg]
  · have hkeep_vars : ∀ g' st1, (Stmt.ledger g' rs ops).exec p st = some st1 →
        ∀ u ∈ g.vars, st1.env u = st.env u := fun g' st1 hst u hu => by
      apply Stmt.exec_keeps (.ledger g' rs ops) hst u
      have hall := List.all_eq_true.mp hdisj u hu
      simpa [Stmt.binds] using hall
    have hnone_side : ∀ g', (do let st1 ← (Stmt.ledger g' rs ops).exec p st; execAll p rest st1) = none := by
      intro g'
      simp only [Option.bind_eq_bind]
      cases hs1 : (Stmt.ledger g' rs ops).exec p st with
      | none => rfl
      | some st1 =>
          simp only [Option.bind_some]
          have hge : g.eval p st1.env = g.eval p st.env :=
            Expr.eval_congr_vars p g (hkeep_vars g' st1 hs1)
          exact laterImpliesGuard1_none_exec p g rest st1 hlat (by rw [hge]; exact hg1)
    rw [hnone_side (.const 1), hnone_side g]

private theorem ledger_strengthen_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {g : Expr} {rs : List Var} {ops : List (Impact.Op Expr)}
    {rest : List Stmt} {st : Exec.State ω σ}
    (hdisj : g.vars.all (fun u => !rs.contains u) = true)
    (hlat : laterImpliesGuard1 g rest = true) :
    (do let st1 ← Exec.step p O st (.ledger (.const 1) rs ops); Exec.steps p O rest st1) =
      (do let st1 ← Exec.step p O st (.ledger g rs ops); Exec.steps p O rest st1) := by
  by_cases hg1 : g.eval p st.env = some 1
  · have hg : (Expr.const 1).eval p st.env = g.eval p st.env := by
      simp only [Expr.eval_const, Fr.ofInt_one, hg1]
    rw [ledger_step_guard_congr p O hg]
  · have hkeep_vars : ∀ g' st1, Exec.step p O st (.ledger g' rs ops) = some st1 →
        ∀ u ∈ g.vars, st1.env u = st.env u := fun g' st1 hst u hu => by
      apply Stmt.step_keeps (.ledger g' rs ops) hst u
      have hall := List.all_eq_true.mp hdisj u hu
      simpa [Stmt.binds] using hall
    have hnone_side : ∀ g', (do let st1 ← Exec.step p O st (.ledger g' rs ops); Exec.steps p O rest st1) = none := by
      intro g'
      simp only [Option.bind_eq_bind]
      cases hs1 : Exec.step p O st (.ledger g' rs ops) with
      | none => rfl
      | some st1 =>
          simp only [Option.bind_some]
          have hge : g.eval p st1.env = g.eval p st.env :=
            Expr.eval_congr_vars p g (hkeep_vars g' st1 hs1)
          exact laterImpliesGuard1_none_steps p O g rest st1 hlat (by rw [hge]; exact hg1)
    rw [hnone_side (.const 1), hnone_side g]

private theorem exec_stepOK (p : Prims) : StepOK p (fun st : RunState => st.env) (fun st t => t.exec p st) :=
  Damp.IR.exec_stepOK p

private theorem step_stepOK {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    StepOK p (fun st : Exec.State ω σ => st.env) (Exec.step p O) :=
  Damp.IR.step_stepOK p O

private theorem constrain_zero_eval {p : Prims} {z : Expr} {st st' : RunState}
    (h : (Stmt.constrain z .zero).exec p st = some st') : z.eval p st.env = some 0 := by
  simp only [Stmt.exec, Option.bind_eq_bind] at h
  cases hz : z.eval p st.env with
  | none => simp [hz] at h
  | some v =>
      simp only [hz, Option.bind_some] at h
      split at h
      · next hh => rw [range_zero_holds_eq hh]
      · cases h

theorem checkImpliesEqConst_spec_exec (p : Prims) {a : Expr} {k : Fr} {t : Stmt} {st st' : RunState}
    (h : checkImpliesEqConst a k t = true) (hex : t.exec p st = some st') :
    a.eval p st.env = some k := by
  cases t with
  | assert cond msg =>
      simp only [Stmt.exec, Option.bind_eq_bind] at hex
      cases hc : cond.eval p st.env with
      | none => simp [hc] at hex
      | some cv =>
          simp only [hc, Option.bind_some] at hex
          cases hb : asBool cv with
          | none => simp [hb] at hex
          | some bv =>
              cases bv
              · simp [hb] at hex
              · have hcv1 : cond.eval p st.env = some 1 := by
                  rw [hc, asBool_eq_true_iff.mp hb]
                simp only [checkImpliesEqConst] at h
                cases cond with
                | eq x y =>
                    cases y with
                    | const c =>
                        simp only [isEqConstMatch, Bool.and_eq_true, beq_iff_eq] at h
                        obtain ⟨rfl, rfl⟩ := h
                        obtain ⟨v, hvx, hvy⟩ := eq_eval_one_spec hcv1
                        simp at hvy; rw [← hvy] at hvx; exact hvx
                    | _ =>
                        cases x with
                        | const c =>
                            simp only [isEqConstMatch, Bool.and_eq_true, beq_iff_eq] at h
                            obtain ⟨rfl, rfl⟩ := h
                            obtain ⟨v, hvx, hvy⟩ := eq_eval_one_spec hcv1
                            simp at hvx; rw [← hvx] at hvy; exact hvy
                        | _ => simp [isEqConstMatch] at h
                | _ => simp [isEqConstMatch] at h
  | constrain e r =>
      cases r with
      | zero =>
          simp only [checkImpliesEqConst, Bool.or_eq_true] at h
          rcases h with hadd | heq
          · cases e with
            | add x y =>
                cases y with
                | const c =>
                    simp only [isAddNegConstMatch, Bool.and_eq_true, beq_iff_eq] at hadd
                    obtain ⟨rfl, hc⟩ := hadd
                    obtain ⟨vx, hx, h0⟩ := add_const_zero_spec p hex
                    have h1 := fr_add_eq_zero_left h0
                    rw [hc, Fr.neg_neg] at h1
                    rw [hx, h1]
                | _ =>
                    cases x with
                    | const c =>
                        simp only [isAddNegConstMatch, Bool.and_eq_true, beq_iff_eq] at hadd
                        obtain ⟨rfl, hc⟩ := hadd
                        obtain ⟨vx, hx, h0⟩ := const_add_zero_spec p hex
                        have h1 := fr_add_eq_zero_right h0
                        rw [hc, Fr.neg_neg] at h1
                        rw [hx, h1]
                    | _ => simp [isAddNegConstMatch] at hadd
            | _ => simp [isAddNegConstMatch] at hadd
          · simp only [Bool.and_eq_true, beq_iff_eq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            exact constrain_zero_eval hex
      | _ => simp [checkImpliesEqConst] at h
  | _ => simp [checkImpliesEqConst] at h

theorem laterImpliesEqConst_none_exec (p : Prims) (a : Expr) (k : Fr) :
    ∀ (rest : List Stmt) (st : RunState),
      laterImpliesEqConst a k rest = true → a.eval p st.env ≠ some k →
      execAll p rest st = none
  | [], _, h, _ => by simp [laterImpliesEqConst] at h
  | t :: rest, st, h, ha => by
      simp only [laterImpliesEqConst] at h
      split at h
      · cases h
      · split at h
        · next himp =>
          simp only [execAll, Option.bind_eq_bind]
          cases ht : t.exec p st with
          | none => rfl
          | some _ => exact absurd (checkImpliesEqConst_spec_exec p himp ht) ha
        · split at h
          · cases h
          · next hnb =>
            simp only [execAll, Option.bind_eq_bind]
            cases ht : t.exec p st with
            | none => rfl
            | some st' =>
                have hkeep : ∀ u ∈ a.vars, st'.env u = st.env u := fun u hu =>
                  Stmt.exec_keeps t ht u (by
                    intro hm
                    apply hnb
                    exact List.any_eq_true.mpr ⟨u, hu, by simp [hm]⟩)
                have ha' : a.eval p st'.env = a.eval p st.env :=
                  Expr.eval_congr_vars p a hkeep
                exact laterImpliesEqConst_none_exec p a k rest st' h (by rw [ha']; exact ha)

theorem laterImpliesEqConst_none_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) (a : Expr) (k : Fr) :
    ∀ (rest : List Stmt) (st : Exec.State ω σ),
      laterImpliesEqConst a k rest = true → a.eval p st.env ≠ some k →
      Exec.steps p O rest st = none
  | [], _, h, _ => by simp [laterImpliesEqConst] at h
  | t :: rest, st, h, ha => by
      simp only [laterImpliesEqConst] at h
      split at h
      · cases h
      · next hloc =>
        have hloc' : Exec.Stmt.isLocal t = true := by
          cases t <;> simp [isLocalStmt, Exec.Stmt.isLocal] at hloc ⊢
        split at h
        · next himp =>
          simp only [Exec.steps, Exec.step_local p O hloc', Option.bind_eq_bind]
          cases ht : t.exec p st.toRun with
          | none => rfl
          | some _ => exact absurd (checkImpliesEqConst_spec_exec p himp ht) ha
        · split at h
          · cases h
          · next hnb =>
            simp only [Exec.steps, Option.bind_eq_bind]
            cases ht : Exec.step p O st t with
            | none => rfl
            | some st' =>
                have hkeep : ∀ u ∈ a.vars, st'.env u = st.env u := fun u hu =>
                  Stmt.step_keeps t ht u (by
                    intro hm
                    apply hnb
                    exact List.any_eq_true.mpr ⟨u, hu, by simp [hm]⟩)
                have ha' : a.eval p st'.env = a.eval p st.env :=
                  Expr.eval_congr_vars p a hkeep
                exact laterImpliesEqConst_none_steps p O a k rest st' h (by rw [ha']; exact ha)

private theorem guardEqTarget_eval_one {p : Prims} {D : Defs} {env : Env} (hD : D.Valid p env)
    {g a : Expr} {k : Fr} (htgt : guardEqTarget? D g = some (a, k))
    (ha : a.eval p env = some k) : g.eval p env = some 1 := by
  rw [← Defs.resolve_eval hD g]
  simp only [guardEqTarget?] at htgt
  cases hres : D.resolve g with
  | eq x y =>
      rw [hres] at htgt
      cases y with
      | const c =>
          simp only [Option.some.injEq, Prod.mk.injEq] at htgt
          obtain ⟨hax, rfl⟩ := htgt
          rw [hax]
          have heq : (Expr.eq a (.const c)).eval p env =
              (a.eval p env).bind fun vx => ((Expr.const c).eval p env).bind fun vy => pure (Fr.ofBool (decide (vx = vy))) := by
                simp only [Expr.eval_eq, Option.bind_eq_bind]
          rw [heq, ha]
          simp [Fr.ofBool]
      | _ =>
          cases x with
          | const c =>
              simp only [Option.some.injEq, Prod.mk.injEq] at htgt
              obtain ⟨hay, rfl⟩ := htgt
              rw [hay]
              have heq : (Expr.eq (.const c) a).eval p env =
                  ((Expr.const c).eval p env).bind fun vx => (a.eval p env).bind fun vy => pure (Fr.ofBool (decide (vx = vy))) := by
                simp only [Expr.eval_eq, Option.bind_eq_bind]
              rw [heq, ha]
              simp [Fr.ofBool]
          | _ => simp at htgt
  | _ => rw [hres] at htgt; simp at htgt

private theorem witness_strengthen_eq_exec (p : Prims) {D : Defs} {g a : Expr} {k : Fr}
    {name : String} {args : List Expr} {outs : List (Var × Option Range)} {hint : Shape}
    {rest : List Stmt} {st : RunState}
    (hD : D.Valid p st.env) (htgt : guardEqTarget? D g = some (a, k))
    (hdisj : a.vars.all (fun u => !(outs.map Prod.fst).contains u) = true)
    (hlat : laterImpliesEqConst a k rest = true) :
    (do let st1 ← (Stmt.witness (.const 1) name args outs hint).exec p st; execAll p rest st1) =
      (do let st1 ← (Stmt.witness g name args outs hint).exec p st; execAll p rest st1) := by
  by_cases ha : a.eval p st.env = some k
  · have hg : (Expr.const 1).eval p st.env = g.eval p st.env := by
      simp only [Expr.eval_const, Fr.ofInt_one, guardEqTarget_eval_one hD htgt ha]
    rw [witness_exec_guard_congr p hg]
  · have hkeep_vars : ∀ g' st1, (Stmt.witness g' name args outs hint).exec p st = some st1 →
        ∀ u ∈ a.vars, st1.env u = st.env u := fun g' st1 hst u hu => by
      apply Stmt.exec_keeps (.witness g' name args outs hint) hst u
      simpa [Stmt.binds] using List.all_eq_true.mp hdisj u hu
    have hnone_side : ∀ g', (do let st1 ← (Stmt.witness g' name args outs hint).exec p st; execAll p rest st1) = none := by
      intro g'
      simp only [Option.bind_eq_bind]
      cases hs1 : (Stmt.witness g' name args outs hint).exec p st with
      | none => rfl
      | some st1 =>
          simp only [Option.bind_some]
          have ha' : a.eval p st1.env = a.eval p st.env := Expr.eval_congr_vars p a (hkeep_vars g' st1 hs1)
          exact laterImpliesEqConst_none_exec p a k rest st1 hlat (by rw [ha']; exact ha)
    rw [hnone_side (.const 1), hnone_side g]

private theorem witness_strengthen_eq_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {D : Defs} {g a : Expr} {k : Fr} {name : String} {args : List Expr}
    {outs : List (Var × Option Range)} {hint : Shape} {rest : List Stmt} {st : Exec.State ω σ}
    (hD : D.Valid p st.env) (htgt : guardEqTarget? D g = some (a, k))
    (hdisj : a.vars.all (fun u => !(outs.map Prod.fst).contains u) = true)
    (hlat : laterImpliesEqConst a k rest = true) :
    (do let st1 ← Exec.step p O st (.witness (.const 1) name args outs hint); Exec.steps p O rest st1) =
      (do let st1 ← Exec.step p O st (.witness g name args outs hint); Exec.steps p O rest st1) := by
  by_cases ha : a.eval p st.env = some k
  · have hg : (Expr.const 1).eval p st.env = g.eval p st.env := by
      simp only [Expr.eval_const, Fr.ofInt_one, guardEqTarget_eval_one hD htgt ha]
    rw [witness_step_guard_congr p O hg]
  · have hkeep_vars : ∀ g' st1, Exec.step p O st (.witness g' name args outs hint) = some st1 →
        ∀ u ∈ a.vars, st1.env u = st.env u := fun g' st1 hst u hu => by
      apply Stmt.step_keeps (.witness g' name args outs hint) hst u
      simpa [Stmt.binds] using List.all_eq_true.mp hdisj u hu
    have hnone_side : ∀ g', (do let st1 ← Exec.step p O st (.witness g' name args outs hint); Exec.steps p O rest st1) = none := by
      intro g'
      simp only [Option.bind_eq_bind]
      cases hs1 : Exec.step p O st (.witness g' name args outs hint) with
      | none => rfl
      | some st1 =>
          simp only [Option.bind_some]
          have ha' : a.eval p st1.env = a.eval p st.env := Expr.eval_congr_vars p a (hkeep_vars g' st1 hs1)
          exact laterImpliesEqConst_none_steps p O a k rest st1 hlat (by rw [ha']; exact ha)
    rw [hnone_side (.const 1), hnone_side g]

private theorem ledger_strengthen_eq_exec (p : Prims) {D : Defs} {g a : Expr} {k : Fr}
    {rs : List Var} {ops : List (Impact.Op Expr)} {rest : List Stmt} {st : RunState}
    (hD : D.Valid p st.env) (htgt : guardEqTarget? D g = some (a, k))
    (hdisj : a.vars.all (fun u => !rs.contains u) = true)
    (hlat : laterImpliesEqConst a k rest = true) :
    (do let st1 ← (Stmt.ledger (.const 1) rs ops).exec p st; execAll p rest st1) =
      (do let st1 ← (Stmt.ledger g rs ops).exec p st; execAll p rest st1) := by
  by_cases ha : a.eval p st.env = some k
  · have hg : (Expr.const 1).eval p st.env = g.eval p st.env := by
      simp only [Expr.eval_const, Fr.ofInt_one, guardEqTarget_eval_one hD htgt ha]
    rw [ledger_exec_guard_congr p hg]
  · have hkeep_vars : ∀ g' st1, (Stmt.ledger g' rs ops).exec p st = some st1 →
        ∀ u ∈ a.vars, st1.env u = st.env u := fun g' st1 hst u hu => by
      apply Stmt.exec_keeps (.ledger g' rs ops) hst u
      simpa [Stmt.binds] using List.all_eq_true.mp hdisj u hu
    have hnone_side : ∀ g', (do let st1 ← (Stmt.ledger g' rs ops).exec p st; execAll p rest st1) = none := by
      intro g'
      simp only [Option.bind_eq_bind]
      cases hs1 : (Stmt.ledger g' rs ops).exec p st with
      | none => rfl
      | some st1 =>
          simp only [Option.bind_some]
          have ha' : a.eval p st1.env = a.eval p st.env := Expr.eval_congr_vars p a (hkeep_vars g' st1 hs1)
          exact laterImpliesEqConst_none_exec p a k rest st1 hlat (by rw [ha']; exact ha)
    rw [hnone_side (.const 1), hnone_side g]

private theorem ledger_strengthen_eq_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {D : Defs} {g a : Expr} {k : Fr} {rs : List Var} {ops : List (Impact.Op Expr)}
    {rest : List Stmt} {st : Exec.State ω σ}
    (hD : D.Valid p st.env) (htgt : guardEqTarget? D g = some (a, k))
    (hdisj : a.vars.all (fun u => !rs.contains u) = true)
    (hlat : laterImpliesEqConst a k rest = true) :
    (do let st1 ← Exec.step p O st (.ledger (.const 1) rs ops); Exec.steps p O rest st1) =
      (do let st1 ← Exec.step p O st (.ledger g rs ops); Exec.steps p O rest st1) := by
  by_cases ha : a.eval p st.env = some k
  · have hg : (Expr.const 1).eval p st.env = g.eval p st.env := by
      simp only [Expr.eval_const, Fr.ofInt_one, guardEqTarget_eval_one hD htgt ha]
    rw [ledger_step_guard_congr p O hg]
  · have hkeep_vars : ∀ g' st1, Exec.step p O st (.ledger g' rs ops) = some st1 →
        ∀ u ∈ a.vars, st1.env u = st.env u := fun g' st1 hst u hu => by
      apply Stmt.step_keeps (.ledger g' rs ops) hst u
      simpa [Stmt.binds] using List.all_eq_true.mp hdisj u hu
    have hnone_side : ∀ g', (do let st1 ← Exec.step p O st (.ledger g' rs ops); Exec.steps p O rest st1) = none := by
      intro g'
      simp only [Option.bind_eq_bind]
      cases hs1 : Exec.step p O st (.ledger g' rs ops) with
      | none => rfl
      | some st1 =>
          simp only [Option.bind_some]
          have ha' : a.eval p st1.env = a.eval p st.env := Expr.eval_congr_vars p a (hkeep_vars g' st1 hs1)
          exact laterImpliesEqConst_none_steps p O a k rest st1 hlat (by rw [ha']; exact ha)
    rw [hnone_side (.const 1), hnone_side g]

private theorem witness_dropRanges_exec (p : Prims) (g : Expr) (name : String) (args : List Expr)
    (outs : List (Var × Option Range)) (hint : Shape) (rest : List Stmt) (st : RunState) :
    (do let st1 ← (Stmt.witness g name args (dropWitnessRanges rest outs) hint).exec p st; execAll p rest st1) =
      (do let st1 ← (Stmt.witness g name args outs hint).exec p st; execAll p rest st1) := by
  simp only [Option.bind_eq_bind]
  cases hwg : (Stmt.witness g name args (dropWitnessRanges rest outs) hint).exec p st with
  | none =>
      have horig : (Stmt.witness g name args outs hint).exec p st = none := by
        simp only [Stmt.exec, dropWitnessRanges_isEmpty, Option.bind_eq_bind] at hwg ⊢
        cases hg : g.eval p st.env with
        | none => rfl
        | some gv =>
            simp only [hg, Option.bind_some] at hwg ⊢
            by_cases hem : outs.isEmpty
            · simp only [hem, ite_true] at hwg ⊢; exact hwg
            · simp only [hem, Bool.false_eq_true, ite_false] at hwg ⊢
              cases hb : asBool gv with
              | none => rfl
              | some act =>
                  simp only [hb, Option.bind_some] at hwg ⊢
                  cases act
                  · rw [readAll_false_drop] at hwg; exact hwg
                  · cases ho : readAll true st.env outs st.priv with
                    | none => rfl
                    | some res =>
                        have h1 := readAll_true_drop_some rest outs st.env res.1 st.priv res.2 ho
                        simp [h1] at hwg
      rw [horig]
  | some st1 =>
      simp only [Option.bind_some]
      simp only [Stmt.exec, dropWitnessRanges_isEmpty, Option.bind_eq_bind] at hwg ⊢
      cases hg : g.eval p st.env with
      | none => simp [hg] at hwg
      | some gv =>
          simp only [hg, Option.bind_some] at hwg ⊢
          by_cases hem : outs.isEmpty
          · simp only [hem, ite_true] at hwg ⊢
            simp only [hwg, Option.bind_some]
          · simp only [hem, Bool.false_eq_true, ite_false] at hwg ⊢
            cases hb : asBool gv with
            | none => simp [hb] at hwg
            | some act =>
                simp only [hb, Option.bind_some] at hwg ⊢
                cases act
                · rw [readAll_false_drop] at hwg
                  simp only [hwg, Option.bind_some]
                · cases hrd : readAll true st.env (dropWitnessRanges rest outs) st.priv with
                  | none => simp [hrd] at hwg
                  | some res =>
                      simp only [hrd, Option.pure_def, Option.bind_some, Option.some.injEq] at hwg
                      rw [← hwg]
                      rcases readAll_true_drop_back rest outs st.env res.1 st.priv res.2 hrd with
                        hok | ⟨hnone, v, r, hlat, x, hx, hf⟩
                      · simp only [hok, Option.pure_def, Option.bind_some]
                      · simp only [hnone, Option.bind_none]
                        exact laterImplies_none_exec p v r rest _ hlat (fun y hy => by simp [hx] at hy; subst hy; exact hf)

private theorem witness_dropRanges_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (g : Expr) (name : String) (args : List Expr)
    (outs : List (Var × Option Range)) (hint : Shape) (rest : List Stmt) (st : Exec.State ω σ) :
    (do let st1 ← Exec.step p O st (.witness g name args (dropWitnessRanges rest outs) hint); Exec.steps p O rest st1) =
      (do let st1 ← Exec.step p O st (.witness g name args outs hint); Exec.steps p O rest st1) := by
  simp only [Option.bind_eq_bind]
  cases hwg : Exec.step p O st (.witness g name args (dropWitnessRanges rest outs) hint) with
  | none =>
      have horig : Exec.step p O st (.witness g name args outs hint) = none := by
        simp only [Exec.step, dropWitnessRanges_isEmpty, Option.bind_eq_bind] at hwg ⊢
        cases hg : g.eval p st.env with
        | none => rfl
        | some gv =>
            simp only [hg, Option.bind_some] at hwg ⊢
            by_cases hem : outs.isEmpty
            · simp only [hem, ite_true] at hwg ⊢; exact hwg
            · simp only [hem, Bool.false_eq_true, ite_false] at hwg ⊢
              cases hb : asBool gv with
              | none => rfl
              | some act =>
                  simp only [hb, Option.bind_some] at hwg ⊢
                  cases act
                  · simp only [Bool.false_eq_true, ite_false] at hwg ⊢
                    rw [assign_zero_drop] at hwg; exact hwg
                  · cases harg : Expr.evalList p st.env args with
                    | none => simp
                    | some argVals =>
                        cases hw : O.witness name argVals st.private_ st.ledger with
                        | none => simp [hw]
                        | some wres =>
                            simp only [harg, hw, ite_true, Option.bind_some] at hwg ⊢
                            cases ha : Exec.assign st.env outs wres.1 with
                            | none => simp
                            | some env' =>
                                have h1 := assign_drop_some rest outs wres.1 st.env env' ha
                                simp [h1] at hwg
      rw [horig]
  | some st1 =>
      simp only [Option.bind_some]
      simp only [Exec.step, dropWitnessRanges_isEmpty, Option.bind_eq_bind] at hwg ⊢
      cases hg : g.eval p st.env with
      | none => simp [hg] at hwg
      | some gv =>
          simp only [hg, Option.bind_some] at hwg ⊢
          by_cases hem : outs.isEmpty
          · simp only [hem, ite_true] at hwg ⊢; simp only [hwg, Option.bind_some]
          · simp only [hem, Bool.false_eq_true, ite_false] at hwg ⊢
            cases hb : asBool gv with
            | none => simp [hb] at hwg
            | some act =>
                simp only [hb, Option.bind_some] at hwg ⊢
                cases act
                · simp only [Bool.false_eq_true, ite_false] at hwg ⊢
                  rw [assign_zero_drop] at hwg; simp only [hwg, Option.bind_some]
                · cases harg : Expr.evalList p st.env args with
                  | none => simp [harg] at hwg
                  | some argVals =>
                      cases hw : O.witness name argVals st.private_ st.ledger with
                      | none => simp [harg, hw] at hwg
                      | some wres =>
                          simp only [harg, hw, ite_true, Option.bind_some] at hwg ⊢
                          cases ha : Exec.assign st.env (dropWitnessRanges rest outs) wres.1 with
                          | none => simp [ha] at hwg
                          | some env' =>
                              simp only [ha, Option.pure_def, Option.bind_some] at hwg
                              cases hwg
                              rcases assign_drop_back rest outs wres.1 st.env env' ha with
                                hok | ⟨hnone, v, r, hlat, x, hx, hf⟩
                              · simp only [hok, Option.pure_def, Option.bind_some]
                              · simp only [hnone, Option.bind_none]
                                exact laterImplies_none_steps p O v r rest _ hlat (fun y hy => by simp [hx] at hy; subst hy; exact hf)

private theorem defs_after_ledger_guard (D : Defs) (g₁ g₂ : Expr) (rs : List Var) (ops : List (Impact.Op Expr)) :
    D.after (.ledger g₁ rs ops) = D.after (.ledger g₂ rs ops) := rfl

private theorem defs_after_witness_drop (D : Defs) (g₁ g₂ : Expr) (name : String) (args : List Expr)
    (outs : List (Var × Option Range)) (hint : Shape) (rest : List Stmt) :
    D.after (.witness g₁ name args (dropWitnessRanges rest outs) hint) =
      D.after (.witness g₂ name args outs hint) := by
  simp only [Defs.after, Stmt.binds, dropWitnessRanges_map_fst]

private theorem disjoint_map_fst_to_any (g : Expr) (outs : List (Var × Option Range))
    (h : g.vars.all (fun u => !(outs.map Prod.fst).contains u) = true) :
    g.vars.all (fun u => !outs.any (fun p => p.1 == u)) = true := by
  simp only [List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, List.mem_map, not_exists, not_and] at h
  simp only [List.all_eq_true, Bool.not_eq_true', List.any_eq_false]
  intro u hu v hv heq
  exact h u hu v hv (beq_iff_eq.mp heq)

theorem backwardCheckGo_exec (p : Prims) :
    ∀ (D : Defs) (l : List Stmt) (st : RunState),
      D.Valid p st.env → execAll p (backwardCheckGo D l) st = execAll p l st
  | _, [], _, _ => rfl
  | D, s :: rest, st, hD => by
      have keep : execAll p (s :: backwardCheckGo (D.after s) rest) st = execAll p (s :: rest) st := by
        simp only [execAll, Option.bind_eq_bind]
        cases hs : s.exec p st with
        | none => rfl
        | some st' => exact backwardCheckGo_exec p (D.after s) rest st' (Defs.valid_after (exec_stepOK p) hD hs)
      cases s with
      | bind _ _ _ | assert _ _ | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _
      | ledgerTyped _ _ _ =>
          simpa [backwardCheckGo] using keep
      | ledger g rs ops =>
          simp only [backwardCheckGo, execAll, Option.bind_eq_bind]
          have htail : ∀ g',
              ((Stmt.ledger g' rs ops).exec p st).bind (fun st1 => execAll p (backwardCheckGo (D.after (.ledger g rs ops)) rest) st1) =
                ((Stmt.ledger g' rs ops).exec p st).bind (fun st1 => execAll p rest st1) := by
            intro g'
            cases hs : (Stmt.ledger g' rs ops).exec p st with
            | none => rfl
            | some st1 =>
                rw [← defs_after_ledger_guard D g' g rs ops]
                exact backwardCheckGo_exec p _ rest st1 (Defs.valid_after (exec_stepOK p) hD hs)
          split
          · next hc =>
            simp only [canStrengthenGuard, Bool.and_eq_true, Bool.or_eq_true] at hc
            rw [htail (.const 1)]
            rcases hc.2 with ⟨hd1, hl1⟩ | hm
            · exact ledger_strengthen_exec p hd1 hl1 (g := g) (rs := rs) (ops := ops) (st := st)
            · cases htgt : guardEqTarget? D g with
              | none => simp [htgt] at hm
              | some p0 =>
                  rw [htgt] at hm
                  simp only [Bool.and_eq_true] at hm
                  exact ledger_strengthen_eq_exec p hD htgt hm.1 hm.2
          · simpa [execAll] using keep
      | witness g name args outs hint =>
          simp only [backwardCheckGo, execAll, Option.bind_eq_bind]
          have htail : ∀ g',
              ((Stmt.witness g' name args (dropWitnessRanges rest outs) hint).exec p st).bind
                  (fun st1 => execAll p (backwardCheckGo (D.after (.witness g name args outs hint)) rest) st1) =
                ((Stmt.witness g' name args (dropWitnessRanges rest outs) hint).exec p st).bind
                  (fun st1 => execAll p rest st1) := by
            intro g'
            cases hs : (Stmt.witness g' name args (dropWitnessRanges rest outs) hint).exec p st with
            | none => rfl
            | some st1 =>
                rw [← defs_after_witness_drop D g' g name args outs hint rest]
                exact backwardCheckGo_exec p _ rest st1 (Defs.valid_after (exec_stepOK p) hD hs)
          split
          · next hc =>
            simp only [canStrengthenGuard, Bool.and_eq_true, Bool.or_eq_true] at hc
            rw [htail (.const 1)]
            rcases hc.2 with ⟨hd1, hl1⟩ | hm
            · have hws := witness_strengthen_exec p (disjoint_map_fst_to_any g _ hd1) hl1
                (name := name) (args := args) (hint := hint) (st := st)
              simp only [Option.bind_eq_bind] at hws
              rw [hws]
              simpa only [Option.bind_eq_bind] using witness_dropRanges_exec p g name args outs hint rest st
            · cases htgt : guardEqTarget? D g with
              | none => simp [htgt] at hm
              | some p0 =>
                  rw [htgt] at hm
                  simp only [Bool.and_eq_true] at hm
                  have hws := witness_strengthen_eq_exec p hD htgt hm.1 hm.2
                    (name := name) (args := args) (outs := dropWitnessRanges rest outs) (hint := hint) (st := st)
                  simp only [Option.bind_eq_bind] at hws
                  rw [hws]
                  simpa only [Option.bind_eq_bind] using witness_dropRanges_exec p g name args outs hint rest st
          · rw [htail g]
            simpa only [Option.bind_eq_bind] using witness_dropRanges_exec p g name args outs hint rest st
      | constrain e r =>
          cases e with
          | var v =>
              simp only [backwardCheckGo]
              split
              · next himp =>
                rw [backwardCheckGo_exec p (D.after (.constrain (.var v) r)) rest st (by
                  have hda : D.after (.constrain (.var v) r) = D := by
                    simp [Defs.after, Stmt.binds]
                  rw [hda]; exact hD)]
                simp only [execAll, Option.bind_eq_bind]
                cases hc : (Stmt.constrain (.var v) r).exec p st with
                | some st' =>
                    have hst : st' = st := by
                      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
                      obtain ⟨_, _, hif⟩ := hc
                      split at hif <;> cases hif; rfl
                    subst hst; rfl
                | none =>
                    refine laterImplies_none_exec p v r rest st himp (fun x hx => ?_)
                    cases hr : r.holds x
                    · rfl
                    · simp [Stmt.exec, hx, hr] at hc
              · exact keep
          | _ => simpa [backwardCheckGo] using keep

theorem backwardCheckGo_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (D : Defs) (l : List Stmt) (st : Exec.State ω σ),
      D.Valid p st.env → Exec.steps p O (backwardCheckGo D l) st = Exec.steps p O l st
  | _, [], _, _ => rfl
  | D, s :: rest, st, hD => by
      have keep : Exec.steps p O (s :: backwardCheckGo (D.after s) rest) st = Exec.steps p O (s :: rest) st := by
        simp only [Exec.steps, Option.bind_eq_bind]
        cases hs : Exec.step p O st s with
        | none => rfl
        | some st' => exact backwardCheckGo_steps p O (D.after s) rest st' (Defs.valid_after (step_stepOK p O) hD hs)
      cases s with
      | bind _ _ _ | assert _ _ | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _
      | ledgerTyped _ _ _ =>
          simpa [backwardCheckGo] using keep
      | ledger g rs ops =>
          simp only [backwardCheckGo, Exec.steps, Option.bind_eq_bind]
          have htail : ∀ g',
              (Exec.step p O st (.ledger g' rs ops)).bind (fun st1 => Exec.steps p O (backwardCheckGo (D.after (.ledger g rs ops)) rest) st1) =
                (Exec.step p O st (.ledger g' rs ops)).bind (fun st1 => Exec.steps p O rest st1) := by
            intro g'
            cases hs : Exec.step p O st (.ledger g' rs ops) with
            | none => rfl
            | some st1 =>
                rw [← defs_after_ledger_guard D g' g rs ops]
                exact backwardCheckGo_steps p O _ rest st1 (Defs.valid_after (step_stepOK p O) hD hs)
          split
          · next hc =>
            simp only [canStrengthenGuard, Bool.and_eq_true, Bool.or_eq_true] at hc
            rw [htail (.const 1)]
            rcases hc.2 with ⟨hd1, hl1⟩ | hm
            · exact ledger_strengthen_steps p O hd1 hl1 (g := g) (rs := rs) (ops := ops) (st := st)
            · cases htgt : guardEqTarget? D g with
              | none => simp [htgt] at hm
              | some p0 =>
                  rw [htgt] at hm
                  simp only [Bool.and_eq_true] at hm
                  exact ledger_strengthen_eq_steps p O hD htgt hm.1 hm.2
          · simpa [Exec.steps] using keep
      | witness g name args outs hint =>
          simp only [backwardCheckGo, Exec.steps, Option.bind_eq_bind]
          have htail : ∀ g',
              ((Exec.step p O st (.witness g' name args (dropWitnessRanges rest outs) hint)).bind fun st1 =>
                  Exec.steps p O (backwardCheckGo (D.after (.witness g name args outs hint)) rest) st1) =
                (Exec.step p O st (.witness g' name args (dropWitnessRanges rest outs) hint)).bind fun st1 =>
                    Exec.steps p O rest st1 := by
            intro g'
            cases hs : Exec.step p O st (.witness g' name args (dropWitnessRanges rest outs) hint) with
            | none => rfl
            | some st1 =>
                rw [← defs_after_witness_drop D g' g name args outs hint rest]
                exact backwardCheckGo_steps p O _ rest st1 (Defs.valid_after (step_stepOK p O) hD hs)
          split
          · next hc =>
            simp only [canStrengthenGuard, Bool.and_eq_true, Bool.or_eq_true] at hc
            rw [htail (.const 1)]
            rcases hc.2 with ⟨hd1, hl1⟩ | hm
            · have hws := witness_strengthen_steps p O (disjoint_map_fst_to_any g _ hd1) hl1
                (name := name) (args := args) (hint := hint) (st := st)
              simp only [Option.bind_eq_bind] at hws
              rw [hws]
              simpa only [Option.bind_eq_bind] using witness_dropRanges_steps p O g name args outs hint rest st
            · cases htgt : guardEqTarget? D g with
              | none => simp [htgt] at hm
              | some p0 =>
                  rw [htgt] at hm
                  simp only [Bool.and_eq_true] at hm
                  have hws := witness_strengthen_eq_steps p O hD htgt hm.1 hm.2
                    (name := name) (args := args) (outs := dropWitnessRanges rest outs) (hint := hint) (st := st)
                  simp only [Option.bind_eq_bind] at hws
                  rw [hws]
                  simpa only [Option.bind_eq_bind] using witness_dropRanges_steps p O g name args outs hint rest st
          · rw [htail g]
            simpa only [Option.bind_eq_bind] using witness_dropRanges_steps p O g name args outs hint rest st
      | constrain e r =>
          cases e with
          | var v =>
              simp only [backwardCheckGo]
              split
              · next himp =>
                rw [backwardCheckGo_steps p O (D.after (.constrain (.var v) r)) rest st (by
                  have hda : D.after (.constrain (.var v) r) = D := by
                    simp [Defs.after, Stmt.binds]
                  rw [hda]; exact hD)]
                simp only [Exec.steps, Option.bind_eq_bind]
                cases hc : Exec.step p O st (.constrain (.var v) r) with
                | some st' =>
                    have hst : st' = st := by
                      simp only [Exec.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
                      obtain ⟨_, _, hif⟩ := hc
                      split at hif <;> cases hif; rfl
                    subst hst; rfl
                | none =>
                    refine laterImplies_none_steps p O v r rest st himp (fun x hx => ?_)
                    cases hr : r.holds x
                    · rfl
                    · simp [Exec.step, hx, hr] at hc
              · exact keep
          | _ => simpa [backwardCheckGo] using keep

theorem backwardCheckGo_ledgerProblem : ∀ (D : Defs) (l : List Stmt),
    (∀ s ∈ l, s.ledgerProblem = none) → ∀ s ∈ backwardCheckGo D l, s.ledgerProblem = none
  | _, [], _ => by simp [backwardCheckGo]
  | D, s :: rest, h => by
      have ih := backwardCheckGo_ledgerProblem (D.after s) rest (fun t ht => h t (List.mem_cons_of_mem _ ht))
      have hs := h s (List.mem_cons_self ..)
      intro t ht
      cases s with
      | constrain e r =>
          cases e with
          | var v =>
              simp only [backwardCheckGo] at ht
              split at ht
              · exact ih t ht
              · rcases List.mem_cons.mp ht with rfl | ht
                · exact hs
                · exact ih t ht
          | _ =>
              rcases List.mem_cons.mp ht with rfl | ht
              · exact hs
              · exact ih t ht
      | ledger g rs ops =>
          simp only [backwardCheckGo] at ht
          split at ht <;>
          · rcases List.mem_cons.mp ht with rfl | ht
            · simpa [Stmt.ledgerProblem] using hs
            · exact ih t ht
      | witness _ _ _ _ _ =>
          simp only [backwardCheckGo] at ht
          split at ht <;>
          · rcases List.mem_cons.mp ht with rfl | ht
            · rfl
            · exact ih t ht
      | _ =>
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hs
          · exact ih t ht

end BackwardCheck

/-- `Circuit.backwardCheck` is sound for all hash implementations. -/
theorem Circuit.backwardCheck_sound : Pass.Sound Circuit.backwardCheck := by
  refine ⟨fun p c inputs priv pub => ?_, fun p O c inputs private_ ledger => ?_⟩
  · simp only [Circuit.run, Circuit.backwardCheck, List.toList_toArray, Option.bind_eq_bind]
    cases bindInputs p (fun _ => .native 0) c.inputs inputs with
    | none => rfl
    | some env0 =>
        simp only [Option.bind_some, BackwardCheck.backwardCheckGo_exec p [] _ _ (Defs.valid_nil p _)]
  · simp only [Exec.run, Circuit.backwardCheck, List.toList_toArray, Option.bind_eq_bind]
    cases bindInputs p (fun _ => .native 0) c.inputs inputs with
    | none => rfl
    | some env0 =>
        simp only [Option.bind_some, BackwardCheck.backwardCheckGo_steps p O [] _ _ (Defs.valid_nil p _)]

/-- `Circuit.backwardCheck` keeps ledger statements well formed. -/
theorem Circuit.backwardCheck_checkLedger (c : Circuit) (h : c.checkLedger = .ok ()) :
    c.backwardCheck.checkLedger = .ok () := by
  simp only [Circuit.checkLedger, Circuit.backwardCheck, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  exact BackwardCheck.backwardCheckGo_ledgerProblem [] _ h

end Damp.IR
