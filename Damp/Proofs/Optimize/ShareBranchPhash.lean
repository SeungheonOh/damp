/-
Soundness of `Circuit.shareBranchPhash` (`Damp/Optimize/ShareBranchPhash.lean`).

* `GuardZero.Valid` is preserved by `Stmt.exec` and `Exec.step`.
* `applyPair` is sound for `Damp.Crypto.prims` on both `execAll` and `Exec.steps`.
* `Circuit.shareBranchPhash_soundFor : Pass.SoundFor Crypto.prims Circuit.shareBranchPhash`.
* `Circuit.shareBranchPhash_checkLedger`: preserves `Circuit.checkLedger`.
-/
import Damp.Optimize.ShareBranchPhash
import Damp.Proofs.Optimize.ShareHashes
import Damp.Proofs.Optimize.GuardPhash
import Damp.Proofs.Optimize.Bounds

namespace Damp.IR
open Damp.Zkir (Prims AlignAtom)

namespace ShareBranchPhash

/-- Invariant for `GuardZero`: whenever the guard evaluates to `0` (`pos = true`)
    or `1` (`pos = false`), the tracked variable equals `0`. -/
def GuardZero.Valid (p : Prims) (env : Env) (GZ : GuardZero) : Prop :=
  ∀ x ∈ GZ, x.2.1.eval p env = some (if x.2.2 then 0 else 1) → env x.1 = .native 0

theorem GuardZero.valid_nil (p : Prims) (env : Env) : GuardZero.Valid p env [] :=
  fun _ hx => by cases hx

private theorem asBool_eq_zero {x : Fr} (h : asBool x = some false) : x = 0 := by
  unfold asBool at h
  split at h
  · assumption
  · split at h <;> cases h

private theorem asBool_eq_one {x : Fr} (h : asBool x = some true) : x = 1 := by
  unfold asBool at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

private theorem eval_select_not (p : Prims) (env : Env) (g : Expr) {gv : Fr} {active : Bool}
    (hg : (Expr.select g (.const 0) (.const 1)).eval p env = some gv) (hb : asBool gv = some active) :
    ∃ gx, g.eval p env = some gx ∧ asBool gx = some (!active) := by
  simp only [Expr.eval_select, Expr.eval_const, Fr.ofInt_zero, Fr.ofInt_one, Option.bind_eq_bind,
    Option.bind_some] at hg
  cases hgx : g.eval p env with
  | none => simp [hgx] at hg
  | some gx =>
      rw [hgx] at hg
      cases hbx : asBool gx with
      | none => simp [hbx] at hg
      | some bg =>
          cases bg <;> simp only [hbx, Option.pure_def, Option.bind_some] at hg <;> cases hg <;>
            cases active <;> simp_all [asBool_zero, asBool_one]

private theorem eval_select_not_none (p : Prims) (env : Env) (g : Expr)
    (hgn : (Expr.select g (.const 0) (.const 1)).eval p env = none) :
    g.eval p env = none ∨ ∃ gx, g.eval p env = some gx ∧ asBool gx = none := by
  simp only [Expr.eval_select, Expr.eval_const, Fr.ofInt_zero, Fr.ofInt_one, Option.bind_eq_bind,
    Option.bind_some] at hgn
  cases hgx : g.eval p env with
  | none => exact Or.inl rfl
  | some gx =>
      rw [hgx] at hgn
      cases hbx : asBool gx with
      | none => exact Or.inr ⟨gx, rfl, hbx⟩
      | some bg => simp [hbx] at hgn

private theorem ite_some_none_eq_some {α : Type} {c : Bool} {a b : α}
    (h : (if c = true then some a else none) = some b) : c = true ∧ a = b := by
  cases c <;> simp_all

private theorem expr_eval_congr_notin (p : Prims) {env env' : Env} {vs : List Var}
    (hag : ∀ u, u ∉ vs → env' u = env u) :
    ∀ e : Expr, (∀ v ∈ e.vars, v ∉ vs) → e.eval p env' = e.eval p env := by
  intro e hv
  exact Expr.eval_congr_vars p e (fun v hm => hag v (hv v hm))

private theorem readAll_false_zero : ∀ (outs : List (Var × Option Range)) (env env' : Env)
    (st st' : List Fr), readAll false env outs st = some (env', st') →
    ∀ q ∈ outs, env' q.1 = .native 0 := by
  intro outs
  induction outs with
  | nil => intro _ _ _ _ _ _ hq; cases hq
  | cons hd rest ih =>
      intro env env' st st' h q hq
      obtain ⟨v, range⟩ := hd
      simp only [readAll, Zkir.readOne, Bool.false_eq_true, ite_false,
        Option.bind_eq_bind, Option.bind_some] at h
      have h' : readAll false (env.set v 0) rest st = some (env', st') := by
        cases range with
        | none => simpa using h
        | some r =>
            simp only at h
            split at h
            · simpa using h
            · cases h
      simp only [List.mem_cons] at hq
      rcases hq with hq | hq
      · cases hq
        by_cases hmem : v ∈ rest.map Prod.fst
        · rw [List.mem_map] at hmem
          obtain ⟨q', hq', heq⟩ := hmem
          rw [← heq]
          exact ih _ _ _ _ h' q' hq'
        · have hk := hr_readAll_keeps rest (env.set v 0) env' st st' h' v hmem
          rw [hk]; simp [Env.set, Env.setVal]
      · exact ih _ _ _ _ h' q hq

private theorem assign_zeros : ∀ (outs : List (Var × Option Range)) (env env' : Env),
    Exec.assign env outs (outs.map fun _ => 0) = some env' →
    ∀ q ∈ outs, env' q.1 = .native 0 := by
  intro outs
  induction outs with
  | nil => intro _ _ _ _ hq; cases hq
  | cons hd rest ih =>
      intro env env' h q hq
      obtain ⟨v, range⟩ := hd
      simp only [List.map_cons, Exec.assign] at h
      have h' : Exec.assign (env.set v 0) rest (rest.map fun _ => 0) = some env' := by
        cases range with
        | none => exact h
        | some r =>
            simp only at h
            split at h
            · exact h
            · cases h
      simp only [List.mem_cons] at hq
      rcases hq with hq | hq
      · cases hq
        by_cases hmem : v ∈ rest.map Prod.fst
        · rw [List.mem_map] at hmem
          obtain ⟨q', hq', heq⟩ := hmem
          rw [← heq]
          exact ih _ _ h' q' hq'
        · have hk := hr_assign_keeps rest (rest.map fun _ => 0) (env.set v 0) env' h' v hmem
          rw [hk]; simp [Env.set, Env.setVal]
      · exact ih _ _ h' q hq

private theorem eval_select_of_cond_zero (p : Prims) {env : Env} {g a : Expr}
    (hg : g.eval p env = some 0) {v : Fr} (hs : (Expr.select g a (.const 0)).eval p env = some v) :
    v = 0 := by
  simp only [Expr.eval_select, Expr.eval_const, hg, Fr.ofInt_zero, Option.bind_eq_bind,
    Option.bind_some] at hs
  cases ha : a.eval p env with
  | none => simp [ha] at hs
  | some xa =>
      simp only [ha, Option.bind_some, asBool, ite_true] at hs
      cases hs; rfl

private theorem eval_select_of_cond_one (p : Prims) {env : Env} {g a : Expr}
    (hg : g.eval p env = some 1) {v : Fr} (hs : (Expr.select g (.const 0) a).eval p env = some v) :
    v = 0 := by
  have h10 : (1 : Fr) ≠ 0 := by decide
  simp only [Expr.eval_select, Expr.eval_const, hg, Fr.ofInt_zero, Option.bind_eq_bind,
    Option.bind_some] at hs
  cases ha : a.eval p env with
  | none => simp [ha] at hs
  | some xa =>
      simp only [ha, Option.bind_some, asBool, h10, ite_false, ite_true] at hs
      cases hs; rfl

private theorem guardZero_kept_after {p : Prims} {env env' : Env} {GZ : GuardZero} {bs : List Var}
    (hGZ : GuardZero.Valid p env GZ) (hk : ∀ u, u ∉ bs → env' u = env u) :
    GuardZero.Valid p env' (GZ.filter fun (w, g, _) => !bs.contains w && g.vars.all (!bs.contains ·)) := by
  intro x hx hgx
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hx
  obtain ⟨hmem, ⟨hw, hgv⟩⟩ := hx
  have hw' : x.1 ∉ bs := by simpa using hw
  have hgv' : ∀ u ∈ x.2.1.vars, u ∉ bs := fun u hu => by simpa using hgv u hu
  rw [hk x.1 hw']
  refine hGZ x hmem ?_
  rw [← expr_eval_congr_notin p hk x.2.1 hgv']
  exact hgx

private theorem guardZero_after_bind {p : Prims} {GZ : GuardZero} {env : Env}
    (hGZ : GuardZero.Valid p env GZ) {v : Var} {hint : String} {e : Expr} {val : Fr}
    (hev : e.eval p env = some val) :
    GuardZero.Valid p (env.set v val) (GuardZero.after GZ (.bind v hint e)) := by
  have hk : ∀ u, u ∉ [v] → (env.set v val) u = env u := fun u hu => by
    have hne : u ≠ v := fun h => hu (by simp [h])
    simp [Env.set, hne]
  have hkept := guardZero_kept_after (bs := [v]) hGZ hk
  intro x hx hgx
  dsimp only [GuardZero.after] at hx
  rw [List.mem_append] at hx
  rcases hx with hadd | hkp
  · split at hadd
    · rename_i heq; cases heq
    · rename_i heq; cases heq
    · rename_i heq
      cases heq
      split at hadd
      · rename_i hgv
        simp only [List.mem_singleton] at hadd
        subst hadd
        simp only [Env.set, Env.setVal, ↓reduceIte]
        rw [expr_eval_congr_notin p hk] at hgx
        · rw [eval_select_of_cond_zero p hgx hev]
        · intro u hu; simp only [List.mem_singleton]
          intro huv; subst huv; simp [hu] at hgv
      · cases hadd
    · rename_i heq
      cases heq
      split at hadd
      · rename_i hgv
        simp only [List.mem_singleton] at hadd
        subst hadd
        simp only [Env.set, Env.setVal, ↓reduceIte]
        rw [expr_eval_congr_notin p hk] at hgx
        · rw [eval_select_of_cond_one p hgx hev]
        · intro u hu; simp only [List.mem_singleton]
          intro huv; subst huv; simp [hu] at hgv
      · cases hadd
    · cases hadd
  · exact hkept x hkp hgx

theorem GuardZero.valid_after_exec (p : Prims) {GZ : GuardZero} {s : RunState}
    (hGZ : GuardZero.Valid p s.env GZ) :
    ∀ (st : Stmt) {s' : RunState}, st.exec p s = some s' →
      GuardZero.Valid p s'.env (GuardZero.after GZ st) := by
  intro st s' hst
  have hk : ∀ u, u ∉ st.binds → s'.env u = s.env u := fun u hu => Stmt.exec_keeps st hst u hu
  cases st with
  | assert c msg =>
      have heq : s' = s := by
        simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
        obtain ⟨_, _, _, _, hif⟩ := hst
        split at hif <;> cases hif; rfl
      subst heq
      intro x hx hgx
      simp only [GuardZero.after, Stmt.binds, List.nil_append, List.mem_filter] at hx
      exact hGZ x hx.1 hgx
  | constrain e r =>
      have heq : s' = s := by
        simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
        obtain ⟨_, _, hif⟩ := hst
        split at hif <;> cases hif; rfl
      subst heq
      intro x hx hgx
      simp only [GuardZero.after, Stmt.binds, List.nil_append, List.mem_filter] at hx
      exact hGZ x hx.1 hgx
  | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
      intro x hx hgx
      simp only [GuardZero.after, List.nil_append] at hx
      exact guardZero_kept_after hGZ hk x hx hgx
  | bind v hint e =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at hst
      obtain ⟨val, hev, hseq⟩ := hst
      subst hseq
      exact guardZero_after_bind hGZ hev
  | witness g name args outs shape =>
      have hkept := guardZero_kept_after hGZ hk
      intro x hx hgx
      simp only [GuardZero.after, List.mem_append] at hx
      rcases hx with hadd | hkp
      · split at hadd
        · next hchk =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hchk
          rw [List.mem_map] at hadd
          obtain ⟨q, hq, rfl⟩ := hadd
          have hgv : ∀ u ∈ g.vars, u ∉ outs.map Prod.fst := fun u hu => by simpa using hchk.2 u hu
          have hgs : g.eval p s.env = some 0 := by
            rw [← expr_eval_congr_notin p (fun u hu => hk u (by simpa [Stmt.binds] using hu)) g hgv]
            exact hgx
          simp only [Stmt.exec, Option.bind_eq_bind, hgs, Option.bind_some] at hst
          have hne : outs ≠ [] := by intro he; subst he; simp at hchk
          simp only [List.isEmpty_iff, hne, ite_false] at hst
          have h0 : asBool 0 = some false := by simp [asBool]
          simp only [h0, Option.bind_some, Option.pure_def,
            Option.bind_eq_some_iff, Option.some.injEq] at hst
          obtain ⟨ep, hr, hseq⟩ := hst
          subst hseq
          exact readAll_false_zero outs s.env ep.1 s.priv ep.2 hr q hq
        · cases hadd
      · exact hkept x hkp hgx
  | ledger g reads ops =>
      have hkept := guardZero_kept_after hGZ hk
      intro x hx hgx
      simp only [GuardZero.after, List.mem_append] at hx
      rcases hx with hadd | hkp
      · split at hadd
        · next hchk =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hchk
          rw [List.mem_map] at hadd
          obtain ⟨v, hv, rfl⟩ := hadd
          have hgv : ∀ u ∈ g.vars, u ∉ reads := fun u hu => by simpa using hchk.2 u hu
          have hgs : g.eval p s.env = some 0 := by
            rw [← expr_eval_congr_notin p (fun u hu => hk u (by simpa [Stmt.binds] using hu)) g hgv]
            exact hgx
          simp only [Stmt.exec, Option.bind_eq_bind, hgs, Option.bind_some] at hst
          have hne : ¬ (reads.isEmpty && ops.isEmpty) := by simpa using hchk.1
          simp only [hne] at hst
          have h0 : asBool 0 = some false := by simp [asBool]
          simp only [h0, Option.bind_some, Bool.false_eq_true, ite_false] at hst
          cases hst' : readAll false s.env (reads.map fun v => (v, none)) s.pub with
          | none => simp [hst'] at hst
          | some ep2 =>
              simp only [hst', Option.bind_some] at hst
              cases hg2 : ledgerGroups p ep2.1 false ops with
              | none => simp [hg2] at hst
              | some gp =>
                  simp only [hg2, Option.bind_some, Option.pure_def, Option.some.injEq] at hst
                  subst hst
                  exact readAll_false_zero (reads.map fun v => (v, none)) s.env ep2.1 s.pub ep2.2 hst'
                    (v, none) (List.mem_map.mpr ⟨v, hv, rfl⟩)
        · cases hadd
      · exact hkept x hkp hgx

theorem GuardZero.valid_after_step {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {GZ : GuardZero} {s : Exec.State ω σ} (hGZ : GuardZero.Valid p s.env GZ) :
    ∀ (st : Stmt) {s' : Exec.State ω σ}, Exec.step p O s st = some s' →
      GuardZero.Valid p s'.env (GuardZero.after GZ st) := by
  intro st s' hst
  have hk : ∀ u, u ∉ st.binds → s'.env u = s.env u := fun u hu => Stmt.step_keeps st hst u hu
  cases st with
  | assert c msg =>
      have heq : s' = s := by
        simp only [Exec.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
        obtain ⟨_, _, _, _, hif⟩ := hst
        split at hif <;> cases hif; rfl
      subst heq
      intro x hx hgx
      simp only [GuardZero.after, Stmt.binds, List.nil_append, List.mem_filter] at hx
      exact hGZ x hx.1 hgx
  | constrain e r =>
      have heq : s' = s := by
        simp only [Exec.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
        obtain ⟨_, _, hif⟩ := hst
        split at hif <;> cases hif; rfl
      subst heq
      intro x hx hgx
      simp only [GuardZero.after, Stmt.binds, List.nil_append, List.mem_filter] at hx
      exact hGZ x hx.1 hgx
  | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
      intro x hx hgx
      simp only [GuardZero.after, List.nil_append] at hx
      exact guardZero_kept_after hGZ hk x hx hgx
  | bind v hint e =>
      simp only [Exec.step, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at hst
      obtain ⟨val, hev, hseq⟩ := hst
      subst hseq
      exact guardZero_after_bind hGZ hev
  | witness g name args outs shape =>
      have hkept := guardZero_kept_after hGZ hk
      intro x hx hgx
      simp only [GuardZero.after, List.mem_append] at hx
      rcases hx with hadd | hkp
      · split at hadd
        · next hchk =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hchk
          rw [List.mem_map] at hadd
          obtain ⟨q, hq, rfl⟩ := hadd
          have hgv : ∀ u ∈ g.vars, u ∉ outs.map Prod.fst := fun u hu => by simpa using hchk.2 u hu
          have hgs : g.eval p s.env = some 0 := by
            rw [← expr_eval_congr_notin p (fun u hu => hk u (by simpa [Stmt.binds] using hu)) g hgv]
            exact hgx
          simp only [Exec.step, Option.bind_eq_bind, hgs, Option.bind_some] at hst
          have hne : outs ≠ [] := by intro he; subst he; simp at hchk
          simp only [List.isEmpty_iff, hne, ite_false] at hst
          have h0 : asBool 0 = some false := by simp [asBool]
          simp only [h0, Option.bind_some, Bool.false_eq_true, ite_false] at hst
          cases ha : Exec.assign s.env outs (outs.map fun _ => 0) with
          | none => simp [ha] at hst
          | some env' =>
              simp only [ha, Option.bind_some, Option.pure_def, Option.some.injEq] at hst
              subst hst
              exact assign_zeros outs s.env env' ha q hq
        · cases hadd
      · exact hkept x hkp hgx
  | ledger g reads ops =>
      have hkept := guardZero_kept_after hGZ hk
      intro x hx hgx
      simp only [GuardZero.after, List.mem_append] at hx
      rcases hx with hadd | hkp
      · split at hadd
        · next hchk =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hchk
          rw [List.mem_map] at hadd
          obtain ⟨v, hv, rfl⟩ := hadd
          have hgv : ∀ u ∈ g.vars, u ∉ reads := fun u hu => by simpa using hchk.2 u hu
          have hgs : g.eval p s.env = some 0 := by
            rw [← expr_eval_congr_notin p (fun u hu => hk u (by simpa [Stmt.binds] using hu)) g hgv]
            exact hgx
          simp only [Exec.step, Option.bind_eq_bind, hgs, Option.bind_some] at hst
          have hne : ¬ (reads.isEmpty && ops.isEmpty) := by simpa using hchk.1
          simp only [hne] at hst
          have h0 : asBool 0 = some false := by simp [asBool]
          simp only [h0, Option.bind_some, Bool.false_eq_true, ite_false] at hst
          cases ha : Exec.assign s.env (reads.map fun v => (v, none)) (reads.map fun _ => 0) with
          | none => simp [ha] at hst
          | some env' =>
              simp only [ha, Option.bind_some] at hst
              cases hg2 : ledgerGroups p env' false ops with
              | none => simp [hg2] at hst
              | some gp =>
                  simp only [hg2, Option.bind_some, Option.pure_def, Option.some.injEq] at hst
                  subst hst
                  have hmap : (reads.map fun v => (v, (none : Option Range))).map (fun _ => (0 : Fr)) =
                      reads.map fun _ => 0 := by simp
                  rw [← hmap] at ha
                  exact assign_zeros (reads.map fun v => (v, none)) s.env env' ha
                    (v, none) (List.mem_map.mpr ⟨v, hv, rfl⟩)
        · cases hadd
      · exact hkept x hkp hgx

/-- Dropping facts keeps the rest valid. -/
theorem GuardZero.Valid.filter {p : Prims} {env : Env} {GZ : GuardZero} (h : GuardZero.Valid p env GZ)
    (q : Var × Expr × Bool → Bool) : GuardZero.Valid p env (GZ.filter q) :=
  fun x hx => h x (List.mem_filter.1 hx).1

theorem GuardZero.Valid.afterSelects {p : Prims} {env : Env} {GZ : GuardZero} (st : Stmt)
    (h : GuardZero.Valid p env (GuardZero.after GZ st)) :
    GuardZero.Valid p env (GuardZero.afterSelects GZ st) := by
  unfold GuardZero.afterSelects
  split <;> first | exact h.filter _ | exact h

theorem checkGuardZeroVar_eval {D : Defs} {GZ : GuardZero} {p : Prims} {env : Env}
    (hD : D.Valid p env) (hGZ : GuardZero.Valid p env GZ)
    {c : Expr} {pos : Bool} {v : Var} (hg : checkGuardZeroVar D GZ c pos v = true)
    (hc : c.eval p env = some (if pos then 0 else 1)) : env v = .native 0 := by
  unfold checkGuardZeroVar at hg
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg
  obtain ⟨⟨w, g, p0⟩, hmem, rfl, hcond⟩ := hg
  refine hGZ (w, g, p0) hmem ?_
  rcases hcond with ⟨hp, hgg⟩ | ⟨hp, hnot⟩
  · have hp' : p0 = pos := hp
    subst hp'
    rw [← Defs.resolve_eval hD g, hgg, Defs.resolve_eval hD c, hc]
  · have hp' : p0 = !pos := by cases p0 <;> cases pos <;> simp_all
    subst hp'
    rcases hnot with h1 | h2
    · have hn := isNot_eval hD h1
      rw [hn]
      simp only [Expr.eval_select, Expr.eval_const, hc, Fr.ofInt_zero, Fr.ofInt_one, Option.bind_eq_bind,
        Option.bind_some]
      cases pos <;> simp [asBool_zero, asBool_one]
    · have hn := isNot_eval hD h2
      simp only [hc, Expr.eval_select, Expr.eval_const, Fr.ofInt_zero, Fr.ofInt_one, Option.bind_eq_bind] at hn
      cases hge : g.eval p env with
      | none => simp [hge] at hn
      | some gv =>
          simp only [hge, Option.bind_some] at hn
          cases hbg : asBool gv with
          | none => simp [hbg] at hn
          | some gb =>
              simp only [hbg, Option.bind_some] at hn
              have h10 : (1 : Fr) ≠ 0 := by decide
              cases pos <;> cases gb <;> simp [h10, h10.symm] at hn
              · simp [asBool_eq_zero hbg]
              · simp [asBool_eq_one hbg]

theorem isGuardZero_eval {D : Defs} {GZ : GuardZero} {p : Prims} {env : Env}
    (hD : D.Valid p env) (hGZ : GuardZero.Valid p env GZ)
    {c e : Expr} {pos : Bool} (hg : isGuardZero D GZ c pos e = true)
    (hc : c.eval p env = some (if pos then 0 else 1)) : e.eval p env = some 0 := by
  unfold isGuardZero at hg
  simp only [Bool.or_eq_true] at hg
  rcases hg with hdirect | hresolved
  · cases e with
    | var v => rw [Expr.eval_var, checkGuardZeroVar_eval hD hGZ hdirect hc]; rfl
    | _ => simp at hdirect
  · cases hres : D.resolve e with
    | var v =>
        rw [hres] at hresolved
        have hv0 := checkGuardZeroVar_eval hD hGZ hresolved hc
        rw [← Defs.resolve_eval hD e, hres, Expr.eval_var, hv0]; rfl
    | _ => rw [hres] at hresolved; simp at hresolved

/-! ## Value-insensitive expression rewriting -/

theorem rwPhashesExpr_const (old new : Expr) (k : Int) :
    rwPhashesExpr old new (.const k) = .const k := rfl

theorem rwPhashesExpr_eval (p : Prims) (env : Env) {old new : Expr}
    (h : new.eval p env = old.eval p env) :
    ∀ e : Expr, (rwPhashesExpr old new e).eval p env = e.eval p env
  | .phash h0 al0 xs0 => by
      simp only [rwPhashesExpr]
      split
      · next heq => rw [← beq_iff_eq.mp heq] at h; exact h
      · rfl
  | .add a b => by simp only [rwPhashesExpr, Expr.eval_add, rwPhashesExpr_eval p env h a, rwPhashesExpr_eval p env h b]
  | .mul a b => by simp only [rwPhashesExpr, Expr.eval_mul, rwPhashesExpr_eval p env h a, rwPhashesExpr_eval p env h b]
  | .eq a b => by simp only [rwPhashesExpr, Expr.eval_eq, rwPhashesExpr_eval p env h a, rwPhashesExpr_eval p env h b]
  | .neg a => by simp only [rwPhashesExpr, Expr.eval_neg, rwPhashesExpr_eval p env h a]
  | .disclose a => by simp only [rwPhashesExpr, Expr.eval_disclose, rwPhashesExpr_eval p env h a]
  | .var _ | .const _ | .invalid _ | .lt .. | .select .. | .hash .. | .divmod .. | .zop .. => rfl

private theorem bind_isSome_pair {α β γ : Type} (A1 A2 : Option α) (B1 B2 : Option β) (f : α → β → γ)
    (hA : A1.isSome = A2.isSome) (hB : B1.isSome = B2.isSome) :
    (A1.bind fun x => B1.bind fun y => some (f x y)).isSome =
      (A2.bind fun x => B2.bind fun y => some (f x y)).isSome := by
  cases A1 <;> cases A2 <;> cases B1 <;> cases B2 <;> simp_all

theorem rwPhashesExpr_isSome (p : Prims) (env : Env) {old new : Expr}
    (h : (new.eval p env).isSome = (old.eval p env).isSome) :
    ∀ e : Expr, ((rwPhashesExpr old new e).eval p env).isSome = (e.eval p env).isSome
  | .phash h0 al0 xs0 => by
      simp only [rwPhashesExpr]
      split
      · next heq => rw [← beq_iff_eq.mp heq] at h; exact h
      · rfl
  | .add a b => by
      simp only [rwPhashesExpr, Expr.eval_add, Option.pure_def, Option.bind_eq_bind]
      exact bind_isSome_pair _ _ _ _ (· + ·)
        (rwPhashesExpr_isSome p env h a) (rwPhashesExpr_isSome p env h b)
  | .mul a b => by
      simp only [rwPhashesExpr, Expr.eval_mul, Option.pure_def, Option.bind_eq_bind]
      exact bind_isSome_pair _ _ _ _ (· * ·)
        (rwPhashesExpr_isSome p env h a) (rwPhashesExpr_isSome p env h b)
  | .eq a b => by
      simp only [rwPhashesExpr, Expr.eval_eq, Option.pure_def, Option.bind_eq_bind]
      exact bind_isSome_pair _ _ _ _ (fun x y => Fr.ofBool (x = y))
        (rwPhashesExpr_isSome p env h a) (rwPhashesExpr_isSome p env h b)
  | .neg a => by
      simp only [rwPhashesExpr, Expr.eval_neg]
      have ha := rwPhashesExpr_isSome p env h a
      cases h1 : (rwPhashesExpr old new a).eval p env <;>
        cases h2 : a.eval p env <;> simp_all [Option.bind_eq_bind]
  | .disclose a => by
      simp only [rwPhashesExpr, Expr.eval_disclose]
      exact rwPhashesExpr_isSome p env h a
  | .var _ | .const _ | .invalid _ | .lt .. | .select .. | .hash .. | .divmod .. | .zop .. => rfl

theorem findPhashesExpr_eval_none (p : Prims) (env : Env) {h0 al0 xs0} :
    ∀ e : Expr, (h0, al0, xs0) ∈ findPhashesExpr e → (Expr.phash h0 al0 xs0).eval p env = none →
      e.eval p env = none
  | .phash h1 al1 xs1, hm, hn => by
      simp only [findPhashesExpr, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm; exact hn
  | .add a b, hm, hn => by
      simp only [findPhashesExpr, List.mem_append] at hm
      rcases hm with hm | hm
      · simp [findPhashesExpr_eval_none p env a hm hn]
      · simp [findPhashesExpr_eval_none p env b hm hn]
  | .mul a b, hm, hn => by
      simp only [findPhashesExpr, List.mem_append] at hm
      rcases hm with hm | hm
      · simp [findPhashesExpr_eval_none p env a hm hn]
      · simp [findPhashesExpr_eval_none p env b hm hn]
  | .eq a b, hm, hn => by
      simp only [findPhashesExpr, List.mem_append] at hm
      rcases hm with hm | hm
      · simp [findPhashesExpr_eval_none p env a hm hn]
      · simp [findPhashesExpr_eval_none p env b hm hn]
  | .neg a, hm, hn => by
      simp only [findPhashesExpr] at hm
      simp [findPhashesExpr_eval_none p env a hm hn]
  | .disclose a, hm, hn => by
      simp only [findPhashesExpr] at hm
      simp [findPhashesExpr_eval_none p env a hm hn]
  | .var _, hm, _ | .const _, hm, _ | .invalid _, hm, _
  | .lt .., hm, _ | .select .., hm, _ | .hash .., hm, _ | .divmod .., hm, _ | .zop .., hm, _ => by
      simp [findPhashesExpr] at hm

theorem rwPhashesExpr_eval_none (p : Prims) (env : Env) {h0 al0 xs0 new} :
    ∀ e : Expr, (h0, al0, xs0) ∈ findPhashesExpr e → new.eval p env = none →
      (rwPhashesExpr (.phash h0 al0 xs0) new e).eval p env = none
  | .phash h1 al1 xs1, hm, hn => by
      simp only [findPhashesExpr, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      simp [rwPhashesExpr, hn]
  | .add a b, hm, hn => by
      simp only [findPhashesExpr, List.mem_append] at hm
      rcases hm with hm | hm
      · simp [rwPhashesExpr, rwPhashesExpr_eval_none p env a hm hn]
      · simp [rwPhashesExpr, rwPhashesExpr_eval_none p env b hm hn]
  | .mul a b, hm, hn => by
      simp only [findPhashesExpr, List.mem_append] at hm
      rcases hm with hm | hm
      · simp [rwPhashesExpr, rwPhashesExpr_eval_none p env a hm hn]
      · simp [rwPhashesExpr, rwPhashesExpr_eval_none p env b hm hn]
  | .eq a b, hm, hn => by
      simp only [findPhashesExpr, List.mem_append] at hm
      rcases hm with hm | hm
      · simp [rwPhashesExpr, rwPhashesExpr_eval_none p env a hm hn]
      · simp [rwPhashesExpr, rwPhashesExpr_eval_none p env b hm hn]
  | .neg a, hm, hn => by
      simp only [findPhashesExpr] at hm
      simp [rwPhashesExpr, rwPhashesExpr_eval_none p env a hm hn]
  | .disclose a, hm, hn => by
      simp only [findPhashesExpr] at hm
      simp [rwPhashesExpr, rwPhashesExpr_eval_none p env a hm hn]
  | .var _, hm, _ | .const _, hm, _ | .invalid _, hm, _
  | .lt .., hm, _ | .select .., hm, _ | .hash .., hm, _ | .divmod .., hm, _ | .zop .., hm, _ => by
      simp [findPhashesExpr] at hm

/-! ## `alignWidths` ↔ `alignSlots` and `SlotsAgree` -/

private theorem take_zip_eq {α β : Type} : ∀ (k : Nat) (as : List α) (bs : List β),
    (as.take k).zip (bs.take k) = (as.zip bs).take k
  | 0, _, _ => rfl
  | _ + 1, [], _ => by simp
  | _ + 1, _, [] => by simp
  | k + 1, a :: as, b :: bs => by simp [take_zip_eq k as bs]

private theorem drop_zip_eq {α β : Type} : ∀ (k : Nat) (as : List α) (bs : List β),
    (as.drop k).zip (bs.drop k) = (as.zip bs).drop k
  | 0, _, _ => rfl
  | _ + 1, [], _ => by simp
  | _ + 1, _, [] => by simp
  | k + 1, a :: as, b :: bs => by simp [drop_zip_eq k as bs]

private theorem mem_map_zip_take {α : Type} (k : Nat) :
    ∀ (as : List Expr) (xs : List α) (a : Expr) (x : α) (w : Nat),
      (a, x) ∈ (as.take k).zip (xs.take k) →
      ((a, some w), x) ∈ ((as.take k).map (·, some w)).zip (xs.take k) := by
  intro as xs a x w h
  induction as generalizing xs k with
  | nil => simp at h
  | cons u us ih =>
      cases k with
      | zero => simp at h
      | succ k' =>
          cases xs with
          | nil => simp at h
          | cons y ys =>
              simp only [List.take_succ_cons, List.map_cons, List.zip_cons_cons, List.mem_cons] at h ⊢
              rcases h with h0 | h0
              · cases h0; exact Or.inl rfl
              · exact Or.inr (ih k' ys h0)

theorem alignWidths_alignSlots {α : Type} : ∀ (al : List AlignAtom) (as : List Expr) (xs : List α),
    as.length = xs.length →
    ∀ q ∈ alignSlots al (as.zip xs), ∃ p ∈ (alignWidths al as).zip xs,
      p.1.1 = q.1.1 ∧ p.2 = q.1.2 ∧ p.1.2 = some q.2
  | [], _, _, _, q, hq => by simp [alignSlots] at hq
  | .compress :: _, _, _, _, q, hq => by simp [alignSlots] at hq
  | .field :: al, [], _, _, q, hq => by simp [alignSlots] at hq
  | .field :: al, _ :: _, [], hl, _, _ => by simp at hl
  | .field :: al, a :: as, x :: xs, hl, q, hq => by
      simp only [List.zip_cons_cons, alignSlots] at hq
      obtain ⟨p, hp, h1, h2, h3⟩ := alignWidths_alignSlots al as xs (by simpa using hl) q hq
      exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2, h3⟩
  | .bytes n :: al, as, xs, hl, q, hq => by
      have hlen : (as.zip xs).length = as.length := by simp [List.length_zip, hl]
      by_cases hsh : as.length < n / 31 + (if n % 31 ≠ 0 then 1 else 0)
      · have hsh' : (as.zip xs).length < n / 31 + (if n % 31 ≠ 0 then 1 else 0) := by
          simpa [hlen] using hsh
        simp only [alignSlots, hsh', ite_true] at hq
        cases hq
      · have hsh' : ¬ (as.zip xs).length < n / 31 + (if n % 31 ≠ 0 then 1 else 0) := by
          simpa [hlen] using hsh
        simp only [alignSlots, hsh', ite_false] at hq
        simp only [alignWidths, hsh, ite_false]
        by_cases hz : n % 31 = 0
        · simp only [hz, ite_true, List.mem_append, List.mem_map] at hq ⊢
          have hzip : ((as.take (n / 31)).map (·, some 248) ++ alignWidths al (as.drop (n / 31))).zip xs =
              ((as.take (n / 31)).map (·, some 248)).zip (xs.take (n / 31)) ++
                (alignWidths al (as.drop (n / 31))).zip (xs.drop (n / 31)) := by
            have hl1 : ((as.take (n / 31)).map (·, some 248)).length = (xs.take (n / 31)).length := by
              simp [List.length_take, hl]
            have hxs_eq : xs = xs.take (n / 31) ++ xs.drop (n / 31) := (List.take_append_drop (n / 31) xs).symm
            rw [← List.zip_append hl1, ← hxs_eq]
          rcases hq with ⟨⟨a, x⟩, hax, rfl⟩ | hdrop
          · rw [← take_zip_eq] at hax
            exact ⟨((a, some 248), x), by rw [hzip, List.mem_append]; exact Or.inl (mem_map_zip_take _ as xs a x 248 hax),
              rfl, rfl, rfl⟩
          · rw [← drop_zip_eq] at hdrop
            obtain ⟨p, hp, h1, h2, h3⟩ := alignWidths_alignSlots al (as.drop (n / 31)) (xs.drop (n / 31))
              (by simp [List.length_drop, hl]) q hdrop
            exact ⟨p, by rw [hzip, List.mem_append]; exact Or.inr hp, h1, h2, h3⟩
        · simp only [hz, ite_false] at hq ⊢
          cases as with
          | nil => simp [hz] at hsh
          | cons a rest =>
              cases xs with
              | nil => simp at hl
              | cons x xrest =>
                  have hl' : rest.length = xrest.length := by simpa using hl
                  simp only [List.zip_cons_cons, List.mem_cons, List.mem_append, List.mem_map] at hq ⊢
                  have hzip : ((rest.take (n / 31)).map (·, some 248) ++ alignWidths al (rest.drop (n / 31))).zip xrest =
                      ((rest.take (n / 31)).map (·, some 248)).zip (xrest.take (n / 31)) ++
                        (alignWidths al (rest.drop (n / 31))).zip (xrest.drop (n / 31)) := by
                    have hl1 : ((rest.take (n / 31)).map (·, some 248)).length = (xrest.take (n / 31)).length := by
                      simp [List.length_take, hl']
                    have hx_eq : xrest = xrest.take (n / 31) ++ xrest.drop (n / 31) :=
                      (List.take_append_drop (n / 31) xrest).symm
                    rw [← List.zip_append hl1, ← hx_eq]
                  rcases hq with rfl | ⟨⟨a', x'⟩, hax, rfl⟩ | hdrop
                  · exact ⟨((a, some (8 * (n % 31))), x), Or.inl rfl, rfl, rfl, rfl⟩
                  · rw [← take_zip_eq] at hax
                    exact ⟨((a', some 248), x'),
                      Or.inr (by rw [hzip, List.mem_append]; exact Or.inl (mem_map_zip_take _ rest xrest a' x' 248 hax)),
                      rfl, rfl, rfl⟩
                  · rw [← drop_zip_eq] at hdrop
                    obtain ⟨p, hp, h1, h2, h3⟩ := alignWidths_alignSlots al (rest.drop (n / 31)) (xrest.drop (n / 31))
                      (by simp [List.length_drop, hl']) q hdrop
                    exact ⟨p, Or.inr (by rw [hzip, List.mem_append]; exact Or.inr hp), h1, h2, h3⟩

private theorem mem_zip3 {α β γ δ : Type} {f : α → δ} :
    ∀ (A : List α) (B : List β) (C : List γ) (u : α) (v : β) (w : γ),
      A.length = B.length → B.length = C.length →
      (u, (v, w)) ∈ A.zip (B.zip C) →
      (u, v) ∈ A.zip B ∧ ((f u, v), w) ∈ ((A.map f).zip B).zip C
  | [], _, _, _, _, _, _, _, h => by simp at h
  | a :: _, [], _, _, _, _, h1, _, _ => by simp at h1
  | _, b :: _, [], _, _, _, _, h2, _ => by simp at h2
  | a :: as, b :: bs, c :: cs, u, v, w, h1, h2, h => by
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h ⊢
      rcases h with h0 | h0
      · cases h0; exact ⟨Or.inl rfl, Or.inl rfl⟩
      · have ih := mem_zip3 (f := f) as bs cs u v w (by simpa using h1) (by simpa using h2) h0
        exact ⟨Or.inr ih.1, Or.inr ih.2⟩

private theorem branchSlots_evalList_aux : ∀ (as bs : List Expr) (f : Bounds.UB) (env : Env),
    Bounds.Holds env f →
    as.length = bs.length →
    (∀ p ∈ as.zip bs, (p.1 == p.2 || (Bounds.totalB f p.1 && Bounds.totalB f p.2)) = true) →
    ∀ {xs : List Fr}, Expr.evalList Crypto.prims env as = some xs →
      ∃ ys, Expr.evalList Crypto.prims env bs = some ys
  | [], [], _, _, _, _, _, _, _ => ⟨[], rfl⟩
  | [], _ :: _, _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _, _ => by simp at hl
  | a :: as, b :: bs, f, env, hf, hl, htot, xs, hxs => by
      rw [evalList_cons] at hxs
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at hxs
      obtain ⟨xa, ha, xs', hxs', rfl⟩ := hxs
      have hba : (a == b || (Bounds.totalB f a && Bounds.totalB f b)) = true :=
        htot (a, b) (by simp)
      have htot' : ∀ p ∈ as.zip bs, (p.1 == p.2 || (Bounds.totalB f p.1 && Bounds.totalB f p.2)) = true :=
        fun p hp => htot p (by simp [hp])
      obtain ⟨ys', hys'⟩ := branchSlots_evalList_aux as bs f env hf (by simpa using hl) htot' hxs'
      have hy : ∃ y, b.eval Crypto.prims env = some y := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hba
        rcases hba with rfl | ⟨_, htb⟩
        · exact ⟨xa, ha⟩
        · exact Bounds.totalB_eval Crypto.prims hf b htb
      obtain ⟨y, hy⟩ := hy
      exact ⟨y :: ys', by simp [evalList_cons, hy, hys']⟩

theorem branchSlots_evalList {D : Defs} {f : Bounds.UB} {GZ : GuardZero} {c : Expr}
    {al : List AlignAtom} {as bs : List Expr} {env : Env}
    (hf : Bounds.Holds env f) (hbt : branchSlotsOk D f GZ c al as bs = true) :
    ∀ {xs : List Fr}, Expr.evalList Crypto.prims env as = some xs →
      ∃ ys, Expr.evalList Crypto.prims env bs = some ys := by
  simp only [branchSlotsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hbt
  obtain ⟨⟨⟨⟨hl, _⟩, htot⟩, _⟩, _⟩ := hbt
  exact branchSlots_evalList_aux as bs f env hf hl htot

private theorem branchSlots_evalList_symm_aux : ∀ (as bs : List Expr) (f : Bounds.UB) (env : Env),
    Bounds.Holds env f →
    as.length = bs.length →
    (∀ p ∈ as.zip bs, (p.1 == p.2 || (Bounds.totalB f p.1 && Bounds.totalB f p.2)) = true) →
    ∀ {ys : List Fr}, Expr.evalList Crypto.prims env bs = some ys →
      ∃ xs, Expr.evalList Crypto.prims env as = some xs
  | [], [], _, _, _, _, _, _, _ => ⟨[], rfl⟩
  | [], _ :: _, _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _, _ => by simp at hl
  | a :: as, b :: bs, f, env, hf, hl, htot, ys, hys => by
      rw [evalList_cons] at hys
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at hys
      obtain ⟨yb, hb, ys', hys', rfl⟩ := hys
      have hba : (a == b || (Bounds.totalB f a && Bounds.totalB f b)) = true :=
        htot (a, b) (by simp)
      have htot' : ∀ p ∈ as.zip bs, (p.1 == p.2 || (Bounds.totalB f p.1 && Bounds.totalB f p.2)) = true :=
        fun p hp => htot p (by simp [hp])
      obtain ⟨xs', hxs'⟩ := branchSlots_evalList_symm_aux as bs f env hf (by simpa using hl) htot' hys'
      have hx : ∃ x, a.eval Crypto.prims env = some x := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hba
        rcases hba with rfl | ⟨hta, _⟩
        · exact ⟨yb, hb⟩
        · exact Bounds.totalB_eval Crypto.prims hf a hta
      obtain ⟨x, hx⟩ := hx
      exact ⟨x :: xs', by simp [evalList_cons, hx, hxs']⟩

theorem branchSlots_evalList_symm {D : Defs} {f : Bounds.UB} {GZ : GuardZero} {c : Expr}
    {al : List AlignAtom} {as bs : List Expr} {env : Env}
    (hf : Bounds.Holds env f) (hbt : branchSlotsOk D f GZ c al as bs = true) :
    ∀ {ys : List Fr}, Expr.evalList Crypto.prims env bs = some ys →
      ∃ xs, Expr.evalList Crypto.prims env as = some xs := by
  simp only [branchSlotsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hbt
  obtain ⟨⟨⟨⟨hl, _⟩, htot⟩, _⟩, _⟩ := hbt
  exact branchSlots_evalList_symm_aux as bs f env hf hl htot

theorem branch_evalList_zipSel {D : Defs} {f : Bounds.UB} {GZ : GuardZero} {c : Expr}
    {al : List AlignAtom} {as bs : List Expr} {env : Env}
    (hf : Bounds.Holds env f) (hbt : branchSlotsOk D f GZ c al as bs = true)
    {cv : Fr} {cb : Bool} (hc : c.eval Crypto.prims env = some cv) (hcb : asBool cv = some cb) :
    Expr.evalList Crypto.prims env (zipSel c as bs) =
      if cb then Expr.evalList Crypto.prims env as else Expr.evalList Crypto.prims env bs := by
  have hbt' := hbt
  simp only [branchSlotsOk, Bool.and_eq_true, beq_iff_eq] at hbt'
  obtain ⟨⟨⟨⟨hl, _⟩, _⟩, _⟩, _⟩ := hbt'
  rw [evalList_zipSel Crypto.prims env c as bs hl]
  by_cases hsame : Expr.sameList as bs = true
  · simp only [hsame, ite_true]
    have heq := Expr.sameList_eq _ _ hsame
    subst heq; cases cb <;> rfl
  · simp only [hsame, Bool.false_eq_true, ite_false, selL]
    cases cb with
    | true =>
        cases ha : Expr.evalList Crypto.prims env as with
        | none => simp [hc]
        | some xs =>
            obtain ⟨ys, hb⟩ := branchSlots_evalList hf hbt ha
            simp [hc, hb, hcb]
    | false =>
        cases hb : Expr.evalList Crypto.prims env bs with
        | none =>
            have han : Expr.evalList Crypto.prims env as = none := by
              cases ha : Expr.evalList Crypto.prims env as with
              | none => rfl
              | some xs =>
                  obtain ⟨ys, hb'⟩ := branchSlots_evalList hf hbt ha
                  rw [hb'] at hb; cases hb
            simp [hc, han]
        | some ys =>
            obtain ⟨xs, ha⟩ := branchSlots_evalList_symm hf hbt hb
            simp [hc, ha, hcb]

private theorem branch_slotsAgree_aux {D : Defs} {f : Bounds.UB} {GZ : GuardZero} {c : Expr}
    {al : List AlignAtom} {as bs : List Expr} {env : Env}
    (hD : D.Valid Crypto.prims env) (hf : Bounds.Holds env f) (hGZ : GuardZero.Valid Crypto.prims env GZ)
    (hbt : branchSlotsOk D f GZ c al as bs = true) (pos : Bool)
    (hc : c.eval Crypto.prims env = some (if pos then 1 else 0))
    {xs ys : List Fr} (hxs : Expr.evalList Crypto.prims env as = some xs)
    (hys : Expr.evalList Crypto.prims env bs = some ys)
    (hfit : (pos = true → ∀ p ∈ alignSlots al xs, p.1.val < 2 ^ p.2) ∧
            (pos = false → ∀ p ∈ alignSlots al ys, p.1.val < 2 ^ p.2)) :
    SlotsAgree al xs ys := by
  have hbt' := hbt
  simp only [branchSlotsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hbt'
  obtain ⟨⟨⟨⟨hl, _⟩, _⟩, hwl⟩, hwchk⟩ := hbt'
  have lx := hr_evalList_length hxs
  have ly := hr_evalList_length hys
  refine ⟨by omega, fun q hq => ?_⟩
  let BXY := bs.zip (xs.zip ys)
  have hlen_xy : (xs.zip ys).length = bs.length := by simp only [List.length_zip]; omega
  have hlen_bxy : BXY.length = as.length := by simp only [BXY, List.length_zip]; omega
  have hmap_snd : BXY.map Prod.snd = xs.zip ys := List.map_snd_zip (by omega)
  let ABXY := as.zip BXY
  have hmap_abxy : ABXY.map Prod.snd = BXY := List.map_snd_zip (by omega)
  have hq' : q ∈ alignSlots al ((ABXY.map Prod.snd).map Prod.snd) := by
    rw [hmap_abxy, hmap_snd]; exact hq
  rw [alignSlots_map, List.mem_map] at hq'
  obtain ⟨q0, hq0, rfl⟩ := hq'
  rw [alignSlots_map, List.mem_map] at hq0
  obtain ⟨q1, hq1, rfl⟩ := hq0
  obtain ⟨⟨⟨a, ow⟩, ⟨b, ⟨x, y⟩⟩⟩, hmem, ha1, hxy1, how⟩ :=
    alignWidths_alignSlots al as BXY hlen_bxy.symm q1 hq1
  simp only at ha1 hxy1 how
  have hx1 : q1.1.2.2.1 = x := by rw [← hxy1]
  have hy1 : q1.1.2.2.2 = y := by rw [← hxy1]
  rw [hx1, hy1]
  obtain ⟨hmem_w, hmem_ev⟩ := mem_zip3 (f := Prod.fst) (alignWidths al as) bs (xs.zip ys) (a, ow) b (x, y)
    (by omega) (by omega) hmem
  rw [alignWidths_fst] at hmem_ev
  obtain ⟨ea, eb⟩ := evalList_zip_rel Crypto.prims env as bs xs ys hxs hys ((a, b), (x, y)) hmem_ev
  have hok := hwchk ((a, ow), b) hmem_w
  simp only [Bool.or_eq_true, beq_iff_eq] at hok
  rcases hok with rfl | hfit_ab
  · exact Or.inl (by rw [ea] at eb; exact Option.some.inj eb)
  · rw [how] at hfit_ab
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hfit_ab
    right
    have hx_lt : x.val < 2 ^ q1.2 := by
      cases pos with
      | true =>
          have hxmem : (x, q1.2) ∈ alignSlots al xs := by
            have hq2 : ((q1.1.2.2.1), q1.2) ∈ (alignSlots al ABXY).map (fun z => (z.1.2.2.1, z.2)) :=
              List.mem_map.mpr ⟨q1, hq1, rfl⟩
            have hxs_map : ABXY.map (fun z => z.2.2.1) = xs := by
              have h1 : BXY.map (fun p => p.2.1) = xs := by
                have hcb : BXY.map (fun p => p.2.1) = (BXY.map Prod.snd).map Prod.fst := by
                  rw [List.map_map]; rfl
                rw [hcb, List.map_snd_zip (by omega), List.map_fst_zip (by omega)]
              have hca : ABXY.map (fun z => z.2.2.1) = (ABXY.map Prod.snd).map (fun p => p.2.1) := by
                rw [List.map_map]; rfl
              rw [hca, hmap_abxy, h1]
            rw [← hxs_map, alignSlots_map]
            simpa [← hxy1] using hq2
          exact hfit.1 rfl (x, q1.2) hxmem
      | false =>
          rcases hfit_ab.1 with ha_fit | ha_gz
          · exact Bounds.fits_spec Crypto.prims hf ha_fit ea
          · have ha0 := isGuardZero_eval hD hGZ ha_gz hc
            rw [ea] at ha0; cases ha0; exact zero_lt_pow2 q1.2
    have hy_lt : y.val < 2 ^ q1.2 := by
      cases pos with
      | false =>
          have hymem : (y, q1.2) ∈ alignSlots al ys := by
            have hq2 : ((q1.1.2.2.2), q1.2) ∈ (alignSlots al ABXY).map (fun z => (z.1.2.2.2, z.2)) :=
              List.mem_map.mpr ⟨q1, hq1, rfl⟩
            have hys_map : ABXY.map (fun z => z.2.2.2) = ys := by
              have h1 : BXY.map (fun p => p.2.2) = ys := by
                have hcb : BXY.map (fun p => p.2.2) = (BXY.map Prod.snd).map Prod.snd := by
                  rw [List.map_map]; rfl
                rw [hcb, List.map_snd_zip (by omega), List.map_snd_zip (by omega)]
              have hca : ABXY.map (fun z => z.2.2.2) = (ABXY.map Prod.snd).map (fun p => p.2.2) := by
                rw [List.map_map]; rfl
              rw [hca, hmap_abxy, h1]
            rw [← hys_map, alignSlots_map]
            simpa [← hxy1] using hq2
          exact hfit.2 rfl (y, q1.2) hymem
      | true =>
          rcases hfit_ab.2 with hb_fit | hb_gz
          · exact Bounds.fits_spec Crypto.prims hf hb_fit eb
          · have hb0 := isGuardZero_eval hD hGZ hb_gz hc
            rw [eb] at hb0; cases hb0; exact zero_lt_pow2 q1.2
    exact ⟨hx_lt, hy_lt⟩

theorem branch_slotsAgree_pos {D : Defs} {f : Bounds.UB} {GZ : GuardZero} {c : Expr}
    {al : List AlignAtom} {as bs : List Expr} {env : Env}
    (hD : D.Valid Crypto.prims env) (hf : Bounds.Holds env f) (hGZ : GuardZero.Valid Crypto.prims env GZ)
    (hbt : branchSlotsOk D f GZ c al as bs = true) (hc : c.eval Crypto.prims env = some 1)
    {xs ys : List Fr} (hxs : Expr.evalList Crypto.prims env as = some xs)
    (hys : Expr.evalList Crypto.prims env bs = some ys)
    {h : Bool} (hok : (phashOf Crypto.prims h al xs).isSome = true) :
    SlotsAgree al xs ys := by
  rw [phashOf_isSome] at hok
  obtain ⟨dig, hdig⟩ := Option.isSome_iff_exists.mp hok
  exact branch_slotsAgree_aux hD hf hGZ hbt true hc hxs hys
    ⟨(fun _ q hq => hr_binaryRepr_slots al xs dig hdig q hq), (fun h0 => by cases h0)⟩

theorem branch_slotsAgree_neg {D : Defs} {f : Bounds.UB} {GZ : GuardZero} {c : Expr}
    {al : List AlignAtom} {as bs : List Expr} {env : Env}
    (hD : D.Valid Crypto.prims env) (hf : Bounds.Holds env f) (hGZ : GuardZero.Valid Crypto.prims env GZ)
    (hbt : branchSlotsOk D f GZ c al as bs = true) (hc : c.eval Crypto.prims env = some 0)
    {xs ys : List Fr} (hxs : Expr.evalList Crypto.prims env as = some xs)
    (hys : Expr.evalList Crypto.prims env bs = some ys)
    {h : Bool} (hok : (phashOf Crypto.prims h al ys).isSome = true) :
    SlotsAgree al xs ys := by
  rw [phashOf_isSome] at hok
  obtain ⟨dig, hdig⟩ := Option.isSome_iff_exists.mp hok
  exact branch_slotsAgree_aux hD hf hGZ hbt false hc hxs hys
    ⟨(fun h0 => by cases h0), (fun _ q hq => hr_binaryRepr_slots al ys dig hdig q hq)⟩

/-! ## Single-pair execution soundness -/

private theorem aligned_mapM_none_of_encode_none (p : Prims) (env : Env)
    (v : Impact.Aligned Expr) (e : Expr) (he : e ∈ v.encode .const) (hn : e.eval p env = none) :
    v.mapM (Expr.eval p env) = none := by
  obtain ⟨al, vs⟩ := v
  simp only [Impact.Aligned.encode, List.mem_append, List.mem_cons, List.mem_map] at he
  rcases he with (rfl | ⟨_, _, rfl⟩) | hc
  · simp at hn
  · simp at hn
  · simp only [Impact.Aligned.mapM, bind]
    have hvm : vs.mapM (Expr.eval p env) = none := by
      induction vs with
      | nil => cases hc
      | cons x xs ih =>
          simp only [List.mem_cons, List.mapM_cons] at hc ⊢
          rcases hc with rfl | hc
          · simp [hn]
          · cases x.eval p env <;> simp_all
    simp [hvm]

mutual
private theorem stateLit_mapM_none_of_encode_none (p : Prims) (env : Env) :
    ∀ (sl : Impact.StateLit Expr) (e : Expr),
      e ∈ sl.encode .const → e.eval p env = none → sl.mapM (Expr.eval p env) = none
  | .null, e, he, hn | .emptyMap, e, he, hn | .emptyMerkleTree _, e, he, hn => by
      simp only [Impact.StateLit.encode, List.mem_singleton] at he
      subst he; simp at hn
  | .cell v, e, he, hn => by
      simp only [Impact.StateLit.encode, List.mem_cons] at he
      rcases he with rfl | hc
      · simp at hn
      · simp [Impact.StateLit.mapM, aligned_mapM_none_of_encode_none p env v e hc hn]
  | .array es, e, he, hn => by
      simp only [Impact.StateLit.encode, List.mem_cons] at he
      rcases he with rfl | hc
      · simp at hn
      · simp [Impact.StateLit.mapM, stateLitList_mapM_none_of_encode_none p env es e hc hn]

private theorem stateLitList_mapM_none_of_encode_none (p : Prims) (env : Env) :
    ∀ (es : List (Impact.StateLit Expr)) (e : Expr),
      e ∈ Impact.StateLit.encodeList .const es → e.eval p env = none →
      Impact.StateLit.mapMList (Expr.eval p env) es = none
  | [], _, he, _ => by simp [Impact.StateLit.encodeList] at he
  | x :: xs, e, he, hn => by
      simp only [Impact.StateLit.encodeList, List.mem_append] at he
      simp only [Impact.StateLit.mapMList, bind]
      rcases he with hx | hxs
      · simp [stateLit_mapM_none_of_encode_none p env x e hx hn]
      · have ih := stateLitList_mapM_none_of_encode_none p env xs e hxs hn
        cases Impact.StateLit.mapM (Expr.eval p env) x <;> simp [ih]
end

private theorem op_mapM_none_of_encode_none (p : Prims) (env : Env) :
    ∀ (op : Impact.Op Expr) (e : Expr), e ∈ op.encode .const → e.eval p env = none →
      op.mapM (Expr.eval p env) = none
  | .lt, e, he, hn | .eq, e, he, hn | .type, e, he, hn | .size, e, he, hn
  | .and, e, he, hn | .or, e, he, hn | .neg, e, he, hn | .log, e, he, hn
  | .root, e, he, hn | .pop, e, he, hn | .add, e, he, hn | .sub, e, he, hn
  | .member, e, he, hn | .ckpt, e, he, hn | .pushNull _, e, he, hn | .rem _, e, he, hn
  | .dup _, e, he, hn | .swap _, e, he, hn | .ins .., e, he, hn
  | .branch _, e, he, hn | .jmp _, e, he, hn | .concat _, e, he, hn
  | .concatCached _, e, he, hn => by
      simp only [Impact.Op.encode, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp at hn
  | .addi i, e, he, hn | .subi i, e, he, hn => by
      simp only [Impact.Op.encode, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp at hn
      · simp [Impact.Op.mapM, hn]
  | .popeq c a r, e, he, hn => by
      simp only [Impact.Op.encode, List.mem_append, List.mem_cons, List.mem_map] at he
      rcases he with (rfl | rfl | ⟨_, _, rfl⟩) | he'
      · simp at hn
      · simp at hn
      · simp at hn
      · simp only [Impact.Op.mapM]
        have hrm : r.mapM (Expr.eval p env) = none := by
          induction r with
          | nil => cases he'
          | cons x xs ih =>
              simp only [List.mem_cons, List.mapM_cons] at he' ⊢
              rcases he' with rfl | he'
              · simp [hn]
              · cases x.eval p env <;> simp_all
        simp [hrm]
  | .push s v, e, he, hn => by
      simp only [Impact.Op.encode, List.mem_cons] at he
      rcases he with rfl | rfl | he'
      · simp at hn
      · simp at hn
      · simp [Impact.Op.mapM, aligned_mapM_none_of_encode_none p env v e he' hn]
  | .pushState s v, e, he, hn => by
      simp only [Impact.Op.encode, List.mem_cons] at he
      rcases he with rfl | he'
      · simp at hn
      · simp [Impact.Op.mapM, stateLit_mapM_none_of_encode_none p env v e he' hn]
  | .idx c p' path, e, he, hn => by
      simp only [Impact.Op.encode, List.mem_cons, List.mem_flatMap] at he
      rcases he with rfl | ⟨k, hk, he'⟩
      · simp at hn
      · simp only [Impact.Op.mapM]
        have hpm : path.mapM (fun k : Impact.Aligned Expr => k.mapM (Expr.eval p env)) = none := by
          induction path with
          | nil => cases hk
          | cons x xs ih =>
              simp only [List.mem_cons, List.mapM_cons] at hk ⊢
              rcases hk with rfl | hk
              · simp [aligned_mapM_none_of_encode_none p env k e he' hn]
              · cases Impact.Aligned.mapM (Expr.eval p env) x <;> simp_all
        simp [hpm]
  | .idxStack pre, e, he, hn => by
      simp only [Impact.Op.encode, List.mem_append, List.mem_cons, List.mem_flatMap] at he
      rcases he with (rfl | ⟨k, hk, he'⟩) | hneg
      · simp at hn
      · simp only [Impact.Op.mapM]
        have hpm : pre.mapM (fun k : Impact.Aligned Expr => k.mapM (Expr.eval p env)) = none := by
          induction pre with
          | nil => cases hk
          | cons x xs ih =>
              simp only [List.mem_cons, List.mapM_cons] at hk ⊢
              rcases hk with rfl | hk
              · simp [aligned_mapM_none_of_encode_none p env k e he' hn]
              · cases Impact.Aligned.mapM (Expr.eval p env) x <;> simp_all
        simp [hpm]
      · simp at hneg
        subst hneg
        simp at hn

private theorem request_eval_none (p : Prims) (env : Env)
    {h0 al0 xs0} (hn : (Expr.phash h0 al0 xs0).eval p env = none) :
    ∀ ops : List (Impact.Op Expr),
      (∃ op ∈ ops, ∃ e ∈ op.encode .const, (h0, al0, xs0) ∈ findPhashesExpr e) →
      Exec.request p env ops = none
  | [], ⟨_, hmem, _⟩ => by cases hmem
  | op :: ops, ⟨op', hmem, e, he, hfind⟩ => by
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · have hev : e.eval p env = none := findPhashesExpr_eval_none p env e hfind hn
        have hop := op_mapM_none_of_encode_none p env op' e he hev
        simp [Exec.request, hop]
      · have ih := request_eval_none p env hn ops ⟨op', hmem, e, he, hfind⟩
        simp only [Exec.request]
        cases op.mapM (Expr.eval p env) <;> simp_all

private theorem evalList_none_of_mem_none (p : Prims) (env : Env) {e : Expr}
    (hn : e.eval p env = none) : ∀ (L : List Expr), e ∈ L → Expr.evalList p env L = none
  | [], h => by cases h
  | x :: xs, h => by
      simp only [List.mem_cons] at h
      rw [evalList_cons]
      rcases h with rfl | h
      · simp [hn]
      · simp [evalList_none_of_mem_none p env hn xs h]

private theorem ledgerGroups_eval_none (p : Prims) (env : Env) (active : Bool)
    {h0 al0 xs0} (hn : (Expr.phash h0 al0 xs0).eval p env = none) :
    ∀ ops : List (Impact.Op Expr),
      (∃ op ∈ ops, ∃ e ∈ op.encode .const, (h0, al0, xs0) ∈ findPhashesExpr e) →
      ledgerGroups p env active ops = none
  | [], ⟨_, hmem, _⟩ => by cases hmem
  | op :: ops, ⟨op', hmem, e, he, hfind⟩ => by
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · have hev : e.eval p env = none := findPhashesExpr_eval_none p env e hfind hn
        simp [ledgerGroups, evalList_none_of_mem_none p env hev _ he]
      · have ih := ledgerGroups_eval_none p env active hn ops ⟨op', hmem, e, he, hfind⟩
        simp [ledgerGroups, ih]

private theorem request_rw_eval_none (p : Prims) (env : Env)
    {h0 al0 xs0 new} (hn : new.eval p env = none) :
    ∀ ops : List (Impact.Op Expr),
      (∃ op ∈ ops, ∃ e ∈ op.encode .const, (h0, al0, xs0) ∈ findPhashesExpr e) →
      Exec.request p env (ops.map (·.map (rwPhashesExpr (.phash h0 al0 xs0) new))) = none
  | [], ⟨_, hmem, _⟩ => by cases hmem
  | op :: ops, ⟨op', hmem, e, he, hfind⟩ => by
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · have hev : (rwPhashesExpr (.phash h0 al0 xs0) new e).eval p env = none :=
          rwPhashesExpr_eval_none p env e hfind hn
        have hem : rwPhashesExpr (.phash h0 al0 xs0) new e ∈
            (op'.map (rwPhashesExpr (.phash h0 al0 xs0) new)).encode .const := by
          rw [Op.encode_map _ (rwPhashesExpr_const _ _)]
          exact List.mem_map.mpr ⟨e, he, rfl⟩
        have hop := op_mapM_none_of_encode_none p env _ _ hem hev
        simp [Exec.request, hop]
      · have ih := request_rw_eval_none p env hn ops ⟨op', hmem, e, he, hfind⟩
        simp only [List.map_cons, Exec.request]
        cases (op.map (rwPhashesExpr (.phash h0 al0 xs0) new)).mapM (Expr.eval p env) <;> simp_all

private theorem ledgerGroups_rw_eval_none (p : Prims) (env : Env) (active : Bool)
    {h0 al0 xs0 new} (hn : new.eval p env = none) :
    ∀ ops : List (Impact.Op Expr),
      (∃ op ∈ ops, ∃ e ∈ op.encode .const, (h0, al0, xs0) ∈ findPhashesExpr e) →
      ledgerGroups p env active (ops.map (·.map (rwPhashesExpr (.phash h0 al0 xs0) new))) = none
  | [], ⟨_, hmem, _⟩ => by cases hmem
  | op :: ops, ⟨op', hmem, e, he, hfind⟩ => by
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · have hev : (rwPhashesExpr (.phash h0 al0 xs0) new e).eval p env = none :=
          rwPhashesExpr_eval_none p env e hfind hn
        have hem : rwPhashesExpr (.phash h0 al0 xs0) new e ∈
            (op'.map (rwPhashesExpr (.phash h0 al0 xs0) new)).encode .const := by
          rw [Op.encode_map _ (rwPhashesExpr_const _ _)]
          exact List.mem_map.mpr ⟨e, he, rfl⟩
        simp [ledgerGroups, evalList_none_of_mem_none p env hev _ hem]
      · have ih := ledgerGroups_rw_eval_none p env active hn ops ⟨op', hmem, e, he, hfind⟩
        simp [ledgerGroups, ih]

private theorem classifyAddSelFrom_toStmt {sel other : Expr} {left : Bool} {k : GuardedKind}
    (hk : classifyAddSelFrom sel other left = some k) :
    k.toStmt = Stmt.constrain (if left then .add sel other else .add other sel) .zero ∧
      (∀ g reads ops, k = GuardedKind.ledger g reads ops → (reads.isEmpty && ops.isEmpty) = false) := by
  cases sel with
  | select g t f =>
      dsimp only [classifyAddSelFrom] at hk
      split at hk
      · simp only [Option.some.injEq] at hk; subst hk
        exact ⟨rfl, fun _ _ _ h => by cases h⟩
      · split at hk
        · simp only [Option.some.injEq] at hk; subst hk
          exact ⟨rfl, fun _ _ _ h => by cases h⟩
        · cases hk
  | var _ | const _ | invalid _ | add _ _ | mul _ _ | neg _ | lt _ _ _
  | eq _ _ | divmod _ _ _ | hash _ | phash _ _ _ | disclose _ | zop _ _ =>
      simp [classifyAddSelFrom] at hk

private theorem classifyGuarded_toStmt {s : Stmt} {k : GuardedKind}
    (hk : classifyGuarded s = some k) :
    k.toStmt = s ∧
      (∀ g reads ops, k = GuardedKind.ledger g reads ops → (reads.isEmpty && ops.isEmpty) = false) := by
  cases s with
  | bind _ _ _ | witness _ _ _ _ _ | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _
  | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ => simp [classifyGuarded] at hk
  | ledger g reads ops =>
      dsimp only [classifyGuarded] at hk
      by_cases hne : (reads.isEmpty && ops.isEmpty) = true
      · simp [hne] at hk
      · have hf : (reads.isEmpty && ops.isEmpty) = false := Bool.eq_false_iff.mpr hne
        simp only [hf, Bool.not_false, ↓reduceIte, Option.some.injEq] at hk
        subst hk
        exact ⟨rfl, fun _ _ _ h => by cases h; exact hf⟩
  | assert e msg =>
      cases e with
      | select g a b =>
          dsimp only [classifyGuarded] at hk
          split at hk
          · next hb =>
            have hb' := beq_iff_eq.mp hb; subst hb'
            simp only [Option.some.injEq] at hk; subst hk
            exact ⟨rfl, fun _ _ _ h => by cases h⟩
          · split at hk
            · next ha =>
              have ha' := beq_iff_eq.mp ha; subst ha'
              simp only [Option.some.injEq] at hk; subst hk
              exact ⟨rfl, fun _ _ _ h => by cases h⟩
            · cases hk
      | _ => simp [classifyGuarded] at hk
  | constrain e r =>
      cases r with
      | bits _ | bool | below _ => simp [classifyGuarded] at hk
      | zero =>
          cases e with
          | mul g body =>
              simp only [classifyGuarded, Option.some.injEq] at hk
              subst hk
              exact ⟨rfl, fun _ _ _ h => by cases h⟩
          | select g a b =>
              dsimp only [classifyGuarded] at hk
              split at hk
              · next hb =>
                have hb' := beq_iff_eq.mp hb; subst hb'
                simp only [Option.some.injEq] at hk; subst hk
                exact ⟨rfl, fun _ _ _ h => by cases h⟩
              · split at hk
                · next ha =>
                  have ha' := beq_iff_eq.mp ha; subst ha'
                  simp only [Option.some.injEq] at hk; subst hk
                  exact ⟨rfl, fun _ _ _ h => by cases h⟩
                · cases hk
          | add x y =>
              dsimp only [classifyGuarded, classifyAddSel] at hk
              cases h1 : classifyAddSelFrom x y true with
              | some k1 =>
                  rw [h1] at hk
                  simp only [Option.some.injEq] at hk; subst hk
                  simpa using classifyAddSelFrom_toStmt h1
              | none =>
                  rw [h1] at hk
                  simpa using classifyAddSelFrom_toStmt hk
          | _ => simp [classifyGuarded] at hk

private theorem select_pos_eval_congr (p : Prims) (env : Env) {g old new e f : Expr}
    {gv : Fr} {active : Bool} (hg : g.eval p env = some gv) (hb : asBool gv = some active)
    (he : (active = true → new.eval p env = old.eval p env) ∧
          (active = false → (new.eval p env).isSome = (old.eval p env).isSome)) :
    (Expr.select g (rwPhashesExpr old new e) f).eval p env = (Expr.select g e f).eval p env := by
  cases active with
  | true => simp only [Expr.eval_select, Option.pure_def, hg, hb, Option.bind_eq_bind, Option.bind_some, rwPhashesExpr_eval p env (he.1 rfl)]
  | false =>
      have his := rwPhashesExpr_isSome p env (he.2 rfl) e
      simp only [Expr.eval_select, Option.pure_def, hg, hb, Option.bind_eq_bind, Option.bind_some]
      cases h1 : (rwPhashesExpr old new e).eval p env <;> cases h2 : e.eval p env <;> simp_all

private theorem select_neg_eval_congr (p : Prims) (env : Env) {g old new t e : Expr}
    {gx : Fr} {active : Bool} (hg : g.eval p env = some gx) (hb : asBool gx = some (!active))
    (he : (active = true → new.eval p env = old.eval p env) ∧
          (active = false → (new.eval p env).isSome = (old.eval p env).isSome)) :
    (Expr.select g t (rwPhashesExpr old new e)).eval p env = (Expr.select g t e).eval p env := by
  cases active with
  | true =>
      simp only [Bool.not_true] at hb
      simp only [Expr.eval_select, Option.pure_def, hg, hb, Option.bind_eq_bind, Option.bind_some, rwPhashesExpr_eval p env (he.1 rfl)]
  | false =>
      simp only [Bool.not_false] at hb
      have his := rwPhashesExpr_isSome p env (he.2 rfl) e
      simp only [Expr.eval_select, Option.pure_def, hg, hb, Option.bind_eq_bind, Option.bind_some]
      cases ht : t.eval p env <;> cases h1 : (rwPhashesExpr old new e).eval p env <;>
        cases h2 : e.eval p env <;> simp_all

private theorem select_eval_none_cond (p : Prims) (env : Env) {g a b : Expr}
    (hg : g.eval p env = none) : (Expr.select g a b).eval p env = none := by
  simp [hg]

private theorem select_pos_eval_none (p : Prims) (env : Env) {g e f : Expr}
    (he : e.eval p env = none) : (Expr.select g e f).eval p env = none := by
  simp only [Expr.eval_select, Option.pure_def, Option.bind_eq_bind]
  cases g.eval p env <;> simp [he]

private theorem select_neg_eval_none_asBool (p : Prims) (env : Env) {g t e : Expr} {gx : Fr}
    (hgx : g.eval p env = some gx) (hbx : asBool gx = none) : (Expr.select g t e).eval p env = none := by
  simp only [Expr.eval_select, Option.pure_def, hgx, Option.bind_eq_bind, Option.bind_some]
  cases t.eval p env <;> cases e.eval p env <;> simp [hbx]

private theorem select_neg_eval_none (p : Prims) (env : Env) {g t e : Expr}
    (he : e.eval p env = none) : (Expr.select g t e).eval p env = none := by
  simp only [Expr.eval_select, Option.pure_def, Option.bind_eq_bind]
  cases g.eval p env <;> cases t.eval p env <;> simp [he]

private theorem constrain_add_eval_none (p : Prims) (env : Env) {a other : Expr} (left : Bool)
    (ha : a.eval p env = none) :
    (∀ st : RunState, st.env = env →
      (Stmt.constrain (if left then .add a other else .add other a) .zero).exec p st = none) ∧
    (∀ {ω σ : Type} (O : Exec.Oracles ω σ) (st : Exec.State ω σ), st.env = env →
      Exec.step p O st (Stmt.constrain (if left then .add a other else .add other a) .zero) = none) := by
  have hadd : (if left then Expr.add a other else Expr.add other a).eval p env = none := by
    cases left
    · simp only [Bool.false_eq_true, ite_false, Expr.eval_add, Option.pure_def, ha, Option.bind_eq_bind]
      cases other.eval p env <;> simp
    · simp [ha]
  exact ⟨fun st hst => by subst hst; simp [Stmt.exec, hadd],
         fun O st hst => by subst hst; simp [Exec.step, hadd]⟩

private theorem add_eval_congr_side (p : Prims) (env : Env) {a a' other : Expr} (left : Bool)
    (h : a'.eval p env = a.eval p env) :
    (if left then Expr.add a' other else Expr.add other a').eval p env =
      (if left then Expr.add a other else Expr.add other a).eval p env := by
  cases left
  · simp only [Bool.false_eq_true, ite_false, Expr.eval_add, Option.pure_def, Option.bind_eq_bind]
    rw [h]
  · simp only [ite_true, Expr.eval_add, Option.pure_def, Option.bind_eq_bind, h]

private theorem classifyGuarded_exec_congr (s : Stmt) {k : GuardedKind}
    (hk : classifyGuarded s = some k) {old new : Expr} (st : RunState)
    {gv : Fr} {active : Bool} (hg : k.guard.eval Crypto.prims st.env = some gv)
    (hb : asBool gv = some active)
    (heq : ∀ env', (∀ u, u ∉ s.binds → env' u = st.env u) →
      (active = true → new.eval Crypto.prims env' = old.eval Crypto.prims env') ∧
      (active = false → (new.eval Crypto.prims env').isSome = (old.eval Crypto.prims env').isSome)) :
    (rwGuardedStmt old new s).exec Crypto.prims st = s.exec Crypto.prims st := by
  obtain ⟨hto, hled⟩ := classifyGuarded_toStmt hk
  rw [rwGuardedStmt, hk, ← hto]
  rw [← hto] at heq
  cases k with
  | ledger g reads ops =>
      have hne := hled g reads ops rfl
      simp only [GuardedKind.guard] at hg
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Stmt.exec, hg, map_ops_isEmpty, hne, hb,
        Option.bind_eq_bind, Option.bind_some]
      cases hr : readAll active st.env (reads.map fun v => (v, none)) st.pub with
      | none => rfl
      | some ep =>
          have hkeep : ∀ u, u ∉ reads → ep.1 u = st.env u := fun u hu =>
            hr_readAll_keeps _ _ _ _ _ hr u (by simpa [List.map_map, Function.comp_def] using hu)
          have hsp := heq ep.1 (fun u hu => hkeep u (by simpa [GuardedKind.toStmt, Stmt.binds] using hu))
          simp only [Option.bind_some]
          rw [ledgerGroups_congr _ (rwPhashesExpr_const old new)
            (fun hbt e => rwPhashesExpr_eval Crypto.prims ep.1 (hsp.1 hbt) e)
            (fun hbf e => rwPhashesExpr_isSome Crypto.prims ep.1 (hsp.2 hbf) e)]
  | constrainMul g body =>
      simp only [GuardedKind.guard] at hg
      have hsp := heq st.env (fun _ _ => rfl)
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Stmt.exec, Range.holds, Expr.eval_mul, Option.pure_def, hg,
        Option.bind_eq_bind, Option.bind_some]
      cases active with
      | true => rw [rwPhashesExpr_eval Crypto.prims st.env (hsp.1 rfl)]
      | false =>
          have hf : gv = 0 := asBool_eq_zero hb
          subst hf
          have his := rwPhashesExpr_isSome Crypto.prims st.env (hsp.2 rfl) body
          cases h1 : (rwPhashesExpr old new body).eval Crypto.prims st.env <;>
            cases h2 : body.eval Crypto.prims st.env <;> simp_all [Fr.zero_mul]
  | constrainSel g body =>
      simp only [GuardedKind.guard] at hg
      have hsp := heq st.env (fun _ _ => rfl)
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Stmt.exec, Range.holds]
      rw [select_pos_eval_congr Crypto.prims st.env hg hb hsp]
  | constrainSelNeg g body =>
      simp only [GuardedKind.guard] at hg
      obtain ⟨gx, hgx, hbx⟩ := eval_select_not Crypto.prims st.env g hg hb
      have hsp := heq st.env (fun _ _ => rfl)
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Stmt.exec, Range.holds]
      rw [select_neg_eval_congr Crypto.prims st.env hgx hbx hsp]
  | constrainAddSel g e f other left =>
      simp only [GuardedKind.guard] at hg
      have hsp := heq st.env (fun _ _ => rfl)
      have hsel := select_pos_eval_congr (e := e) (f := f) Crypto.prims st.env hg hb hsp
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Stmt.exec,
        add_eval_congr_side Crypto.prims st.env left hsel]
  | constrainAddSelNeg g t e other left =>
      simp only [GuardedKind.guard] at hg
      obtain ⟨gx, hgx, hbx⟩ := eval_select_not Crypto.prims st.env g hg hb
      have hsp := heq st.env (fun _ _ => rfl)
      have hsel := select_neg_eval_congr (t := t) (e := e) Crypto.prims st.env hgx hbx hsp
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Stmt.exec,
        add_eval_congr_side Crypto.prims st.env left hsel]
  | assertSel g body msg =>
      simp only [GuardedKind.guard] at hg
      have hsp := heq st.env (fun _ _ => rfl)
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Stmt.exec]
      rw [select_pos_eval_congr Crypto.prims st.env hg hb hsp]
  | assertSelNeg g body msg =>
      simp only [GuardedKind.guard] at hg
      obtain ⟨gx, hgx, hbx⟩ := eval_select_not Crypto.prims st.env g hg hb
      have hsp := heq st.env (fun _ _ => rfl)
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Stmt.exec]
      rw [select_neg_eval_congr Crypto.prims st.env hgx hbx hsp]

private theorem classifyGuarded_step_congr {ω σ : Type} (O : Exec.Oracles ω σ)
    (s : Stmt) {k : GuardedKind} (hk : classifyGuarded s = some k) {old new : Expr}
    (st : Exec.State ω σ) {gv : Fr} {active : Bool}
    (hg : k.guard.eval Crypto.prims st.env = some gv) (hb : asBool gv = some active)
    (heq : ∀ env', (∀ u, u ∉ s.binds → env' u = st.env u) →
      (active = true → new.eval Crypto.prims env' = old.eval Crypto.prims env') ∧
      (active = false → (new.eval Crypto.prims env').isSome = (old.eval Crypto.prims env').isSome)) :
    Exec.step Crypto.prims O st (rwGuardedStmt old new s) = Exec.step Crypto.prims O st s := by
  obtain ⟨hto, hled⟩ := classifyGuarded_toStmt hk
  rw [rwGuardedStmt, hk, ← hto]
  rw [← hto] at heq
  cases k with
  | ledger g reads ops =>
      have hne := hled g reads ops rfl
      simp only [GuardedKind.guard] at hg
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Exec.step, hg, map_ops_isEmpty, hne, hb,
        Option.bind_eq_bind, Option.bind_some]
      cases active with
      | true =>
          simp only [ite_true]
          have hsp := heq st.env (fun _ _ => rfl)
          rw [request_congr _ (fun e => rwPhashesExpr_eval Crypto.prims st.env (hsp.1 rfl) e)]
          cases Exec.request Crypto.prims st.env ops with
          | none => rfl
          | some req =>
              simp only [Option.bind_some]
              cases O.ledger req st.ledger with
              | none => rfl
              | some vl =>
                  obtain ⟨vals, l⟩ := vl
                  simp only [Option.bind_some]
                  cases ha : Exec.assign st.env (reads.map fun v => (v, none)) vals with
                  | none => rfl
                  | some env' =>
                      have hkeep : ∀ u, u ∉ reads → env' u = st.env u := fun u hu =>
                        hr_assign_keeps _ _ _ _ ha u (by simpa [List.map_map, Function.comp_def] using hu)
                      have hsp' := heq env' (fun u hu => hkeep u (by simpa [GuardedKind.toStmt, Stmt.binds] using hu))
                      simp only [Option.bind_some]
                      rw [ledgerGroups_congr _ (rwPhashesExpr_const old new)
                        (fun hbt e => rwPhashesExpr_eval Crypto.prims env' (hsp'.1 hbt) e)
                        (fun hbf e => rwPhashesExpr_isSome Crypto.prims env' (hsp'.2 hbf) e)]
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          cases ha : Exec.assign st.env (reads.map fun v => (v, none)) (reads.map fun _ => 0) with
          | none => rfl
          | some env' =>
              have hkeep : ∀ u, u ∉ reads → env' u = st.env u := fun u hu =>
                hr_assign_keeps _ _ _ _ ha u (by simpa [List.map_map, Function.comp_def] using hu)
              have hsp' := heq env' (fun u hu => hkeep u (by simpa [GuardedKind.toStmt, Stmt.binds] using hu))
              simp only [Option.bind_some]
              rw [ledgerGroups_congr _ (rwPhashesExpr_const old new)
                (fun hbt e => rwPhashesExpr_eval Crypto.prims env' (hsp'.1 hbt) e)
                (fun hbf e => rwPhashesExpr_isSome Crypto.prims env' (hsp'.2 hbf) e)]
  | constrainMul g body =>
      simp only [GuardedKind.guard] at hg
      have hsp := heq st.env (fun _ _ => rfl)
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Exec.step, Range.holds, Expr.eval_mul, Option.pure_def, hg,
        Option.bind_eq_bind, Option.bind_some]
      cases active with
      | true => rw [rwPhashesExpr_eval Crypto.prims st.env (hsp.1 rfl)]
      | false =>
          have hf : gv = 0 := asBool_eq_zero hb
          subst hf
          have his := rwPhashesExpr_isSome Crypto.prims st.env (hsp.2 rfl) body
          cases h1 : (rwPhashesExpr old new body).eval Crypto.prims st.env <;>
            cases h2 : body.eval Crypto.prims st.env <;> simp_all [Fr.zero_mul]
  | constrainSel g body =>
      simp only [GuardedKind.guard] at hg
      have hsp := heq st.env (fun _ _ => rfl)
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Exec.step, Range.holds]
      rw [select_pos_eval_congr Crypto.prims st.env hg hb hsp]
  | constrainSelNeg g body =>
      simp only [GuardedKind.guard] at hg
      obtain ⟨gx, hgx, hbx⟩ := eval_select_not Crypto.prims st.env g hg hb
      have hsp := heq st.env (fun _ _ => rfl)
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Exec.step, Range.holds]
      rw [select_neg_eval_congr Crypto.prims st.env hgx hbx hsp]
  | constrainAddSel g e f other left =>
      simp only [GuardedKind.guard] at hg
      have hsp := heq st.env (fun _ _ => rfl)
      have hsel := select_pos_eval_congr (e := e) (f := f) Crypto.prims st.env hg hb hsp
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Exec.step,
        add_eval_congr_side Crypto.prims st.env left hsel]
  | constrainAddSelNeg g t e other left =>
      simp only [GuardedKind.guard] at hg
      obtain ⟨gx, hgx, hbx⟩ := eval_select_not Crypto.prims st.env g hg hb
      have hsp := heq st.env (fun _ _ => rfl)
      have hsel := select_neg_eval_congr (t := t) (e := e) Crypto.prims st.env hgx hbx hsp
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Exec.step,
        add_eval_congr_side Crypto.prims st.env left hsel]
  | assertSel g body msg =>
      simp only [GuardedKind.guard] at hg
      have hsp := heq st.env (fun _ _ => rfl)
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Exec.step]
      rw [select_pos_eval_congr Crypto.prims st.env hg hb hsp]
  | assertSelNeg g body msg =>
      simp only [GuardedKind.guard] at hg
      obtain ⟨gx, hgx, hbx⟩ := eval_select_not Crypto.prims st.env g hg hb
      have hsp := heq st.env (fun _ _ => rfl)
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Exec.step]
      rw [select_neg_eval_congr Crypto.prims st.env hgx hbx hsp]

private theorem classifyGuarded_guard_none (s : Stmt) {k : GuardedKind}
    (hk : classifyGuarded s = some k) (old new : Expr) (p : Prims) (env : Env)
    (hgn : k.guard.eval p env = none) :
    (∀ st : RunState, st.env = env → s.exec p st = none ∧ (rwGuardedStmt old new s).exec p st = none) ∧
    (∀ {ω σ : Type} (O : Exec.Oracles ω σ) (st : Exec.State ω σ), st.env = env →
      Exec.step p O st s = none ∧ Exec.step p O st (rwGuardedStmt old new s) = none) := by
  obtain ⟨hto, _⟩ := classifyGuarded_toStmt hk
  rw [rwGuardedStmt, hk, ← hto]
  cases k with
  | ledger g reads ops =>
      simp only [GuardedKind.guard] at hgn
      exact ⟨fun st hst => by subst hst; simp [GuardedKind.toStmt, GuardedKind.rwStmt, Stmt.exec, hgn],
             fun O st hst => by subst hst; simp [GuardedKind.toStmt, GuardedKind.rwStmt, Exec.step, hgn]⟩
  | constrainMul g body =>
      simp only [GuardedKind.guard] at hgn
      exact ⟨fun st hst => by subst hst; simp [GuardedKind.toStmt, GuardedKind.rwStmt, Stmt.exec, hgn],
             fun O st hst => by subst hst; simp [GuardedKind.toStmt, GuardedKind.rwStmt, Exec.step, hgn]⟩
  | constrainSel g body =>
      simp only [GuardedKind.guard] at hgn
      exact ⟨fun st hst => by subst hst; simp [GuardedKind.toStmt, GuardedKind.rwStmt, Stmt.exec, hgn],
             fun O st hst => by subst hst; simp [GuardedKind.toStmt, GuardedKind.rwStmt, Exec.step, hgn]⟩
  | constrainSelNeg g body =>
      simp only [GuardedKind.guard] at hgn
      rcases eval_select_not_none p env g hgn with hnone | ⟨gx, hgx, hbx⟩
      · exact ⟨fun st hst => by subst hst; simp [GuardedKind.toStmt, GuardedKind.rwStmt, Stmt.exec, hnone],
               fun O st hst => by subst hst; simp [GuardedKind.toStmt, GuardedKind.rwStmt, Exec.step, hnone]⟩
      · refine ⟨fun st hst => ?_, fun O st hst => ?_⟩ <;>
          (subst hst; simp only [GuardedKind.toStmt, GuardedKind.rwStmt, Stmt.exec, Exec.step, Range.holds,
             Expr.eval_select, Expr.eval_const, Option.pure_def, Fr.ofInt_zero, hgx, Option.bind_eq_bind, Option.bind_some];
           constructor <;> cases body.eval p st.env <;> simp [hbx])
  | constrainAddSel g e f other left =>
      simp only [GuardedKind.guard] at hgn
      have ho := constrain_add_eval_none p env (other := other) left (select_eval_none_cond p env hgn (a := e) (b := f))
      have hrw := constrain_add_eval_none p env (other := other) left (select_eval_none_cond p env hgn (a := rwPhashesExpr old new e) (b := f))
      exact ⟨fun st hst => ⟨ho.1 st hst, hrw.1 st hst⟩, fun O st hst => ⟨ho.2 O st hst, hrw.2 O st hst⟩⟩
  | constrainAddSelNeg g t e other left =>
      simp only [GuardedKind.guard] at hgn
      rcases eval_select_not_none p env g hgn with hnone | ⟨gx, hgx, hbx⟩
      · have ho := constrain_add_eval_none p env (other := other) left (select_eval_none_cond p env hnone (a := t) (b := e))
        have hrw := constrain_add_eval_none p env (other := other) left (select_eval_none_cond p env hnone (a := t) (b := rwPhashesExpr old new e))
        exact ⟨fun st hst => ⟨ho.1 st hst, hrw.1 st hst⟩, fun O st hst => ⟨ho.2 O st hst, hrw.2 O st hst⟩⟩
      · have ho := constrain_add_eval_none p env (other := other) left (select_neg_eval_none_asBool p env hgx hbx (t := t) (e := e))
        have hrw := constrain_add_eval_none p env (other := other) left (select_neg_eval_none_asBool p env hgx hbx (t := t) (e := rwPhashesExpr old new e))
        exact ⟨fun st hst => ⟨ho.1 st hst, hrw.1 st hst⟩, fun O st hst => ⟨ho.2 O st hst, hrw.2 O st hst⟩⟩
  | assertSel g body msg =>
      simp only [GuardedKind.guard] at hgn
      exact ⟨fun st hst => by subst hst; simp [GuardedKind.toStmt, GuardedKind.rwStmt, Stmt.exec, hgn],
             fun O st hst => by subst hst; simp [GuardedKind.toStmt, GuardedKind.rwStmt, Exec.step, hgn]⟩
  | assertSelNeg g body msg =>
      simp only [GuardedKind.guard] at hgn
      rcases eval_select_not_none p env g hgn with hnone | ⟨gx, hgx, hbx⟩
      · exact ⟨fun st hst => by subst hst; simp [GuardedKind.toStmt, GuardedKind.rwStmt, Stmt.exec, hnone],
               fun O st hst => by subst hst; simp [GuardedKind.toStmt, GuardedKind.rwStmt, Exec.step, hnone]⟩
      · refine ⟨fun st hst => ?_, fun O st hst => ?_⟩ <;>
          (subst hst; simp only [GuardedKind.toStmt, GuardedKind.rwStmt, Stmt.exec, Exec.step,
             Expr.eval_select, Expr.eval_const, Option.pure_def, Fr.ofInt_one, hgx, Option.bind_eq_bind, Option.bind_some];
           constructor <;> cases body.eval p st.env <;> simp [hbx])

private theorem classifyGuarded_orig_none_active (s : Stmt) {k : GuardedKind}
    (hk : classifyGuarded s = some k) {h0 al0 xs0} (hmem : (h0, al0, xs0) ∈ k.phashes)
    (p : Prims) (env : Env) {gv : Fr}
    (hg : k.guard.eval p env = some gv) (hb : asBool gv = some true)
    (hn : (Expr.phash h0 al0 xs0).eval p env = none)
    (hnb : ∀ v ∈ Expr.varsList xs0, v ∉ s.binds) :
    (∀ st : RunState, st.env = env → s.exec p st = none) ∧
    (∀ {ω σ : Type} (O : Exec.Oracles ω σ) (st : Exec.State ω σ), st.env = env → Exec.step p O st s = none) := by
  obtain ⟨hto, hled⟩ := classifyGuarded_toStmt hk
  rw [← hto] at hnb ⊢
  cases k with
  | ledger g reads ops =>
      have hne := hled g reads ops rfl
      simp only [GuardedKind.guard, GuardedKind.phashes, List.mem_flatMap] at hg hmem
      constructor
      · intro st hst; subst hst
        simp only [GuardedKind.toStmt, Stmt.exec, hg, hne, hb, Option.bind_eq_bind, Option.bind_some]
        cases hr : readAll true st.env (reads.map fun v => (v, none)) st.pub with
        | none => rfl
        | some ep =>
            have hkeep : ∀ u, u ∉ reads → ep.1 u = st.env u := fun u hu =>
              hr_readAll_keeps _ _ _ _ _ hr u (by simpa [List.map_map, Function.comp_def] using hu)
            have hn' : (Expr.phash h0 al0 xs0).eval p ep.1 = none := by
              rw [Expr.eval_congr_vars p (.phash h0 al0 xs0) (fun v hv => hkeep v (by simpa [GuardedKind.toStmt, Stmt.binds] using hnb v hv))]
              exact hn
            simp [ledgerGroups_eval_none p ep.1 true hn' ops hmem]
      · intro ω σ O st hst; subst hst
        simp only [GuardedKind.toStmt, Exec.step, hg, hne, hb, ite_true,
          Option.bind_eq_bind, Option.bind_some]
        simp [request_eval_none p st.env hn ops hmem]
  | constrainMul g body =>
      simp only [GuardedKind.guard, GuardedKind.phashes] at hg hmem
      have he := findPhashesExpr_eval_none p env _ hmem hn
      exact ⟨fun st hst => by subst hst; simp [GuardedKind.toStmt, Stmt.exec, hg, he],
             fun O st hst => by subst hst; simp [GuardedKind.toStmt, Exec.step, hg, he]⟩
  | constrainSel g body =>
      simp only [GuardedKind.guard, GuardedKind.phashes] at hg hmem
      have he := findPhashesExpr_eval_none p env _ hmem hn
      exact ⟨fun st hst => by subst hst; simp [GuardedKind.toStmt, Stmt.exec, hg, he],
             fun O st hst => by subst hst; simp [GuardedKind.toStmt, Exec.step, hg, he]⟩
  | constrainSelNeg g body =>
      simp only [GuardedKind.guard, GuardedKind.phashes] at hg hmem
      obtain ⟨gx, hgx, _⟩ := eval_select_not p env g hg hb
      have he := findPhashesExpr_eval_none p env _ hmem hn
      exact ⟨fun st hst => by subst hst; simp [GuardedKind.toStmt, Stmt.exec, hgx, he],
             fun O st hst => by subst hst; simp [GuardedKind.toStmt, Exec.step, hgx, he]⟩
  | constrainAddSel g e f other left =>
      simp only [GuardedKind.guard, GuardedKind.phashes] at hg hmem
      have he := findPhashesExpr_eval_none p env _ hmem hn
      exact constrain_add_eval_none p env (other := other) left (select_pos_eval_none p env he)
  | constrainAddSelNeg g t e other left =>
      simp only [GuardedKind.guard, GuardedKind.phashes] at hg hmem
      have he := findPhashesExpr_eval_none p env _ hmem hn
      exact constrain_add_eval_none p env (other := other) left (select_neg_eval_none p env he)
  | assertSel g body msg =>
      simp only [GuardedKind.guard, GuardedKind.phashes] at hg hmem
      have he := findPhashesExpr_eval_none p env _ hmem hn
      exact ⟨fun st hst => by subst hst; simp [GuardedKind.toStmt, Stmt.exec, hg, he],
             fun O st hst => by subst hst; simp [GuardedKind.toStmt, Exec.step, hg, he]⟩
  | assertSelNeg g body msg =>
      simp only [GuardedKind.guard, GuardedKind.phashes] at hg hmem
      obtain ⟨gx, hgx, _⟩ := eval_select_not p env g hg hb
      have he := findPhashesExpr_eval_none p env _ hmem hn
      exact ⟨fun st hst => by subst hst; simp [GuardedKind.toStmt, Stmt.exec, hgx, he],
             fun O st hst => by subst hst; simp [GuardedKind.toStmt, Exec.step, hgx, he]⟩

private theorem classifyGuarded_rw_none (s : Stmt) {k : GuardedKind}
    (hk : classifyGuarded s = some k) {h0 al0 xs0 new} (hmem : (h0, al0, xs0) ∈ k.phashes)
    (p : Prims) (env : Env) {gv : Fr} {active : Bool}
    (hg : k.guard.eval p env = some gv) (hb : asBool gv = some active)
    (hn : new.eval p env = none)
    (hnb : ∀ v ∈ new.vars, v ∉ s.binds) :
    (∀ st : RunState, st.env = env → (rwGuardedStmt (.phash h0 al0 xs0) new s).exec p st = none) ∧
    (∀ {ω σ : Type} (O : Exec.Oracles ω σ) (st : Exec.State ω σ), st.env = env →
      Exec.step p O st (rwGuardedStmt (.phash h0 al0 xs0) new s) = none) := by
  obtain ⟨hto, hled⟩ := classifyGuarded_toStmt hk
  rw [← hto] at hnb
  rw [rwGuardedStmt, hk]
  cases k with
  | ledger g reads ops =>
      have hne := hled g reads ops rfl
      simp only [GuardedKind.guard, GuardedKind.phashes, List.mem_flatMap] at hg hmem
      constructor
      · intro st hst; subst hst
        simp only [GuardedKind.rwStmt, Stmt.exec, hg, map_ops_isEmpty, hne, hb,
          Option.bind_eq_bind, Option.bind_some]
        cases hr : readAll active st.env (reads.map fun v => (v, none)) st.pub with
        | none => rfl
        | some ep =>
            have hkeep : ∀ u, u ∉ reads → ep.1 u = st.env u := fun u hu =>
              hr_readAll_keeps _ _ _ _ _ hr u (by simpa [List.map_map, Function.comp_def] using hu)
            have hn' : new.eval p ep.1 = none := by
              rw [Expr.eval_congr_vars p new (fun v hv => hkeep v (by simpa [GuardedKind.toStmt, Stmt.binds] using hnb v hv))]
              exact hn
            simp [ledgerGroups_rw_eval_none p ep.1 active hn' ops hmem]
      · intro ω σ O st hst; subst hst
        simp only [GuardedKind.rwStmt, Exec.step, hg, map_ops_isEmpty, hne, hb,
          Option.bind_eq_bind, Option.bind_some]
        cases active with
        | true => simp [request_rw_eval_none p st.env hn ops hmem]
        | false =>
            simp only [Bool.false_eq_true, ite_false]
            cases ha : Exec.assign st.env (reads.map fun v => (v, none)) (reads.map fun _ => 0) with
            | none => rfl
            | some env' =>
                have hkeep : ∀ u, u ∉ reads → env' u = st.env u := fun u hu =>
                  hr_assign_keeps _ _ _ _ ha u (by simpa [List.map_map, Function.comp_def] using hu)
                have hn' : new.eval p env' = none := by
                  rw [Expr.eval_congr_vars p new (fun v hv => hkeep v (by simpa [GuardedKind.toStmt, Stmt.binds] using hnb v hv))]
                  exact hn
                simp [ledgerGroups_rw_eval_none p env' false hn' ops hmem]
  | constrainMul g body =>
      simp only [GuardedKind.guard, GuardedKind.phashes] at hg hmem
      have he := rwPhashesExpr_eval_none p env _ hmem hn
      exact ⟨fun st hst => by subst hst; simp [GuardedKind.rwStmt, Stmt.exec, hg, he],
             fun O st hst => by subst hst; simp [GuardedKind.rwStmt, Exec.step, hg, he]⟩
  | constrainSel g body =>
      simp only [GuardedKind.guard, GuardedKind.phashes] at hg hmem
      have he := rwPhashesExpr_eval_none p env _ hmem hn
      exact ⟨fun st hst => by subst hst; simp [GuardedKind.rwStmt, Stmt.exec, hg, he],
             fun O st hst => by subst hst; simp [GuardedKind.rwStmt, Exec.step, hg, he]⟩
  | constrainSelNeg g body =>
      simp only [GuardedKind.guard, GuardedKind.phashes] at hg hmem
      obtain ⟨gx, hgx, _⟩ := eval_select_not p env g hg hb
      have he := rwPhashesExpr_eval_none p env _ hmem hn
      exact ⟨fun st hst => by subst hst; simp [GuardedKind.rwStmt, Stmt.exec, hgx, he],
             fun O st hst => by subst hst; simp [GuardedKind.rwStmt, Exec.step, hgx, he]⟩
  | constrainAddSel g e f other left =>
      simp only [GuardedKind.guard, GuardedKind.phashes] at hg hmem
      have he := rwPhashesExpr_eval_none p env _ hmem hn
      exact constrain_add_eval_none p env (other := other) left (select_pos_eval_none p env he)
  | constrainAddSelNeg g t e other left =>
      simp only [GuardedKind.guard, GuardedKind.phashes] at hg hmem
      have he := rwPhashesExpr_eval_none p env _ hmem hn
      exact constrain_add_eval_none p env (other := other) left (select_neg_eval_none p env he)
  | assertSel g body msg =>
      simp only [GuardedKind.guard, GuardedKind.phashes] at hg hmem
      have he := rwPhashesExpr_eval_none p env _ hmem hn
      exact ⟨fun st hst => by subst hst; simp [GuardedKind.rwStmt, Stmt.exec, hg, he],
             fun O st hst => by subst hst; simp [GuardedKind.rwStmt, Exec.step, hg, he]⟩
  | assertSelNeg g body msg =>
      simp only [GuardedKind.guard, GuardedKind.phashes] at hg hmem
      obtain ⟨gx, hgx, _⟩ := eval_select_not p env g hg hb
      have he := rwPhashesExpr_eval_none p env _ hmem hn
      exact ⟨fun st hst => by subst hst; simp [GuardedKind.rwStmt, Stmt.exec, hgx, he],
             fun O st hst => by subst hst; simp [GuardedKind.rwStmt, Exec.step, hgx, he]⟩

/-! ## `stateAt`, `setAt`, and slice properties -/

private theorem stateAt_split : ∀ (D : Defs) (f : Bounds.UB) (GZ : GuardZero) (n : Nat)
    (L : List Stmt) {Dn fn GZn sn},
    stateAt D f GZ n L = some (Dn, fn, GZn, sn) →
    n < L.length ∧ L.drop n = sn :: L.drop (n + 1)
  | _, _, _, _, [], _, _, _, _, h => by simp [stateAt] at h
  | D, f, GZ, 0, s :: rest, Dn, fn, GZn, sn, h => by
      simp only [stateAt, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h
      exact ⟨by simp, rfl⟩
  | D, f, GZ, n + 1, s :: rest, Dn, fn, GZn, sn, h => by
      obtain ⟨hl, hd⟩ := stateAt_split _ _ _ n rest h
      exact ⟨by simp; omega, hd⟩

private theorem setAt_split : ∀ (n : Nat) (L : List Stmt) (s s' : Stmt),
    n < L.length → L.drop n = s :: L.drop (n + 1) →
    setAt L n s' = L.take n ++ s' :: L.drop (n + 1)
  | 0, x :: xs, s, s', _, hd => by
      dsimp only [setAt, List.take_zero, List.drop_one, List.tail_cons, List.nil_append]
      rfl
  | n + 1, x :: xs, s, s', hl, hd => by
      have hl' : n < xs.length := by simpa using hl
      simp only [List.drop_succ_cons] at hd
      dsimp only [setAt]
      rw [setAt_split n xs s s' hl' hd]
      rfl
  | _, [], _, _, hl, _ => by simp at hl

private theorem pair_split_eq (i j : Nat) (L : List Stmt) (si si' sj sj' : Stmt)
    (hij : i < j) (hjl : j < L.length)
    (hdi : L.drop i = si :: L.drop (i + 1)) (hdj : L.drop j = sj :: L.drop (j + 1)) :
    let pre := L.take i
    let mid := (L.drop (i + 1)).take (j - i - 1)
    let post := L.drop (j + 1)
    L = pre ++ [si] ++ mid ++ [sj] ++ post ∧
    setAt (setAt L i si') j sj' = pre ++ [si'] ++ mid ++ [sj'] ++ post ∧
    (L.drop i).take (j - i + 1) = [si] ++ mid ++ [sj] ∧
    L.take j = pre ++ [si] ++ mid := by
  intro pre mid post
  have hi_l : i < L.length := by omega
  have hpre_len : pre.length = i := by simp [pre, List.length_take]; omega
  have hmid_len : mid.length = j - i - 1 := by simp [mid, List.length_take, List.length_drop]; omega
  have hmid_split : L.drop (i + 1) = mid ++ sj :: post := by
    have hdrop : (L.drop (i + 1)).drop (j - i - 1) = L.drop j := by
      rw [List.drop_drop]; congr 1; omega
    have h1 : L.drop (i + 1) = (L.drop (i + 1)).take (j - i - 1) ++ (L.drop (i + 1)).drop (j - i - 1) :=
      (List.take_append_drop _ _).symm
    rw [hdrop, hdj] at h1
    exact h1
  have hL : L = pre ++ [si] ++ mid ++ [sj] ++ post := by
    have h1 : L = L.take i ++ L.drop i := (List.take_append_drop i L).symm
    rw [hdi, hmid_split] at h1
    simpa [pre, List.append_assoc] using h1
  have hs1 : setAt L i si' = pre ++ si' :: L.drop (i + 1) :=
    setAt_split i L si si' hi_l hdi
  have hs1_len : (setAt L i si').length = L.length := by
    rw [hs1, List.length_append, hpre_len, List.length_cons, List.length_drop]; omega
  have hs1_drop : (setAt L i si').drop j = sj :: post := by
    have hs1' : setAt L i si' = (pre ++ [si']) ++ L.drop (i + 1) := by
      rw [hs1]; simp [List.append_assoc]
    have hpre_l : (pre ++ [si']).length = i + 1 := by simp [hpre_len]
    rw [hs1', List.drop_append, List.drop_of_length_le (by omega), hpre_l, List.nil_append,
        List.drop_drop, show i + 1 + (j - (i + 1)) = j by omega, hdj]
  have hs1_post : (setAt L i si').drop (j + 1) = post := by
    have hd1 : ((setAt L i si').drop j).drop 1 = post := by rw [hs1_drop]; rfl
    rw [List.drop_drop] at hd1
    exact hd1
  have hs2 : setAt (setAt L i si') j sj' = (setAt L i si').take j ++ sj' :: post := by
    rw [setAt_split j (setAt L i si') sj sj' (by omega) (by rw [hs1_drop, hs1_post]), hs1_post]
  have hs1_take : (setAt L i si').take j = pre ++ [si'] ++ mid := by
    have hs1' : setAt L i si' = (pre ++ [si']) ++ L.drop (i + 1) := by
      rw [hs1]; simp [List.append_assoc]
    have hpre_l : (pre ++ [si']).length = i + 1 := by simp [hpre_len]
    rw [hs1', List.take_append, List.take_of_length_le (by rw [hpre_l]; omega), hpre_l,
        show j - (i + 1) = j - i - 1 by omega]
  have hslice : (L.drop i).take (j - i + 1) = [si] ++ mid ++ [sj] := by
    rw [hdi, hmid_split]
    rw [show si :: (mid ++ sj :: post) = ([si] ++ mid ++ [sj]) ++ post by simp [List.append_assoc]]
    rw [List.take_append_of_le_length (by simp [hmid_len]; omega),
        List.take_of_length_le (by simp [hmid_len]; omega)]
  have htake_j : L.take j = pre ++ [si] ++ mid := by
    have hlen_pm : (pre ++ [si] ++ mid).length = j := by simp [hpre_len, hmid_len]; omega
    have hL' : L = (pre ++ [si] ++ mid) ++ ([sj] ++ post) := by rw [hL]; simp [List.append_assoc]
    rw [hL', List.take_append_of_le_length (by omega)]
    exact List.take_of_length_le (by omega)
  refine ⟨hL, ?_, hslice, htake_j⟩
  rw [hs2, hs1_take]; simp [List.append_assoc]

private theorem stateAt_execAll : ∀ (D : Defs) (f : Bounds.UB) (GZ : GuardZero) (n : Nat)
    (L : List Stmt) {Dn fn GZn sn s s_n},
    stateAt D f GZ n L = some (Dn, fn, GZn, sn) →
    D.Valid Crypto.prims s.env → Bounds.Holds s.env f → GuardZero.Valid Crypto.prims s.env GZ →
    execAll Crypto.prims (L.take n) s = some s_n →
    Dn.Valid Crypto.prims s_n.env ∧ Bounds.Holds s_n.env fn ∧ GuardZero.Valid Crypto.prims s_n.env GZn
  | D, f, GZ, 0, s0 :: _, _, _, _, _, s, s_n, h, hD, hf, hGZ, he => by
      simp only [stateAt, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      simp only [List.take_zero, execAll, Option.some.injEq] at he
      subst he; exact ⟨hD, hf, hGZ⟩
  | _, _, _, _, [], _, _, _, _, _, _, h, _, _, _, _ => by simp [stateAt] at h
  | D, f, GZ, n + 1, s0 :: rest, Dn, fn, GZn, sn, s, s_n, h, hD, hf, hGZ, he => by
      simp only [List.take_succ_cons, execAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨s1, hs1, hrest⟩ := he
      exact stateAt_execAll _ _ _ n rest h
        (Defs.valid_after (exec_stepOK Crypto.prims) hD hs1)
        ((Bounds.stmt_exec Crypto.prims hf s0).2 s1 hs1)
        (GuardZero.valid_after_exec Crypto.prims hGZ s0 hs1)
        hrest

private theorem stateAt_steps {ω σ : Type} (O : Exec.Oracles ω σ) :
    ∀ (D : Defs) (f : Bounds.UB) (GZ : GuardZero) (n : Nat) (L : List Stmt)
      {Dn fn GZn sn} {s s_n : Exec.State ω σ},
      stateAt D f GZ n L = some (Dn, fn, GZn, sn) →
      D.Valid Crypto.prims s.env → Bounds.Holds s.env f → GuardZero.Valid Crypto.prims s.env GZ →
      Exec.steps Crypto.prims O (L.take n) s = some s_n →
      Dn.Valid Crypto.prims s_n.env ∧ Bounds.Holds s_n.env fn ∧ GuardZero.Valid Crypto.prims s_n.env GZn
  | D, f, GZ, 0, s0 :: _, _, _, _, _, s, s_n, h, hD, hf, hGZ, he => by
      simp only [stateAt, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      simp only [List.take_zero, Exec.steps, Option.some.injEq] at he
      subst he; exact ⟨hD, hf, hGZ⟩
  | _, _, _, _, [], _, _, _, _, _, _, h, _, _, _, _ => by simp [stateAt] at h
  | D, f, GZ, n + 1, s0 :: rest, Dn, fn, GZn, sn, s, s_n, h, hD, hf, hGZ, he => by
      simp only [List.take_succ_cons, Exec.steps, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨s1, hs1, hrest⟩ := he
      exact stateAt_steps O _ _ _ n rest h
        (Defs.valid_after (step_stepOK Crypto.prims O) hD hs1)
        ((Bounds.stmt_step Crypto.prims O hf s0).2 s1 hs1)
        (GuardZero.valid_after_step Crypto.prims O hGZ s0 hs1)
        hrest

private theorem runL_agree_notin {S : Type} {envOf : S → Env} {step : S → Stmt → Option S}
    (hk : ∀ (st : Stmt) {s s' : S}, step s st = some s' → ∀ u, u ∉ st.binds → envOf s' u = envOf s u)
    {vs : List Var} : ∀ (L : List Stmt) {s s' : S},
    (∀ st ∈ L, ∀ v ∈ vs, v ∉ st.binds) → runL step L s = some s' → ∀ v ∈ vs, envOf s' v = envOf s v
  | [], _, _, _, h, _, _ => by cases h; rfl
  | st :: rest, s, s', hnb, h, v, hv => by
      simp only [runL, Option.bind_eq_some_iff] at h
      obtain ⟨s1, hs1, hrest⟩ := h
      have h1 := hk st hs1 v (hnb st (by simp) v hv)
      have h2 := runL_agree_notin hk rest (fun u hu => hnb u (by simp [hu])) hrest v hv
      exact h2.trans h1

private theorem isNot_guard_bool {D : Defs} {p : Prims} {env : Env} (hD : D.Valid p env)
    {g c : Expr} (hn : (D.isNot g c || D.isNot c g) = true) {b : Bool}
    (hc : c.eval p env = some (if b then 1 else 0)) :
    ∃ gv, g.eval p env = some gv ∧ asBool gv = some (!b) := by
  simp only [Bool.or_eq_true] at hn
  rcases hn with h1 | h2
  · have he := isNot_eval hD h1
    rw [he]
    simp only [Expr.eval_select, Expr.eval_const, Option.pure_def, hc, Fr.ofInt_zero, Fr.ofInt_one, Option.bind_eq_bind, Option.bind_some]
    cases b
    · exact ⟨1, by simp [asBool_zero], by simp [asBool_one]⟩
    · exact ⟨0, by simp [asBool_one], by simp [asBool_zero]⟩
  · have he := isNot_eval hD h2
    simp only [hc, Expr.eval_select, Expr.eval_const, Option.pure_def, Fr.ofInt_zero, Fr.ofInt_one, Option.bind_eq_bind] at he
    cases hge : g.eval p env with
    | none => simp [hge] at he
    | some gv =>
        simp only [hge, Option.bind_some] at he
        cases hbg : asBool gv with
        | none => simp [hbg] at he
        | some gb =>
            simp only [hbg, Option.bind_some] at he
            have h10 : (1 : Fr) ≠ 0 := by decide
            cases b <;> cases gb <;> simp [h10, h10.symm] at he
            · exact ⟨gv, rfl, hbg⟩
            · exact ⟨gv, rfl, hbg⟩

private theorem steps_append {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (a b : List Stmt) (s : Exec.State ω σ),
      Exec.steps p O (a ++ b) s = (Exec.steps p O a s).bind (Exec.steps p O b)
  | [], b, s => by simp [Exec.steps]
  | st :: as, b, s => by
      simp only [List.cons_append, Exec.steps, Option.bind_eq_bind]
      cases Exec.step p O s st <;> simp [steps_append p O as b]

private theorem zipSel_varsList : ∀ (c : Expr) (as bs : List Expr) (v : Var),
    v ∈ Expr.varsList (zipSel c as bs) → v ∈ c.vars ∨ v ∈ Expr.varsList as ∨ v ∈ Expr.varsList bs
  | c, [], _, v, hv => by simp [zipSel, Expr.varsList] at hv
  | c, a :: as, [], v, hv => by simp [zipSel, Expr.varsList] at hv
  | c, a :: as, b :: bs, v, hv => by
      simp only [zipSel, Expr.varsList, List.mem_append] at hv ⊢
      split at hv
      · rcases hv with ha | hr
        · exact Or.inr (Or.inl (Or.inl ha))
        · rcases zipSel_varsList c as bs v hr with hc | has | hbs
          · exact Or.inl hc
          · exact Or.inr (Or.inl (Or.inr has))
          · exact Or.inr (Or.inr (Or.inr hbs))
      · rcases hv with hs | hr
        · simp only [Expr.vars, List.mem_append] at hs
          rcases hs with (hc | ha) | hb
          · exact Or.inl hc
          · exact Or.inr (Or.inl (Or.inl ha))
          · exact Or.inr (Or.inr (Or.inl hb))
        · rcases zipSel_varsList c as bs v hr with hc | has | hbs
          · exact Or.inl hc
          · exact Or.inr (Or.inl (Or.inr has))
          · exact Or.inr (Or.inr (Or.inr hbs))

theorem applyPair_exec (f0 : Bounds.UB) (pair : BranchPair) (stmts : List Stmt) (s : RunState)
    (hf0 : Bounds.Holds s.env f0) :
    execAll Crypto.prims (applyPair f0 pair stmts) s = execAll Crypto.prims stmts s := by
  unfold applyPair
  cases hval : validatePair f0 pair stmts with
  | none => rfl
  | some p' =>
      obtain ⟨si', sj'⟩ := p'
      simp only [validatePair, Option.bind_eq_bind] at hval
      split at hval; · cases hval
      next hlt =>
      simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hlt
      cases hsi : stateAt [] f0 [] pair.i stmts with
      | none => simp [hsi] at hval
      | some st_i =>
          obtain ⟨Di, fi, GZi, si⟩ := st_i
          cases hsj : stateAt [] f0 [] pair.j stmts with
          | none => simp [hsi, hsj] at hval
          | some st_j =>
              obtain ⟨Dj, fj, GZj, sj⟩ := st_j
              simp only [hsi, hsj, Option.bind_some] at hval
              cases hki : classifyGuarded si with
              | none => simp [hki] at hval
              | some ki =>
                  cases hkj : classifyGuarded sj with
                  | none => simp [hki, hkj] at hval
                  | some kj =>
                      simp only [hki, hkj, Option.bind_some] at hval
                      split at hval; · cases hval
                      next hgc =>
                      split at hval; · cases hval
                      next hgj =>
                      split at hval; · cases hval
                      next hnb =>
                      split at hval; · cases hval
                      next hbt =>
                      split at hval; · cases hval
                      next hphi =>
                      split at hval; · cases hval
                      next hphj =>
                      obtain ⟨_, hpair⟩ := ite_some_none_eq_some hval
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
                      dsimp only
                      obtain ⟨hil, hdi⟩ := stateAt_split [] f0 [] pair.i stmts hsi
                      obtain ⟨hjl, hdj⟩ := stateAt_split [] f0 [] pair.j stmts hsj
                      obtain ⟨hL, hRw, hslice, htake_j⟩ :=
                        pair_split_eq pair.i pair.j stmts si _ sj _ hlt.1 hlt.2 hdi hdj
                      simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hgc hgj hnb hbt hphi hphj
                      have hphi' : (pair.h, pair.al, pair.as) ∈ ki.phashes := by simpa using hphi
                      have hphj' : (pair.h, pair.al, pair.bs) ∈ kj.phashes := by simpa using hphj
                      have hnb_list : ∀ st ∈ [si] ++ ((stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) ++ [sj],
                          ∀ v ∈ pair.c.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs, v ∉ st.binds := by
                        simp only [noBindsInRange, List.all_eq_true, Bool.not_eq_true'] at hnb
                        rw [hslice] at hnb
                        intro st hst v hv
                        have hst' := hnb st (by simpa [List.append_assoc] using hst) v hv
                        simpa using hst'
                      have hzip_vars : ∀ v ∈ Expr.varsList (zipSel pair.c pair.as pair.bs),
                          ∀ st ∈ [si] ++ ((stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) ++ [sj], v ∉ st.binds := by
                        intro v hv st hst
                        apply hnb_list st hst v
                        rcases zipSel_varsList pair.c pair.as pair.bs v hv with h | h | h <;> simp [h]
                      conv => lhs; rw [hRw]
                      conv => rhs; rw [hL]
                      simp only [List.append_assoc, execAll_append]
                      cases hpre : execAll Crypto.prims (stmts.take pair.i) s with
                      | none => rfl
                      | some si_st =>
                          simp only [Option.bind_some]
                          obtain ⟨hDi, hfi, hGZi⟩ := stateAt_execAll [] f0 [] pair.i stmts hsi
                            (Defs.valid_nil _ _) hf0 (GuardZero.valid_nil _ _) hpre
                          have hgi_eq : ki.guard.eval Crypto.prims si_st.env = pair.c.eval Crypto.prims si_st.env := by
                            rw [← Defs.resolve_eval hDi ki.guard, hgc.1, Defs.resolve_eval hDi pair.c]
                          cases hce : pair.c.eval Crypto.prims si_st.env with
                          | none =>
                              have hgn := (classifyGuarded_guard_none si hki
                                (Expr.phash pair.h pair.al pair.as)
                                (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs))
                                Crypto.prims si_st.env (by rw [hgi_eq, hce])).1 si_st rfl
                              simp [execAll, hgn.1, hgn.2]
                          | some cv =>
                              rcases Bounds.isBit_spec Crypto.prims hfi hgc.2 hce with rfl | rfl
                              · -- c = 0: Branch 1 inactive, Branch 2 active
                                have hz_si : Expr.evalList Crypto.prims si_st.env (zipSel pair.c pair.as pair.bs) =
                                    Expr.evalList Crypto.prims si_st.env pair.bs :=
                                  branch_evalList_zipSel hfi hbt hce asBool_zero
                                have hnew_si : (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)).eval Crypto.prims si_st.env =
                                    (Expr.phash pair.h pair.al pair.bs).eval Crypto.prims si_st.env := by
                                  rw [eval_phash, eval_phash, hz_si]
                                cases hbn : (Expr.phash pair.h pair.al pair.bs).eval Crypto.prims si_st.env with
                                | none =>
                                    have hsi'_none := (classifyGuarded_rw_none si hki hphi' Crypto.prims si_st.env
                                      (hgi_eq.trans hce) asBool_zero (by rw [hnew_si, hbn])
                                      (fun v hv => hzip_vars v (by simpa [Expr.vars] using hv) si (by simp))).1 si_st rfl
                                    simp only [execAll_append, execAll, Option.bind_eq_bind, hsi'_none, Option.bind_none]
                                    cases hsi_r : si.exec Crypto.prims si_st with
                                    | none => simp [Option.bind_none]
                                    | some s1 =>
                                        simp only [Option.bind_some, execAll_append]
                                        cases hmid : execAll Crypto.prims ((stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) s1 with
                                        | none => simp [Option.bind_none]
                                        | some sj_st =>
                                            simp only [Option.bind_some]
                                            have hpre_j : execAll Crypto.prims (stmts.take pair.j) s = some sj_st := by
                                              rw [htake_j, show stmts.take pair.i ++ [si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1) =
                                                  stmts.take pair.i ++ ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) by simp [List.append_assoc]]
                                              rw [execAll_append, hpre, Option.bind_some, execAll_append]
                                              simp [execAll, hsi_r, hmid]
                                            obtain ⟨hDj, _, _⟩ := stateAt_execAll [] f0 [] pair.j stmts hsj
                                              (Defs.valid_nil _ _) hf0 (GuardZero.valid_nil _ _) hpre_j
                                            have hag_mid : ∀ v ∈ pair.c.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs,
                                                sj_st.env v = si_st.env v := by
                                              have h12 : execAll Crypto.prims ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) si_st = some sj_st := by
                                                simp [execAll, hsi_r, hmid]
                                              rw [execAll_eq_runL] at h12
                                              exact runL_agree_notin (fun st _ _ hs' u hu => Stmt.exec_keeps st hs' u hu)
                                                ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1))
                                                (fun st hst v hv => hnb_list st (by simp only [List.mem_append] at hst ⊢; exact Or.inl hst) v hv)
                                                h12
                                            have hce_j : pair.c.eval Crypto.prims sj_st.env = some 0 := by
                                              rw [Expr.eval_congr_vars Crypto.prims pair.c (fun v hv => hag_mid v (by simp [hv])), hce]
                                            obtain ⟨gv, hgjv, hgb⟩ := isNot_guard_bool hDj hgj (b := false) hce_j
                                            have hbn_j : (Expr.phash pair.h pair.al pair.bs).eval Crypto.prims sj_st.env = none := by
                                              rw [Expr.eval_congr_vars Crypto.prims (.phash pair.h pair.al pair.bs)
                                                (fun v hv => hag_mid v (by simp only [Expr.vars, List.mem_append] at hv ⊢; exact Or.inr hv)), hbn]
                                            have hsj_none := (classifyGuarded_orig_none_active sj hkj hphj' Crypto.prims sj_st.env hgjv hgb hbn_j
                                              (fun v hv => hnb_list sj (by simp) v (by simp [hv]))).1 sj_st rfl
                                            simp [execAll, Option.bind_eq_bind, hsj_none]
                                | some db =>
                                    rw [eval_phash] at hbn
                                    obtain ⟨ys, hys, hd_b⟩ := Option.bind_eq_some_iff.mp hbn
                                    obtain ⟨xs, hxs⟩ := branchSlots_evalList_symm hfi hbt hys
                                    have hagree : SlotsAgree pair.al xs ys :=
                                      branch_slotsAgree_neg hDi hfi hGZi hbt hce hxs hys (h := pair.h) (by simp [hd_b])
                                    have hxs_ok : (phashOf Crypto.prims pair.h pair.al xs).isSome = true := by
                                      rw [phashOf_isSome_transfer hagree pair.h, hd_b]; rfl
                                    have hag_env : ∀ (st : Stmt),
                                        st ∈ [si] ++ ((stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) ++ [sj] →
                                        ∀ (sA env' : Env), (∀ v ∈ pair.c.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs, sA v = si_st.env v) →
                                        (∀ u, u ∉ st.binds → env' u = sA u) →
                                        ∀ v ∈ pair.c.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs, env' v = si_st.env v := by
                                      intro st hst sA env' hsA hu v hv
                                      exact (hu v (hnb_list st hst v hv)).trans (hsA v hv)
                                    have hsi_eq : (rwGuardedStmt (Expr.phash pair.h pair.al pair.as)
                                        (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)) si).exec Crypto.prims si_st =
                                        si.exec Crypto.prims si_st := by
                                      refine classifyGuarded_exec_congr si hki si_st (hgi_eq.trans hce) asBool_zero ?_
                                      intro env' hu
                                      have henv := hag_env si (by simp) si_st.env env' (fun _ _ => rfl) hu
                                      constructor
                                      · intro hf; cases hf
                                      · intro _
                                        have hnew' : (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)).eval Crypto.prims env' = some db := by
                                          rw [Expr.eval_congr_vars Crypto.prims (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs))
                                            (fun v hv => by
                                              simp only [Expr.vars] at hv
                                              rcases zipSel_varsList pair.c pair.as pair.bs v hv with h | h | h <;> exact henv v (by simp [h]))]
                                          rw [hnew_si, eval_phash, hys, Option.bind_some, hd_b]
                                        have hold' : (Expr.phash pair.h pair.al pair.as).eval Crypto.prims env' =
                                            phashOf Crypto.prims pair.h pair.al xs := by
                                          rw [Expr.eval_congr_vars Crypto.prims (.phash pair.h pair.al pair.as)
                                            (fun v hv => henv v (by simp only [Expr.vars, List.mem_append] at hv ⊢; exact Or.inl (Or.inr hv)))]
                                          rw [eval_phash, hxs, Option.bind_some]
                                        rw [hnew', hold', hxs_ok]; rfl
                                    simp only [execAll_append, execAll, Option.bind_eq_bind, hsi_eq]
                                    cases hsi_r : si.exec Crypto.prims si_st with
                                    | none => simp
                                    | some s1 =>
                                        simp only [Option.bind_some, execAll_append]
                                        cases hmid : execAll Crypto.prims ((stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) s1 with
                                        | none => simp
                                        | some sj_st =>
                                            simp only [Option.bind_some]
                                            have hpre_j : execAll Crypto.prims (stmts.take pair.j) s = some sj_st := by
                                              rw [htake_j, show stmts.take pair.i ++ [si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1) =
                                                  stmts.take pair.i ++ ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) by simp [List.append_assoc]]
                                              rw [execAll_append, hpre, Option.bind_some, execAll_append]
                                              simp [execAll, hsi_r, hmid]
                                            obtain ⟨hDj, _, _⟩ := stateAt_execAll [] f0 [] pair.j stmts hsj
                                              (Defs.valid_nil _ _) hf0 (GuardZero.valid_nil _ _) hpre_j
                                            have hag_mid : ∀ v ∈ pair.c.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs,
                                                sj_st.env v = si_st.env v := by
                                              have h12 : execAll Crypto.prims ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) si_st = some sj_st := by
                                                simp [execAll, hsi_r, hmid]
                                              rw [execAll_eq_runL] at h12
                                              exact runL_agree_notin (fun st _ _ hs' u hu => Stmt.exec_keeps st hs' u hu)
                                                ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1))
                                                (fun st hst v hv => hnb_list st (by simp only [List.mem_append] at hst ⊢; exact Or.inl hst) v hv)
                                                h12
                                            have hce_j : pair.c.eval Crypto.prims sj_st.env = some 0 := by
                                              rw [Expr.eval_congr_vars Crypto.prims pair.c (fun v hv => hag_mid v (by simp [hv])), hce]
                                            obtain ⟨gv, hgjv, hgb⟩ := isNot_guard_bool hDj hgj (b := false) hce_j
                                            have hsj_eq : (rwGuardedStmt (Expr.phash pair.h pair.al pair.bs)
                                                (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)) sj).exec Crypto.prims sj_st =
                                                sj.exec Crypto.prims sj_st := by
                                              refine classifyGuarded_exec_congr sj hkj sj_st hgjv hgb ?_
                                              intro env' hu
                                              have henv := hag_env sj (by simp) sj_st.env env' hag_mid hu
                                              constructor
                                              · intro _
                                                have hnew' : (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)).eval Crypto.prims env' = some db := by
                                                  rw [Expr.eval_congr_vars Crypto.prims (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs))
                                                    (fun v hv => by
                                                      simp only [Expr.vars] at hv
                                                      rcases zipSel_varsList pair.c pair.as pair.bs v hv with h | h | h <;> exact henv v (by simp [h]))]
                                                  rw [hnew_si, eval_phash, hys, Option.bind_some, hd_b]
                                                have hold' : (Expr.phash pair.h pair.al pair.bs).eval Crypto.prims env' = some db := by
                                                  rw [Expr.eval_congr_vars Crypto.prims (.phash pair.h pair.al pair.bs)
                                                    (fun v hv => henv v (by simp only [Expr.vars, List.mem_append] at hv ⊢; exact Or.inr hv))]
                                                  rw [eval_phash, hys, Option.bind_some, hd_b]
                                                rw [hnew', hold']
                                              · intro hf; cases hf
                                            simp [execAll, hsj_eq]
                              · -- c = 1: Branch 1 active, Branch 2 inactive
                                have hz_si : Expr.evalList Crypto.prims si_st.env (zipSel pair.c pair.as pair.bs) =
                                    Expr.evalList Crypto.prims si_st.env pair.as :=
                                  branch_evalList_zipSel hfi hbt hce asBool_one
                                have hnew_si : (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)).eval Crypto.prims si_st.env =
                                    (Expr.phash pair.h pair.al pair.as).eval Crypto.prims si_st.env := by
                                  rw [eval_phash, eval_phash, hz_si]
                                cases han : (Expr.phash pair.h pair.al pair.as).eval Crypto.prims si_st.env with
                                | none =>
                                    have hsi_none := (classifyGuarded_orig_none_active si hki hphi' Crypto.prims si_st.env
                                      (hgi_eq.trans hce) asBool_one han
                                      (fun v hv => hnb_list si (by simp) v (by simp [hv]))).1 si_st rfl
                                    have hsi'_none := (classifyGuarded_rw_none si hki hphi' Crypto.prims si_st.env
                                      (hgi_eq.trans hce) asBool_one (by rw [hnew_si, han])
                                      (fun v hv => hzip_vars v (by simpa [Expr.vars] using hv) si (by simp))).1 si_st rfl
                                    simp [execAll, hsi_none, hsi'_none]
                                | some da =>
                                    rw [eval_phash] at han
                                    obtain ⟨xs, hxs, hd_a⟩ := Option.bind_eq_some_iff.mp han
                                    obtain ⟨ys, hys⟩ := branchSlots_evalList hfi hbt hxs
                                    have hagree : SlotsAgree pair.al xs ys :=
                                      branch_slotsAgree_pos hDi hfi hGZi hbt hce hxs hys (h := pair.h) (by simp [hd_a])
                                    have hys_ok : (phashOf Crypto.prims pair.h pair.al ys).isSome = true := by
                                      rw [← phashOf_isSome_transfer hagree pair.h, hd_a]; rfl
                                    have hag_env : ∀ (st : Stmt),
                                        st ∈ [si] ++ ((stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) ++ [sj] →
                                        ∀ (sA env' : Env), (∀ v ∈ pair.c.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs, sA v = si_st.env v) →
                                        (∀ u, u ∉ st.binds → env' u = sA u) →
                                        ∀ v ∈ pair.c.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs, env' v = si_st.env v := by
                                      intro st hst sA env' hsA hu v hv
                                      exact (hu v (hnb_list st hst v hv)).trans (hsA v hv)
                                    have hsi_eq : (rwGuardedStmt (Expr.phash pair.h pair.al pair.as)
                                        (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)) si).exec Crypto.prims si_st =
                                        si.exec Crypto.prims si_st := by
                                      refine classifyGuarded_exec_congr si hki si_st (hgi_eq.trans hce) asBool_one ?_
                                      intro env' hu
                                      have henv := hag_env si (by simp) si_st.env env' (fun _ _ => rfl) hu
                                      constructor
                                      · intro _
                                        have hnew' : (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)).eval Crypto.prims env' = some da := by
                                          rw [Expr.eval_congr_vars Crypto.prims (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs))
                                            (fun v hv => by
                                              simp only [Expr.vars] at hv
                                              rcases zipSel_varsList pair.c pair.as pair.bs v hv with h | h | h <;> exact henv v (by simp [h]))]
                                          rw [hnew_si, eval_phash, hxs, Option.bind_some, hd_a]
                                        have hold' : (Expr.phash pair.h pair.al pair.as).eval Crypto.prims env' = some da := by
                                          rw [Expr.eval_congr_vars Crypto.prims (.phash pair.h pair.al pair.as)
                                            (fun v hv => henv v (by simp only [Expr.vars, List.mem_append] at hv ⊢; exact Or.inl (Or.inr hv)))]
                                          rw [eval_phash, hxs, Option.bind_some, hd_a]
                                        rw [hnew', hold']
                                      · intro hf; cases hf
                                    simp only [execAll_append, execAll, Option.bind_eq_bind, hsi_eq]
                                    cases hsi_r : si.exec Crypto.prims si_st with
                                    | none => simp
                                    | some s1 =>
                                        simp only [Option.bind_some, execAll_append]
                                        cases hmid : execAll Crypto.prims ((stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) s1 with
                                        | none => simp
                                        | some sj_st =>
                                            simp only [Option.bind_some]
                                            have hpre_j : execAll Crypto.prims (stmts.take pair.j) s = some sj_st := by
                                              rw [htake_j, show stmts.take pair.i ++ [si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1) =
                                                  stmts.take pair.i ++ ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) by simp [List.append_assoc]]
                                              rw [execAll_append, hpre, Option.bind_some, execAll_append]
                                              simp [execAll, hsi_r, hmid]
                                            obtain ⟨hDj, _, _⟩ := stateAt_execAll [] f0 [] pair.j stmts hsj
                                              (Defs.valid_nil _ _) hf0 (GuardZero.valid_nil _ _) hpre_j
                                            have hag_mid : ∀ v ∈ pair.c.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs,
                                                sj_st.env v = si_st.env v := by
                                              have h12 : execAll Crypto.prims ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) si_st = some sj_st := by
                                                simp [execAll, hsi_r, hmid]
                                              rw [execAll_eq_runL] at h12
                                              exact runL_agree_notin (fun st _ _ hs' u hu => Stmt.exec_keeps st hs' u hu)
                                                ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1))
                                                (fun st hst v hv => hnb_list st (by simp only [List.mem_append] at hst ⊢; exact Or.inl hst) v hv)
                                                h12
                                            have hce_j : pair.c.eval Crypto.prims sj_st.env = some 1 := by
                                              rw [Expr.eval_congr_vars Crypto.prims pair.c (fun v hv => hag_mid v (by simp [hv])), hce]
                                            obtain ⟨gv, hgjv, hgb⟩ := isNot_guard_bool hDj hgj (b := true) hce_j
                                            have hsj_eq : (rwGuardedStmt (Expr.phash pair.h pair.al pair.bs)
                                                (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)) sj).exec Crypto.prims sj_st =
                                                sj.exec Crypto.prims sj_st := by
                                              refine classifyGuarded_exec_congr sj hkj sj_st hgjv hgb ?_
                                              intro env' hu
                                              have henv := hag_env sj (by simp) sj_st.env env' hag_mid hu
                                              constructor
                                              · intro hf; cases hf
                                              · intro _
                                                have hnew' : (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)).eval Crypto.prims env' = some da := by
                                                  rw [Expr.eval_congr_vars Crypto.prims (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs))
                                                    (fun v hv => by
                                                      simp only [Expr.vars] at hv
                                                      rcases zipSel_varsList pair.c pair.as pair.bs v hv with h | h | h <;> exact henv v (by simp [h]))]
                                                  rw [hnew_si, eval_phash, hxs, Option.bind_some, hd_a]
                                                have hold' : (Expr.phash pair.h pair.al pair.bs).eval Crypto.prims env' =
                                                    phashOf Crypto.prims pair.h pair.al ys := by
                                                  rw [Expr.eval_congr_vars Crypto.prims (.phash pair.h pair.al pair.bs)
                                                    (fun v hv => henv v (by simp only [Expr.vars, List.mem_append] at hv ⊢; exact Or.inr hv))]
                                                  rw [eval_phash, hys, Option.bind_some]
                                                rw [hnew', hold', hys_ok]; rfl
                                            simp [execAll, hsj_eq]

theorem applyPair_steps {ω σ : Type} (O : Exec.Oracles ω σ)
    (f0 : Bounds.UB) (pair : BranchPair) (stmts : List Stmt) (s : Exec.State ω σ)
    (hf0 : Bounds.Holds s.env f0) :
    Exec.steps Crypto.prims O (applyPair f0 pair stmts) s = Exec.steps Crypto.prims O stmts s := by
  unfold applyPair
  cases hval : validatePair f0 pair stmts with
  | none => rfl
  | some p' =>
      obtain ⟨si', sj'⟩ := p'
      simp only [validatePair, Option.bind_eq_bind] at hval
      split at hval; · cases hval
      next hlt =>
      simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hlt
      cases hsi : stateAt [] f0 [] pair.i stmts with
      | none => simp [hsi] at hval
      | some st_i =>
          obtain ⟨Di, fi, GZi, si⟩ := st_i
          cases hsj : stateAt [] f0 [] pair.j stmts with
          | none => simp [hsi, hsj] at hval
          | some st_j =>
              obtain ⟨Dj, fj, GZj, sj⟩ := st_j
              simp only [hsi, hsj, Option.bind_some] at hval
              cases hki : classifyGuarded si with
              | none => simp [hki] at hval
              | some ki =>
                  cases hkj : classifyGuarded sj with
                  | none => simp [hki, hkj] at hval
                  | some kj =>
                      simp only [hki, hkj, Option.bind_some] at hval
                      split at hval; · cases hval
                      next hgc =>
                      split at hval; · cases hval
                      next hgj =>
                      split at hval; · cases hval
                      next hnb =>
                      split at hval; · cases hval
                      next hbt =>
                      split at hval; · cases hval
                      next hphi =>
                      split at hval; · cases hval
                      next hphj =>
                      obtain ⟨_, hpair⟩ := ite_some_none_eq_some hval
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
                      dsimp only
                      obtain ⟨hil, hdi⟩ := stateAt_split [] f0 [] pair.i stmts hsi
                      obtain ⟨hjl, hdj⟩ := stateAt_split [] f0 [] pair.j stmts hsj
                      obtain ⟨hL, hRw, hslice, htake_j⟩ :=
                        pair_split_eq pair.i pair.j stmts si _ sj _ hlt.1 hlt.2 hdi hdj
                      simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hgc hgj hnb hbt hphi hphj
                      have hphi' : (pair.h, pair.al, pair.as) ∈ ki.phashes := by simpa using hphi
                      have hphj' : (pair.h, pair.al, pair.bs) ∈ kj.phashes := by simpa using hphj
                      have hnb_list : ∀ st ∈ [si] ++ ((stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) ++ [sj],
                          ∀ v ∈ pair.c.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs, v ∉ st.binds := by
                        simp only [noBindsInRange, List.all_eq_true, Bool.not_eq_true'] at hnb
                        rw [hslice] at hnb
                        intro st hst v hv
                        have hst' := hnb st (by simpa [List.append_assoc] using hst) v hv
                        simpa using hst'
                      have hzip_vars : ∀ v ∈ Expr.varsList (zipSel pair.c pair.as pair.bs),
                          ∀ st ∈ [si] ++ ((stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) ++ [sj], v ∉ st.binds := by
                        intro v hv st hst
                        apply hnb_list st hst v
                        rcases zipSel_varsList pair.c pair.as pair.bs v hv with h | h | h <;> simp [h]
                      conv => lhs; rw [hRw]
                      conv => rhs; rw [hL]
                      simp only [List.append_assoc, steps_append]
                      cases hpre : Exec.steps Crypto.prims O (stmts.take pair.i) s with
                      | none => rfl
                      | some si_st =>
                          simp only [Option.bind_some]
                          obtain ⟨hDi, hfi, hGZi⟩ := stateAt_steps O [] f0 [] pair.i stmts hsi
                            (Defs.valid_nil _ _) hf0 (GuardZero.valid_nil _ _) hpre
                          have hgi_eq : ki.guard.eval Crypto.prims si_st.env = pair.c.eval Crypto.prims si_st.env := by
                            rw [← Defs.resolve_eval hDi ki.guard, hgc.1, Defs.resolve_eval hDi pair.c]
                          cases hce : pair.c.eval Crypto.prims si_st.env with
                          | none =>
                              have hgn := (classifyGuarded_guard_none si hki
                                (Expr.phash pair.h pair.al pair.as)
                                (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs))
                                Crypto.prims si_st.env (by rw [hgi_eq, hce])).2 O si_st rfl
                              simp [Exec.steps, hgn.1, hgn.2]
                          | some cv =>
                              rcases Bounds.isBit_spec Crypto.prims hfi hgc.2 hce with rfl | rfl
                              · -- c = 0
                                have hz_si : Expr.evalList Crypto.prims si_st.env (zipSel pair.c pair.as pair.bs) =
                                    Expr.evalList Crypto.prims si_st.env pair.bs :=
                                  branch_evalList_zipSel hfi hbt hce asBool_zero
                                have hnew_si : (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)).eval Crypto.prims si_st.env =
                                    (Expr.phash pair.h pair.al pair.bs).eval Crypto.prims si_st.env := by
                                  rw [eval_phash, eval_phash, hz_si]
                                cases hbn : (Expr.phash pair.h pair.al pair.bs).eval Crypto.prims si_st.env with
                                | none =>
                                    have hsi'_none := (classifyGuarded_rw_none si hki hphi' Crypto.prims si_st.env
                                      (hgi_eq.trans hce) asBool_zero (by rw [hnew_si, hbn])
                                      (fun v hv => hzip_vars v (by simpa [Expr.vars] using hv) si (by simp))).2 O si_st rfl
                                    simp only [steps_append, Exec.steps, Option.bind_eq_bind, hsi'_none, Option.bind_none]
                                    cases hsi_r : Exec.step Crypto.prims O si_st si with
                                    | none => simp [Option.bind_none]
                                    | some s1 =>
                                        simp only [Option.bind_some, steps_append]
                                        cases hmid : Exec.steps Crypto.prims O ((stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) s1 with
                                        | none => simp [Option.bind_none]
                                        | some sj_st =>
                                            simp only [Option.bind_some]
                                            have hpre_j : Exec.steps Crypto.prims O (stmts.take pair.j) s = some sj_st := by
                                              rw [htake_j, show stmts.take pair.i ++ [si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1) =
                                                  stmts.take pair.i ++ ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) by simp [List.append_assoc]]
                                              rw [steps_append, hpre, Option.bind_some, steps_append]
                                              simp [Exec.steps, hsi_r, hmid]
                                            obtain ⟨hDj, _, _⟩ := stateAt_steps O [] f0 [] pair.j stmts hsj
                                              (Defs.valid_nil _ _) hf0 (GuardZero.valid_nil _ _) hpre_j
                                            have hag_mid : ∀ v ∈ pair.c.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs,
                                                sj_st.env v = si_st.env v := by
                                              have h12 : Exec.steps Crypto.prims O ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) si_st = some sj_st := by
                                                simp [Exec.steps, hsi_r, hmid]
                                              rw [steps_eq_runL] at h12
                                              exact runL_agree_notin (fun st _ _ hs' u hu => Stmt.step_keeps st hs' u hu)
                                                ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1))
                                                (fun st hst v hv => hnb_list st (by simp only [List.mem_append] at hst ⊢; exact Or.inl hst) v hv)
                                                h12
                                            have hce_j : pair.c.eval Crypto.prims sj_st.env = some 0 := by
                                              rw [Expr.eval_congr_vars Crypto.prims pair.c (fun v hv => hag_mid v (by simp [hv])), hce]
                                            obtain ⟨gv, hgjv, hgb⟩ := isNot_guard_bool hDj hgj (b := false) hce_j
                                            have hbn_j : (Expr.phash pair.h pair.al pair.bs).eval Crypto.prims sj_st.env = none := by
                                              rw [Expr.eval_congr_vars Crypto.prims (.phash pair.h pair.al pair.bs)
                                                (fun v hv => hag_mid v (by simp only [Expr.vars, List.mem_append] at hv ⊢; exact Or.inr hv)), hbn]
                                            have hsj_none := (classifyGuarded_orig_none_active sj hkj hphj' Crypto.prims sj_st.env hgjv hgb hbn_j
                                              (fun v hv => hnb_list sj (by simp) v (by simp [hv]))).2 O sj_st rfl
                                            simp [Exec.steps, Option.bind_eq_bind, hsj_none]
                                | some db =>
                                    rw [eval_phash] at hbn
                                    obtain ⟨ys, hys, hd_b⟩ := Option.bind_eq_some_iff.mp hbn
                                    obtain ⟨xs, hxs⟩ := branchSlots_evalList_symm hfi hbt hys
                                    have hagree : SlotsAgree pair.al xs ys :=
                                      branch_slotsAgree_neg hDi hfi hGZi hbt hce hxs hys (h := pair.h) (by simp [hd_b])
                                    have hxs_ok : (phashOf Crypto.prims pair.h pair.al xs).isSome = true := by
                                      rw [phashOf_isSome_transfer hagree pair.h, hd_b]; rfl
                                    have hag_env : ∀ (st : Stmt),
                                        st ∈ [si] ++ ((stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) ++ [sj] →
                                        ∀ (sA env' : Env), (∀ v ∈ pair.c.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs, sA v = si_st.env v) →
                                        (∀ u, u ∉ st.binds → env' u = sA u) →
                                        ∀ v ∈ pair.c.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs, env' v = si_st.env v := by
                                      intro st hst sA env' hsA hu v hv
                                      exact (hu v (hnb_list st hst v hv)).trans (hsA v hv)
                                    have hsi_eq : Exec.step Crypto.prims O si_st (rwGuardedStmt (Expr.phash pair.h pair.al pair.as)
                                        (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)) si) =
                                        Exec.step Crypto.prims O si_st si := by
                                      refine classifyGuarded_step_congr O si hki si_st (hgi_eq.trans hce) asBool_zero ?_
                                      intro env' hu
                                      have henv := hag_env si (by simp) si_st.env env' (fun _ _ => rfl) hu
                                      constructor
                                      · intro hf; cases hf
                                      · intro _
                                        have hnew' : (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)).eval Crypto.prims env' = some db := by
                                          rw [Expr.eval_congr_vars Crypto.prims (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs))
                                            (fun v hv => by
                                              simp only [Expr.vars] at hv
                                              rcases zipSel_varsList pair.c pair.as pair.bs v hv with h | h | h <;> exact henv v (by simp [h]))]
                                          rw [hnew_si, eval_phash, hys, Option.bind_some, hd_b]
                                        have hold' : (Expr.phash pair.h pair.al pair.as).eval Crypto.prims env' =
                                            phashOf Crypto.prims pair.h pair.al xs := by
                                          rw [Expr.eval_congr_vars Crypto.prims (.phash pair.h pair.al pair.as)
                                            (fun v hv => henv v (by simp only [Expr.vars, List.mem_append] at hv ⊢; exact Or.inl (Or.inr hv)))]
                                          rw [eval_phash, hxs, Option.bind_some]
                                        rw [hnew', hold', hxs_ok]; rfl
                                    simp only [steps_append, Exec.steps, Option.bind_eq_bind, hsi_eq]
                                    cases hsi_r : Exec.step Crypto.prims O si_st si with
                                    | none => simp
                                    | some s1 =>
                                        simp only [Option.bind_some, steps_append]
                                        cases hmid : Exec.steps Crypto.prims O ((stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) s1 with
                                        | none => simp
                                        | some sj_st =>
                                            simp only [Option.bind_some]
                                            have hpre_j : Exec.steps Crypto.prims O (stmts.take pair.j) s = some sj_st := by
                                              rw [htake_j, show stmts.take pair.i ++ [si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1) =
                                                  stmts.take pair.i ++ ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) by simp [List.append_assoc]]
                                              rw [steps_append, hpre, Option.bind_some, steps_append]
                                              simp [Exec.steps, hsi_r, hmid]
                                            obtain ⟨hDj, _, _⟩ := stateAt_steps O [] f0 [] pair.j stmts hsj
                                              (Defs.valid_nil _ _) hf0 (GuardZero.valid_nil _ _) hpre_j
                                            have hag_mid : ∀ v ∈ pair.c.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs,
                                                sj_st.env v = si_st.env v := by
                                              have h12 : Exec.steps Crypto.prims O ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) si_st = some sj_st := by
                                                simp [Exec.steps, hsi_r, hmid]
                                              rw [steps_eq_runL] at h12
                                              exact runL_agree_notin (fun st _ _ hs' u hu => Stmt.step_keeps st hs' u hu)
                                                ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1))
                                                (fun st hst v hv => hnb_list st (by simp only [List.mem_append] at hst ⊢; exact Or.inl hst) v hv)
                                                h12
                                            have hce_j : pair.c.eval Crypto.prims sj_st.env = some 0 := by
                                              rw [Expr.eval_congr_vars Crypto.prims pair.c (fun v hv => hag_mid v (by simp [hv])), hce]
                                            obtain ⟨gv, hgjv, hgb⟩ := isNot_guard_bool hDj hgj (b := false) hce_j
                                            have hsj_eq : Exec.step Crypto.prims O sj_st (rwGuardedStmt (Expr.phash pair.h pair.al pair.bs)
                                                (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)) sj) =
                                                Exec.step Crypto.prims O sj_st sj := by
                                              refine classifyGuarded_step_congr O sj hkj sj_st hgjv hgb ?_
                                              intro env' hu
                                              have henv := hag_env sj (by simp) sj_st.env env' hag_mid hu
                                              constructor
                                              · intro _
                                                have hnew' : (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)).eval Crypto.prims env' = some db := by
                                                  rw [Expr.eval_congr_vars Crypto.prims (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs))
                                                    (fun v hv => by
                                                      simp only [Expr.vars] at hv
                                                      rcases zipSel_varsList pair.c pair.as pair.bs v hv with h | h | h <;> exact henv v (by simp [h]))]
                                                  rw [hnew_si, eval_phash, hys, Option.bind_some, hd_b]
                                                have hold' : (Expr.phash pair.h pair.al pair.bs).eval Crypto.prims env' = some db := by
                                                  rw [Expr.eval_congr_vars Crypto.prims (.phash pair.h pair.al pair.bs)
                                                    (fun v hv => henv v (by simp only [Expr.vars, List.mem_append] at hv ⊢; exact Or.inr hv))]
                                                  rw [eval_phash, hys, Option.bind_some, hd_b]
                                                rw [hnew', hold']
                                              · intro hf; cases hf
                                            simp [Exec.steps, hsj_eq]
                              · -- c = 1
                                have hz_si : Expr.evalList Crypto.prims si_st.env (zipSel pair.c pair.as pair.bs) =
                                    Expr.evalList Crypto.prims si_st.env pair.as :=
                                  branch_evalList_zipSel hfi hbt hce asBool_one
                                have hnew_si : (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)).eval Crypto.prims si_st.env =
                                    (Expr.phash pair.h pair.al pair.as).eval Crypto.prims si_st.env := by
                                  rw [eval_phash, eval_phash, hz_si]
                                cases han : (Expr.phash pair.h pair.al pair.as).eval Crypto.prims si_st.env with
                                | none =>
                                    have hsi_none := (classifyGuarded_orig_none_active si hki hphi' Crypto.prims si_st.env
                                      (hgi_eq.trans hce) asBool_one han
                                      (fun v hv => hnb_list si (by simp) v (by simp [hv]))).2 O si_st rfl
                                    have hsi'_none := (classifyGuarded_rw_none si hki hphi' Crypto.prims si_st.env
                                      (hgi_eq.trans hce) asBool_one (by rw [hnew_si, han])
                                      (fun v hv => hzip_vars v (by simpa [Expr.vars] using hv) si (by simp))).2 O si_st rfl
                                    simp [Exec.steps, hsi_none, hsi'_none]
                                | some da =>
                                    rw [eval_phash] at han
                                    obtain ⟨xs, hxs, hd_a⟩ := Option.bind_eq_some_iff.mp han
                                    obtain ⟨ys, hys⟩ := branchSlots_evalList hfi hbt hxs
                                    have hagree : SlotsAgree pair.al xs ys :=
                                      branch_slotsAgree_pos hDi hfi hGZi hbt hce hxs hys (h := pair.h) (by simp [hd_a])
                                    have hys_ok : (phashOf Crypto.prims pair.h pair.al ys).isSome = true := by
                                      rw [← phashOf_isSome_transfer hagree pair.h, hd_a]; rfl
                                    have hag_env : ∀ (st : Stmt),
                                        st ∈ [si] ++ ((stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) ++ [sj] →
                                        ∀ (sA env' : Env), (∀ v ∈ pair.c.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs, sA v = si_st.env v) →
                                        (∀ u, u ∉ st.binds → env' u = sA u) →
                                        ∀ v ∈ pair.c.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs, env' v = si_st.env v := by
                                      intro st hst sA env' hsA hu v hv
                                      exact (hu v (hnb_list st hst v hv)).trans (hsA v hv)
                                    have hsi_eq : Exec.step Crypto.prims O si_st (rwGuardedStmt (Expr.phash pair.h pair.al pair.as)
                                        (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)) si) =
                                        Exec.step Crypto.prims O si_st si := by
                                      refine classifyGuarded_step_congr O si hki si_st (hgi_eq.trans hce) asBool_one ?_
                                      intro env' hu
                                      have henv := hag_env si (by simp) si_st.env env' (fun _ _ => rfl) hu
                                      constructor
                                      · intro _
                                        have hnew' : (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)).eval Crypto.prims env' = some da := by
                                          rw [Expr.eval_congr_vars Crypto.prims (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs))
                                            (fun v hv => by
                                              simp only [Expr.vars] at hv
                                              rcases zipSel_varsList pair.c pair.as pair.bs v hv with h | h | h <;> exact henv v (by simp [h]))]
                                          rw [hnew_si, eval_phash, hxs, Option.bind_some, hd_a]
                                        have hold' : (Expr.phash pair.h pair.al pair.as).eval Crypto.prims env' = some da := by
                                          rw [Expr.eval_congr_vars Crypto.prims (.phash pair.h pair.al pair.as)
                                            (fun v hv => henv v (by simp only [Expr.vars, List.mem_append] at hv ⊢; exact Or.inl (Or.inr hv)))]
                                          rw [eval_phash, hxs, Option.bind_some, hd_a]
                                        rw [hnew', hold']
                                      · intro hf; cases hf
                                    simp only [steps_append, Exec.steps, Option.bind_eq_bind, hsi_eq]
                                    cases hsi_r : Exec.step Crypto.prims O si_st si with
                                    | none => simp
                                    | some s1 =>
                                        simp only [Option.bind_some, steps_append]
                                        cases hmid : Exec.steps Crypto.prims O ((stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) s1 with
                                        | none => simp
                                        | some sj_st =>
                                            simp only [Option.bind_some]
                                            have hpre_j : Exec.steps Crypto.prims O (stmts.take pair.j) s = some sj_st := by
                                              rw [htake_j, show stmts.take pair.i ++ [si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1) =
                                                  stmts.take pair.i ++ ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) by simp [List.append_assoc]]
                                              rw [steps_append, hpre, Option.bind_some, steps_append]
                                              simp [Exec.steps, hsi_r, hmid]
                                            obtain ⟨hDj, _, _⟩ := stateAt_steps O [] f0 [] pair.j stmts hsj
                                              (Defs.valid_nil _ _) hf0 (GuardZero.valid_nil _ _) hpre_j
                                            have hag_mid : ∀ v ∈ pair.c.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs,
                                                sj_st.env v = si_st.env v := by
                                              have h12 : Exec.steps Crypto.prims O ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) si_st = some sj_st := by
                                                simp [Exec.steps, hsi_r, hmid]
                                              rw [steps_eq_runL] at h12
                                              exact runL_agree_notin (fun st _ _ hs' u hu => Stmt.step_keeps st hs' u hu)
                                                ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1))
                                                (fun st hst v hv => hnb_list st (by simp only [List.mem_append] at hst ⊢; exact Or.inl hst) v hv)
                                                h12
                                            have hce_j : pair.c.eval Crypto.prims sj_st.env = some 1 := by
                                              rw [Expr.eval_congr_vars Crypto.prims pair.c (fun v hv => hag_mid v (by simp [hv])), hce]
                                            obtain ⟨gv, hgjv, hgb⟩ := isNot_guard_bool hDj hgj (b := true) hce_j
                                            have hsj_eq : Exec.step Crypto.prims O sj_st (rwGuardedStmt (Expr.phash pair.h pair.al pair.bs)
                                                (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)) sj) =
                                                Exec.step Crypto.prims O sj_st sj := by
                                              refine classifyGuarded_step_congr O sj hkj sj_st hgjv hgb ?_
                                              intro env' hu
                                              have henv := hag_env sj (by simp) sj_st.env env' hag_mid hu
                                              constructor
                                              · intro hf; cases hf
                                              · intro _
                                                have hnew' : (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)).eval Crypto.prims env' = some da := by
                                                  rw [Expr.eval_congr_vars Crypto.prims (Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs))
                                                    (fun v hv => by
                                                      simp only [Expr.vars] at hv
                                                      rcases zipSel_varsList pair.c pair.as pair.bs v hv with h | h | h <;> exact henv v (by simp [h]))]
                                                  rw [hnew_si, eval_phash, hxs, Option.bind_some, hd_a]
                                                have hold' : (Expr.phash pair.h pair.al pair.bs).eval Crypto.prims env' =
                                                    phashOf Crypto.prims pair.h pair.al ys := by
                                                  rw [Expr.eval_congr_vars Crypto.prims (.phash pair.h pair.al pair.bs)
                                                    (fun v hv => henv v (by simp only [Expr.vars, List.mem_append] at hv ⊢; exact Or.inr hv))]
                                                  rw [eval_phash, hys, Option.bind_some]
                                                rw [hnew', hold', hys_ok]; rfl
                                            simp [Exec.steps, hsj_eq]

private theorem applyPair_ledgerProblem (f0 : Bounds.UB) (pair : BranchPair) (stmts : List Stmt)
    (h : ∀ s ∈ stmts, s.ledgerProblem = none) :
    ∀ s ∈ applyPair f0 pair stmts, s.ledgerProblem = none := by
  unfold applyPair
  cases hval : validatePair f0 pair stmts with
  | none => exact h
  | some p' =>
      obtain ⟨si', sj'⟩ := p'
      simp only [validatePair, Option.bind_eq_bind] at hval
      split at hval; · cases hval
      next hlt =>
      simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hlt
      cases hsi : stateAt [] f0 [] pair.i stmts with
      | none => simp [hsi] at hval
      | some st_i =>
          obtain ⟨Di, fi, GZi, si⟩ := st_i
          cases hsj : stateAt [] f0 [] pair.j stmts with
          | none => simp [hsi, hsj] at hval
          | some st_j =>
              obtain ⟨Dj, fj, GZj, sj⟩ := st_j
              simp only [hsi, hsj, Option.bind_some] at hval
              cases hki : classifyGuarded si with
              | none => simp [hki] at hval
              | some ki =>
                  cases hkj : classifyGuarded sj with
                  | none => simp [hki, hkj] at hval
                  | some kj =>
                      simp only [hki, hkj, Option.bind_some] at hval
                      split at hval; · cases hval
                      split at hval; · cases hval
                      split at hval; · cases hval
                      split at hval; · cases hval
                      split at hval; · cases hval
                      split at hval; · cases hval
                      obtain ⟨hok, hpair⟩ := ite_some_none_eq_some hval
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
                      dsimp only
                      obtain ⟨_, hdi⟩ := stateAt_split [] f0 [] pair.i stmts hsi
                      obtain ⟨_, hdj⟩ := stateAt_split [] f0 [] pair.j stmts hsj
                      obtain ⟨hL, hRw, _, _⟩ := pair_split_eq pair.i pair.j stmts si _ sj _ hlt.1 hlt.2 hdi hdj
                      rw [hRw]
                      simp only [Bool.and_eq_true] at hok
                      have ok_prob : ∀ st : Stmt, st.ledgerProblem.isNone = true →
                          st.ledgerProblem = none := fun _ => Option.isNone_iff_eq_none.mp
                      intro s hs
                      simp only [List.mem_append, List.mem_singleton] at hs
                      rcases hs with (((hp | rfl) | hm) | rfl) | hq
                      · exact h s (by rw [hL]; simp [hp])
                      · exact ok_prob _ hok.1
                      · exact h s (by rw [hL]; simp [hm])
                      · exact ok_prob _ hok.2
                      · exact h s (by rw [hL]; simp [hq])

private theorem foldl_applyPair_exec (f0 : Bounds.UB) : ∀ (ps : List BranchPair) (stmts : List Stmt)
    (s : RunState), Bounds.Holds s.env f0 →
    execAll Crypto.prims (ps.foldl (fun acc p => applyPair f0 p acc) stmts) s = execAll Crypto.prims stmts s
  | [], _, _, _ => rfl
  | p :: ps, stmts, s, hf0 => by
      simp only [List.foldl_cons]
      rw [foldl_applyPair_exec f0 ps _ s hf0, applyPair_exec f0 _ _ _ hf0]

private theorem foldl_applyPair_steps {ω σ : Type} (O : Exec.Oracles ω σ) (f0 : Bounds.UB) :
    ∀ (ps : List BranchPair) (stmts : List Stmt) (s : Exec.State ω σ), Bounds.Holds s.env f0 →
    Exec.steps Crypto.prims O (ps.foldl (fun acc p => applyPair f0 p acc) stmts) s =
      Exec.steps Crypto.prims O stmts s
  | [], _, _, _ => rfl
  | p :: ps, stmts, s, hf0 => by
      simp only [List.foldl_cons]
      rw [foldl_applyPair_steps O f0 ps _ s hf0, applyPair_steps O f0 _ _ _ hf0]

private theorem foldl_applyPair_ledgerProblem (f0 : Bounds.UB) : ∀ (ps : List BranchPair) (stmts : List Stmt),
    (∀ s ∈ stmts, s.ledgerProblem = none) →
    ∀ s ∈ ps.foldl (fun acc p => applyPair f0 p acc) stmts, s.ledgerProblem = none
  | [], _, h => h
  | p :: ps, stmts, h => by
      simp only [List.foldl_cons]
      exact foldl_applyPair_ledgerProblem f0 ps _ (applyPair_ledgerProblem f0 p stmts h)

end ShareBranchPhash

open ShareBranchPhash in
theorem Circuit.shareBranchPhash_run (c : Circuit) (inputs priv pub : List Fr) :
    Circuit.run Crypto.prims c.shareBranchPhash inputs priv pub =
      Circuit.run Crypto.prims c inputs priv pub := by
  simp only [Circuit.run, Circuit.shareBranchPhash, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs Crypto.prims (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      rw [foldl_applyPair_exec _ _ _ _
        (Bounds.init_holds Crypto.prims c.inputs [] _ inputs (Bounds.holds_nil _) hb)]

open ShareBranchPhash in
theorem Circuit.shareBranchPhash_exec {ω σ : Type} (O : Exec.Oracles ω σ)
    (c : Circuit) (inputs : List Fr) (w : ω) (l : σ) :
    Exec.run Crypto.prims O c.shareBranchPhash inputs w l =
      Exec.run Crypto.prims O c inputs w l := by
  simp only [Exec.run, Circuit.shareBranchPhash, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs Crypto.prims (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      rw [foldl_applyPair_steps O _ _ _ _
        (Bounds.init_holds Crypto.prims c.inputs [] _ inputs (Bounds.holds_nil _) hb)]

/-- `Circuit.shareBranchPhash` is sound for `Damp.Crypto.prims`. -/
theorem Circuit.shareBranchPhash_soundFor : Pass.SoundFor Crypto.prims Circuit.shareBranchPhash :=
  ⟨fun c i pr pu => by rw [Circuit.shareBranchPhash_run],
   fun O c i w l => by rw [Circuit.shareBranchPhash_exec O]⟩

open ShareBranchPhash in
/-- `Circuit.shareBranchPhash` preserves ledger statement well-formedness. -/
theorem Circuit.shareBranchPhash_ledgerProblem (c : Circuit)
    (h : ∀ s ∈ c.body.toList, s.ledgerProblem = none) :
    ∀ s ∈ c.shareBranchPhash.body.toList, s.ledgerProblem = none := by
  simpa [Circuit.shareBranchPhash] using foldl_applyPair_ledgerProblem _ _ _ h

end Damp.IR
