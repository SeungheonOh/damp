/-
Soundness of `Circuit.guardSelect` (`Damp/Optimize/GuardSelect.lean`,
`Pass.Sound`).
-/
import Damp.Optimize.GuardSelect
import Damp.Proofs.Optimize.Bounds
import Damp.Proofs.Optimize.MergeChecks
import Damp.Proofs.Optimize.BoolNorm
import Damp.Proofs.Optimize.AssertZero

namespace Damp.IR
namespace GuardSelect
open Damp.Zkir (Prims)

private theorem fr_one_ne_zero : (1 : Fr) ≠ 0 := by decide

private theorem asBool_zero : asBool 0 = some false := by simp [asBool]

private theorem asBool_one : asBool 1 = some true := by simp [asBool, fr_one_ne_zero]

private theorem bind_some_elim {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases hx : x with
  | none => simp [hx] at h
  | some a => simp only [hx, Option.bind_some] at h; exact ⟨a, rfl, h⟩

private theorem option_bind_add_isSome (oa ob : Option Fr) :
    (do let a ← oa; let b ← ob; pure (a + b)).isSome = (oa.isSome && ob.isSome) := by
  cases oa <;> cases ob <;> simp

private theorem option_bind_mul_isSome (oa ob : Option Fr) :
    (do let a ← oa; let b ← ob; pure (a * b)).isSome = (oa.isSome && ob.isSome) := by
  cases oa <;> cases ob <;> simp

private theorem option_bind_neg_isSome (o : Option Fr) :
    (do let x ← o; pure (-x)).isSome = o.isSome := by
  cases o <;> simp

private theorem option_bind_eq_isSome (oa ob : Option Fr) :
    (do let a ← oa; let b ← ob; pure (Fr.ofBool (decide (a = b)))).isSome =
      (oa.isSome && ob.isSome) := by
  cases oa <;> cases ob <;> simp

private theorem asBool_ofBool_isSome (b : Bool) : (asBool (Fr.ofBool b)).isSome = true := by
  cases b
  · simp [Fr.ofBool, asBool_zero]
  · simp [Fr.ofBool, asBool_one]

private theorem select_eval_isSome (p : Prims) (env : Env) (c y z : Expr) :
    ((Expr.select c y z).eval p env).isSome =
      (((c.eval p env).bind asBool).isSome && (y.eval p env).isSome && (z.eval p env).isSome) := by
  simp only [Option.bind_eq_bind, Expr.eval_select]
  cases hc : c.eval p env with
  | none => simp
  | some cv =>
      simp only [Option.bind_some]
      cases hy : y.eval p env <;> cases hz : z.eval p env <;> cases asBool cv <;> simp

theorem asNative_eq_some {x : Zkir.Value} {y : Fr} (h : x.asNative = some y) : x = .native y := by
  cases x <;> simp_all

/-! ## Sub-pass A: `guardSimp` -/

def GZValid (p : Prims) (GZ : GuardZero) (env : Env) : Prop :=
  ∀ w g0 p0, (w, g0, p0) ∈ GZ → ∀ vg, g0.eval p env = some vg →
    ((p0 = true ∧ vg = 0) ∨ (p0 = false ∧ vg = 1)) → env w = .native 0

private theorem asBool_some_cases {x : Fr} {act : Bool} (h : asBool x = some act) :
    (act = true ∧ x = 1) ∨ (act = false ∧ x = 0) := by
  unfold asBool at h
  split at h
  · cases h; simp [*]
  · split at h
    · cases h; simp [*]
    · cases h

private theorem checkGZ_spec (p : Prims) {D : Defs} {env : Env} {GZ : GuardZero}
    (hd : Defs.Valid p D env) (hgz : GZValid p GZ env) {g : Expr} {pos : Bool} {v : Var}
    (h : checkGZ D GZ g pos v = true) {vg : Fr} (hg : g.eval p env = some vg)
    (hinact : (pos = true ∧ vg = 0) ∨ (pos = false ∧ vg = 1)) :
    env v = .native 0 := by
  unfold checkGZ at h
  rw [List.any_eq_true] at h
  obtain ⟨⟨w, g0, p0⟩, hmem, hc⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hc
  obtain ⟨rfl, hc⟩ := hc
  have hg0 : ∃ vg0, g0.eval p env = some vg0 ∧
      ((p0 = true ∧ vg0 = 0) ∨ (p0 = false ∧ vg0 = 1)) := by
    rcases hc with ⟨hp, hres⟩ | ⟨hp, hnot⟩
    · subst hp
      have hev : g0.eval p env = g.eval p env := by
        rw [← Defs.resolve_eval hd g0, hres, Defs.resolve_eval hd g]
      exact ⟨vg, hev.trans hg, hinact⟩
    · rcases hnot with hn | hn
      · have he := isNot_eval hd hn
        rw [he]; simp only [hg, Option.bind_eq_bind, Option.bind_some, Expr.eval_select, Expr.eval_const]
        rcases hinact with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases p0 <;> simp_all [asBool_zero, Fr.ofInt_one]
        · cases p0 <;> simp_all [asBool_one, Fr.ofInt_zero]
      · have he := isNot_eval hd hn
        rw [hg] at he
        cases hg0v : g0.eval p env with
        | none => simp [hg0v] at he
        | some vg0 =>
            simp only [hg0v, Fr.ofInt_zero, Fr.ofInt_one, Option.bind_eq_bind, Option.bind_some,
                Expr.eval_select, Expr.eval_const] at he
            cases hab : asBool vg0 with
            | none => simp [hab] at he
            | some act =>
                simp only [hab, Option.bind_some, Option.pure_def, Option.some.injEq] at he
                rcases asBool_some_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp only [ite_true] at he
                  rcases hinact with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · cases p0
                    · exact ⟨1, rfl, Or.inr ⟨rfl, rfl⟩⟩
                    · simp at hp
                  · exact absurd he fr_one_ne_zero
                · simp at he
                  rcases hinact with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact absurd he fr_one_ne_zero.symm
                  · cases p0
                    · simp at hp
                    · exact ⟨0, rfl, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨vg0, hg0v, hin0⟩ := hg0
  exact hgz w g0 p0 hmem vg0 hg0v hin0

private theorem exprZeroWhen_spec (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {GZ : GuardZero}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (hgz : GZValid p GZ env)
    {g : Expr} {pos : Bool} {vg : Fr} (hg : g.eval p env = some vg)
    (hinact : (pos = true ∧ vg = 0) ∨ (pos = false ∧ vg = 1)) :
    ∀ e : Expr, exprZeroWhen D f GZ g pos e = true → e.eval p env = some 0
  | .const k, h => by
      simp only [exprZeroWhen, beq_iff_eq] at h; subst h; simp [Fr.ofInt_zero]
  | .var v, h => by
      simp only [exprZeroWhen] at h
      simp only [checkGZ_spec p hd hgz h hg hinact, Expr.eval_var, Value.asNative_native]
  | .neg x, h => by
      simp only [exprZeroWhen] at h
      have hnz : -(0 : Fr) = 0 := by decide
      simp [exprZeroWhen_spec p hd hf hgz hg hinact x h, hnz]
  | .disclose x, h => by
      simp only [exprZeroWhen] at h
      exact exprZeroWhen_spec p hd hf hgz hg hinact x h
  | .add a b, h => by
      simp only [exprZeroWhen, Bool.and_eq_true] at h
      have ha := exprZeroWhen_spec p hd hf hgz hg hinact a h.1
      have hb := exprZeroWhen_spec p hd hf hgz hg hinact b h.2
      simp [ha, hb, Fr.add_zero]
  | .mul a b, h => by
      simp only [exprZeroWhen, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨ha, htb⟩ | ⟨hb, hta⟩
      · have hea := exprZeroWhen_spec p hd hf hgz hg hinact a ha
        obtain ⟨vb, hvb⟩ := Bounds.totalB_eval p hf b htb
        simp [hea, hvb, Fr.zero_mul]
      · have heb := exprZeroWhen_spec p hd hf hgz hg hinact b hb
        obtain ⟨va, hva⟩ := Bounds.totalB_eval p hf a hta
        simp [hva, heb, Fr.mul_zero]
  | .select d t e, h => by
      simp only [exprZeroWhen] at h
      split at h
      · rename_i hc1
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hc1
        obtain ⟨⟨⟨rfl, htd⟩, htt⟩, hpol⟩ := hc1
        obtain ⟨vt, hvt⟩ := Bounds.totalB_eval p hf t htt
        have hd0 : d.eval p env = some 0 := by
          rcases hpol with ⟨hp, hdeq⟩ | ⟨hp, hnot⟩
          · rw [hp] at hinact
            rcases hinact with ⟨_, rfl⟩ | ⟨hfl, _⟩
            · rw [← Defs.resolve_eval hd d, hdeq, Defs.resolve_eval hd g, hg]
            · cases hfl
          · have hp0 : pos = false := by cases pos <;> simp_all
            subst hp0
            rcases hinact with ⟨hfl, _⟩ | ⟨_, rfl⟩
            · cases hfl
            · rcases hnot with hn | hn
              · have he := isNot_eval hd hn
                rw [he]; simp [hg, asBool_one, Fr.ofInt_zero]
              · have he := isNot_eval hd hn
                obtain ⟨vd, hvd⟩ := Bounds.totalB_eval p hf d htd
                rw [hg] at he
                simp only [hvd, Fr.ofInt_zero, Fr.ofInt_one, Option.bind_eq_bind, Option.bind_some,
                    Expr.eval_select, Expr.eval_const] at he
                cases hab : asBool vd with
                | none => simp [hab] at he
                | some act =>
                    simp only [hab, Option.bind_some, Option.pure_def, Option.some.injEq] at he
                    rcases asBool_some_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · simp at he; exact absurd he fr_one_ne_zero
                    · exact hvd
        simp [hd0, hvt, asBool_zero, Fr.ofInt_zero]
      · split at h
        · rename_i hc2
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hc2
          obtain ⟨⟨⟨rfl, htd⟩, hte⟩, hpol⟩ := hc2
          obtain ⟨ve, hve⟩ := Bounds.totalB_eval p hf e hte
          have hd1 : d.eval p env = some 1 := by
            rcases hpol with ⟨hp, hdeq⟩ | ⟨hp, hnot⟩
            · have hp0 : pos = false := by cases pos <;> simp_all
              subst hp0
              rcases hinact with ⟨hfl, _⟩ | ⟨_, rfl⟩
              · cases hfl
              · rw [← Defs.resolve_eval hd d, hdeq, Defs.resolve_eval hd g, hg]
            · have hp0 : pos = true := by cases pos <;> simp_all
              subst hp0
              rcases hinact with ⟨_, rfl⟩ | ⟨hfl, _⟩
              · rcases hnot with hn | hn
                · have he := isNot_eval hd hn
                  rw [he]; simp [hg, asBool_zero, Fr.ofInt_one]
                · have he := isNot_eval hd hn
                  obtain ⟨vd, hvd⟩ := Bounds.totalB_eval p hf d htd
                  rw [hg] at he
                  simp only [hvd, Fr.ofInt_zero, Fr.ofInt_one, Option.bind_eq_bind,
                      Option.bind_some, Expr.eval_select, Expr.eval_const] at he
                  cases hab : asBool vd with
                  | none => simp [hab] at he
                  | some act =>
                      simp only [hab, Option.bind_some, Option.pure_def, Option.some.injEq] at he
                      rcases asBool_some_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact hvd
                      · simp at he; exact absurd he fr_one_ne_zero.symm
              · cases hfl
          simp [hd1, hve, asBool_one, Fr.ofInt_zero]
        · split at h
          · rename_i hte01
            simp only [Bool.and_eq_true, beq_iff_eq] at hte01
            obtain ⟨rfl, rfl⟩ := hte01
            cases hrd : D.resolve d with
            | eq a b =>
                rw [hrd] at h
                cases a with
                | var x =>
                    cases b with
                    | const k =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at h
                        obtain ⟨rfl, hgzx⟩ := h
                        have hxv := checkGZ_spec p hd hgz hgzx hg hinact
                        have hdv : d.eval p env = some 1 := by
                          rw [← Defs.resolve_eval hd d, hrd]
                          simp [hxv, Fr.ofInt_zero, Fr.ofBool]
                        simp [hdv, asBool_one, Fr.ofInt_zero]
                    | _ => simp at h
                | const k =>
                    cases b with
                    | var x =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at h
                        obtain ⟨rfl, hgzx⟩ := h
                        have hxv := checkGZ_spec p hd hgz hgzx hg hinact
                        have hdv : d.eval p env = some 1 := by
                          rw [← Defs.resolve_eval hd d, hrd]
                          simp [hxv, Fr.ofInt_zero, Fr.ofBool]
                        simp [hdv, asBool_one, Fr.ofInt_zero]
                    | _ => simp at h
                | _ => simp at h
            | _ => rw [hrd] at h; simp at h
          · simp only [Bool.and_eq_true] at h
            obtain ⟨⟨⟨hdb, hdt⟩, htz⟩, hte⟩ := h
            obtain ⟨vd, hvd⟩ := Bounds.totalB_eval p hf d hdt
            have ht0 := exprZeroWhen_spec p hd hf hgz hg hinact t htz
            have he0 := exprZeroWhen_spec p hd hf hgz hg hinact e hte
            rcases Bounds.isBit_spec p hf hdb hvd with rfl | rfl <;>
              simp [hvd, ht0, he0, asBool_zero, asBool_one]
  | .lt _ _ _, h => by simp [exprZeroWhen] at h
  | .eq _ _, h => by simp [exprZeroWhen] at h
  | .hash _, h => by simp [exprZeroWhen] at h
  | .phash _ _ _, h => by simp [exprZeroWhen] at h
  | .divmod _ _ _, h => by simp [exprZeroWhen] at h
  | .invalid _, h => by simp [exprZeroWhen] at h

private theorem readAll_false_notin : ∀ (rs : List (Var × Option Range)) (e e' : Env) (s s' : List Fr),
    readAll false e rs s = some (e', s') →
    ∀ w, (∀ q ∈ rs, q.1 ≠ w) → e' w = e w
  | [], e, e', _, _, hr, w, _ => by
      simp [readAll] at hr
      exact congrFun hr.1.symm w
  | (v, rg) :: tl, e, e', s, s', hr, w, hw => by
      simp only [readAll, Zkir.readOne, Bool.false_eq_true, ite_false,
        Option.bind_eq_bind, Option.bind_some] at hr
      have hne : w ≠ v := fun heq => hw (v, rg) (List.mem_cons_self ..) heq.symm
      have hw' : ∀ q ∈ tl, q.1 ≠ w := fun q hq => hw q (List.mem_cons_of_mem _ hq)
      have hsub : readAll false (e.set v 0) tl s = some (e', s') := by
        cases rg with
        | none => exact hr
        | some r =>
            dsimp only at hr
            split at hr
            · exact hr
            · cases hr
      rw [readAll_false_notin tl (e.set v 0) e' s s' hsub w hw']
      simp [Env.set, hne]

private theorem readAll_false_zeros : ∀ (outs : List (Var × Option Range)) (env env' : Env)
    (st st' : List Fr), readAll false env outs st = some (env', st') →
    ∀ q ∈ outs, env' q.1 = .native 0
  | [], _, _, _, _, _, q, hq => by cases hq
  | (v, range) :: rest, env, env', st, st', h, q, hq => by
      simp only [readAll, Zkir.readOne, Bool.false_eq_true, ite_false,
        Option.bind_eq_bind, Option.bind_some] at h
      have h' : readAll false (env.set v 0) rest st = some (env', st') := by
        cases range with
        | none => exact h
        | some r =>
            dsimp only at h
            split at h
            · exact h
            · cases h
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · by_cases hv : v ∈ rest.map Prod.fst
        · obtain ⟨u, hum, rfl⟩ := List.mem_map.mp hv
          exact readAll_false_zeros rest (env.set u.1 0) env' st st' h' u hum
        · dsimp only
          rw [readAll_false_notin rest (env.set v 0) env' st st' h' v
            (fun p hp heq => hv (List.mem_map.mpr ⟨p, hp, heq⟩))]
          simp [Env.set]
      · exact readAll_false_zeros rest (env.set v 0) env' st st' h' q hq

private theorem assign_notin :
    ∀ (outs : List (Var × Option Range)) (vals : List Fr) (env env' : Env),
      Exec.assign env outs vals = some env' →
      ∀ w, (∀ q ∈ outs, q.1 ≠ w) → env' w = env w
  | [], [], _, _, h, _, _ => by simp [Exec.assign] at h; subst h; rfl
  | [], _ :: _, _, _, h, _, _ => by simp [Exec.assign] at h
  | _ :: _, [], _, _, h, _, _ => by simp [Exec.assign] at h
  | (v, r) :: outs, x :: xs, env, env', h, w, hw => by
      have hne : w ≠ v := fun heq => hw (v, r) (List.mem_cons_self ..) heq.symm
      have hw' : ∀ q ∈ outs, q.1 ≠ w := fun q hq => hw q (List.mem_cons_of_mem _ hq)
      simp only [Exec.assign] at h
      cases r with
      | none => rw [assign_notin outs xs (env.set v x) env' h w hw']; simp [Env.set, hne]
      | some rg =>
          simp only at h
          split at h
          · rw [assign_notin outs xs (env.set v x) env' h w hw']; simp [Env.set, hne]
          · cases h

private theorem assign_zeros_mem :
    ∀ {rs : List Var} {env env' : Env},
      Exec.assign env (rs.map (·, none)) (rs.map fun _ => 0) = some env' →
      ∀ w ∈ rs, env' w = .native 0
  | [], _, _, _, w, hw => by cases hw
  | r :: rs, env, env', h, w, hw => by
      simp only [List.map_cons, Exec.assign] at h
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · by_cases hwr : w ∈ rs
        · exact assign_zeros_mem h w hwr
        · rw [assign_notin (rs.map (·, none)) (rs.map fun _ => 0) (env.set w 0) env' h w]
          · simp [Env.set]
          · intro q hq heq
            simp only [List.mem_map] at hq
            obtain ⟨u, hu, rfl⟩ := hq
            exact hwr (heq ▸ hu)
      · exact assign_zeros_mem h w hw

private theorem assign_outs_zeros_mem :
    ∀ {outs : List (Var × Option Range)} {env env' : Env},
      Exec.assign env outs (outs.map fun _ => 0) = some env' →
      ∀ w ∈ outs.map Prod.fst, env' w = .native 0
  | [], _, _, _, w, hw => by cases hw
  | (v, r) :: outs, env, env', h, w, hw => by
      simp only [List.map_cons, List.mem_cons] at hw
      have hsub : Exec.assign (env.set v 0) outs (outs.map fun _ => 0) = some env' := by
        simp only [List.map_cons, Exec.assign] at h
        cases r with
        | none => exact h
        | some rg =>
            simp only at h
            split at h
            · exact h
            · cases h
      rcases hw with rfl | hw
      · by_cases hwv : w ∈ outs.map Prod.fst
        · exact assign_outs_zeros_mem hsub w hwv
        · rw [assign_notin outs (outs.map fun _ => 0) (env.set w 0) env' hsub w]
          · simp [Env.set]
          · intro q hq heq
            exact hwv (List.mem_map.mpr ⟨q, hq, heq⟩)
      · exact assign_outs_zeros_mem hsub w hw

private theorem eval_congr_vars (p : Prims) {e1 e2 : Env} :
    ∀ ex : Expr, (∀ v ∈ ex.vars, e1 v = e2 v) → ex.eval p e1 = ex.eval p e2 := by
  intro ex h; exact Expr.eval_congr_vars p ex h

private theorem gzAfter_kept {p : Prims} {GZ : GuardZero} {s : Stmt} {env env' : Env}
    (hgz : GZValid p GZ env)
    (hk : ∀ u, u ∉ s.binds → env' u = env u) :
    GZValid p (GZ.filter fun (w, g, _) => !s.binds.contains w && g.vars.all (!s.binds.contains ·)) env' := by
  intro w g0 p0 hm vg hg0 hinact
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨hm, hwb, hgb⟩ := hm
  have hw_nb : w ∉ s.binds := by simpa using hwb
  have hg_nb : ∀ u ∈ g0.vars, u ∉ s.binds := fun u hu => by
    have := List.all_eq_true.mp hgb u hu; simpa using this
  have hg0' : g0.eval p env = some vg :=
    (Expr.eval_congr_vars p g0 (fun u hu => (hk u (hg_nb u hu)).symm)).trans hg0
  exact (hk w hw_nb).trans (hgz w g0 p0 hm vg hg0' hinact)

private theorem gzInherit_valid {p : Prims} {D : Defs} {GZ : GuardZero} {env env' : Env}
    {v : Var} {c : Expr}
    (hd : Defs.Valid p D env) (hgz : GZValid p GZ env)
    (hk : ∀ u, u ≠ v → env' u = env u)
    (hb : (Expr.select c (.const 0) (.const 1)).eval p env = (Expr.var v).eval p env') :
    GZValid p (gzInherit D (GZ.filter fun (w, g, _) =>
      !([v].contains w) && g.vars.all (fun u => !([v].contains u))) v c) env' := by
  intro w g0 p0 hm vg hg0 hinact
  unfold gzInherit at hm
  have hm_eq : ∀ x : Var,
      D.resolve c = .eq (.var x) (.const 0) ∨ D.resolve c = .eq (.const 0) (.var x) →
      (w, g0, p0) ∈ ((GZ.filter fun (w, g, _) => !([v].contains w) && g.vars.all (fun u => !([v].contains u))).filterMap
        fun (w', g0', p0') => if w' == x && !g0'.vars.contains v then some (v, g0', p0') else none) →
      env' w = .native 0 := by
    intro x hceq hfm
    rw [List.mem_filterMap] at hfm
    obtain ⟨⟨w', g0', p0'⟩, hkept, hopt⟩ := hfm
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hkept
    dsimp only at hopt
    split at hopt
    · rename_i hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at hopt
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
      obtain ⟨hwx, hg0_nv⟩ := hcond
      obtain ⟨rfl, hg0eq, hp0eq⟩ := hopt
      subst hg0eq; subst hp0eq
      have hg0_pre : g0'.eval p env = some vg :=
        (Expr.eval_congr_vars p g0' (fun u hu => (hk u (fun heq => by subst heq; simp_all)).symm)).trans hg0
      have hx0 : env x = .native 0 := hwx ▸ hgz w' g0' p0' hkept.1 vg hg0_pre hinact
      have hdv : c.eval p env = some 1 := by
        rw [← Defs.resolve_eval hd c]
        rcases hceq with hc1 | hc2
        · rw [hc1]; simp [hx0, Fr.ofInt_zero, Fr.ofBool]
        · rw [hc2]; simp [hx0, Fr.ofInt_zero, Fr.ofBool]
      simp [hdv, asBool_one, Fr.ofInt_zero] at hb
      exact asNative_eq_some hb.symm
    · cases hopt
  cases hrd : D.resolve c with
  | eq a b =>
      rw [hrd] at hm
      cases a <;> cases b <;> try (simp at hm; done)
      · rename_i x k
        by_cases hk0 : (k == 0) = true
        · have hk0' : k = 0 := by simpa using hk0
          subst hk0'
          simp only [beq_self_eq_true, ite_true] at hm
          exact hm_eq x (Or.inl hrd) hm
        · simp [hk0] at hm
      · rename_i k x
        by_cases hk0 : (k == 0) = true
        · have hk0' : k = 0 := by simpa using hk0
          subst hk0'
          simp only [beq_self_eq_true, ite_true] at hm
          exact hm_eq x (Or.inr hrd) hm
        · simp [hk0] at hm
  | _ => rw [hrd] at hm; simp at hm

private theorem bind_exec_isSome {p : Prims} {s s' : RunState} {v : Var} {hint : String} {e : Expr}
    (h : (Stmt.bind v hint e).exec p s = some s') : (e.eval p s.env).isSome := by
  simp only [Stmt.exec, Option.bind_eq_bind] at h
  cases he : e.eval p s.env <;> simp_all

private theorem bind_step_isSome {ω σ : Type} {p : Prims} {O : Exec.Oracles ω σ} {s s' : Exec.State ω σ}
    {v : Var} {hint : String} {e : Expr}
    (h : Exec.step p O s (.bind v hint e) = some s') : (e.eval p s.env).isSome := by
  simp only [Exec.step, Option.bind_eq_bind] at h
  cases he : e.eval p s.env <;> simp_all

private theorem gzAfter_bind {p : Prims} {D : Defs} {GZ : GuardZero} {env env' : Env}
    {v : Var} {hnt : String} {e : Expr}
    (hd : Defs.Valid p D env) (hgz : GZValid p GZ env)
    (hk : ∀ u, u ∉ Stmt.binds (.bind v hnt e) → env' u = env u)
    (hb : e.eval p env = (Expr.var v).eval p env') (hs : (e.eval p env).isSome) :
    GZValid p (gzAfter D GZ (.bind v hnt e)) env' := by
  have hk_kept := gzAfter_kept (GZ := GZ) (s := .bind v hnt e) hgz hk
  intro w g0 p0 hm vg hg0 hinact
  unfold gzAfter at hm
  dsimp only at hm
  rw [List.mem_append] at hm
  rcases hm with hadd | hkept
  · cases he : e with
    | select c a b =>
        rw [he] at hadd hb hs
        rw [List.mem_append] at hadd
        rcases hadd with hinh | hbase
        · split at hinh
          · rename_i hab
            simp only [Bool.and_eq_true, beq_iff_eq] at hab
            obtain ⟨rfl, rfl⟩ := hab
            have hk' : ∀ u, u ≠ v → env' u = env u := fun u hu =>
              hk u (fun hm => hu (by simpa [Stmt.binds] using hm))
            have hinv := gzInherit_valid hd hgz hk' hb
            exact hinv w g0 p0 (by simpa [Stmt.binds] using hinh) vg hg0 hinact
          · cases hinh
        · split at hbase
          · rename_i hcv
            have hcv' : v ∉ c.vars := by simpa using hcv
            have hc_eq : c.eval p env = c.eval p env' :=
              Expr.eval_congr_vars p c (fun u hu => (hk u (fun heq => by
                simp [Stmt.binds] at heq; subst heq; exact hcv' hu)).symm)
            rw [List.mem_append] at hbase
            rcases hbase with hb0 | ha0
            · split at hb0
              · rename_i hb0eq
                have hbeq : b = .const 0 := by simpa using hb0eq
                subst hbeq
                simp only [List.mem_singleton, Prod.mk.injEq] at hb0
                obtain ⟨rfl, rfl, rfl⟩ := hb0
                rcases hinact with ⟨_, rfl⟩ | ⟨hfl, _⟩
                · have hg0' : g0.eval p env = some 0 := hc_eq.trans hg0
                  simp only [hg0', asBool_zero, Fr.ofInt_zero, Option.bind_eq_bind,
                      Option.bind_some, Expr.eval_select, Expr.eval_var, Expr.eval_const] at hb
                  cases hae : a.eval p env with
                  | none => simp [hae, hg0'] at hs
                  | some va => simp [hae] at hb; exact asNative_eq_some hb.symm
                · cases hfl
              · cases hb0
            · split at ha0
              · rename_i ha0eq
                have haeq : a = .const 0 := by simpa using ha0eq
                subst haeq
                simp only [List.mem_singleton, Prod.mk.injEq] at ha0
                obtain ⟨rfl, rfl, rfl⟩ := ha0
                rcases hinact with ⟨hfl, _⟩ | ⟨_, rfl⟩
                · cases hfl
                · have hg0' : g0.eval p env = some 1 := hc_eq.trans hg0
                  simp only [hg0', asBool_one, Fr.ofInt_zero, Option.bind_eq_bind, Option.bind_some,
                      ite_true, Expr.eval_select, Expr.eval_var, Expr.eval_const] at hb
                  cases hbe : b.eval p env with
                  | none => simp [hbe, hg0'] at hs
                  | some vb => simp [hbe] at hb; exact asNative_eq_some hb.symm
              · cases ha0
          · cases hbase
    | _ => rw [he] at hadd; simp at hadd
  · exact hk_kept w g0 p0 hkept vg hg0 hinact

private theorem gzAfter_exec {p : Prims} {D : Defs} {GZ : GuardZero} {s s' : RunState} {st : Stmt}
    (hd : Defs.Valid p D s.env) (hgz : GZValid p GZ s.env) (h : st.exec p s = some s') :
    GZValid p (gzAfter D GZ st) s'.env := by
  have hkeeps := (exec_stepOK p).keeps s s' st h
  have hkept := gzAfter_kept (GZ := GZ) (s := st) hgz hkeeps
  cases st with
  | bind v hint e =>
      exact gzAfter_bind hd hgz hkeeps ((exec_stepOK p).bind s s' v hint e h) (bind_exec_isSome h)
  | assert c msg =>
      intro w g0 p0 hm vg hg0 hinact
      exact hkept w g0 p0 (by simpa [gzAfter] using hm) vg hg0 hinact
  | constrain e r =>
      intro w g0 p0 hm vg hg0 hinact
      exact hkept w g0 p0 (by simpa [gzAfter] using hm) vg hg0 hinact
  | witness g name args outs shape =>
      intro w g0 p0 hm vg hg0 hinact
      unfold gzAfter at hm
      dsimp only at hm
      rw [List.mem_append] at hm
      rcases hm with hadd | hk0
      · split at hadd
        · rename_i hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.mem_map, Prod.mk.injEq] at hadd hcond
          obtain ⟨⟨w', r'⟩, hwm, rfl, rfl, rfl⟩ := hadd
          have hne_emp : outs.isEmpty = false := hcond.1
          have hg_nb : ∀ u ∈ g.vars, u ∉ Stmt.binds (.witness g name args outs shape) := fun u hu hmem => by
            simp only [Stmt.binds, List.mem_map, Prod.exists] at hmem
            obtain ⟨w0, hp, hmem_eq⟩ := hmem
            have hmem' : u ∈ outs.map Prod.fst := List.mem_map.mpr ⟨(w0, hp), hmem_eq.1, hmem_eq.2⟩
            have := List.all_eq_true.mp hcond.2 u hu
            simp_all
          have hg_pre : g.eval p s.env = some vg :=
            (Expr.eval_congr_vars p g (fun u hu => (hkeeps u (hg_nb u hu)).symm)).trans hg0
          rcases hinact with ⟨_, rfl⟩ | ⟨hfl, _⟩
          · simp only [Stmt.exec, hg_pre, hne_emp, Bool.false_eq_true, ite_false, asBool_zero,
              Option.bind_eq_bind, Option.bind_some] at h
            cases hr : readAll false s.env outs s.priv with
            | none => simp [hr] at h
            | some rp =>
                simp only [hr, Option.bind_some, Option.pure_def, Option.some.injEq] at h
                cases h
                exact readAll_false_zeros outs s.env rp.1 s.priv rp.2 hr (w', r') hwm
          · cases hfl
        · simp at hadd
      · exact hkept w g0 p0 hk0 vg hg0 hinact
  | ledger g reads ops =>
      intro w g0 p0 hm vg hg0 hinact
      unfold gzAfter at hm
      dsimp only at hm
      rw [List.mem_append] at hm
      rcases hm with hadd | hk0
      · split at hadd
        · rename_i hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.mem_map, Prod.mk.injEq] at hadd hcond
          obtain ⟨w', hwm, rfl, rfl, rfl⟩ := hadd
          have hne : (reads.isEmpty && ops.isEmpty) = false := hcond.1
          have hg_nb : ∀ u ∈ g.vars, u ∉ Stmt.binds (.ledger g reads ops) := fun u hu hmem => by
            simp only [Stmt.binds] at hmem
            have := List.all_eq_true.mp hcond.2 u hu
            simp_all
          have hg_pre : g.eval p s.env = some vg :=
            (Expr.eval_congr_vars p g (fun u hu => (hkeeps u (hg_nb u hu)).symm)).trans hg0
          rcases hinact with ⟨_, rfl⟩ | ⟨hfl, _⟩
          · simp only [Stmt.exec, hg_pre, hne, Bool.false_eq_true, ite_false, asBool_zero,
              Option.bind_eq_bind, Option.bind_some] at h
            cases hr : readAll false s.env (reads.map fun v => (v, none)) s.pub with
            | none => simp [hr] at h
            | some rp =>
                cases hlg : ledgerGroups p rp.1 false ops with
                | none => simp [hr, hlg] at h
                | some gs =>
                    simp only [hr, hlg, Option.bind_some, Option.pure_def, Option.some.injEq] at h
                    cases h
                    exact readAll_false_zeros (reads.map fun v => (v, none)) s.env rp.1 s.pub rp.2 hr
                      (w', none) (List.mem_map.mpr ⟨w', hwm, rfl⟩)
          · cases hfl
        · simp at hadd
      · exact hkept w g0 p0 hk0 vg hg0 hinact
  | _ =>
      intro w g0 p0 hm vg hg0 hinact
      exact hkept w g0 p0 (by simpa [gzAfter] using hm) vg hg0 hinact

private theorem gzAfter_step {ω σ : Type} {p : Prims} {O : Exec.Oracles ω σ}
    {D : Defs} {GZ : GuardZero} {s s' : Exec.State ω σ} {st : Stmt}
    (hd : Defs.Valid p D s.env) (hgz : GZValid p GZ s.env) (h : Exec.step p O s st = some s') :
    GZValid p (gzAfter D GZ st) s'.env := by
  have hkeeps := (step_stepOK p O).keeps s s' st h
  have hkept := gzAfter_kept (GZ := GZ) (s := st) hgz hkeeps
  cases st with
  | bind v hint e =>
      exact gzAfter_bind hd hgz hkeeps ((step_stepOK p O).bind s s' v hint e h) (bind_step_isSome h)
  | assert c msg =>
      intro w g0 p0 hm vg hg0 hinact
      exact hkept w g0 p0 (by simpa [gzAfter] using hm) vg hg0 hinact
  | constrain e r =>
      intro w g0 p0 hm vg hg0 hinact
      exact hkept w g0 p0 (by simpa [gzAfter] using hm) vg hg0 hinact
  | witness g name args outs shape =>
      intro w g0 p0 hm vg hg0 hinact
      unfold gzAfter at hm
      dsimp only at hm
      rw [List.mem_append] at hm
      rcases hm with hadd | hk0
      · split at hadd
        · rename_i hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.mem_map, Prod.mk.injEq] at hadd hcond
          obtain ⟨⟨w', r'⟩, hwm, rfl, rfl, rfl⟩ := hadd
          have hne_emp : outs.isEmpty = false := hcond.1
          have hg_nb : ∀ u ∈ g.vars, u ∉ Stmt.binds (.witness g name args outs shape) := fun u hu hmem => by
            simp only [Stmt.binds, List.mem_map, Prod.exists] at hmem
            obtain ⟨w0, hp, hmem_eq⟩ := hmem
            have hmem' : u ∈ outs.map Prod.fst := List.mem_map.mpr ⟨(w0, hp), hmem_eq.1, hmem_eq.2⟩
            have := List.all_eq_true.mp hcond.2 u hu
            simp_all
          have hg_pre : g.eval p s.env = some vg :=
            (Expr.eval_congr_vars p g (fun u hu => (hkeeps u (hg_nb u hu)).symm)).trans hg0
          rcases hinact with ⟨_, rfl⟩ | ⟨hfl, _⟩
          · simp only [Exec.step, hg_pre, hne_emp, Bool.false_eq_true, ite_false, asBool_zero,
              Option.bind_eq_bind, Option.bind_some] at h
            cases has : Exec.assign s.env outs (outs.map fun _ => 0) with
            | none => simp [has] at h
            | some env' =>
                simp [has] at h; subst h
                exact assign_outs_zeros_mem has w' (List.mem_map.mpr ⟨(w', r'), hwm, rfl⟩)
          · cases hfl
        · simp at hadd
      · exact hkept w g0 p0 hk0 vg hg0 hinact
  | ledger g reads ops =>
      intro w g0 p0 hm vg hg0 hinact
      unfold gzAfter at hm
      dsimp only at hm
      rw [List.mem_append] at hm
      rcases hm with hadd | hk0
      · split at hadd
        · rename_i hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.mem_map, Prod.mk.injEq] at hadd hcond
          obtain ⟨w', hwm, rfl, rfl, rfl⟩ := hadd
          have hne : (reads.isEmpty && ops.isEmpty) = false := hcond.1
          have hg_nb : ∀ u ∈ g.vars, u ∉ Stmt.binds (.ledger g reads ops) := fun u hu hmem => by
            simp only [Stmt.binds] at hmem
            have := List.all_eq_true.mp hcond.2 u hu
            simp_all
          have hg_pre : g.eval p s.env = some vg :=
            (Expr.eval_congr_vars p g (fun u hu => (hkeeps u (hg_nb u hu)).symm)).trans hg0
          rcases hinact with ⟨_, rfl⟩ | ⟨hfl, _⟩
          · simp only [Exec.step, hg_pre, hne, Bool.false_eq_true, ite_false, asBool_zero,
              Option.bind_eq_bind, Option.bind_some] at h
            cases has : Exec.assign s.env (reads.map (·, none)) (reads.map fun _ => 0) with
            | none => simp [has] at h
            | some env' =>
                cases hlg : ledgerGroups p env' false ops with
                | none => simp [has, hlg] at h
                | some gs =>
                    simp only [has, hlg, Option.bind_some, Option.pure_def, Option.some.injEq] at h
                    cases h
                    exact assign_zeros_mem has w' hwm
          · cases hfl
        · simp at hadd
      · exact hkept w g0 p0 hk0 vg hg0 hinact
  | _ =>
      intro w g0 p0 hm vg hg0 hinact
      exact hkept w g0 p0 (by simpa [gzAfter] using hm) vg hg0 hinact

private theorem assumeBit_atom_spec (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {b : Expr} {pos : Bool}
    {bv : Fr} (hb : Bounds.isBit f b = true) (hbv : b.eval p env = some bv) (e : Expr)
    (hdef : assumeBit D f b pos e =
      match D.resolve e with
      | .select c y z =>
          if D.resolve c == D.resolve b && Bounds.totalB f y && Bounds.totalB f z then
            if pos then y else z
          else e
      | _ => e) :
    ((assumeBit D f b pos e).eval p env).isSome = (e.eval p env).isSome ∧
      (((pos = true ∧ bv = 1) ∨ (pos = false ∧ bv = 0)) →
        (assumeBit D f b pos e).eval p env = e.eval p env) := by
  rw [hdef]
  cases hres : D.resolve e with
  | select c y z =>
      dsimp only []
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨hcb, hty⟩, htz⟩ := hcond
        have heval : (D.resolve e).eval p env = e.eval p env := Defs.resolve_eval hd e
        rw [hres] at heval
        have hc : c.eval p env = some bv := by
          rw [← Defs.resolve_eval hd c, hcb, Defs.resolve_eval hd b, hbv]
        obtain ⟨vy, hvy⟩ := Bounds.totalB_eval p hf y hty
        obtain ⟨vz, hvz⟩ := Bounds.totalB_eval p hf z htz
        have hsel : (Expr.select c y z).eval p env = some (if bv = 0 then vz else vy) := by
          rcases Bounds.isBit_spec p hf hb hbv with rfl | rfl
          · simp [hc, hvy, hvz, asBool_zero]
          · simp [hc, hvy, hvz, asBool_one, fr_one_ne_zero]
        have he0 : e.eval p env = some (if bv = 0 then vz else vy) := heval.symm.trans hsel
        refine ⟨?_, fun hact => ?_⟩
        · cases pos <;> simp [hvy, hvz, he0]
        · rcases hact with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hvy, he0, fr_one_ne_zero]
          · simp [hvz, he0]
      · exact ⟨rfl, fun _ => rfl⟩
  | _ => exact ⟨rfl, fun _ => rfl⟩

private theorem option_bind_divmod_q_isSome (q : Bool) (bits : Nat) (oa : Option Fr) :
    (do let x ← oa; if bits ≤ 248 then pure (Fr.ofNat (if q then x.val / 2 ^ bits else x.val % 2 ^ bits)) else none).isSome =
      (oa.isSome && decide (bits ≤ 248)) := by
  cases oa <;> by_cases h : bits ≤ 248 <;> simp [h]

mutual
theorem assumeBit_spec (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {b : Expr} {pos : Bool}
    {bv : Fr} (hb : Bounds.isBit f b = true) (hbv : b.eval p env = some bv) :
    ∀ e : Expr,
      ((assumeBit D f b pos e).eval p env).isSome = (e.eval p env).isSome ∧
        (((pos = true ∧ bv = 1) ∨ (pos = false ∧ bv = 0)) →
          (assumeBit D f b pos e).eval p env = e.eval p env)
  | .add x y => by
      obtain ⟨hx1, hx2⟩ := assumeBit_spec p hd hf hb hbv x
      obtain ⟨hy1, hy2⟩ := assumeBit_spec p hd hf hb hbv y
      refine ⟨?_, fun hact => ?_⟩
      · simp only [assumeBit, Expr.eval_add]
        rw [option_bind_add_isSome, option_bind_add_isSome, hx1, hy1]
      · simp only [assumeBit, hx2 hact, hy2 hact, Expr.eval_add]
  | .mul x y => by
      obtain ⟨hx1, hx2⟩ := assumeBit_spec p hd hf hb hbv x
      obtain ⟨hy1, hy2⟩ := assumeBit_spec p hd hf hb hbv y
      refine ⟨?_, fun hact => ?_⟩
      · simp only [assumeBit, Expr.eval_mul]
        rw [option_bind_mul_isSome, option_bind_mul_isSome, hx1, hy1]
      · simp only [assumeBit, hx2 hact, hy2 hact, Expr.eval_mul]
  | .neg x => by
      obtain ⟨hx1, hx2⟩ := assumeBit_spec p hd hf hb hbv x
      refine ⟨?_, fun hact => ?_⟩
      · simp only [assumeBit, Expr.eval_neg]
        rw [option_bind_neg_isSome, option_bind_neg_isSome, hx1]
      · simp only [assumeBit, hx2 hact, Expr.eval_neg]
  | .eq x y => by
      obtain ⟨hx1, hx2⟩ := assumeBit_spec p hd hf hb hbv x
      obtain ⟨hy1, hy2⟩ := assumeBit_spec p hd hf hb hbv y
      refine ⟨?_, fun hact => ?_⟩
      · simp only [assumeBit, Expr.eval_eq]
        rw [option_bind_eq_isSome, option_bind_eq_isSome, hx1, hy1]
      · simp only [assumeBit, hx2 hact, hy2 hact, Expr.eval_eq]
  | .disclose x => by
      obtain ⟨hx1, hx2⟩ := assumeBit_spec p hd hf hb hbv x
      exact ⟨hx1, fun hact => hx2 hact⟩
  | .divmod q bits x => by
      obtain ⟨hx1, hx2⟩ := assumeBit_spec p hd hf hb hbv x
      refine ⟨?_, fun hact => ?_⟩
      · simp only [assumeBit, Expr.eval_divmod]
        rw [option_bind_divmod_q_isSome, option_bind_divmod_q_isSome, hx1]
      · simp only [assumeBit, hx2 hact, Expr.eval_divmod]
  | .hash xs => by
      obtain ⟨hxs1, hxs2⟩ := assumeBitList_spec p hd hf hb hbv (pos := pos) xs
      refine ⟨?_, fun hact => ?_⟩
      · simp only [assumeBit, Expr.eval_hash]
        cases h1 : Expr.evalList p env (assumeBitList D f b pos xs) <;>
          cases h2 : Expr.evalList p env xs <;> simp_all
      · simp only [assumeBit, hxs2 hact, Expr.eval_hash]
  | .select c y z => by
      by_cases hcond : (D.resolve c == D.resolve b && Bounds.totalB f y && Bounds.totalB f z) = true
      · simp only [assumeBit, hcond, ite_true]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨hcb, hty⟩, htz⟩ := hcond
        have hc : c.eval p env = some bv := by
          rw [← Defs.resolve_eval hd c, hcb, Defs.resolve_eval hd b, hbv]
        obtain ⟨vy, hvy⟩ := Bounds.totalB_eval p hf y hty
        obtain ⟨vz, hvz⟩ := Bounds.totalB_eval p hf z htz
        have hsel : (Expr.select c y z).eval p env = some (if bv = 0 then vz else vy) := by
          rcases Bounds.isBit_spec p hf hb hbv with rfl | rfl
          · simp [hc, hvy, hvz, asBool_zero]
          · simp [hc, hvy, hvz, asBool_one, fr_one_ne_zero]
        refine ⟨?_, fun hact => ?_⟩
        · cases pos <;> simp [hvy, hvz, hsel]
        · rcases hact with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hvy, hsel, fr_one_ne_zero]
          · simp [hvz, hsel]
      · have hy := assumeBit_spec p hd hf hb hbv (pos := pos) y
        have hz := assumeBit_spec p hd hf hb hbv (pos := pos) z
        simp only [assumeBit, hcond, Bool.false_eq_true, ite_false]
        cases c with
        | eq u v =>
            obtain ⟨hu1, hu2⟩ := assumeBit_spec p hd hf hb hbv (pos := pos) u
            obtain ⟨hv1, hv2⟩ := assumeBit_spec p hd hf hb hbv (pos := pos) v
            have hc1 : (((assumeBit D f b pos (.eq u v)).eval p env).bind asBool).isSome =
                (((Expr.eq u v).eval p env).bind asBool).isSome := by
              simp only [assumeBit, Option.bind_eq_bind, Expr.eval_eq]
              cases hua : (assumeBit D f b pos u).eval p env with
              | none =>
                  have hu0 : u.eval p env = none := by
                    cases h : u.eval p env <;> simp_all
                  simp [hu0]
              | some vu' =>
                  obtain ⟨vu, hvu⟩ : ∃ vu, u.eval p env = some vu := by
                    cases h : u.eval p env with | none => simp_all | some vu => exact ⟨vu, rfl⟩
                  cases hva : (assumeBit D f b pos v).eval p env with
                  | none =>
                      have hv0 : v.eval p env = none := by
                        cases h : v.eval p env <;> simp_all
                      simp [hvu, hv0]
                  | some vv' =>
                      obtain ⟨vv, hvv⟩ : ∃ vv, v.eval p env = some vv := by
                        cases h : v.eval p env with | none => simp_all | some vv => exact ⟨vv, rfl⟩
                      simp [hvu, hvv, asBool_ofBool_isSome]
            have hc2 : ((pos = true ∧ bv = 1) ∨ (pos = false ∧ bv = 0)) →
                (assumeBit D f b pos (.eq u v)).eval p env = (Expr.eq u v).eval p env := fun hact => by
              simp only [assumeBit, hu2 hact, hv2 hact, Expr.eval_eq]
            refine ⟨?_, fun hact => by simp only [hc2 hact, hy.2 hact, hz.2 hact, Expr.eval_select,
                Expr.eval_eq]⟩
            rw [select_eval_isSome, select_eval_isSome]
            rw [hc1, hy.1, hz.1]
        | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | select _ _ _
        | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
            refine ⟨?_, fun hact => by simp only [hy.2 hact, hz.2 hact, Expr.eval_add,
                Expr.eval_mul, Expr.eval_neg, Expr.eval_select, Expr.eval_lt, Expr.eval_var,
                Expr.eval_const, Expr.eval_disclose, Expr.eval_divmod, Expr.eval_hash,
                Expr.eval_phash, Expr.eval_invalid]⟩
            rw [select_eval_isSome, select_eval_isSome, hy.1, hz.1]
  | .var _ => assumeBit_atom_spec p hd hf hb hbv _ rfl
  | .const _ => assumeBit_atom_spec p hd hf hb hbv _ rfl
  | .invalid _ => assumeBit_atom_spec p hd hf hb hbv _ rfl
  | .lt _ _ _ => assumeBit_atom_spec p hd hf hb hbv _ rfl
  | .phash _ _ _ => assumeBit_atom_spec p hd hf hb hbv _ rfl
  | .zop _ _ => assumeBit_atom_spec p hd hf hb hbv _ rfl

theorem assumeBitList_spec (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {b : Expr} {pos : Bool}
    {bv : Fr} (hb : Bounds.isBit f b = true) (hbv : b.eval p env = some bv) :
    ∀ es : List Expr,
      ((Expr.evalList p env (assumeBitList D f b pos es)).isSome = (Expr.evalList p env es).isSome) ∧
        (((pos = true ∧ bv = 1) ∨ (pos = false ∧ bv = 0)) →
          Expr.evalList p env (assumeBitList D f b pos es) = Expr.evalList p env es)
  | [] => ⟨rfl, fun _ => rfl⟩
  | e :: es => by
      obtain ⟨he1, he2⟩ := assumeBit_spec p hd hf hb hbv (pos := pos) e
      obtain ⟨hes1, hes2⟩ := assumeBitList_spec p hd hf hb hbv (pos := pos) es
      refine ⟨?_, fun hact => ?_⟩
      · simp only [assumeBitList, Expr.evalList, Option.bind_eq_bind]
        cases h1 : (assumeBit D f b pos e).eval p env <;>
          cases h2 : e.eval p env <;>
          cases h3 : Expr.evalList p env (assumeBitList D f b pos es) <;>
          cases h4 : Expr.evalList p env es <;> simp_all
      · simp only [assumeBitList, Expr.evalList, he2 hact, hes2 hact]
end

private theorem assumeBit_mul_left (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {a b : Expr} (ha : Bounds.isBit f a = true) :
    (Expr.mul a (assumeBit D f a true b)).eval p env = (Expr.mul a b).eval p env := by
  cases hae : a.eval p env with
  | none => simp [hae]
  | some av =>
      obtain ⟨his, hact⟩ := assumeBit_spec p hd hf ha hae (pos := true) b
      rcases Bounds.isBit_spec p hf ha hae with rfl | rfl
      · simp only [hae, Expr.eval_mul]
        cases hbe : b.eval p env <;> cases hbe' : (assumeBit D f a true b).eval p env
        · rfl
        · rw [hbe, hbe'] at his; simp at his
        · rw [hbe, hbe'] at his; simp at his
        · simp [Fr.zero_mul]
      · simp only [hae, hact (Or.inl ⟨rfl, rfl⟩), Expr.eval_mul]

private theorem assumeBit_mul_right (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {a b : Expr} (hb : Bounds.isBit f b = true) :
    (Expr.mul (assumeBit D f b true a) b).eval p env = (Expr.mul a b).eval p env := by
  cases hbe : b.eval p env with
  | none =>
      simp only [hbe, Expr.eval_mul]
      cases (assumeBit D f b true a).eval p env <;> cases a.eval p env <;> simp
  | some bv =>
      obtain ⟨his, hact⟩ := assumeBit_spec p hd hf hb hbe (pos := true) a
      rcases Bounds.isBit_spec p hf hb hbe with rfl | rfl
      · simp only [hbe, Expr.eval_mul]
        cases hae : a.eval p env <;> cases hae' : (assumeBit D f b true a).eval p env
        · rfl
        · rw [hae, hae'] at his; simp at his
        · rw [hae, hae'] at his; simp at his
        · simp [Fr.mul_zero]
      · simp only [hact (Or.inl ⟨rfl, rfl⟩), Expr.eval_mul]

private theorem assumeBit_select_both (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {c a b : Expr} (hc : Bounds.isBit f c = true) :
    (Expr.select c (assumeBit D f c true a) (assumeBit D f c false b)).eval p env =
      (Expr.select c a b).eval p env := by
  cases hce : c.eval p env with
  | none => simp [hce]
  | some cv =>
      obtain ⟨hisa, hacta⟩ := assumeBit_spec p hd hf hc hce (pos := true) a
      obtain ⟨hisb, hactb⟩ := assumeBit_spec p hd hf hc hce (pos := false) b
      rcases Bounds.isBit_spec p hf hc hce with rfl | rfl
      · simp only [hce, hactb (Or.inr ⟨rfl, rfl⟩), Expr.eval_select]
        cases hae : a.eval p env <;> cases hae' : (assumeBit D f c true a).eval p env
        · rfl
        · rw [hae, hae'] at hisa; simp at hisa
        · rw [hae, hae'] at hisa; simp at hisa
        · cases hb : b.eval p env <;> simp [asBool_zero]
      · simp only [hce, hacta (Or.inl ⟨rfl, rfl⟩), Expr.eval_select]
        cases hbe : b.eval p env <;> cases hbe' : (assumeBit D f c false b).eval p env
        · rfl
        · rw [hbe, hbe'] at hisb; simp at hisb
        · rw [hbe, hbe'] at hisb; simp at hisb
        · cases ha : a.eval p env <;> simp [asBool_one]

mutual
theorem rwGuard_eval (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {GZ : GuardZero}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (hgz : GZValid p GZ env) :
    ∀ e : Expr, (rwGuard D f GZ e).eval p env = e.eval p env
  | .var _ | .const _ | .invalid _ | .zop _ _ => rfl
  | .add a b => by
      simp only [rwGuard, rwGuard_eval p hd hf hgz a, rwGuard_eval p hd hf hgz b, Expr.eval_add]
  | .mul a b => by
      simp only [rwGuard]
      split
      · rename_i ha
        rw [assumeBit_mul_left p hd hf ha]
        simp only [rwGuard_eval p hd hf hgz a, rwGuard_eval p hd hf hgz b, Expr.eval_mul]
      · split
        · rename_i hb
          rw [assumeBit_mul_right p hd hf hb]
          simp only [rwGuard_eval p hd hf hgz a, rwGuard_eval p hd hf hgz b, Expr.eval_mul]
        · simp only [rwGuard_eval p hd hf hgz a, rwGuard_eval p hd hf hgz b, Expr.eval_mul]
  | .neg a => by simp only [rwGuard, rwGuard_eval p hd hf hgz a, Expr.eval_neg]
  | .lt bits a b => by
      simp only [rwGuard, rwGuard_eval p hd hf hgz a, rwGuard_eval p hd hf hgz b, Expr.eval_lt]
  | .eq a b => by
      simp only [rwGuard, rwGuard_eval p hd hf hgz a, rwGuard_eval p hd hf hgz b, Expr.eval_eq]
  | .select c a b => by
      simp only [rwGuard]
      have hc' := rwGuard_eval p hd hf hgz c
      have ha' := rwGuard_eval p hd hf hgz a
      have hb' := rwGuard_eval p hd hf hgz b
      split
      · rename_i hgz1
        simp only [Bool.and_eq_true, beq_iff_eq] at hgz1
        obtain ⟨⟨⟨hb0, hcb⟩, hct⟩, hza⟩ := hgz1
        obtain ⟨vc, hvc⟩ := Bounds.totalB_eval p hf _ hct
        have ha0 := fun hin => exprZeroWhen_spec p hd hf hgz hvc hin _ hza
        rw [Expr.eval_select, ← hc', ← ha', ← hb', hb0]
        rcases Bounds.isBit_spec p hf hcb hvc with rfl | rfl
        · simp [hvc, ha0 (Or.inl ⟨rfl, rfl⟩), asBool_zero, Fr.ofInt_zero]
        · simp only [hvc, asBool_one, Fr.ofInt_zero, Option.bind_eq_bind, Option.bind_some,
            ite_true, Expr.eval_const]
          cases (rwGuard D f GZ a).eval p env <;> simp
      · split
        · rename_i hgz2
          simp only [Bool.and_eq_true, beq_iff_eq] at hgz2
          obtain ⟨⟨⟨ha0, hcb⟩, hct⟩, hzb⟩ := hgz2
          obtain ⟨vc, hvc⟩ := Bounds.totalB_eval p hf _ hct
          have hb0 := fun hin => exprZeroWhen_spec p hd hf hgz hvc hin _ hzb
          rw [Expr.eval_select, ← hc', ← ha', ← hb', ha0]
          rcases Bounds.isBit_spec p hf hcb hvc with rfl | rfl
          · simp only [hvc, asBool_zero, Fr.ofInt_zero, Option.bind_eq_bind, Option.bind_some,
              Expr.eval_const]
            cases (rwGuard D f GZ b).eval p env <;> simp
          · simp [hvc, hb0 (Or.inr ⟨rfl, rfl⟩), asBool_one, Fr.ofInt_zero]
        · split
          · rename_i hc
            rw [assumeBit_select_both p hd hf hc]
            simp only [hc', ha', hb', Expr.eval_select]
          · simp only [hc', ha', hb', Expr.eval_select]
  | .hash xs => by simp only [rwGuard, rwGuardList_eval p hd hf hgz xs, Expr.eval_hash]
  | .phash h al xs => by simp only [rwGuard, rwGuardList_eval p hd hf hgz xs, Expr.eval_phash]
  | .divmod q bits a => by simp only [rwGuard, rwGuard_eval p hd hf hgz a, Expr.eval_divmod]
  | .disclose a => by simp only [rwGuard, rwGuard_eval p hd hf hgz a, Expr.eval_disclose]

theorem rwGuardList_eval (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {GZ : GuardZero}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (hgz : GZValid p GZ env) :
    ∀ xs : List Expr, Expr.evalList p env (rwGuardList D f GZ xs) = Expr.evalList p env xs
  | [] => rfl
  | x :: xs => by
      simp only [rwGuardList, Expr.evalList, rwGuard_eval p hd hf hgz x, rwGuardList_eval p hd hf hgz xs]
end

theorem evalList_rwGuard (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {GZ : GuardZero}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (hgz : GZValid p GZ env) :
    ∀ xs : List Expr, Expr.evalList p env (xs.map (rwGuard D f GZ)) = Expr.evalList p env xs
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, Expr.evalList, rwGuard_eval p hd hf hgz x, evalList_rwGuard p hd hf hgz xs]

private theorem defs_lookup_mem : ∀ {D : Defs} {v : Var} {e : Expr},
    D.lookup v = some e → (v, e) ∈ D
  | [], _, _, h => by simp [List.lookup] at h
  | (u, f) :: rest, v, e, h => by
      simp only [List.lookup] at h
      split at h
      · next heq =>
        simp only [beq_iff_eq] at heq
        simp only [Option.some.injEq] at h
        subst heq; subst h
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (defs_lookup_mem h)

mutual
private theorem inlineBitSel_eval (p : Prims) {D : Defs} {env : Env} (hd : Defs.Valid p D env) :
    ∀ e : Expr, (inlineBitSel D e).eval p env = e.eval p env
  | .var v => by
      simp only [inlineBitSel]
      cases hlk : D.lookup v with
      | none => rfl
      | some e =>
          have hmem := defs_lookup_mem hlk
          have hev := hd v e hmem
          cases e with
          | select sc sa sb =>
              cases sc <;> cases sa <;> cases sb <;> try rfl
              simpa [Expr.eval] using hev
          | _ => rfl
  | .const _ | .invalid _ | .zop _ _ => rfl
  | .add a b => by
      simp only [inlineBitSel, inlineBitSel_eval p hd a, inlineBitSel_eval p hd b, Expr.eval_add]
  | .mul a b => by
      simp only [inlineBitSel, inlineBitSel_eval p hd a, inlineBitSel_eval p hd b, Expr.eval_mul]
  | .neg a => by simp only [inlineBitSel, inlineBitSel_eval p hd a, Expr.eval_neg]
  | .lt bits a b => by
      simp only [inlineBitSel, inlineBitSel_eval p hd a, inlineBitSel_eval p hd b, Expr.eval_lt]
  | .eq a b => by
      simp only [inlineBitSel, inlineBitSel_eval p hd a, inlineBitSel_eval p hd b, Expr.eval_eq]
  | .select c a b => by
      simp only [inlineBitSel, inlineBitSel_eval p hd c, inlineBitSel_eval p hd a,
          inlineBitSel_eval p hd b, Expr.eval_select]
  | .hash xs => by simp only [inlineBitSel, inlineBitSelList_eval p hd xs, Expr.eval_hash]
  | .phash h al xs => by simp only [inlineBitSel, inlineBitSelList_eval p hd xs, Expr.eval_phash]
  | .divmod q bits a => by simp only [inlineBitSel, inlineBitSel_eval p hd a, Expr.eval_divmod]
  | .disclose a => by simp only [inlineBitSel, inlineBitSel_eval p hd a, Expr.eval_disclose]
private theorem inlineBitSelList_eval (p : Prims) {D : Defs} {env : Env} (hd : Defs.Valid p D env) :
    ∀ xs : List Expr, Expr.evalList p env (inlineBitSelList D xs) = Expr.evalList p env xs
  | [] => rfl
  | x :: xs => by
      simp only [inlineBitSelList, Expr.evalList, inlineBitSel_eval p hd x,
        inlineBitSelList_eval p hd xs]
end

private theorem rwWitnessArg_eval (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {GZ : GuardZero}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (hgz : GZValid p GZ env) {g : Expr}
    (hg : g.eval p env = some 1) (a : Expr) :
    (rwWitnessArg D f GZ g a).eval p env = a.eval p env := by
  unfold rwWitnessArg
  dsimp only
  let a0 : Expr := inlineBitSel D a
  have ha0 : a0.eval p env = a.eval p env := inlineBitSel_eval p hd a
  have ha1 : (rwGuard D f GZ a0).eval p env = a.eval p env :=
    (rwGuard_eval p hd hf hgz a0).trans ha0
  by_cases hgb : Bounds.isBit f g = true
  · simp only [hgb, ite_true]
    have ha2 : (assumeBit D f g true (rwGuard D f GZ a0)).eval p env = (rwGuard D f GZ a0).eval p env :=
      (assumeBit_spec p hd hf hgb hg (pos := true) (rwGuard D f GZ a0)).2 (Or.inl ⟨rfl, rfl⟩)
    split
    · rename_i b hres
      by_cases hcond : (Bounds.isBit f b && Bounds.totalB f b) = true
      · simp only [hcond, ite_true]
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨hbb, hbt⟩ := hcond
        obtain ⟨vb, hvb⟩ := Bounds.totalB_eval p hf b hbt
        have hb0 : vb = 0 := by
          rcases Bounds.isBit_spec p hf hbb hvb with rfl | rfl
          · rfl
          · have hge : (D.resolve g).eval p env = g.eval p env := Defs.resolve_eval hd g
            rw [hres, hg] at hge
            simp [hvb, asBool_one, Fr.ofInt_zero] at hge
            exact absurd hge fr_one_ne_zero.symm
        subst hb0
        have ha3 := (assumeBit_spec p hd hf hbb hvb (pos := false)
          (assumeBit D f g true (rwGuard D f GZ a0))).2 (Or.inr ⟨rfl, rfl⟩)
        exact ha3.trans (ha2.trans ha1)
      · simp only [hcond]
        exact ha2.trans ha1
    · exact ha2.trans ha1
  · simp only [hgb, Bool.false_eq_true, ite_false]
    exact ha1

private theorem rwWitnessArgs_eval (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {GZ : GuardZero}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (hgz : GZValid p GZ env) {g : Expr}
    (hg : g.eval p env = some 1) :
    ∀ args : List Expr, Expr.evalList p env (args.map (rwWitnessArg D f GZ g)) = Expr.evalList p env args
  | [] => rfl
  | a :: rest => by
      simp only [List.map_cons, Expr.evalList, rwWitnessArg_eval p hd hf hgz hg a,
        rwWitnessArgs_eval p hd hf hgz hg rest]

theorem simpStmt_exec (p : Prims) {D : Defs} {f : Bounds.UB} {GZ : GuardZero} {s : RunState}
    (hd : Defs.Valid p D s.env) (hf : Bounds.Holds s.env f) (hgz : GZValid p GZ s.env) (st : Stmt) :
    (simpStmt D f GZ st).1.exec p s = st.exec p s ∧
      ∀ s', st.exec p s = some s' →
        Defs.Valid p (simpStmt D f GZ st).2.1 s'.env ∧
        Bounds.Holds s'.env (simpStmt D f GZ st).2.2.1 ∧
        GZValid p (simpStmt D f GZ st).2.2.2 s'.env := by
  have hdv : ∀ s', st.exec p s = some s' → Defs.Valid p (D.after st) s'.env := fun s' h =>
    Defs.valid_after (exec_stepOK p) hd h
  have hb := (Bounds.stmt_exec p hf st).2
  have hgza : ∀ s', st.exec p s = some s' → GZValid p (gzAfter D GZ st) s'.env := fun s' h =>
    gzAfter_exec hd hgz h
  cases st with
  | bind v hint e =>
      exact ⟨by simp [simpStmt, Stmt.exec, rwGuard_eval p hd hf hgz],
        fun s' h => ⟨hdv s' h, hb s' h, hgza s' h⟩⟩
  | assert c msg =>
      exact ⟨by simp [simpStmt, Stmt.exec, rwGuard_eval p hd hf hgz],
        fun s' h => ⟨hdv s' h, hb s' h, hgza s' h⟩⟩
  | constrain e r =>
      exact ⟨by simp [simpStmt, Stmt.exec, rwGuard_eval p hd hf hgz],
        fun s' h => ⟨hdv s' h, hb s' h, hgza s' h⟩⟩
  | witness g name args outs shape =>
      exact ⟨by simp [simpStmt, Stmt.exec, rwGuard_eval p hd hf hgz],
        fun s' h => ⟨hdv s' h, hb s' h, hgza s' h⟩⟩
  | _ => exact ⟨rfl, fun s' h => ⟨hdv s' h, hb s' h, hgza s' h⟩⟩

theorem simpStmts_exec (p : Prims) : ∀ (D : Defs) (f : Bounds.UB) (GZ : GuardZero) (l : List Stmt) (s : RunState),
    Defs.Valid p D s.env → Bounds.Holds s.env f → GZValid p GZ s.env →
    execAll p (simpStmts D f GZ l).1 s = execAll p l s
  | _, _, _, [], _, _, _, _ => rfl
  | D, f, GZ, st :: rest, s, hd, hf, hgz => by
      obtain ⟨h1, h2⟩ := simpStmt_exec p hd hf hgz st
      simp only [simpStmts, execAll, h1, Option.bind_eq_bind]
      cases h : st.exec p s with
      | none => rfl
      | some s' =>
          have hs' := h2 s' h
          exact simpStmts_exec p _ _ _ rest s' hs'.1 hs'.2.1 hs'.2.2

theorem simpStmts_final_exec (p : Prims) : ∀ (D : Defs) (f : Bounds.UB) (GZ : GuardZero)
    (l : List Stmt) (s s' : RunState),
    Defs.Valid p D s.env → Bounds.Holds s.env f → GZValid p GZ s.env →
    execAll p l s = some s' →
      Defs.Valid p (simpStmts D f GZ l).2.1 s'.env ∧
      Bounds.Holds s'.env (simpStmts D f GZ l).2.2.1 ∧
      GZValid p (simpStmts D f GZ l).2.2.2 s'.env
  | _, _, _, [], s, s', hd, hf, hgz, h => by cases h; exact ⟨hd, hf, hgz⟩
  | D, f, GZ, st :: rest, s, s', hd, hf, hgz, h => by
      simp only [execAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, h⟩ := h
      have hs1 := (simpStmt_exec p hd hf hgz st).2 s1 h1
      exact simpStmts_final_exec p _ _ _ rest s1 s' hs1.1 hs1.2.1 hs1.2.2 h

theorem simpStmt_step {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) {D : Defs} {f : Bounds.UB}
    {GZ : GuardZero} {s : Exec.State ω σ}
    (hd : Defs.Valid p D s.env) (hf : Bounds.Holds s.env f) (hgz : GZValid p GZ s.env) (st : Stmt) :
    Exec.step p O s (simpStmt D f GZ st).1 = Exec.step p O s st ∧
      ∀ s', Exec.step p O s st = some s' →
        Defs.Valid p (simpStmt D f GZ st).2.1 s'.env ∧
        Bounds.Holds s'.env (simpStmt D f GZ st).2.2.1 ∧
        GZValid p (simpStmt D f GZ st).2.2.2 s'.env := by
  have hdv : ∀ s', Exec.step p O s st = some s' → Defs.Valid p (D.after st) s'.env := fun s' h =>
    Defs.valid_after (step_stepOK p O) hd h
  have hb := (Bounds.stmt_step p O hf st).2
  have hgza : ∀ s', Exec.step p O s st = some s' → GZValid p (gzAfter D GZ st) s'.env := fun s' h =>
    gzAfter_step hd hgz h
  cases st with
  | bind v hint e =>
      exact ⟨by simp [simpStmt, Exec.step, rwGuard_eval p hd hf hgz],
        fun s' h => ⟨hdv s' h, hb s' h, hgza s' h⟩⟩
  | assert c msg =>
      exact ⟨by simp [simpStmt, Exec.step, rwGuard_eval p hd hf hgz],
        fun s' h => ⟨hdv s' h, hb s' h, hgza s' h⟩⟩
  | constrain e r =>
      exact ⟨by simp [simpStmt, Exec.step, rwGuard_eval p hd hf hgz],
        fun s' h => ⟨hdv s' h, hb s' h, hgza s' h⟩⟩
  | witness g name args outs shape =>
      have hstep : Exec.step p O s (simpStmt D f GZ (.witness g name args outs shape)).1 =
          Exec.step p O s (.witness g name args outs shape) := by
        simp only [simpStmt, Exec.step, rwGuard_eval p hd hf hgz g, Option.bind_eq_bind]
        cases hg : g.eval p s.env with
        | none => rfl
        | some gv =>
            simp only [Option.bind_some]
            split
            · by_cases hgv : gv = 1
              · subst hgv
                have hge' : (rwGuard D f GZ g).eval p s.env = some 1 := (rwGuard_eval p hd hf hgz g).trans hg
                simp only [ite_true, rwWitnessArgs_eval p hd hf hgz hge']
              · simp [hgv]
            · cases hb0 : asBool gv with
              | none => rfl
              | some act =>
                  cases act with
                  | false => rfl
                  | true =>
                      have hgv : gv = 1 := by
                        unfold asBool at hb0
                        split at hb0
                        · cases hb0
                        · split at hb0
                          · assumption
                          · cases hb0
                      subst hgv
                      have hge' : (rwGuard D f GZ g).eval p s.env = some 1 :=
                        (rwGuard_eval p hd hf hgz g).trans hg
                      simp only [Option.bind_some, ite_true, rwWitnessArgs_eval p hd hf hgz hge']
      exact ⟨hstep, fun s' h => ⟨hdv s' h, hb s' h, hgza s' h⟩⟩
  | _ => exact ⟨rfl, fun s' h => ⟨hdv s' h, hb s' h, hgza s' h⟩⟩

theorem simpStmts_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (D : Defs) (f : Bounds.UB) (GZ : GuardZero) (l : List Stmt) (s : Exec.State ω σ),
      Defs.Valid p D s.env → Bounds.Holds s.env f → GZValid p GZ s.env →
        Exec.steps p O (simpStmts D f GZ l).1 s = Exec.steps p O l s
  | _, _, _, [], _, _, _, _ => rfl
  | D, f, GZ, st :: rest, s, hd, hf, hgz => by
      obtain ⟨h1, h2⟩ := simpStmt_step p O hd hf hgz st
      simp only [simpStmts, Exec.steps, h1, Option.bind_eq_bind]
      cases h : Exec.step p O s st with
      | none => rfl
      | some s' =>
          have hs' := h2 s' h
          exact simpStmts_steps p O _ _ _ rest s' hs'.1 hs'.2.1 hs'.2.2

theorem simpStmts_final_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (D : Defs) (f : Bounds.UB) (GZ : GuardZero) (l : List Stmt) (s s' : Exec.State ω σ),
      Defs.Valid p D s.env → Bounds.Holds s.env f → GZValid p GZ s.env →
      Exec.steps p O l s = some s' →
        Defs.Valid p (simpStmts D f GZ l).2.1 s'.env ∧
        Bounds.Holds s'.env (simpStmts D f GZ l).2.2.1 ∧
        GZValid p (simpStmts D f GZ l).2.2.2 s'.env
  | _, _, _, [], s, s', hd, hf, hgz, h => by cases h; exact ⟨hd, hf, hgz⟩
  | D, f, GZ, st :: rest, s, s', hd, hf, hgz, h => by
      simp only [Exec.steps, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, h⟩ := h
      have hs1 := (simpStmt_step p O hd hf hgz st).2 s1 h1
      exact simpStmts_final_steps p O _ _ _ rest s1 s' hs1.1 hs1.2.1 hs1.2.2 h

theorem guardSimp_run (p : Prims) (c : Circuit) (inputs priv pub : List Fr) :
    (guardSimp c).run p inputs priv pub = c.run p inputs priv pub := by
  simp only [Circuit.run, guardSimp, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      rw [simpStmts_exec p [] _ [] _ _ (Defs.valid_nil p _) (Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb) (fun _ _ _ hm => by cases hm)]
      cases h : execAll p c.body.toList { env := env0, priv, pub } with
      | none => rfl
      | some s =>
          simp only [Option.bind_some]
          obtain ⟨hd, hf, hgz⟩ := simpStmts_final_exec p [] _ [] c.body.toList _ s
            (Defs.valid_nil p _) (Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb) (fun _ _ _ hm => by cases hm) h
          rw [Circuit.mapNativeOutputs, evalOutputs_mapNativeOutputs p _ _ (rwGuard_eval p hd hf hgz)]

theorem guardSimp_exec {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) (c : Circuit)
    (inputs : List Fr) (private_ : ω) (ledger : σ) :
    Exec.run p O (guardSimp c) inputs private_ ledger = Exec.run p O c inputs private_ ledger := by
  simp only [Exec.run, guardSimp, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      rw [simpStmts_steps p O [] _ [] _ _ (Defs.valid_nil p _) (Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb) (fun _ _ _ hm => by cases hm)]
      cases h : Exec.steps p O c.body.toList { env := env0, private_, ledger } with
      | none => rfl
      | some s =>
          simp only [Option.bind_some]
          obtain ⟨hd, hf, hgz⟩ := simpStmts_final_steps p O [] _ [] c.body.toList _ s
            (Defs.valid_nil p _) (Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb) (fun _ _ _ hm => by cases hm) h
          rw [Circuit.mapNativeOutputs, evalOutputs_mapNativeOutputs p _ _ (rwGuard_eval p hd hf hgz)]

theorem guardSimp_sound : Pass.Sound guardSimp :=
  ⟨fun p c i pr pu => by rw [guardSimp_run],
   fun p O c i w l => by rw [guardSimp_exec]⟩

theorem simpStmts_ledgerProblem : ∀ (D : Defs) (f : Bounds.UB) (GZ : GuardZero) (l : List Stmt),
    (∀ s ∈ l, s.ledgerProblem = none) → ∀ s ∈ (simpStmts D f GZ l).1, s.ledgerProblem = none
  | _, _, _, [], _ => by simp [simpStmts]
  | D, f, GZ, st :: rest, h => by
      intro s hs
      simp only [simpStmts, List.mem_cons] at hs
      rcases hs with rfl | hs
      · have hst := h st (List.mem_cons_self ..)
        cases st with
        | ledger => exact hst
        | _ => simp_all [simpStmt, Stmt.ledgerProblem]
      · exact simpStmts_ledgerProblem _ _ _ rest (fun t ht => h t (List.mem_cons_of_mem _ ht)) s hs

/-! ## Sub-pass B: `mergeGuardedEq` -/

private theorem eval_mul_step (p : Prims) (env : Env) (a b : Expr) :
    (Expr.mul a b).eval p env =
      (a.eval p env).bind fun x => (b.eval p env).bind fun y => pure (x * y) := by
  simp only [Expr.eval_mul, Option.bind_eq_bind]

private theorem eval_select_step (p : Prims) (env : Env) (c a b : Expr) :
    (Expr.select c a b).eval p env =
      (c.eval p env).bind fun cv =>
        (a.eval p env).bind fun av =>
          (b.eval p env).bind fun bv =>
            (asBool cv).bind fun cb => pure (if cb then av else bv) := by
  simp only [Expr.eval_select, Option.bind_eq_bind]

private theorem matchDiff_cases {e a : Expr} {rhs : Sum Expr Int} (h : matchDiff e = some (a, rhs)) :
    (∃ c, rhs = .inl c ∧ (e = .add a (.neg c) ∨ e = .add (.neg c) a)) ∨
    (∃ k, rhs = .inr k ∧ (e = .add a (.const k) ∨ e = .add (.const k) a)) := by
  unfold matchDiff at h
  cases e with
  | add x y =>
      cases y with
      | neg c0 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact Or.inl ⟨c0, rfl, Or.inl rfl⟩
      | const k =>
          cases x with
          | neg c0 =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact Or.inl ⟨c0, rfl, Or.inr rfl⟩
          | _ =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact Or.inr ⟨k, rfl, Or.inl rfl⟩
      | _ =>
          cases x with
          | neg c0 =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact Or.inl ⟨c0, rfl, Or.inr rfl⟩
          | const k =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact Or.inr ⟨k, rfl, Or.inr rfl⟩
          | _ => simp at h
  | _ => simp at h

private theorem matchDiff_eval (p : Prims) {D : Defs} {env : Env}
    (hd : Defs.Valid p D env) {d a : Expr} {rhs : Sum Expr Int}
    (h : matchDiff (D.resolve d) = some (a, rhs)) :
    ((a.eval p env = none ∨ (diffRhs rhs).eval p env = none) ∧ d.eval p env = none) ∨
    (∃ xa xc, a.eval p env = some xa ∧ (diffRhs rhs).eval p env = some xc ∧
      d.eval p env = some (xa + -xc)) := by
  have hdv : (D.resolve d).eval p env = d.eval p env := Defs.resolve_eval hd d
  rcases matchDiff_cases h with ⟨c, rfl, hadd⟩ | ⟨k, rfl, hadd⟩
  · cases ha : a.eval p env with
    | none =>
        left; refine ⟨Or.inl rfl, ?_⟩
        rcases hadd with heq | heq <;> rw [← hdv, heq] <;>
          simp only [ha, Option.bind_eq_bind, Option.bind_none, Expr.eval_add, Expr.eval_neg]
        cases c.eval p env <;> simp
    | some xa =>
        cases hc : c.eval p env with
        | none =>
            left; refine ⟨Or.inr (by simp [diffRhs, hc]), ?_⟩
            rcases hadd with heq | heq <;> rw [← hdv, heq] <;>
              simp [ha, hc]
        | some xc =>
            right; refine ⟨xa, xc, rfl, by simp [diffRhs, hc], ?_⟩
            rcases hadd with heq | heq
            · rw [← hdv, heq]; simp [ha, hc]
            · rw [← hdv, heq]; simp [ha, hc, Algebra.fr_add_comm]
  · have hc : (canon (-Fr.ofInt k)).eval p env = some (-Fr.ofInt k) := by
      simp only [canon, Expr.eval_const]; rw [Fr.ofInt_ofNat_val]
    cases ha : a.eval p env with
    | none =>
        left; refine ⟨Or.inl rfl, ?_⟩
        rcases hadd with heq | heq <;> rw [← hdv, heq] <;>
          simp [ha]
    | some xa =>
        right; refine ⟨xa, -Fr.ofInt k, rfl, by simp [diffRhs, hc], ?_⟩
        rcases hadd with heq | heq
        · rw [← hdv, heq]; simp [ha, Fr.neg_neg]
        · rw [← hdv, heq]; simp [ha, Fr.neg_neg, Algebra.fr_add_comm]

theorem asDiff_spec (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {d a c : Expr}
    (h : asDiff D f d = some (a, c)) :
    ∃ xa xc, a.eval p env = some xa ∧ c.eval p env = some xc ∧ d.eval p env = some (xa + -xc) := by
  unfold asDiff at h
  cases hmd : matchDiff (D.resolve d) with
  | none => rw [hmd] at h; cases h
  | some p0 =>
      rcases p0 with ⟨a0, rhs⟩
      rw [hmd] at h
      have hev := matchDiff_eval p hd hmd
      cases rhs with
      | inl c0 =>
          simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq,
            Bool.and_eq_true] at h
          rcases h with ⟨⟨ha, hc0⟩, h1, h2⟩
          subst h1; subst h2
          obtain ⟨xa, hxa⟩ := Bounds.totalB_eval p hf _ ha
          obtain ⟨xc, hxc⟩ := Bounds.totalB_eval p hf _ hc0
          rcases hev with ⟨hn, _⟩ | ⟨xa', xc', hxa', hxc', hd'⟩
          · rcases hn with hna | hnc
            · rw [hxa] at hna; cases hna
            · simp only [diffRhs] at hnc; rw [hxc] at hnc; cases hnc
          · exact ⟨xa', xc', hxa', hxc', by simpa [diffRhs] using hd'⟩
      | inr k =>
          simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨ha, h1, h2⟩
          subst h1; subst h2
          obtain ⟨xa, hxa⟩ := Bounds.totalB_eval p hf _ ha
          rcases hev with ⟨hn, _⟩ | ⟨xa', xc', hxa', hxc', hd'⟩
          · rcases hn with hna | hnc
            · rw [hxa] at hna; cases hna
            · simp only [diffRhs, canon, Expr.eval_const] at hnc; cases hnc
          · exact ⟨xa', xc', hxa', hxc', by simpa [diffRhs] using hd'⟩

theorem asDiffRaw_spec (p : Prims) {D : Defs} {env : Env}
    (hd : Defs.Valid p D env) {d a c : Expr}
    (h : asDiffRaw D d = some (a, c)) :
    ((a.eval p env = none ∨ c.eval p env = none) ∧ d.eval p env = none) ∨
    (∃ xa xc, a.eval p env = some xa ∧ c.eval p env = some xc ∧ d.eval p env = some (xa + -xc)) := by
  unfold asDiffRaw at h
  obtain ⟨⟨a0, rhs⟩, hmd, hm⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  exact matchDiff_eval p hd hmd

private theorem asGuardedEqShape_cases {D : Defs} {f : Bounds.UB} {s : Stmt} {g d : Expr} {pos : Bool}
    (h : asGuardedEqShape D f s = some (g, pos, d)) :
    ∃ e, s = .constrain e .zero ∧ Bounds.isBit f g = true ∧ Bounds.totalB f g = true ∧
      ((D.resolve e = .mul g d ∧ pos = true) ∨
       (D.resolve e = .mul d g ∧ pos = true) ∨
       (D.resolve e = .select g d (.const 0) ∧ pos = true) ∨
       (D.resolve e = .select g (.const 0) d ∧ pos = false)) := by
  cases s with
  | constrain e r =>
      cases r with
      | zero =>
          unfold asGuardedEqShape at h
          dsimp only at h
          refine ⟨e, rfl, ?_⟩
          split at h
          · next g0 d0 hres =>
            split at h
            · next hgb =>
              simp only [Bool.and_eq_true] at hgb
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨hgb.1, hgb.2, Or.inl ⟨hres, rfl⟩⟩
            · split at h
              · next hdb =>
                simp only [Bool.and_eq_true] at hdb
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                exact ⟨hdb.1, hdb.2, Or.inr (Or.inl ⟨hres, rfl⟩)⟩
              · cases h
          · next g0 d0 hres =>
            split at h
            · next hgb =>
              simp only [Bool.and_eq_true] at hgb
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨hgb.1, hgb.2, Or.inr (Or.inr (Or.inl ⟨hres, rfl⟩))⟩
            · cases h
          · next g0 d0 _ hres =>
            split at h
            · next hgb =>
              simp only [Bool.and_eq_true] at hgb
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨hgb.1, hgb.2, Or.inr (Or.inr (Or.inr ⟨hres, rfl⟩))⟩
            · cases h
          · cases h
      | _ => simp [asGuardedEqShape] at h
  | _ => simp [asGuardedEqShape] at h

private theorem asDiffRaw_checkOk (p : Prims) {D : Defs} {env : Env} (hd : Defs.Valid p D env)
    {e e₁ e₂ : Expr} (h : asDiffRaw D e = some (e₁, e₂)) :
    checkOk p env (.constrain e .zero) =
      match e₁.eval p env, e₂.eval p env with
      | some v₁, some v₂ => decide (v₁ = v₂)
      | _, _ => false := by
  rw [checkOk_constrain]
  rcases asDiffRaw_spec p hd h with ⟨hna, hne⟩ | ⟨xa, xc, h1, h2, he⟩
  · cases hna with
    | inl h1 => simp [h1, hne, holdsv]
    | inr h2 => cases e₁.eval p env <;> simp [h2, hne, holdsv]
  · simp [h1, h2, he, holdsv, Range.holds, fr_add_neg_eq_zero]

private theorem option_orelse_eq_some {α : Type} {a b : Option α} {x : α}
    (h : (a <|> b) = some x) : a = some x ∨ b = some x := by
  cases a with
  | none => right; simpa using h
  | some y => left; exact h

private theorem asSelectDiffArm_core (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {raw : Bool}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {e₁ e₂ g aSel bSel x y : Expr}
    {pos : Bool}
    (he1 : D.resolve e₁ = .select g aSel bSel)
    (harm : asSelectDiffArm D f raw g aSel bSel e₂ = some (pos, x, y)) :
    (raw = false → Bounds.totalB f x = true ∧ Bounds.totalB f y = true) ∧
    ∃ vg, g.eval p env = some vg ∧ (vg = 0 ∨ vg = 1) ∧
      (((x.eval p env = none ∨ y.eval p env = none) ∧
          (match e₁.eval p env, e₂.eval p env with | some v₁, some v₂ => decide (v₁ = v₂) | _, _ => false) = false) ∨
       (∃ xa xc v₁ v₂, x.eval p env = some xa ∧ y.eval p env = some xc ∧
          e₁.eval p env = some v₁ ∧ e₂.eval p env = some v₂ ∧
          decide (v₁ = v₂) =
            if (pos = true ∧ vg = 1) ∨ (pos = false ∧ vg = 0) then decide (xa = xc) else true)) := by
  unfold asSelectDiffArm at harm
  split at harm
  · next hgb =>
    simp only [Bool.and_eq_true] at hgb
    obtain ⟨vg, hvg⟩ := Bounds.totalB_eval p hf g hgb.2
    have hvb := Bounds.isBit_spec p hf hgb.1 hvg
    have hev1 : e₁.eval p env = (Expr.select g aSel bSel).eval p env := by
      rw [← Defs.resolve_eval hd e₁, he1]
    split at harm
    · next h1 =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
      simp only [Option.some.injEq, Prod.mk.injEq] at harm
      obtain ⟨rfl, rfl, rfl⟩ := harm
      have hbe2 : bSel.eval p env = e₂.eval p env := by
        rcases h1.1 with rfl | hrs
        · rfl
        · rw [← Defs.resolve_eval hd bSel, hrs, Defs.resolve_eval hd e₂]
      refine ⟨fun hr => by subst hr; simpa using h1.2, vg, hvg, hvb, ?_⟩
      cases hxa : aSel.eval p env with
      | none =>
          left; refine ⟨Or.inl rfl, ?_⟩
          rw [hev1, eval_select_step, hvg, hxa]; simp
      | some xa =>
          cases hxc : e₂.eval p env with
          | none => left; exact ⟨Or.inr rfl, by simp⟩
          | some xc =>
              have hb : bSel.eval p env = some xc := hbe2.trans hxc
              have hv1 : e₁.eval p env = some (if vg = 0 then xc else xa) := by
                rw [hev1, eval_select_step, hvg, hxa, hb]
                rcases hvb with rfl | rfl <;> simp [asBool_zero, asBool_one, fr_one_ne_zero]
              right; refine ⟨xa, xc, if vg = 0 then xc else xa, xc, rfl, rfl, hv1, rfl, ?_⟩
              rcases hvb with rfl | rfl <;> simp [fr_one_ne_zero, fr_one_ne_zero.symm]
    · split at harm
      · next h2 =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h2
        simp only [Option.some.injEq, Prod.mk.injEq] at harm
        obtain ⟨rfl, rfl, rfl⟩ := harm
        have hae2 : aSel.eval p env = e₂.eval p env := by
          rcases h2.1 with rfl | hrs
          · rfl
          · rw [← Defs.resolve_eval hd aSel, hrs, Defs.resolve_eval hd e₂]
        refine ⟨fun hr => by subst hr; simpa using h2.2, vg, hvg, hvb, ?_⟩
        cases hxb : bSel.eval p env with
        | none =>
            left; refine ⟨Or.inl rfl, ?_⟩
            rw [hev1, eval_select_step, hvg, hxb]
            cases aSel.eval p env <;> cases e₂.eval p env <;> simp
        | some xb =>
            cases hxc : e₂.eval p env with
            | none => left; exact ⟨Or.inr rfl, by simp⟩
            | some xc =>
                have ha : aSel.eval p env = some xc := hae2.trans hxc
                have hv1 : e₁.eval p env = some (if vg = 0 then xb else xc) := by
                  rw [hev1, eval_select_step, hvg, ha, hxb]
                  rcases hvb with rfl | rfl <;> simp [asBool_zero, asBool_one, fr_one_ne_zero]
                right; refine ⟨xb, xc, if vg = 0 then xb else xc, xc, rfl, rfl, hv1, rfl, ?_⟩
                rcases hvb with rfl | rfl <;> simp [fr_one_ne_zero, fr_one_ne_zero.symm]
      · cases harm
  · cases harm

private theorem asSelectDiffBoth_core (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {raw : Bool}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {e₁ e₂ g x y : Expr} {pos : Bool}
    (hb : asSelectDiffBoth D f raw e₁ e₂ = some (g, pos, x, y)) :
    (raw = false → Bounds.totalB f x = true ∧ Bounds.totalB f y = true) ∧
    ∃ vg, g.eval p env = some vg ∧ (vg = 0 ∨ vg = 1) ∧
      (((x.eval p env = none ∨ y.eval p env = none) ∧
          (match e₁.eval p env, e₂.eval p env with | some v₁, some v₂ => decide (v₁ = v₂) | _, _ => false) = false) ∨
       (∃ xa xc, x.eval p env = some xa ∧ y.eval p env = some xc ∧
          (match e₁.eval p env, e₂.eval p env with | some v₁, some v₂ => decide (v₁ = v₂) | _, _ => false) =
            if (pos = true ∧ vg = 1) ∨ (pos = false ∧ vg = 0) then decide (xa = xc) else true)) := by
  unfold asSelectDiffBoth at hb
  cases hr1 : D.resolve e₁ with
  | select g₁ a₁ b₁ =>
      cases hr2 : D.resolve e₂ with
      | select g₂ a₂ b₂ =>
          rw [hr1, hr2] at hb
          dsimp only at hb
          split at hb
          · next hgg =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hgg
            obtain ⟨⟨hgeq, hgb1⟩, hgb2⟩ := hgg
            obtain ⟨vg, hvg⟩ := Bounds.totalB_eval p hf g₁ hgb2
            have hvb := Bounds.isBit_spec p hf hgb1 hvg
            have hg2v : g₂.eval p env = some vg := by
              rw [← Defs.resolve_eval hd g₂, ← hgeq, Defs.resolve_eval hd g₁, hvg]
            have hev1 : e₁.eval p env = (Expr.select g₁ a₁ b₁).eval p env := by
              rw [← Defs.resolve_eval hd e₁, hr1]
            have hev2 : e₂.eval p env = (Expr.select g₂ a₂ b₂).eval p env := by
              rw [← Defs.resolve_eval hd e₂, hr2]
            split at hb
            · next hcase1 =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcase1
              obtain ⟨⟨rfl, hbtot⟩, hraw⟩ := hcase1
              simp only [Option.some.injEq, Prod.mk.injEq] at hb
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
              obtain ⟨vb, hvb_eval⟩ := Bounds.totalB_eval p hf b₁ hbtot
              refine ⟨fun hr => by subst hr; simpa using hraw, vg, hvg, hvb, ?_⟩
              cases hxa : a₁.eval p env with
              | none =>
                  left; refine ⟨Or.inl rfl, ?_⟩
                  rw [hev1, eval_select_step, hvg, hxa]; simp
              | some xa =>
                  cases hxc : a₂.eval p env with
                  | none =>
                      left; refine ⟨Or.inr rfl, ?_⟩
                      rw [hev2, eval_select_step, hg2v, hxc]
                      cases e₁.eval p env <;> simp
                  | some xc =>
                      right; refine ⟨xa, xc, rfl, rfl, ?_⟩
                      rw [hev1, hev2]
                      simp only [eval_select_step, hvg, hg2v, hxa, hxc, hvb_eval,
                        Option.bind_some, Option.pure_def]
                      rcases hvb with rfl | rfl <;> simp [asBool_zero, asBool_one, fr_one_ne_zero, fr_one_ne_zero.symm]
            · split at hb
              · next hcase2 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hcase2
                obtain ⟨⟨rfl, hatot⟩, hraw⟩ := hcase2
                simp only [Option.some.injEq, Prod.mk.injEq] at hb
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
                obtain ⟨va, hva_eval⟩ := Bounds.totalB_eval p hf a₁ hatot
                refine ⟨fun hr => by subst hr; simpa using hraw, vg, hvg, hvb, ?_⟩
                cases hxb : b₁.eval p env with
                | none =>
                    left; refine ⟨Or.inl rfl, ?_⟩
                    rw [hev1, eval_select_step, hvg, hva_eval, hxb]
                    cases e₂.eval p env <;> simp
                | some xb =>
                    cases hxc : b₂.eval p env with
                    | none =>
                        left; refine ⟨Or.inr rfl, ?_⟩
                        rw [hev2, eval_select_step, hg2v, hva_eval, hxc]
                        cases e₁.eval p env <;> simp
                    | some xc =>
                        right; refine ⟨xb, xc, rfl, rfl, ?_⟩
                        rw [hev1, hev2, eval_select_step, eval_select_step, hvg, hg2v, hva_eval, hxb, hxc]
                        rcases hvb with rfl | rfl
                        · simp [asBool_zero]
                        · simp [asBool_one, fr_one_ne_zero]
              · cases hb
          · cases hb
      | _ => rw [hr1, hr2] at hb; cases hb
  | _ => rw [hr1] at hb; cases hb

private theorem asSelectDiffEq_spec (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {raw : Bool}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {s : Stmt} {g a c : Expr} {pos : Bool}
    (h : asSelectDiffEq D f raw s = some (g, pos, a, c)) :
    (raw = false → Bounds.totalB f a = true ∧ Bounds.totalB f c = true) ∧
    s.isCheck = true ∧
    ∃ vg, g.eval p env = some vg ∧ (vg = 0 ∨ vg = 1) ∧
      (((a.eval p env = none ∨ c.eval p env = none) ∧ checkOk p env s = false) ∨
       (∃ xa xc, a.eval p env = some xa ∧ c.eval p env = some xc ∧
         checkOk p env s = if (pos = true ∧ vg = 1) ∨ (pos = false ∧ vg = 0) then decide (xa = xc) else true)) := by
  cases s with
  | constrain e r =>
      cases r with
      | zero =>
          unfold asSelectDiffEq at h
          simp only [Option.bind_eq_bind] at h
          obtain ⟨⟨e₁, e₂⟩, hmn, hrest⟩ := bind_some_elim h
          have hev := asDiffRaw_checkOk p hd hmn
          rcases option_orelse_eq_some hrest with hb | hrest2
          · obtain ⟨htot, vg, hvg, hvb, hcore⟩ := asSelectDiffBoth_core p hd hf hb
            exact ⟨htot, rfl, vg, hvg, hvb, by simpa [hev] using hcore⟩
          · rcases option_orelse_eq_some hrest2 with h2 | h3
            · cases hr1 : D.resolve e₁ with
              | select g₁ a₁ b₁ =>
                  rw [hr1] at h2
                  obtain ⟨⟨pos0, x0, y0⟩, harm, hm⟩ := Option.map_eq_some_iff.mp h2
                  simp only [Prod.mk.injEq] at hm
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
                  obtain ⟨htot, vg, hvg, hvb, hcore⟩ := asSelectDiffArm_core p hd hf hr1 harm
                  refine ⟨htot, rfl, vg, hvg, hvb, ?_⟩
                  rcases hcore with ⟨hna, hchk⟩ | ⟨xa, xc, v₁, v₂, hxa, hxc, hv1, hv2, hchk⟩
                  · exact Or.inl ⟨hna, by simpa [hev] using hchk⟩
                  · exact Or.inr ⟨xa, xc, hxa, hxc, by simp [hev, hv1, hv2, hchk]⟩
              | _ => rw [hr1] at h2; cases h2
            · cases hr2 : D.resolve e₂ with
              | select g₂ a₂ b₂ =>
                  rw [hr2] at h3
                  obtain ⟨⟨pos0, x0, y0⟩, harm, hm⟩ := Option.map_eq_some_iff.mp h3
                  simp only [Prod.mk.injEq] at hm
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
                  obtain ⟨htot, vg, hvg, hvb, hcore⟩ := asSelectDiffArm_core p hd hf hr2 harm
                  refine ⟨fun hr => And.symm (htot hr), rfl, vg, hvg, hvb, ?_⟩
                  rcases hcore with ⟨hna, hchk⟩ | ⟨xa, xc, v₂, v₁, hxa, hxc, hv2, hv1, hchk⟩
                  · left; refine ⟨hna.symm, ?_⟩
                    rw [hev]
                    cases h1e : e₁.eval p env <;> cases h2e : e₂.eval p env <;> simp_all
                    exact Ne.symm ‹_›
                  · right; refine ⟨xc, xa, hxc, hxa, ?_⟩
                    rw [hev, hv1, hv2]
                    dsimp only
                    have hcm1 : decide (v₁ = v₂) = decide (v₂ = v₁) := by simp [eq_comm]
                    have hcm2 : decide (xa = xc) = decide (xc = xa) := by simp [eq_comm]
                    rw [hcm1, hchk, hcm2]
              | _ => rw [hr2] at h3; cases h3
      | _ => simp [asSelectDiffEq] at h
  | _ => simp [asSelectDiffEq] at h

theorem asGuardedEqWith_spec (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {raw : Bool}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {s : Stmt} {g a c : Expr} {pos : Bool}
    (h : asGuardedEqWith D f raw s = some (g, pos, a, c)) :
    (raw = false → Bounds.totalB f a = true ∧ Bounds.totalB f c = true) ∧
    s.isCheck = true ∧
    ∃ vg, g.eval p env = some vg ∧ (vg = 0 ∨ vg = 1) ∧
      (((a.eval p env = none ∨ c.eval p env = none) ∧ checkOk p env s = false) ∨
       (∃ xa xc, a.eval p env = some xa ∧ c.eval p env = some xc ∧
         checkOk p env s = if (pos = true ∧ vg = 1) ∨ (pos = false ∧ vg = 0) then decide (xa = xc) else true)) := by
  unfold asGuardedEqWith at h
  rcases option_orelse_eq_some h with hleft | hright
  · obtain ⟨⟨g0, pos0, d⟩, hsh, hm⟩ := bind_some_elim hleft
    obtain ⟨⟨a0, c0⟩, had, hm⟩ := Option.map_eq_some_iff.mp hm
    simp only [Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨e, rfl, hgb1, hgb2, hshape⟩ := asGuardedEqShape_cases hsh
    have hev : (D.resolve e).eval p env = e.eval p env := Defs.resolve_eval hd e
    obtain ⟨vg, hvg⟩ := Bounds.totalB_eval p hf _ hgb2
    have hvb := Bounds.isBit_spec p hf hgb1 hvg
    have htot : raw = false → Bounds.totalB f a0 = true ∧ Bounds.totalB f c0 = true := by
      intro hr; subst hr
      unfold asDiff at had
      cases hmd : matchDiff (D.resolve d) with
      | none => rw [hmd] at had; cases had
      | some p0 =>
          rcases p0 with ⟨a1, rhs⟩; rw [hmd] at had
          cases rhs with
          | inl c1 =>
              by_cases hbt : (Bounds.totalB f a1 && Bounds.totalB f c1) = true
              · simp only [hbt, ite_true] at had
                cases had; simpa [Bool.and_eq_true] using hbt
              · have hbt' : (Bounds.totalB f a1 && Bounds.totalB f c1) = false := Bool.eq_false_iff.mpr hbt
                simp [hbt'] at had
          | inr k =>
              by_cases hbt : Bounds.totalB f a1 = true
              · simp only [hbt, ite_true] at had
                cases had; exact ⟨hbt, by simp [canon, Bounds.totalB]⟩
              · have hbt' : Bounds.totalB f a1 = false := Bool.eq_false_iff.mpr hbt
                simp [hbt'] at had
    refine ⟨htot, rfl, vg, hvg, hvb, ?_⟩
    have hdiff : ((a0.eval p env = none ∨ c0.eval p env = none) ∧ d.eval p env = none) ∨
        (∃ xa xc, a0.eval p env = some xa ∧ c0.eval p env = some xc ∧ d.eval p env = some (xa + -xc)) := by
      cases raw
      · exact Or.inr (asDiff_spec p hd hf (by simpa using had))
      · exact asDiffRaw_spec p hd (by simpa using had)
    rcases hdiff with ⟨hna, hdn⟩ | ⟨xa, xc, hxa, hxc, hxd⟩
    · left; refine ⟨hna, ?_⟩
      simp only [checkOk_constrain]
      rcases hshape with ⟨hres, _⟩ | ⟨hres, _⟩ | ⟨hres, _⟩ | ⟨hres, _⟩
      · rw [← hev, hres, eval_mul_step, hvg, hdn]; simp [holdsv]
      · rw [← hev, hres, eval_mul_step, hdn]; simp [holdsv]
      · rw [← hev, hres, eval_select_step, hvg, hdn]; simp [holdsv]
      · rw [← hev, hres, eval_select_step, hvg, hdn]; simp [holdsv]
    · right; refine ⟨xa, xc, hxa, hxc, ?_⟩
      simp only [checkOk_constrain]
      rcases hshape with ⟨hres, rfl⟩ | ⟨hres, rfl⟩ | ⟨hres, rfl⟩ | ⟨hres, rfl⟩
      · rw [← hev, hres, eval_mul_step, hvg, hxd]
        rcases hvb with rfl | rfl
        · simp [Fr.zero_mul, holdsv, Range.holds, fr_one_ne_zero.symm]
        · simp [Fr.one_mul, holdsv, Range.holds, fr_add_neg_eq_zero, fr_one_ne_zero]
      · rw [← hev, hres, eval_mul_step, hvg, hxd]
        rcases hvb with rfl | rfl
        · simp [Fr.mul_zero, holdsv, Range.holds, fr_one_ne_zero.symm]
        · simp [Fr.mul_one, holdsv, Range.holds, fr_add_neg_eq_zero, fr_one_ne_zero]
      · rw [← hev, hres, eval_select_step, hvg, hxd]
        rcases hvb with rfl | rfl
        · simp [asBool_zero, Fr.ofInt_zero, holdsv, Range.holds, fr_one_ne_zero.symm]
        · simp [asBool_one, Fr.ofInt_zero, holdsv, Range.holds, fr_add_neg_eq_zero, fr_one_ne_zero]
      · rw [← hev, hres, eval_select_step, hvg, hxd]
        rcases hvb with rfl | rfl
        · simp [asBool_zero, Fr.ofInt_zero, holdsv, Range.holds, fr_add_neg_eq_zero]
        · simp [asBool_one, Fr.ofInt_zero, holdsv, Range.holds, fr_one_ne_zero]
  · exact asSelectDiffEq_spec p hd hf hright

theorem asGuardedEq_spec (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {s : Stmt} {g a c : Expr} {pos : Bool}
    (h : asGuardedEq D f s = some (g, pos, a, c)) :
    s.isCheck = true ∧
    ∃ vg xa xc,
      g.eval p env = some vg ∧ (vg = 0 ∨ vg = 1) ∧
      a.eval p env = some xa ∧ c.eval p env = some xc ∧
      (checkOk p env s = if (pos = true ∧ vg = 1) ∨ (pos = false ∧ vg = 0) then decide (xa = xc) else true) := by
  obtain ⟨htot, hchk, vg, hvg, hvb, hrest⟩ := asGuardedEqWith_spec p hd hf h
  obtain ⟨haT, hcT⟩ := htot rfl
  obtain ⟨xa, hxa⟩ := Bounds.totalB_eval p hf a haT
  obtain ⟨xc, hxc⟩ := Bounds.totalB_eval p hf c hcT
  rcases hrest with ⟨hn, _⟩ | ⟨xa', xc', hxa', hxc', hok⟩
  · rcases hn with hna | hnc
    · rw [hxa] at hna; cases hna
    · rw [hxc] at hnc; cases hnc
  · exact ⟨hchk, vg, xa', xc', hvg, hvb, hxa', hxc', hok⟩

theorem sharedEqArms_spec (p : Prims) (env : Env) {pos1 : Bool} {a1 c1 a2 c2 tArm fArm common : Expr}
    {xa1 xc1 xa2 xc2 : Fr} (ha1 : a1.eval p env = some xa1) (hc1 : c1.eval p env = some xc1)
    (ha2 : a2.eval p env = some xa2) (hc2 : c2.eval p env = some xc2)
    (h : sharedEqArms pos1 a1 c1 a2 c2 = some (tArm, fArm, common)) :
    ∃ vt vf vcom,
      tArm.eval p env = some vt ∧ fArm.eval p env = some vf ∧ common.eval p env = some vcom ∧
      (if pos1 then decide (vt = vcom) else decide (vf = vcom)) = decide (xa1 = xc1) ∧
      (if pos1 then decide (vf = vcom) else decide (vt = vcom)) = decide (xa2 = xc2) := by
  unfold sharedEqArms at h
  dsimp only at h
  by_cases h1 : c1 == c2
  · have hc := eq_of_beq h1; subst hc
    have hxc : xc1 = xc2 := by rw [hc1] at hc2; cases hc2; rfl
    subst hxc
    simp only [h1, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    cases pos1
    · simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨xa2, xa1, xc1, ha2, ha1, hc1, rfl, rfl⟩
    · simp only [ite_true] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨xa1, xa2, xc1, ha1, ha2, hc1, rfl, rfl⟩
  · by_cases h2 : a1 == a2
    · have ha := eq_of_beq h2; subst ha
      have hxa : xa1 = xa2 := by rw [ha1] at ha2; cases ha2; rfl
      subst hxa
      simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      cases pos1
      · simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨xc2, xc1, xa1, hc2, hc1, ha1, by simp [eq_comm], by simp [eq_comm]⟩
      · simp only [ite_true] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨xc1, xc2, xa1, hc1, hc2, ha1, by simp [eq_comm], by simp [eq_comm]⟩
    · by_cases h3 : a1 == c2
      · have hac := eq_of_beq h3; subst hac
        have hxac : xa1 = xc2 := by rw [ha1] at hc2; cases hc2; rfl
        subst hxac
        simp only [h1, h2, h3, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        cases pos1
        · simp only [Bool.false_eq_true, ite_false] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨xa2, xc1, xa1, ha2, hc1, ha1, by simp [eq_comm], rfl⟩
        · simp only [ite_true] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨xc1, xa2, xa1, hc1, ha2, ha1, by simp [eq_comm], rfl⟩
      · by_cases h4 : c1 == a2
        · have hca := eq_of_beq h4; subst hca
          have hxca : xc1 = xa2 := by rw [hc1] at ha2; cases ha2; rfl
          subst hxca
          simp only [h1, h2, h3, h4, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          cases pos1
          · simp only [Bool.false_eq_true, ite_false] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨xc2, xa1, xc1, hc2, ha1, hc1, rfl, by simp [eq_comm]⟩
          · simp only [ite_true] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨xa1, xc2, xc1, ha1, hc2, hc1, rfl, by simp [eq_comm]⟩
        · simp [h1, h2, h3, h4] at h

private theorem sharedEqArms_eval_none (p : Prims) (env : Env) {pos1 : Bool}
    {a1 c1 a2 c2 tArm fArm common : Expr}
    (h : sharedEqArms pos1 a1 c1 a2 c2 = some (tArm, fArm, common))
    (hn : a1.eval p env = none ∨ c1.eval p env = none ∨ a2.eval p env = none ∨ c2.eval p env = none) :
    tArm.eval p env = none ∨ fArm.eval p env = none ∨ common.eval p env = none := by
  unfold sharedEqArms at h
  dsimp only at h
  by_cases h1 : c1 == c2
  · have hc := eq_of_beq h1; subst hc
    simp only [h1, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    cases pos1 <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h <;>
      · rcases hn with h0 | h0 | h0 | h0 <;> simp [h0]
  · by_cases h2 : a1 == a2
    · have ha := eq_of_beq h2; subst ha
      simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      cases pos1 <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;>
        obtain ⟨rfl, rfl, rfl⟩ := h <;>
        · rcases hn with h0 | h0 | h0 | h0 <;> simp [h0]
    · by_cases h3 : a1 == c2
      · have hac := eq_of_beq h3; subst hac
        simp only [h1, h2, h3, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        cases pos1 <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;>
          obtain ⟨rfl, rfl, rfl⟩ := h <;>
          · rcases hn with h0 | h0 | h0 | h0 <;> simp [h0]
      · by_cases h4 : c1 == a2
        · have hca := eq_of_beq h4; subst hca
          simp only [h1, h2, h3, h4, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          cases pos1 <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;>
            obtain ⟨rfl, rfl, rfl⟩ := h <;>
            · rcases hn with h0 | h0 | h0 | h0 <;> simp [h0]
        · simp [h1, h2, h3, h4] at h

private theorem eqShape_eval (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {raw : Bool}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {s : Stmt} {g d a c : Expr} {pos : Bool}
    (hsh : asGuardedEqShape D f s = some (g, pos, d))
    (hrd : D.resolve d = .eq a c)
    (_htot : raw = true ∨ (Bounds.totalB f a = true ∧ Bounds.totalB f c = true)) :
    s.isCheck = true ∧
    ∃ vg, g.eval p env = some vg ∧ (vg = 0 ∨ vg = 1) ∧
      (((a.eval p env = none ∨ c.eval p env = none) ∧ checkOk p env s = false) ∨
       (∃ xa xc, a.eval p env = some xa ∧ c.eval p env = some xc ∧
         checkOk p env s = if (pos = true ∧ vg = 1) ∨ (pos = false ∧ vg = 0) then decide (xa ≠ xc) else true)) := by
  obtain ⟨e, rfl, hgb1, hgb2, hshape⟩ := asGuardedEqShape_cases hsh
  have hev : (D.resolve e).eval p env = e.eval p env := Defs.resolve_eval hd e
  have hdev : (D.resolve d).eval p env = d.eval p env := Defs.resolve_eval hd d
  obtain ⟨vg, hvg⟩ := Bounds.totalB_eval p hf g hgb2
  have hvb := Bounds.isBit_spec p hf hgb1 hvg
  refine ⟨rfl, vg, hvg, hvb, ?_⟩
  cases ha : a.eval p env with
  | none =>
      have hdn : d.eval p env = none := by rw [← hdev, hrd]; simp [ha]
      left; refine ⟨Or.inl rfl, ?_⟩
      simp only [checkOk_constrain]
      rcases hshape with ⟨hres, _⟩ | ⟨hres, _⟩ | ⟨hres, _⟩ | ⟨hres, _⟩
      · rw [← hev, hres, eval_mul_step, hvg, hdn]; simp [holdsv]
      · rw [← hev, hres, eval_mul_step, hdn]; simp [holdsv]
      · rw [← hev, hres, eval_select_step, hvg, hdn]; simp [holdsv]
      · rw [← hev, hres, eval_select_step, hvg, hdn]; simp [holdsv]
  | some xa =>
      cases hc : c.eval p env with
      | none =>
          have hdn : d.eval p env = none := by rw [← hdev, hrd]; simp [ha, hc]
          left; refine ⟨Or.inr rfl, ?_⟩
          simp only [checkOk_constrain]
          rcases hshape with ⟨hres, _⟩ | ⟨hres, _⟩ | ⟨hres, _⟩ | ⟨hres, _⟩
          · rw [← hev, hres, eval_mul_step, hvg, hdn]; simp [holdsv]
          · rw [← hev, hres, eval_mul_step, hdn]; simp [holdsv]
          · rw [← hev, hres, eval_select_step, hvg, hdn]; simp [holdsv]
          · rw [← hev, hres, eval_select_step, hvg, hdn]; simp [holdsv]
      | some xc =>
          have hdv : d.eval p env = some (Fr.ofBool (decide (xa = xc))) := by
            rw [← hdev, hrd]; simp [ha, hc]
          right; refine ⟨xa, xc, rfl, rfl, ?_⟩
          simp only [checkOk_constrain]
          rcases hshape with ⟨hres, rfl⟩ | ⟨hres, rfl⟩ | ⟨hres, rfl⟩ | ⟨hres, rfl⟩ <;>
          · rw [← hev, hres]
            rcases hvb with rfl | rfl <;>
              by_cases heq : xa = xc <;>
              simp [hvg, hdv, asBool_zero, asBool_one, Fr.ofInt_zero, Fr.mul_zero, Fr.mul_one,
                  holdsv, Range.holds, Fr.ofBool, heq, fr_one_ne_zero, fr_one_ne_zero.symm]

private theorem mergeGuardedEqCmp_ok (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {raw : Bool}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {s t m : Stmt}
    (h : mergeGuardedEqCmp D f raw s t = some m) :
    s.isCheck = true ∧ t.isCheck = true ∧ m.isCheck = true ∧
      checkOk p env m = (checkOk p env s && checkOk p env t) := by
  unfold mergeGuardedEqCmp at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨g1, pos1, d1⟩, hs1, h⟩ := bind_some_elim h
  obtain ⟨⟨g2, pos2, d2⟩, ht2, h⟩ := bind_some_elim h
  split at h
  · cases h
  · have hchk' : D.resolve g1 = D.resolve g2 ∧ pos1 ≠ pos2 := by
      cases hb : (D.resolve g1 == D.resolve g2 && pos1 != pos2) <;> simp_all [Bool.and_eq_true]
    obtain ⟨hgeq, hpne⟩ := hchk'
    cases hr1 : D.resolve d1 with
    | eq a1 c1 =>
        cases hr2 : D.resolve d2 with
        | eq a2 c2 =>
            rw [hr1, hr2] at h
            dsimp only at h
            split at h
            · next htot =>
              have htot' : raw = true ∨ (Bounds.totalB f a1 = true ∧ Bounds.totalB f c1 = true) := by
                cases raw <;> simp_all [Bool.and_eq_true]
              have htot2 : raw = true ∨ (Bounds.totalB f a2 = true ∧ Bounds.totalB f c2 = true) := by
                cases raw <;> simp_all [Bool.and_eq_true]
              obtain ⟨⟨tArm, fArm, common⟩, hsh, hm⟩ := bind_some_elim h
              simp only [Option.pure_def, Option.some.injEq] at hm; subst hm
              obtain ⟨hsChk, vg1, hg1, hvb1, hrest1⟩ := eqShape_eval p hd hf hs1 hr1 htot'
              obtain ⟨htChk, vg2, hg2, _, hrest2⟩ := eqShape_eval p hd hf ht2 hr2 htot2
              have hvg : vg1 = vg2 := by
                have hg12 : g1.eval p env = g2.eval p env := by
                  rw [← Defs.resolve_eval hd g1, hgeq, Defs.resolve_eval hd g2]
                rw [hg1] at hg12; rw [hg2] at hg12; cases hg12; rfl
              subst hvg
              refine ⟨hsChk, htChk, rfl, ?_⟩
              have hmNone : (a1.eval p env = none ∨ c1.eval p env = none ∨
                  a2.eval p env = none ∨ c2.eval p env = none) →
                  checkOk p env (.constrain (.eq (.select g1 tArm fArm) common) .zero) = false := by
                intro hn
                simp only [checkOk_constrain]
                rcases sharedEqArms_eval_none p env hsh hn with htn | hfn | hcn
                · simp [holdsv, hg1, htn, Option.bind_eq_bind]
                · cases ht : tArm.eval p env <;>
                    simp [holdsv, hg1, ht, hfn, Option.bind_eq_bind]
                · cases ht : tArm.eval p env <;> cases hf0 : fArm.eval p env <;>
                    rcases hvb1 with rfl | rfl <;>
                    simp [holdsv, hg1, ht, hf0, hcn, asBool_zero, asBool_one, Option.bind_eq_bind]
              rcases hrest1 with ⟨hn1, hok1⟩ | ⟨xa1, xc1, ha1, hc1, hok1⟩
              · cases hn1 with
                | inl h0 => simp [hmNone (Or.inl h0), hok1]
                | inr h0 => simp [hmNone (Or.inr (Or.inl h0)), hok1]
              · rcases hrest2 with ⟨hn2, hok2⟩ | ⟨xa2, xc2, ha2, hc2, hok2⟩
                · cases hn2 with
                  | inl h0 => simp [hmNone (Or.inr (Or.inr (Or.inl h0))), hok2]
                  | inr h0 => simp [hmNone (Or.inr (Or.inr (Or.inr h0))), hok2]
                · obtain ⟨vt, vf, vcom, hvt, hvf, hvcom, hm1, hm2⟩ :=
                    sharedEqArms_spec p env ha1 hc1 ha2 hc2 hsh
                  simp only [checkOk_constrain]
                  rcases hvb1 with rfl | rfl
                  · simp only [hg1, hvt, hvf, hvcom, asBool_zero, Option.bind_eq_bind,
                      Option.bind_some, Option.pure_def, holdsv, Range.holds, Expr.eval_select,
                      Expr.eval_eq]
                    cases pos1 <;> cases pos2 <;>
                      simp_all [Fr.ofBool, fr_one_ne_zero, fr_one_ne_zero.symm] <;>
                      by_cases h1 : vf = vcom <;> by_cases h2 : vt = vcom <;> simp_all [Fr.ofBool, fr_one_ne_zero]
                  · simp only [hg1, hvt, hvf, hvcom, asBool_one, Option.bind_eq_bind,
                      Option.bind_some, Option.pure_def, holdsv, Range.holds, Expr.eval_select,
                      Expr.eval_eq]
                    cases pos1 <;> cases pos2 <;>
                      simp_all [Fr.ofBool, fr_one_ne_zero] <;>
                      by_cases h1 : vf = vcom <;> by_cases h2 : vt = vcom <;> simp_all [Fr.ofBool, fr_one_ne_zero]
            · cases h
        | _ => rw [hr1, hr2] at h; cases h
    | _ => rw [hr1] at h; cases h

theorem mergeGuardedPairWith_ok (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {raw : Bool}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {s t m : Stmt}
    (h : mergeGuardedPairWith D f raw s t = some m) :
    s.isCheck = true ∧ t.isCheck = true ∧ m.isCheck = true ∧
      checkOk p env m = (checkOk p env s && checkOk p env t) := by
  unfold mergeGuardedPairWith at h
  rcases option_orelse_eq_some h with hleft | hright
  · simp only [Option.bind_eq_bind] at hleft
    obtain ⟨⟨g1, pos1, a1, c1⟩, hs1, hleft⟩ := bind_some_elim hleft
    obtain ⟨⟨g2, pos2, a2, c2⟩, ht2, hleft⟩ := bind_some_elim hleft
    cases hchk : (D.resolve g1 == D.resolve g2 && pos1 != pos2)
    · simp [hchk] at hleft
    · simp only [hchk, Bool.not_true, Bool.false_eq_true, ite_false] at hleft
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hchk
      obtain ⟨hgeq, hpne⟩ := hchk
      obtain ⟨_, hsChk, vg1, hg1, hvb1, hrest1⟩ := asGuardedEqWith_spec p hd hf hs1
      obtain ⟨_, htChk, vg2, hg2, _, hrest2⟩ := asGuardedEqWith_spec p hd hf ht2
      have hvg : vg1 = vg2 := by
        have hg12 : g1.eval p env = g2.eval p env := by
          rw [← Defs.resolve_eval hd g1, hgeq, Defs.resolve_eval hd g2]
        rw [hg1] at hg12; rw [hg2] at hg12; cases hg12; rfl
      subst hvg
      by_cases hsame : ((a1 == a2 && c1 == c2) || (a1 == c2 && c1 == a2)) = true
      · simp only [hsame, ite_true, Option.pure_def, Option.some.injEq] at hleft
        subst hleft
        refine ⟨hsChk, htChk, rfl, ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsame
        have h21_12 : a2.eval p env = a1.eval p env ∧ c2.eval p env = c1.eval p env ∨
            a2.eval p env = c1.eval p env ∧ c2.eval p env = a1.eval p env := by
          rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        simp only [checkOk_constrain]
        rcases hrest1 with ⟨hn1, hok1⟩ | ⟨xa1, xc1, ha1, hc1, hok1⟩
        · cases hn1 with
          | inl h0 => simp [h0, holdsv, hok1]
          | inr h0 =>
              simp only [h0, holdsv, hok1, Option.bind_eq_bind, Bool.false_and, Expr.eval_add,
                  Expr.eval_neg]
              cases a1.eval p env <;> simp
        · rcases hrest2 with ⟨hn2, hok2⟩ | ⟨xa2, xc2, ha2, hc2, hok2⟩
          · rcases h21_12 with ⟨ea, ec⟩ | ⟨ea, ec⟩ <;> rcases hn2 with h0 | h0
            · rw [ea] at h0; simp [h0, holdsv, hok2]
            · rw [ec] at h0; cases a1.eval p env <;> simp [h0, holdsv, hok2]
            · rw [ea] at h0; cases a1.eval p env <;> simp [h0, holdsv, hok2]
            · rw [ec] at h0; simp [h0, holdsv, hok2]
          · rcases h21_12 with ⟨ea, ec⟩ | ⟨ea, ec⟩
            · have hxa : xa1 = xa2 := Option.some.inj (ha1.symm.trans (ea.symm.trans ha2))
              have hxc : xc1 = xc2 := Option.some.inj (hc1.symm.trans (ec.symm.trans hc2))
              subst hxa; subst hxc
              simp only [ha1, hc1, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                  Expr.eval_add, Expr.eval_neg]
              rcases hvb1 with rfl | rfl <;> cases pos1 <;> cases pos2 <;>
                simp_all [holdsv, Range.holds, fr_add_neg_eq_zero, fr_one_ne_zero, fr_one_ne_zero.symm]
            · have hxa : xa1 = xc2 := Option.some.inj (ha1.symm.trans (ec.symm.trans hc2))
              have hxc : xc1 = xa2 := Option.some.inj (hc1.symm.trans (ea.symm.trans ha2))
              subst hxa; subst hxc
              simp only [ha1, hc1, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                  Expr.eval_add, Expr.eval_neg]
              rcases hvb1 with rfl | rfl <;> cases pos1 <;> cases pos2 <;>
                simp_all [holdsv, Range.holds, fr_add_neg_eq_zero, fr_one_ne_zero, fr_one_ne_zero.symm] <;>
                simp [eq_comm]
      · have hsame' : (a1 == a2 && c1 == c2 || a1 == c2 && c1 == a2) = false := Bool.eq_false_iff.mpr hsame
        simp only [hsame', Bool.false_eq_true, ite_false] at hleft
        obtain ⟨⟨tArm, fArm, common⟩, hsh, hm⟩ := bind_some_elim hleft
        simp only [Option.pure_def, Option.some.injEq] at hm
        subst hm
        refine ⟨hsChk, htChk, rfl, ?_⟩
        have hmNone : (a1.eval p env = none ∨ c1.eval p env = none ∨
            a2.eval p env = none ∨ c2.eval p env = none) →
            checkOk p env (.constrain (.add (.select g1 tArm fArm) (.neg common)) .zero) = false := by
          intro hn
          simp only [checkOk_constrain]
          rcases sharedEqArms_eval_none p env hsh hn with htn | hfn | hcn
          · simp [holdsv, hg1, htn, Option.bind_eq_bind]
          · cases ht : tArm.eval p env <;>
              simp [holdsv, hg1, ht, hfn, Option.bind_eq_bind]
          · cases ht : tArm.eval p env <;> cases hf0 : fArm.eval p env <;>
              rcases hvb1 with rfl | rfl <;>
              simp [holdsv, hg1, ht, hf0, hcn, asBool_zero, asBool_one, Option.bind_eq_bind]
        rcases hrest1 with ⟨hn1, hok1⟩ | ⟨xa1, xc1, ha1, hc1, hok1⟩
        · cases hn1 with
          | inl h0 => have := hmNone (Or.inl h0); simp [this, hok1]
          | inr h0 => have := hmNone (Or.inr (Or.inl h0)); simp [this, hok1]
        · rcases hrest2 with ⟨hn2, hok2⟩ | ⟨xa2, xc2, ha2, hc2, hok2⟩
          · cases hn2 with
            | inl h0 => have := hmNone (Or.inr (Or.inr (Or.inl h0))); simp [this, hok2]
            | inr h0 => have := hmNone (Or.inr (Or.inr (Or.inr h0))); simp [this, hok2]
          · obtain ⟨vt, vf, vcom, hvt, hvf, hvcom, hm1, hm2⟩ :=
              sharedEqArms_spec p env ha1 hc1 ha2 hc2 hsh
            simp only [checkOk_constrain]
            rcases hvb1 with rfl | rfl
            · simp only [hg1, hvt, hvf, hvcom, Option.bind_eq_bind, Option.bind_some,
                Option.pure_def, holdsv, Range.holds, Expr.eval_add, Expr.eval_neg,
                Expr.eval_select]
              rw [asBool_zero]
              cases pos1 <;> cases pos2 <;> simp_all [fr_add_neg_eq_zero, fr_one_ne_zero.symm]
            · simp only [hg1, hvt, hvf, hvcom, Option.bind_eq_bind, Option.bind_some,
                Option.pure_def, holdsv, Range.holds, Expr.eval_add, Expr.eval_neg,
                Expr.eval_select]
              rw [asBool_one]
              cases pos1 <;> cases pos2 <;> simp_all [fr_add_neg_eq_zero, fr_one_ne_zero]
  · exact mergeGuardedEqCmp_ok p hd hf hright

theorem mergeGuardedPair_ok (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {s t m : Stmt}
    (h : mergeGuardedPair D f s t = some m) :
    s.isCheck = true ∧ t.isCheck = true ∧ m.isCheck = true ∧
      checkOk p env m = (checkOk p env s && checkOk p env t) :=
  mergeGuardedPairWith_ok p hd hf h

private theorem asGuardedEqShape_spec_at (p : Prims) {Dt : Defs} {env_s : Env} {f : Bounds.UB}
    (hf : Bounds.Holds env_s f) {s : Stmt} {g d : Expr} {pos : Bool}
    (hsh : asGuardedEqShape Dt f s = some (g, pos, d)) :
    s.isCheck = true ∧
    ∃ vg, g.eval p env_s = some vg ∧ (vg = 0 ∨ vg = 1) ∧
      ∀ env_t, Defs.Valid p Dt env_t → (∀ v ∈ g.vars, env_t v = env_s v) →
      checkOk p env_t s =
        match d.eval p env_t with
        | none => false
        | some vd => if (pos = true ∧ vg = 1) ∨ (pos = false ∧ vg = 0) then decide (vd = 0) else true := by
  obtain ⟨e, rfl, hgb1, hgb2, hshape⟩ := asGuardedEqShape_cases hsh
  obtain ⟨vg, hvg⟩ := Bounds.totalB_eval p hf g hgb2
  have hvb := Bounds.isBit_spec p hf hgb1 hvg
  refine ⟨rfl, vg, hvg, hvb, fun env_t hdt hag => ?_⟩
  have hev : (Dt.resolve e).eval p env_t = e.eval p env_t := Defs.resolve_eval hdt e
  have hvgt : g.eval p env_t = some vg := (Expr.eval_congr_vars p g hag).trans hvg
  simp only [checkOk_constrain]
  cases hdv : d.eval p env_t with
  | none =>
      rcases hshape with ⟨hres, rfl⟩ | ⟨hres, rfl⟩ | ⟨hres, rfl⟩ | ⟨hres, rfl⟩
      · rw [← hev, hres, eval_mul_step, hvgt, hdv]; simp [holdsv]
      · rw [← hev, hres, eval_mul_step, hdv]; simp [holdsv]
      · rw [← hev, hres, eval_select_step, hvgt, hdv]; simp [holdsv]
      · rw [← hev, hres, eval_select_step, hvgt, hdv]; simp [holdsv]
  | some vd =>
      rcases hshape with ⟨hres, rfl⟩ | ⟨hres, rfl⟩ | ⟨hres, rfl⟩ | ⟨hres, rfl⟩
      · rw [← hev, hres, eval_mul_step, hvgt, hdv]
        rcases hvb with rfl | rfl <;>
          simp [Fr.zero_mul, Fr.one_mul, holdsv, Range.holds, fr_one_ne_zero.symm]
      · rw [← hev, hres, eval_mul_step, hvgt, hdv]
        rcases hvb with rfl | rfl <;>
          simp [Fr.mul_zero, Fr.mul_one, holdsv, Range.holds, fr_one_ne_zero.symm]
      · rw [← hev, hres, eval_select_step, hvgt, hdv]
        rcases hvb with rfl | rfl <;>
          simp [asBool_zero, asBool_one, Fr.ofInt_zero, holdsv, Range.holds, fr_one_ne_zero.symm]
      · rw [← hev, hres, eval_select_step, hvgt, hdv]
        rcases hvb with rfl | rfl <;>
          simp [asBool_zero, asBool_one, Fr.ofInt_zero, holdsv, Range.holds, fr_one_ne_zero]

private theorem sameDiffExpr_eval (p : Prims) {Dt : Defs} {env : Env}
    {a1 c1 x : Expr} {xa1 xc1 : Fr}
    (hsd : sameDiffExpr Dt a1 c1 x = true)
    (ha1 : a1.eval p env = some xa1) (hc1 : c1.eval p env = some xc1) :
    ∃ v, (Dt.resolve x).eval p env = some v ∧ (v = 0 ↔ xa1 = xc1) := by
  unfold sameDiffExpr at hsd
  cases had : asDiffRaw Dt x with
  | none => rw [had] at hsd; cases hsd
  | some p0 =>
      rcases p0 with ⟨a', c'⟩
      rw [had] at hsd
      dsimp only at hsd
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsd
      unfold asDiffRaw at had
      obtain ⟨⟨a0, rhs⟩, hmd, hm⟩ := Option.map_eq_some_iff.mp had
      simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have hnil : Defs.resolve [] (Dt.resolve x) = Dt.resolve x := by cases Dt.resolve x <;> rfl
      have hdv := matchDiff_eval p (D := []) (Defs.valid_nil p env) (d := Dt.resolve x)
        (hnil.symm ▸ hmd)
      have ha'c' : (a0.eval p env = some xa1 ∧ (diffRhs rhs).eval p env = some xc1) ∨
          (a0.eval p env = some xc1 ∧ (diffRhs rhs).eval p env = some xa1) := by
        rcases hsd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨ha1, hc1⟩
        · exact Or.inr ⟨hc1, ha1⟩
      rcases hdv with ⟨hn, _⟩ | ⟨xa, xc, hxa, hxc, hrx⟩
      · rcases ha'c' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hn with hn1 | hn2 <;>
          simp_all
      · rcases ha'c' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1] at hxa; rw [h2] at hxc; cases hxa; cases hxc
          exact ⟨xa1 + -xc1, hrx, fr_add_neg_eq_zero xa1 xc1⟩
        · rw [h1] at hxa; rw [h2] at hxc; cases hxa; cases hxc
          exact ⟨xc1 + -xa1, hrx, (fr_add_neg_eq_zero xc1 xa1).trans eq_comm⟩

theorem mergeGuardedEqMul_spec (p : Prims) {D Dt : Defs} {env_s : Env} {f : Bounds.UB}
    {bound : List Var} (hd : Defs.Valid p D env_s) (hf : Bounds.Holds env_s f) {s t m : Stmt}
    (h : mergeGuardedEqMul D Dt f bound s t = some m) :
    s.isCheck = true ∧ t.isCheck = true ∧ m.isCheck = true ∧
      ∃ bt : Bool,
        (∀ env_t, Defs.Valid p Dt env_t → (∀ v, v ∉ bound → env_t v = env_s v) → checkOk p env_t t = bt) ∧
        checkOk p env_s m = (checkOk p env_s s && bt) := by
  unfold mergeGuardedEqMul at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨g1, pos1, a1, c1⟩, hs1, h⟩ := bind_some_elim h
  obtain ⟨⟨g2, pos2, d2⟩, ht2, h⟩ := bind_some_elim h
  dsimp only at h
  cases hcmp : (D.resolve g1 == D.resolve g2 && pos1 != pos2)
  · simp [hcmp] at h
  · simp only [hcmp, Bool.not_true, Bool.false_eq_true, ite_false] at h
    cases hr2 : Dt.resolve d2 with
    | mul x y =>
        rw [hr2] at h
        dsimp only at h
        obtain ⟨⟨matched, other⟩, hpair, h⟩ := bind_some_elim h
        dsimp only at h
        cases htot : (Bounds.totalB f matched && Bounds.totalB f other &&
            (g2.vars ++ matched.vars ++ other.vars).all (fun v => !bound.contains v))
        · simp only [htot, Bool.not_false, ite_true] at h; cases h
        · simp only [htot, Bool.not_true, Bool.false_eq_true, ite_false, Option.pure_def,
            Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcmp htot
          obtain ⟨hgeq, hpne⟩ := hcmp
          obtain ⟨⟨htm, hto⟩, hdisj⟩ := htot
          obtain ⟨hsChk, vg1, xa1, xc1, hg1, hvb1, ha1, hc1, hok1⟩ := asGuardedEq_spec p hd hf hs1
          obtain ⟨htChk, vg2, hg2, _, hok2⟩ := asGuardedEqShape_spec_at p hf ht2
          have hdisj_mem : ∀ v ∈ g2.vars ++ matched.vars ++ other.vars, v ∉ bound := fun v hv => by
            have := List.all_eq_true.mp hdisj v hv
            simpa using this
          have hvg : vg1 = vg2 := by
            have hg12 : g1.eval p env_s = g2.eval p env_s := by
              rw [← Defs.resolve_eval hd g1, hgeq, Defs.resolve_eval hd g2]
            rw [hg1, hg2] at hg12; cases hg12; rfl
          subst hvg
          obtain ⟨vm, hvm⟩ := Bounds.totalB_eval p hf matched htm
          obtain ⟨vo, hvo⟩ := Bounds.totalB_eval p hf other hto
          have hvm_iff : (matched = Dt.resolve x ∧ other = Dt.resolve y ∧
              ∃ v, (Dt.resolve x).eval p env_s = some v ∧ (v = 0 ↔ xa1 = xc1)) ∨
              (matched = Dt.resolve y ∧ other = Dt.resolve x ∧
              ∃ v, (Dt.resolve y).eval p env_s = some v ∧ (v = 0 ↔ xa1 = xc1)) := by
            split at hpair
            · rename_i hsx
              simp only [Option.some.injEq, Prod.mk.injEq] at hpair
              obtain ⟨rfl, rfl⟩ := hpair
              exact Or.inl ⟨rfl, rfl, sameDiffExpr_eval p hsx ha1 hc1⟩
            · split at hpair
              · rename_i hsy
                simp only [Option.some.injEq, Prod.mk.injEq] at hpair
                obtain ⟨rfl, rfl⟩ := hpair
                exact Or.inr ⟨rfl, rfl, sameDiffExpr_eval p hsy ha1 hc1⟩
              · cases hpair
          let bt : Bool :=
            if (pos2 = true ∧ vg1 = 1) ∨ (pos2 = false ∧ vg1 = 0) then decide (vm * vo = 0) else true
          refine ⟨hsChk, htChk, rfl, bt, fun env_t hdt hag => ?_, ?_⟩
          · have hg2_t : ∀ v ∈ g2.vars, env_t v = env_s v := fun v hv =>
              hag v (hdisj_mem v (by simp [hv]))
            have hm_t : matched.eval p env_t = some vm :=
              (Expr.eval_congr_vars p matched (fun v hv =>
                hag v (hdisj_mem v (by simp [hv])))).trans hvm
            have ho_t : other.eval p env_t = some vo :=
              (Expr.eval_congr_vars p other (fun v hv =>
                hag v (hdisj_mem v (by simp [hv])))).trans hvo
            have hd2_ev : d2.eval p env_t = some (vm * vo) := by
              rw [← Defs.resolve_eval hdt d2, hr2, eval_mul_step,
                ← Defs.resolve_eval hdt x, ← Defs.resolve_eval hdt y]
              rcases hvm_iff with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
              · simp [hm_t, ho_t]
              · simp [hm_t, ho_t, Algebra.fr_mul_comm]
            rw [hok2 env_t hdt hg2_t, hd2_ev]
          · have hax : vm = 0 ↔ xa1 = xc1 := by
              rcases hvm_iff with ⟨hm_e, _, v, hv, hiff⟩ | ⟨hm_e, _, v, hv, hiff⟩
              · rw [← hm_e, hvm] at hv; cases hv; exact hiff
              · rw [← hm_e, hvm] at hv; cases hv; exact hiff
            dsimp only [bt]
            rw [hok1]
            simp only [checkOk_constrain]
            rcases hvb1 with rfl | rfl <;> cases pos1 <;> cases pos2 <;>
              (try exact absurd rfl hpne) <;>
              simp [hg1, hvm, hvo, asBool_zero, asBool_one, Option.bind_eq_bind, holdsv,
                  Range.holds, Fr.ofInt_one, Fr.mul_one, fr_one_ne_zero,
                  fr_one_ne_zero.symm] at hax ⊢ <;>
              by_cases hx : xa1 = xc1 <;> simp_all
    | _ => rw [hr2] at h; simp at h

theorem mergePartnerAt_spec (p : Prims) {D Dt : Defs} {env_s : Env} {f : Bounds.UB}
    {bound : List Var} (hd : Defs.Valid p D env_s) (hf : Bounds.Holds env_s f) {s t m : Stmt}
    (h : mergePartnerAt D Dt f bound s t = some m) :
    s.isCheck = true ∧ t.isCheck = true ∧ m.isCheck = true ∧
      ∃ bt : Bool,
        (∀ env_t, Defs.Valid p Dt env_t → (∀ v, v ∉ bound → env_t v = env_s v) → checkOk p env_t t = bt) ∧
        checkOk p env_s m = (checkOk p env_s s && bt) := by
  unfold mergePartnerAt at h
  rcases option_orelse_eq_some h with hleft | hright
  · split at hleft
    · rename_i hall
      obtain ⟨hs, ht, hm, hok⟩ := mergeGuardedPairWith_ok p hd hf hleft
      refine ⟨hs, ht, hm, checkOk p env_s t, fun env_t _ hag => ?_, hok⟩
      exact checkOk_congr p t (fun v hv => hag v (fun hb => by
        have := List.all_eq_true.mp hall v hv; simp_all))
    · cases hleft
  · exact mergeGuardedEqMul_spec p hd hf hright

theorem findPartner_spec (D : Defs) (f : Bounds.UB) (s : Stmt) :
    ∀ (Dt : Defs) (bound : List Var) (l : List Stmt) (m : Stmt) (l' : List Stmt),
      findPartner D f s Dt bound l = some (m, l') →
      ∃ pre t post, l = pre ++ t :: post ∧ l' = pre ++ post ∧
        mergePartnerAt D (pre.foldl Defs.after Dt) f (bound ++ pre.flatMap Stmt.binds) s t = some m
  | _, _, [], _, _, h => by simp [findPartner] at h
  | Dt, bound, t :: ts, m, l', h => by
      have later : (findPartner D f s (Dt.after t) (bound ++ t.binds) ts).map
            (fun r => (r.1, t :: r.2)) = some (m, l') →
          ∃ pre t' post, t :: ts = pre ++ t' :: post ∧ l' = pre ++ post ∧
            mergePartnerAt D (pre.foldl Defs.after Dt) f (bound ++ pre.flatMap Stmt.binds) s t' = some m := by
        intro h'
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h'
        obtain ⟨⟨m', r⟩, hr, rfl, rfl⟩ := h'
        obtain ⟨pre, t', post, rfl, rfl, hm⟩ :=
          findPartner_spec D f s (Dt.after t) (bound ++ t.binds) ts m' r hr
        exact ⟨t :: pre, t', post, rfl, rfl, by simpa [List.foldl_cons, List.flatMap_cons, List.append_assoc] using hm⟩
      simp only [findPartner] at h
      split at h
      · rename_i m' hm
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], t, ts, rfl, rfl, by simpa using hm⟩
      · exact later h

section Runner
variable {S : Type} {p : Prims} {envOf : S → Env} {step : S → Stmt → Option S}

private theorem runL_defs_agree (hs : StepOK p envOf step) :
    ∀ (pre : List Stmt) (D : Defs) (st st' : S),
      Defs.Valid p D (envOf st) →
      runL step pre st = some st' →
      Defs.Valid p (pre.foldl Defs.after D) (envOf st') ∧
      ∀ v, v ∉ pre.flatMap Stmt.binds → envOf st' v = envOf st v
  | [], _, st, st', hD, h => by
      simp only [runL, Option.some.injEq] at h; subst h
      exact ⟨hD, fun _ _ => rfl⟩
  | u :: pre, D, st, st', hD, h => by
      simp only [runL] at h
      cases hu : step st u with
      | none => simp [hu] at h
      | some st1 =>
          simp only [hu, Option.bind_some] at h
          have hD1 : Defs.Valid p (D.after u) (envOf st1) := Defs.valid_after hs hD hu
          obtain ⟨hDf, hag⟩ := runL_defs_agree hs pre (D.after u) st1 st' hD1 h
          refine ⟨hDf, fun v hv => ?_⟩
          simp only [List.flatMap_cons, List.mem_append, not_or] at hv
          exact (hag v hv.2).trans (hs.keeps st st1 u hu v hv.1)

private theorem runL_split_check (hs : StepOK p envOf step) {t : Stmt} (ht : t.isCheck = true) (b : Bool) :
    ∀ (pre post : List Stmt) (st : S),
      (∀ st', runL step pre st = some st' → checkOk p (envOf st') t = b) →
      runL step (pre ++ t :: post) st =
        if b then runL step (pre ++ post) st else none
  | [], post, st, hb => by
      have hbt := hb st rfl
      simp only [List.nil_append, runL, hs.check st t ht, hbt]
      split <;> simp
  | u :: pre, post, st, hb => by
      simp only [List.cons_append, runL]
      cases hu : step st u with
      | none => cases b <;> simp
      | some st1 =>
          simp only [Option.bind_some]
          rw [runL_split_check hs ht b pre post st1 (fun st' hpre => hb st' (by simp [runL, hu, hpre]))]

private theorem step_binds_ok (hs : StepOK p envOf step) (hb : ∀ (f : Bounds.UB) st s s',
    Bounds.Holds (envOf s) f → step s st = some s' → Bounds.Holds (envOf s') (Bounds.stmt f st).2) :
    ∀ (n : Nat) (D : Defs) (f : Bounds.UB) (L : List Stmt) (st : S),
      Defs.Valid p D (envOf st) → Bounds.Holds (envOf st) f →
      runL step (mergeGo n D f L) st = runL step L st
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, [], _, _, _ => rfl
  | n + 1, D, f, s :: rest, st, hD, hf => by
      simp only [mergeGo]
      split
      · rename_i hcheck
        split
        · rename_i m rest' hfnd
          obtain ⟨pre, t, post, rfl, rfl, hm⟩ := findPartner_spec D f s D [] rest m rest' hfnd
          simp only [List.nil_append] at hm
          obtain ⟨_, ht, hmc, bt, hbt, hok⟩ := mergePartnerAt_spec p hD hf hm
          simp only [runL, hs.check st m hmc, hs.check st s hcheck, hok]
          by_cases h1 : checkOk p (envOf st) s = true
          · simp only [h1, Bool.true_and, ite_true, Option.bind_some]
            have hbt_pre : ∀ st', runL step pre st = some st' → checkOk p (envOf st') t = bt := by
              intro st' hpre
              obtain ⟨hD', hag'⟩ := runL_defs_agree hs pre D st st' hD hpre
              exact hbt (envOf st') hD' hag'
            rw [runL_split_check hs ht bt pre post st hbt_pre]
            cases bt <;> simp [step_binds_ok hs hb n D f _ st hD hf]
          · simp [h1]
        · simp only [runL, hs.check st s hcheck]
          by_cases hok : checkOk p (envOf st) s = true
          · simp only [hok, ite_true, Option.bind_some]
            have hf' : Bounds.Holds (envOf st) (Bounds.stmt f s).2 := by
              refine hb f s st st hf ?_
              rw [hs.check st s hcheck, hok]; rfl
            exact step_binds_ok hs hb n D _ rest st hD hf'
          · simp [hok]
      · simp only [runL]
        cases h : step st s with
        | none => rfl
        | some st' =>
            exact step_binds_ok hs hb n _ _ rest st' (Defs.valid_after hs hD h) (hb f s st st' hf h)

end Runner

theorem mergeGuardedEq_run (p : Prims) (c : Circuit) (inputs priv pub : List Fr) :
    (mergeGuardedEq c).run p inputs priv pub = c.run p inputs priv pub := by
  simp only [Circuit.run, mergeGuardedEq, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env =>
    simp only [Option.bind_some]
    congr 1
    rw [execAll_eq_runL, execAll_eq_runL,
      step_binds_ok (exec_stepOK p) (fun f st s s' hf h => (Bounds.stmt_exec p hf st).2 s' h)
        _ _ _ _ _ (Defs.valid_nil p _) (Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb)]

theorem mergeGuardedEq_exec {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) (c : Circuit)
    (inputs : List Fr) (private_ : ω) (ledger : σ) :
    Exec.run p O (mergeGuardedEq c) inputs private_ ledger = Exec.run p O c inputs private_ ledger := by
  simp only [Exec.run, mergeGuardedEq, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env =>
    simp only [Option.bind_some]
    congr 1
    rw [steps_eq_runL, steps_eq_runL,
      step_binds_ok (step_stepOK p O) (fun f st s s' hf h => (Bounds.stmt_step p O hf st).2 s' h)
        _ _ _ _ _ (Defs.valid_nil p _) (Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb)]

theorem mergeGuardedEq_sound : Pass.Sound mergeGuardedEq :=
  ⟨fun p c i pr pu => by rw [mergeGuardedEq_run],
   fun p O c i w l => by rw [mergeGuardedEq_exec]⟩

theorem mergeGuardedPairWith_check {D : Defs} {f : Bounds.UB} {raw : Bool} {s t m : Stmt}
    (h : mergeGuardedPairWith D f raw s t = some m) : m.ledgerProblem = none := by
  unfold mergeGuardedPairWith at h
  rcases option_orelse_eq_some h with hleft | hright
  · simp only [Option.bind_eq_bind] at hleft
    obtain ⟨_, _, hleft⟩ := bind_some_elim hleft
    obtain ⟨_, _, hleft⟩ := bind_some_elim hleft
    split at hleft
    · cases hleft
    · split at hleft
      · simp only [Option.pure_def, Option.some.injEq] at hleft; subst hleft; rfl
      · obtain ⟨_, _, hm⟩ := bind_some_elim hleft
        simp only [Option.pure_def, Option.some.injEq] at hm
        subst hm; rfl
  · unfold mergeGuardedEqCmp at hright
    simp only [Option.bind_eq_bind] at hright
    obtain ⟨_, _, hright⟩ := bind_some_elim hright
    obtain ⟨_, _, hright⟩ := bind_some_elim hright
    split at hright
    · cases hright
    · split at hright <;> try contradiction
      split at hright
      · obtain ⟨_, _, hm⟩ := bind_some_elim hright
        simp only [Option.pure_def, Option.some.injEq] at hm
        subst hm; rfl
      · cases hright

theorem mergeGuardedEqMul_check {D Dt : Defs} {f : Bounds.UB} {bound : List Var} {s t m : Stmt}
    (h : mergeGuardedEqMul D Dt f bound s t = some m) : m.ledgerProblem = none := by
  unfold mergeGuardedEqMul at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨_, _, h⟩ := bind_some_elim h
  obtain ⟨_, _, h⟩ := bind_some_elim h
  split at h
  · cases h
  · split at h <;> try (simp at h; done)
    obtain ⟨_, _, h⟩ := bind_some_elim h
    split at h
    · cases h
    · simp only [Option.pure_def, Option.some.injEq] at h; subst h; rfl

theorem mergePartnerAt_check {D Dt : Defs} {f : Bounds.UB} {bound : List Var} {s t m : Stmt}
    (h : mergePartnerAt D Dt f bound s t = some m) : m.ledgerProblem = none := by
  unfold mergePartnerAt at h
  rcases option_orelse_eq_some h with hleft | hright
  · split at hleft
    · exact mergeGuardedPairWith_check hleft
    · cases hleft
  · exact mergeGuardedEqMul_check hright

theorem mergeGuardedPair_check {D : Defs} {f : Bounds.UB} {s t m : Stmt}
    (h : mergeGuardedPair D f s t = some m) : m.ledgerProblem = none :=
  mergeGuardedPairWith_check h

theorem mergeGo_ledgerProblem : ∀ (n : Nat) (D : Defs) (f : Bounds.UB) (L : List Stmt),
    (∀ s ∈ L, s.ledgerProblem = none) →
    ∀ s ∈ mergeGo n D f L, s.ledgerProblem = none
  | 0, _, _, _, h => h
  | _ + 1, _, _, [], _ => by simp [mergeGo]
  | n + 1, D, f, s :: rest, h => by
      simp only [mergeGo]
      split
      · split
        · rename_i m rest' hf
          obtain ⟨pre, t, post, rfl, rfl, hm⟩ := findPartner_spec D f s D [] rest m rest' hf
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact mergePartnerAt_check hm
          · exact mergeGo_ledgerProblem n D f (pre ++ post)
              (fun y hy => h y (by simp only [List.mem_cons, List.mem_append] at hy ⊢; rcases hy with hy | hy <;> simp [hy])) x hx
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact h _ (by simp)
          · exact mergeGo_ledgerProblem n D _ rest (fun y hy => h y (by simp [hy])) x hx
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact h _ (by simp)
        · exact mergeGo_ledgerProblem n _ _ rest (fun y hy => h y (by simp [hy])) x hx

/-! ## Sub-pass C: `simpGuardedEq` -/

theorem simpGuardedStmt_ok (skipHash : Bool) (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {multi : List Var} {s s' : Stmt}
    (h : simpGuardedStmt skipHash D f multi s = some s') :
    s.isCheck = true ∧ s'.isCheck = true ∧ checkOk p env s' = checkOk p env s := by
  unfold simpGuardedStmt at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨g, pos, d⟩, hsh, h⟩ := bind_some_elim h
  by_cases hmv : isMulMulti D multi s d = true
  · simp [hmv] at h
  · simp only [hmv, Bool.false_eq_true, ite_false] at h
    obtain ⟨⟨a, rhs⟩, hm, hbody⟩ := bind_some_elim h
    obtain ⟨e, rfl, hgb1, hgb2, hshape⟩ := asGuardedEqShape_cases hsh
    have hev : (D.resolve e).eval p env = e.eval p env := Defs.resolve_eval hd e
    obtain ⟨vg, hvg⟩ := Bounds.totalB_eval p hf _ hgb2
    have hvb := Bounds.isBit_spec p hf hgb1 hvg
    have hevD := matchDiff_eval p hd hm
    have hsrcNone : d.eval p env = none → checkOk p env (.constrain e .zero) = false := by
      intro hdn
      simp only [checkOk_constrain]
      rcases hshape with ⟨hres, _⟩ | ⟨hres, _⟩ | ⟨hres, _⟩ | ⟨hres, _⟩
      · rw [← hev, hres, eval_mul_step, hvg, hdn]; simp [holdsv]
      · rw [← hev, hres, eval_mul_step, hdn]; simp [holdsv]
      · rw [← hev, hres, eval_select_step, hvg, hdn]; simp [holdsv]
      · rw [← hev, hres, eval_select_step, hvg, hdn]; simp [holdsv]
    have hsrcSome : ∀ xd, d.eval p env = some xd →
        checkOk p env (.constrain e .zero) =
          if (pos = true ∧ vg = 1) ∨ (pos = false ∧ vg = 0) then decide (xd = 0) else true := by
      intro xd hxd
      simp only [checkOk_constrain]
      rcases hshape with ⟨hres, rfl⟩ | ⟨hres, rfl⟩ | ⟨hres, rfl⟩ | ⟨hres, rfl⟩
      · rw [← hev, hres, eval_mul_step, hvg, hxd]
        rcases hvb with rfl | rfl
        · simp [Fr.zero_mul, holdsv, Range.holds, fr_one_ne_zero.symm]
        · simp [Fr.one_mul, holdsv, Range.holds, fr_one_ne_zero]
      · rw [← hev, hres, eval_mul_step, hvg, hxd]
        rcases hvb with rfl | rfl
        · simp [Fr.mul_zero, holdsv, Range.holds, fr_one_ne_zero.symm]
        · simp [Fr.mul_one, holdsv, Range.holds, fr_one_ne_zero]
      · rw [← hev, hres, eval_select_step, hvg, hxd]
        rcases hvb with rfl | rfl
        · simp [asBool_zero, Fr.ofInt_zero, holdsv, Range.holds, fr_one_ne_zero.symm]
        · simp [asBool_one, Fr.ofInt_zero, holdsv, Range.holds, fr_one_ne_zero]
      · rw [← hev, hres, eval_select_step, hvg, hxd]
        rcases hvb with rfl | rfl
        · simp [asBool_zero, Fr.ofInt_zero, holdsv, Range.holds]
        · simp [asBool_one, Fr.ofInt_zero, holdsv, Range.holds, fr_one_ne_zero]
    cases rhs with
    | inl c =>
        dsimp only at hbody
        split at hbody
        · cases hbody
        · split at hbody
          · split at hbody
            · cases hbody
            · simp only [Option.some.injEq] at hbody
              subst hbody
              refine ⟨rfl, rfl, ?_⟩
              rcases hevD with ⟨hn, hdn⟩ | ⟨xa, xc, hxa, hxc, hxd⟩
              · simp only [diffRhs] at hn
                have hs0 := hsrcNone hdn
                simp only [checkOk_constrain, hs0]
                rcases hn with hna | hnc
                · cases pos <;>
                    simp [holdsv, hvg, hna, Option.bind_eq_bind] <;>
                    cases c.eval p env <;> rcases hvb with rfl | rfl <;> simp [holdsv, asBool_zero, asBool_one]
                · cases pos <;>
                    simp [holdsv, hvg, hnc, Option.bind_eq_bind] <;>
                    cases a.eval p env <;> simp [holdsv]
              · simp only [diffRhs] at hxc
                rw [hsrcSome _ hxd]
                simp only [checkOk_constrain]
                by_cases hax : xa = xc
                · subst hax
                  rcases hvb with rfl | rfl <;> cases pos <;>
                    simp [hvg, hxa, hxc, asBool_zero, asBool_one, holdsv, Range.holds,
                        fr_one_ne_zero, fr_one_ne_zero.symm, Algebra.fr_add_neg]
                · have hax' : xc ≠ xa := Ne.symm hax
                  rcases hvb with rfl | rfl <;> cases pos <;>
                    simp [hvg, hxa, hxc, asBool_zero, asBool_one, holdsv, Range.holds,
                        fr_one_ne_zero, fr_one_ne_zero.symm, Algebra.fr_add_neg, fr_add_neg_eq_zero,
                        hax, hax']
          · simp only [Option.some.injEq] at hbody
            subst hbody
            refine ⟨rfl, rfl, ?_⟩
            rcases hevD with ⟨hn, hdn⟩ | ⟨xa, xc, hxa, hxc, hxd⟩
            · simp only [diffRhs] at hn
              have hs0 := hsrcNone hdn
              simp only [checkOk_constrain, hs0]
              rcases hn with hna | hnc
              · cases pos <;>
                  simp [holdsv, hvg, hna, Option.bind_eq_bind] <;>
                  cases c.eval p env <;> simp [holdsv]
              · cases pos <;>
                  simp [holdsv, hvg, hnc, Option.bind_eq_bind] <;>
                  cases a.eval p env <;> rcases hvb with rfl | rfl <;>
                  simp [holdsv, asBool_zero, asBool_one]
            · simp only [diffRhs] at hxc
              rw [hsrcSome _ hxd]
              simp only [checkOk_constrain]
              rcases hvb with rfl | rfl <;> cases pos <;>
                simp [hvg, hxa, hxc, asBool_zero, asBool_one, holdsv, Range.holds, fr_one_ne_zero,
                    fr_one_ne_zero.symm, Algebra.fr_add_neg, fr_add_neg_eq_zero]
    | inr k =>
        dsimp only at hbody
        split at hbody
        · cases hbody
        · simp only [Option.some.injEq] at hbody
          subst hbody
          refine ⟨rfl, rfl, ?_⟩
          rcases hevD with ⟨hn, hdn⟩ | ⟨xa, xc, hxa, hxc, hxd⟩
          · simp only [diffRhs] at hn
            have hs0 := hsrcNone hdn
            simp only [checkOk_constrain, hs0]
            have hck : (canon (-Fr.ofInt k)).eval p env = some (-Fr.ofInt k) := by
              simp only [canon, Expr.eval_const]; rw [Fr.ofInt_ofNat_val]
            rcases hn with hna | hnc
            · cases pos <;>
                simp [holdsv, hvg, hna, hck, Option.bind_eq_bind]
            · rw [hck] at hnc; cases hnc
          · have hck : (canon (-Fr.ofInt k)).eval p env = some (-Fr.ofInt k) := by
              simp only [canon, Expr.eval_const]; rw [Fr.ofInt_ofNat_val]
            have hxcv : xc = -Fr.ofInt k := by
              simp only [diffRhs] at hxc; rw [hck] at hxc; cases hxc; rfl
            subst hxcv
            rw [hsrcSome _ hxd]
            simp only [checkOk_constrain]
            rcases hvb with rfl | rfl <;> cases pos <;>
              simp [hvg, hxa, hck, asBool_zero, asBool_one, holdsv, Range.holds, fr_one_ne_zero,
                  fr_one_ne_zero.symm, Algebra.fr_neg_add, Fr.neg_neg]

private theorem simpGuardedGo_exec (skipHash : Bool) (p : Prims) (multi : List Var) :
    ∀ (D : Defs) (f : Bounds.UB) (l : List Stmt) (s : RunState),
      Defs.Valid p D s.env → Bounds.Holds s.env f →
      execAll p (simpGuardedGo skipHash multi D f l) s = execAll p l s
  | _, _, [], _, _, _ => rfl
  | D, f, st :: rest, s, hd, hf => by
      simp only [simpGuardedGo, execAll, Option.bind_eq_bind]
      have hstep : ((simpGuardedStmt skipHash D f multi st).getD st).exec p s = st.exec p s := by
        cases hsm : simpGuardedStmt skipHash D f multi st with
        | none => rfl
        | some s' =>
            obtain ⟨hs, hs', hok⟩ := simpGuardedStmt_ok skipHash p hd hf hsm
            simp only [Option.getD_some, exec_check p s s' hs', exec_check p s st hs, hok]
      rw [hstep]
      cases h : st.exec p s with
      | none => rfl
      | some s1 =>
          exact simpGuardedGo_exec skipHash p multi (D.after st) (Bounds.stmt f st).2 rest s1
            (Defs.valid_after (exec_stepOK p) hd h) ((Bounds.stmt_exec p hf st).2 s1 h)

private theorem simpGuardedGo_steps {ω σ : Type} (skipHash : Bool) (p : Prims) (O : Exec.Oracles ω σ)
    (multi : List Var) :
    ∀ (D : Defs) (f : Bounds.UB) (l : List Stmt) (s : Exec.State ω σ),
      Defs.Valid p D s.env → Bounds.Holds s.env f →
      Exec.steps p O (simpGuardedGo skipHash multi D f l) s = Exec.steps p O l s
  | _, _, [], _, _, _ => rfl
  | D, f, st :: rest, s, hd, hf => by
      simp only [simpGuardedGo, Exec.steps, Option.bind_eq_bind]
      have hstep : Exec.step p O s ((simpGuardedStmt skipHash D f multi st).getD st) = Exec.step p O s st := by
        cases hsm : simpGuardedStmt skipHash D f multi st with
        | none => rfl
        | some s' =>
            obtain ⟨hs, hs', hok⟩ := simpGuardedStmt_ok skipHash p hd hf hsm
            simp only [Option.getD_some, step_check p O s s' hs', step_check p O s st hs, hok]
      rw [hstep]
      cases h : Exec.step p O s st with
      | none => rfl
      | some s1 =>
          exact simpGuardedGo_steps skipHash p O multi (D.after st) (Bounds.stmt f st).2 rest s1
            (Defs.valid_after (step_stepOK p O) hd h) ((Bounds.stmt_step p O hf st).2 s1 h)

theorem simpGuardedEq_run (skipHash : Bool) (p : Prims) (c : Circuit) (inputs priv pub : List Fr) :
    (simpGuardedEq skipHash c).run p inputs priv pub = c.run p inputs priv pub := by
  simp only [Circuit.run, simpGuardedEq, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env =>
    simp only [Option.bind_some]
    congr 1
    exact simpGuardedGo_exec skipHash p _ [] _ _ _ (Defs.valid_nil p _) (Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb)

theorem simpGuardedEq_exec {ω σ : Type} (skipHash : Bool) (p : Prims) (O : Exec.Oracles ω σ) (c : Circuit)
    (inputs : List Fr) (private_ : ω) (ledger : σ) :
    Exec.run p O (simpGuardedEq skipHash c) inputs private_ ledger = Exec.run p O c inputs private_ ledger := by
  simp only [Exec.run, simpGuardedEq, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env =>
    simp only [Option.bind_some]
    congr 1
    exact simpGuardedGo_steps skipHash p O _ [] _ _ _ (Defs.valid_nil p _) (Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb)

theorem simpGuardedEq_sound (skipHash : Bool) : Pass.Sound (simpGuardedEq skipHash) :=
  ⟨fun p c i pr pu => by rw [simpGuardedEq_run],
   fun p O c i w l => by rw [simpGuardedEq_exec]⟩

theorem simpGuardedStmt_check {skipHash : Bool} {D : Defs} {f : Bounds.UB} {multi : List Var} {s s' : Stmt}
    (h : simpGuardedStmt skipHash D f multi s = some s') : s'.ledgerProblem = none := by
  unfold simpGuardedStmt at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨g, pos, d⟩, _, h⟩ := bind_some_elim h
  by_cases hmv : isMulMulti D multi s d = true
  · simp [hmv] at h
  · simp only [hmv, Bool.false_eq_true, ite_false] at h
    obtain ⟨⟨a, rhs⟩, _, h⟩ := bind_some_elim h
    cases rhs with
    | inl c =>
        dsimp only at h
        split at h
        · cases h
        · split at h
          · split at h <;> cases h; rfl
          · cases h; rfl
    | inr k =>
        dsimp only at h; split at h <;> cases h <;> rfl

theorem simpGuardedGo_ledgerProblem (skipHash : Bool) (multi : List Var) :
    ∀ (D : Defs) (f : Bounds.UB) (L : List Stmt),
      (∀ s ∈ L, s.ledgerProblem = none) →
      ∀ s ∈ simpGuardedGo skipHash multi D f L, s.ledgerProblem = none
  | _, _, [], _ => by simp [simpGuardedGo]
  | D, f, st :: rest, h => by
      intro x hx
      simp only [simpGuardedGo, List.mem_cons] at hx
      rcases hx with rfl | hx
      · cases hsm : simpGuardedStmt skipHash D f multi st with
        | none => exact h st (List.mem_cons_self ..)
        | some s' => exact simpGuardedStmt_check hsm
      · exact simpGuardedGo_ledgerProblem skipHash multi (D.after st) (Bounds.stmt f st).2 rest
          (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx

end GuardSelect

/-- `Circuit.guardSelect` is sound for all hash implementations (`Pass.Sound`). -/
theorem Circuit.guardSelect_sound : Pass.Sound Circuit.guardSelect :=
  ⟨fun p c i pr pu => by
      simp only [Circuit.guardSelect]
      exact (GuardSelect.mergeGuardedEq_sound.run p _ i pr pu).trans
        (GuardSelect.guardSimp_sound.run p c i pr pu),
   fun p O c i pr l => by
      simp only [Circuit.guardSelect]
      exact (GuardSelect.mergeGuardedEq_sound.exec p O _ i pr l).trans
        (GuardSelect.guardSimp_sound.exec p O c i pr l)⟩

/-- `Circuit.simpGuardedEq` is sound for all hash implementations (`Pass.Sound`). -/
theorem Circuit.simpGuardedEq_sound : Pass.Sound Circuit.simpGuardedEq :=
  GuardSelect.simpGuardedEq_sound false

/-- `Circuit.simpGuardedEqNoHash` is sound for all hash implementations (`Pass.Sound`). -/
theorem Circuit.simpGuardedEqNoHash_sound : Pass.Sound Circuit.simpGuardedEqNoHash :=
  GuardSelect.simpGuardedEq_sound true

end Damp.IR