/-
Soundness of `Circuit.assertSplit` (`Damp/Optimize/AssertSplit.lean`).

* Splitting `assert (select a b 0)` into `[assert a, assert b]`,
  `assert (select a 0 b)` into `[constrain a .zero, assert b]`,
  `assert (eq a b)` into `[constrain (eqDiff a b) .zero]`,
  and guarded implications `assert (select g body 1)` when safe
  preserves both `Stmt.exec` and `Exec.step` semantics for every `Prims`
  and `Oracles`.
* `Circuit.assertSplit_sound : Pass.Sound Circuit.assertSplit`.
* `Circuit.assertSplit_checkLedger`: witness and ledger statements are untouched.
-/
import Damp.Optimize.AssertSplit
import Damp.Proofs.Optimize.AssertZero
import Damp.Proofs.Optimize.Bounds
import Damp.Proofs.Optimize.MergeChecks

namespace Damp.IR
open Damp.Zkir (Prims)

private theorem fr_one_ne_zero' : (1 : Fr) ≠ 0 := by decide

private theorem eqDiff_eq_zero_iff (p : Prims) (env : Env) (a b : Expr) :
    (eqDiff a b).eval p env = some 0 ↔ (Expr.eq a b).eval p env = some 1 := by
  have h := assertZero_cond p env a b
  cases hd : (eqDiff a b).eval p env with
  | none =>
      simp only [hd, Option.map_none, reduceCtorEq, false_iff] at h
      simp [h]
  | some x =>
      simp only [hd, Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
      simpa using h

private theorem eqDiff_isSome (p : Prims) (env : Env) (a b : Expr) :
    ((eqDiff a b).eval p env).isSome ↔ ((Expr.eq a b).eval p env).isSome := by
  unfold eqDiff
  split
  · rename_i k hb
    have hbc := Expr.asConst_eq hb; subst hbc
    unfold subConst
    cases hae : a.eval p env <;> split <;> simp [Expr.eval, negConst, hae]
  · split
    · rename_i _ _ ha
      have hac := Expr.asConst_eq ha; subst hac
      unfold subConst
      cases hbe : b.eval p env <;> split <;> simp [Expr.eval, negConst, hbe]
    · simp only [Expr.eval, Option.bind_eq_bind]
      cases a.eval p env <;> cases b.eval p env <;> simp

private theorem eqDiff_none_iff (p : Prims) (env : Env) (a b : Expr) :
    (eqDiff a b).eval p env = none ↔ (Expr.eq a b).eval p env = none := by
  have h := eqDiff_isSome p env a b
  cases ha : (eqDiff a b).eval p env <;> cases hb : (Expr.eq a b).eval p env <;> simp_all

section Helpers
variable {S : Type} {envOf : S → Env} {step : S → Stmt → Option S}

private theorem step_assert_eq {p : Prims}
    (hc : ∀ (st : S) (c : Expr) (msg : String),
      step st (.assert c msg) =
        (c.eval p (envOf st)).bind fun x => (asBool x).bind fun b => if b then some st else none)
    (hcz : ∀ (st : S) (e : Expr),
      step st (.constrain e .zero) =
        (e.eval p (envOf st)).bind fun x => if x = 0 then some st else none)
    {st : S} {a b : Expr} (msg : String) :
    step st (.constrain (eqDiff a b) .zero) = step st (.assert (.eq a b) msg) := by
  rw [hcz, hc]
  by_cases h1 : (Expr.eq a b).eval p (envOf st) = some 1
  · have h0 := (eqDiff_eq_zero_iff p (envOf st) a b).mpr h1
    simp [h0, h1, asBool_one]
  · cases heq : (Expr.eq a b).eval p (envOf st) with
    | none =>
        have hdn := (eqDiff_none_iff p (envOf st) a b).mpr heq
        simp [hdn]
    | some v =>
        have hv1 : v ≠ 1 := fun hv => h1 (by simp [heq, hv])
        have hne0 : (eqDiff a b).eval p (envOf st) ≠ some 0 := fun h0 =>
          hv1 (by have := (eqDiff_eq_zero_iff p (envOf st) a b).mp h0; simp_all)
        have hvn : v = 0 := by
          simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at heq
          obtain ⟨xa, _, xb, _, h⟩ := heq
          injection h with h; subst h
          by_cases hxy : xa = xb
          · exfalso; apply hv1; simp [Fr.ofBool, hxy]
          · simp [Fr.ofBool, hxy]
        subst hvn
        cases hd : (eqDiff a b).eval p (envOf st) with
        | none => simp [asBool_zero]
        | some xd =>
            have hxd : xd ≠ 0 := fun h0 => hne0 (by simp [hd, h0])
            simp [hxd, asBool_zero]

private theorem eval_select' (p : Prims) (env : Env) (c a b : Expr) :
    (Expr.select c a b).eval p env =
      (c.eval p env).bind fun cv => (a.eval p env).bind fun av => (b.eval p env).bind fun bv =>
        (asBool cv).bind fun cond => some (if cond then av else bv) := rfl

private theorem eval_mul' (p : Prims) (env : Env) (a b : Expr) :
    (Expr.mul a b).eval p env =
      (a.eval p env).bind fun av => (b.eval p env).bind fun bv => some (av * bv) := rfl

private theorem step_guarded_eq {p : Prims}
    (hc : ∀ (st : S) (c : Expr) (msg : String),
      step st (.assert c msg) =
        (c.eval p (envOf st)).bind fun x => (asBool x).bind fun b => if b then some st else none)
    (hcz : ∀ (st : S) (e : Expr),
      step st (.constrain e .zero) =
        (e.eval p (envOf st)).bind fun x => if x = 0 then some st else none)
    {st : S} {f : Bounds.UB} (hf : Bounds.Holds (envOf st) f)
    {g a b : Expr} (msg : String) :
    step st (.constrain (guardedEqDiff f g a b) .zero) =
      step st (.assert (.select g (.eq a b) (.const 1)) msg) := by
  rw [hcz, hc, eval_select']
  have hc1 : (Expr.const 1).eval p (envOf st) = some 1 := by simp [Expr.eval, Fr.ofInt_one]
  have hc0 : (Expr.const 0).eval p (envOf st) = some 0 := by simp [Expr.eval, Fr.ofInt_zero]
  rw [hc1]
  unfold guardedEqDiff
  split
  · rename_i hbit
    rw [eval_mul']
    cases hg : g.eval p (envOf st) with
    | none => simp
    | some xg =>
        cases hq : (Expr.eq a b).eval p (envOf st) with
        | none =>
            have hdn := (eqDiff_none_iff p (envOf st) a b).mpr hq
            simp [hdn]
        | some vq =>
            have hds : ∃ xd, (eqDiff a b).eval p (envOf st) = some xd :=
              Option.isSome_iff_exists.mp ((eqDiff_isSome p (envOf st) a b).mpr (by simp [hq]))
            obtain ⟨xd, hd⟩ := hds
            rw [hd]
            simp only [Option.bind_some]
            rcases Bounds.isBit_spec p hf hbit hg with rfl | rfl
            · simp [asBool_zero, asBool_one, Fr.zero_mul]
            · simp only [asBool_one, Option.bind_some, Fr.one_mul, ite_true]
              by_cases hq1 : vq = 1
              · subst hq1
                have h0 := (eqDiff_eq_zero_iff p (envOf st) a b).mpr hq
                have hxd0 : xd = 0 := by rw [hd] at h0; exact Option.some.inj h0
                simp [hxd0, asBool_one]
              · have hxdne : xd ≠ 0 := fun h0 => by
                  apply hq1
                  have h1 := (eqDiff_eq_zero_iff p (envOf st) a b).mp (by rw [hd, h0])
                  rw [hq] at h1; exact Option.some.inj h1
                have hv0 : vq = 0 := by
                  simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hq
                  obtain ⟨xa, _, xb, _, h⟩ := hq
                  injection h with h; subst h
                  by_cases hxy : xa = xb <;> simp [Fr.ofBool, hxy] at hq1 ⊢
                subst hv0
                simp [hxdne, asBool_zero]
  · rw [eval_select', hc0]
    cases hg : g.eval p (envOf st) with
    | none => simp
    | some xg =>
        cases hq : (Expr.eq a b).eval p (envOf st) with
        | none =>
            have hdn := (eqDiff_none_iff p (envOf st) a b).mpr hq
            simp [hdn]
        | some vq =>
            have hds : ∃ xd, (eqDiff a b).eval p (envOf st) = some xd :=
              Option.isSome_iff_exists.mp ((eqDiff_isSome p (envOf st) a b).mpr (by simp [hq]))
            obtain ⟨xd, hd⟩ := hds
            rw [hd]
            simp only [Option.bind_some]
            cases hb : asBool xg with
            | none => simp
            | some bg =>
                cases bg
                · simp [asBool_one]
                · simp only [ite_true, Option.bind_some]
                  by_cases hq1 : vq = 1
                  · subst hq1
                    have h0 := (eqDiff_eq_zero_iff p (envOf st) a b).mpr hq
                    have hxd0 : xd = 0 := by rw [hd] at h0; exact Option.some.inj h0
                    simp [hxd0, asBool_one]
                  · have hxdne : xd ≠ 0 := fun h0 => by
                      apply hq1
                      have h1 := (eqDiff_eq_zero_iff p (envOf st) a b).mp (by rw [hd, h0])
                      rw [hq] at h1; exact Option.some.inj h1
                    have hv0 : vq = 0 := by
                      simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hq
                      obtain ⟨xa, _, xb, _, h⟩ := hq
                      injection h with h; subst h
                      by_cases hxy : xa = xb <;> simp [Fr.ofBool, hxy] at hq1 ⊢
                    subst hv0
                    simp [hxdne, asBool_zero]

private theorem step_guarded_not {p : Prims}
    (hc : ∀ (st : S) (c : Expr) (msg : String),
      step st (.assert c msg) =
        (c.eval p (envOf st)).bind fun x => (asBool x).bind fun b => if b then some st else none)
    (hcz : ∀ (st : S) (e : Expr),
      step st (.constrain e .zero) =
        (e.eval p (envOf st)).bind fun x => if x = 0 then some st else none)
    {st : S} {f : Bounds.UB} (hf : Bounds.Holds (envOf st) f)
    {g a : Expr} (ha : Bounds.isBit f a = true) (msg : String) :
    step st (.constrain (if Bounds.isBit f g then .mul g a else .select g a (.const 0)) .zero) =
      step st (.assert (.select g (.select a (.const 0) (.const 1)) (.const 1)) msg) := by
  rw [hcz, hc]
  by_cases hbg : Bounds.isBit f g
  · simp only [hbg, ite_true, Expr.eval, Fr.ofInt_zero, Fr.ofInt_one, Option.bind_eq_bind]
    cases hg : g.eval p (envOf st) with
    | none => simp
    | some xg =>
        cases hae : a.eval p (envOf st) with
        | none => simp
        | some xa =>
            rcases Bounds.isBit_spec p hf ha hae with rfl | rfl <;>
              rcases Bounds.isBit_spec p hf hbg hg with rfl | rfl <;>
              simp [asBool_zero, asBool_one, Fr.mul_zero, Fr.mul_one, fr_one_ne_zero']
  · simp only [hbg, Bool.false_eq_true, ite_false, Expr.eval, Fr.ofInt_zero, Fr.ofInt_one, Option.bind_eq_bind]
    cases hg : g.eval p (envOf st) with
    | none => simp
    | some xg =>
        cases hae : a.eval p (envOf st) with
        | none => simp
        | some xa =>
            rcases Bounds.isBit_spec p hf ha hae with rfl | rfl <;>
              cases hb : asBool xg with
              | none => simp [hb, asBool_zero, asBool_one]
              | some bg => cases bg <;> simp [hb, asBool_zero, asBool_one, fr_one_ne_zero']

private theorem step_negGuarded_eq {p : Prims}
    (hc : ∀ (st : S) (c : Expr) (msg : String),
      step st (.assert c msg) =
        (c.eval p (envOf st)).bind fun x => (asBool x).bind fun b => if b then some st else none)
    (hcz : ∀ (st : S) (e : Expr),
      step st (.constrain e .zero) =
        (e.eval p (envOf st)).bind fun x => if x = 0 then some st else none)
    {st : S} {g a b : Expr} (msg : String) :
    step st (.constrain (.select g (.const 0) (eqDiff a b)) .zero) =
      step st (.assert (.select g (.const 1) (.eq a b)) msg) := by
  rw [hcz, hc, eval_select', eval_select']
  have hc0 : (Expr.const 0).eval p (envOf st) = some 0 := by simp [Expr.eval, Fr.ofInt_zero]
  have hc1 : (Expr.const 1).eval p (envOf st) = some 1 := by simp [Expr.eval, Fr.ofInt_one]
  rw [hc0, hc1]
  simp only [Option.bind_some]
  cases hg : g.eval p (envOf st) with
  | none => simp
  | some xg =>
      cases hq : (Expr.eq a b).eval p (envOf st) with
      | none =>
          have hdn := (eqDiff_none_iff p (envOf st) a b).mpr hq
          simp [hdn]
      | some vq =>
          have hds : ∃ xd, (eqDiff a b).eval p (envOf st) = some xd :=
            Option.isSome_iff_exists.mp ((eqDiff_isSome p (envOf st) a b).mpr (by simp [hq]))
          obtain ⟨xd, hd⟩ := hds
          rw [hd]
          simp only [Option.bind_some]
          cases hb : asBool xg with
          | none => simp
          | some bg =>
              cases bg
              · simp only [Bool.false_eq_true, ite_false, Option.bind_some]
                by_cases hq1 : vq = 1
                · subst hq1
                  have h0 := (eqDiff_eq_zero_iff p (envOf st) a b).mpr hq
                  have hxd0 : xd = 0 := by rw [hd] at h0; exact Option.some.inj h0
                  simp [hxd0, asBool_one]
                · have hxdne : xd ≠ 0 := fun h0 => by
                    apply hq1
                    have h1 := (eqDiff_eq_zero_iff p (envOf st) a b).mp (by rw [hd, h0])
                    rw [hq] at h1; exact Option.some.inj h1
                  have hv0 : vq = 0 := by
                    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hq
                    obtain ⟨xa, _, xb, _, h⟩ := hq
                    injection h with h; subst h
                    by_cases hxy : xa = xb <;> simp [Fr.ofBool, hxy] at hq1 ⊢
                  subst hv0
                  simp [hxdne, asBool_zero]
              · simp [asBool_one]

private theorem step_negGuarded_not {p : Prims}
    (hc : ∀ (st : S) (c : Expr) (msg : String),
      step st (.assert c msg) =
        (c.eval p (envOf st)).bind fun x => (asBool x).bind fun b => if b then some st else none)
    (hcz : ∀ (st : S) (e : Expr),
      step st (.constrain e .zero) =
        (e.eval p (envOf st)).bind fun x => if x = 0 then some st else none)
    {st : S} {f : Bounds.UB} (hf : Bounds.Holds (envOf st) f)
    {g a : Expr} (ha : Bounds.isBit f a = true) (msg : String) :
    step st (.constrain (.select g (.const 0) a) .zero) =
      step st (.assert (.select g (.const 1) (.select a (.const 0) (.const 1))) msg) := by
  rw [hcz, hc]
  simp only [Expr.eval, Fr.ofInt_zero, Fr.ofInt_one, Option.bind_eq_bind]
  cases hg : g.eval p (envOf st) with
  | none => simp
  | some xg =>
      cases hae : a.eval p (envOf st) with
      | none => simp
      | some xa =>
          rcases Bounds.isBit_spec p hf ha hae with rfl | rfl <;>
            cases hb : asBool xg with
            | none => simp [hb, asBool_zero, asBool_one]
            | some bg => cases bg <;> simp [hb, asBool_zero, asBool_one, fr_one_ne_zero']

private theorem step_negGuarded_and {p : Prims}
    (hc : ∀ (st : S) (c : Expr) (msg : String),
      step st (.assert c msg) =
        (c.eval p (envOf st)).bind fun x => (asBool x).bind fun b => if b then some st else none)
    {st : S} {f : Bounds.UB} (hf : Bounds.Holds (envOf st) f)
    {g a b : Expr} (ha : Bounds.isBit f a = true) (msg : String) :
    (step st (.assert (.select g (.const 1) a) msg)).bind
        (fun s1 => step s1 (.assert (.select g (.const 1) b) msg)) =
      step st (.assert (.select g (.const 1) (.select a b (.const 0))) msg) := by
  simp only [hc, Expr.eval, Fr.ofInt_zero, Fr.ofInt_one, Option.bind_eq_bind]
  cases hg : g.eval p (envOf st) with
  | none => simp
  | some xg =>
      cases hae : a.eval p (envOf st) with
      | none => simp
      | some xa =>
          cases hbe : b.eval p (envOf st) with
          | none =>
              rcases Bounds.isBit_spec p hf ha hae with rfl | rfl
              · cases hb : asBool xg with
                | none => simp [hb]
                | some bg => cases bg <;> simp [hg, hb, asBool_zero, asBool_one, hbe]
              · cases hb : asBool xg with
                | none => simp [hb]
                | some bg => cases bg <;> simp [hg, hb, asBool_one, hbe]
          | some xb =>
              rcases Bounds.isBit_spec p hf ha hae with rfl | rfl <;>
                cases hb : asBool xg with
                | none => simp [hb]
                | some bg =>
                    cases bg
                    · simp only [hb, Bool.false_eq_true, ite_false, Option.bind_some, Option.pure_def,
                        asBool_zero, asBool_one]
                      cases hb2 : asBool xb with
                      | none => simp [hg, hbe, hb, hb2]
                      | some bb => cases bb <;> simp [hg, hbe, hb, hb2]
                    · simp [hg, hbe, hb, asBool_zero, asBool_one]

private theorem step_guarded_and {p : Prims}
    (hc : ∀ (st : S) (c : Expr) (msg : String),
      step st (.assert c msg) =
        (c.eval p (envOf st)).bind fun x => (asBool x).bind fun b => if b then some st else none)
    {st : S} {f : Bounds.UB} (hf : Bounds.Holds (envOf st) f)
    {g a b : Expr} (ha : Bounds.isBit f a = true) (msg : String) :
    (step st (.assert (.select g a (.const 1)) msg)).bind
        (fun s1 => step s1 (.assert (.select g b (.const 1)) msg)) =
      step st (.assert (.select g (.select a b (.const 0)) (.const 1)) msg) := by
  simp only [hc, Expr.eval, Fr.ofInt_zero, Fr.ofInt_one, Option.bind_eq_bind]
  cases hg : g.eval p (envOf st) with
  | none => simp
  | some xg =>
      cases hae : a.eval p (envOf st) with
      | none => simp
      | some xa =>
          cases hbe : b.eval p (envOf st) with
          | none =>
              rcases Bounds.isBit_spec p hf ha hae with rfl | rfl <;>
                cases hb : asBool xg with
                | none => simp [hb]
                | some bg =>
                    cases bg
                    · simp [hb, asBool_one, hbe]
                    · simp [hg, hb, asBool_zero, asBool_one, hbe]
          | some xb =>
              rcases Bounds.isBit_spec p hf ha hae with rfl | rfl <;>
                cases hb : asBool xg with
                | none => simp [hb]
                | some bg =>
                    cases bg
                    · simp [hg, hbe, hb, asBool_zero, asBool_one]
                    · simp only [hb, ite_true, Option.bind_some, Option.pure_def, asBool_zero, asBool_one]
                      cases hb2 : asBool xb with
                      | none => simp [hg, hbe, hb, hb2, asBool_zero]
                      | some bb => cases bb <;> simp [hg, hbe, hb, hb2, asBool_zero]

private theorem asBool_eq_false' {x : Fr} (h : asBool x = some false) : x = 0 := by
  unfold asBool at h; split at h
  · assumption
  · split at h <;> simp at h

private theorem step_select_and {p : Prims}
    (hc : ∀ (st : S) (c : Expr) (msg : String),
      step st (.assert c msg) =
        (c.eval p (envOf st)).bind fun x => (asBool x).bind fun b => if b then some st else none)
    (st : S) (a b : Expr) (msg : String) :
    (step st (.assert a msg)).bind (fun s1 => step s1 (.assert b msg)) =
      step st (.assert (.select a b (.const 0)) msg) := by
  simp only [hc, Expr.eval, Fr.ofInt_zero, Option.bind_eq_bind]
  cases ha : a.eval p (envOf st) with
  | none => simp
  | some xa =>
      cases hb : b.eval p (envOf st) with
      | none =>
          cases hba : asBool xa with
          | none => simp [hba]
          | some bv =>
              cases bv
              · simp [hba]
              · simp [hba, hb]
      | some xb =>
          cases hba : asBool xa with
          | none => simp [hba]
          | some bv =>
              cases bv
              · simp [hba, asBool_zero]
              · simp only [hba, Option.bind_some, ite_true, Option.pure_def]
                cases hb2 : asBool xb with
                | none => simp [hb, hb2]
                | some b2 => cases b2 <;> simp [hb, hb2]

private theorem step_select_not {p : Prims}
    (hc : ∀ (st : S) (c : Expr) (msg : String),
      step st (.assert c msg) =
        (c.eval p (envOf st)).bind fun x => (asBool x).bind fun b => if b then some st else none)
    (hcz : ∀ (st : S) (e : Expr),
      step st (.constrain e .zero) =
        (e.eval p (envOf st)).bind fun x => if x = 0 then some st else none)
    (st : S) (a b : Expr) (msg : String) :
    (step st (.constrain a .zero)).bind
        (fun s1 => if b == .const 1 then some s1 else step s1 (.assert b msg)) =
      step st (.assert (.select a (.const 0) b) msg) := by
  simp only [hc, hcz, Expr.eval, Fr.ofInt_zero, Option.bind_eq_bind]
  cases ha : a.eval p (envOf st) with
  | none => simp
  | some xa =>
      cases hb : b.eval p (envOf st) with
      | none =>
          cases hba : asBool xa with
          | none =>
              have hne : xa ≠ 0 := fun h0 => by subst h0; simp [asBool_zero] at hba
              simp [hne]
          | some bv =>
              cases bv
              · have hzero : xa = 0 := asBool_eq_false' hba
                subst hzero
                have hb1 : ¬ (b == .const 1) := fun h => by
                  have h' := beq_iff_eq.mp h; subst h'; simp [Expr.eval] at hb
                simp [hb1, hb]
              · have hne : xa ≠ 0 := fun h0 => by subst h0; simp [asBool_zero] at hba
                simp [hne]
      | some xb =>
          cases hba : asBool xa with
          | none =>
              have hne : xa ≠ 0 := fun h0 => by subst h0; simp [asBool_zero] at hba
              simp [hne, hba]
          | some bv =>
              cases bv
              · have hzero : xa = 0 := asBool_eq_false' hba
                subst hzero
                by_cases hbeq : b == .const 1
                · have hb1 : b = .const 1 := beq_iff_eq.mp hbeq
                  subst hb1
                  simp [Expr.eval, Fr.ofInt_one] at hb
                  subst hb
                  simp [hba, asBool_one]
                · simp [hbeq, hb, hba]
              · have hne : xa ≠ 0 := fun h0 => by subst h0; simp [asBool_zero] at hba
                simp [hne, hba, asBool_zero]

private theorem asAssertSplit_true {e a b : Expr} (h : asAssertSplit e = some (true, a, b)) :
    e = .select a b (.const 0) := by
  unfold asAssertSplit at h; split at h
  · split at h
    · next hb => injection h with h; cases h; rw [beq_iff_eq.mp hb]
    · split at h <;> simp at h
  · simp at h

private theorem asAssertSplit_false {e a b : Expr} (h : asAssertSplit e = some (false, a, b)) :
    e = .select a (.const 0) b := by
  unfold asAssertSplit at h; split at h
  · split at h
    · simp at h
    · split at h
      · next ha => injection h with h; cases h; rw [beq_iff_eq.mp ha]
      · simp at h
  · simp at h

private theorem asAssertLower_eq {e a b : Expr} (h : asAssertLower e = some (.eq a b)) :
    e = .eq a b := by
  unfold asAssertLower at h; split at h <;> cases h; rfl

private theorem asAssertLower_guarded {e g body : Expr} (h : asAssertLower e = some (.guarded g body)) :
    e = .select g body (.const 1) := by
  unfold asAssertLower at h; split at h <;> cases h; rfl

private theorem asAssertLower_negGuarded {e g body : Expr} (h : asAssertLower e = some (.negGuarded g body)) :
    e = .select g (.const 1) body := by
  unfold asAssertLower at h; split at h <;> cases h; rfl

private theorem asGuardedBody_eq {e a b : Expr} (h : asGuardedBody e = some (.eq a b)) :
    e = .eq a b := by
  unfold asGuardedBody at h; split at h <;> cases h; rfl

private theorem asGuardedBody_and {e a b : Expr} (h : asGuardedBody e = some (.and a b)) :
    e = .select a b (.const 0) := by
  unfold asGuardedBody at h; split at h <;> cases h; rfl

private theorem asGuardedBody_not {e a : Expr} (h : asGuardedBody e = some (.not a)) :
    e = .select a (.const 0) (.const 1) := by
  unfold asGuardedBody at h; split at h <;> cases h; rfl

private theorem runL_append (step : S → Stmt → Option S) :
    ∀ (xs ys : List Stmt) (s : S), runL step (xs ++ ys) s = (runL step xs s).bind (runL step ys)
  | [], _, _ => rfl
  | x :: xs, ys, s => by
      simp only [List.cons_append, runL]
      cases step s x with
      | none => rfl
      | some s' => exact runL_append step xs ys s'

private theorem runL_singleton (step : S → Stmt → Option S) (st : Stmt) (s : S) :
    runL step [st] s = step s st := by
  simp only [runL]
  cases step s st <;> rfl

private theorem splitAssertWith_runL {p : Prims}
    (hc : ∀ (st : S) (c : Expr) (msg : String),
      step st (.assert c msg) =
        (c.eval p (envOf st)).bind fun x => (asBool x).bind fun b => if b then some st else none)
    (hcz : ∀ (st : S) (e : Expr),
      step st (.constrain e .zero) =
        (e.eval p (envOf st)).bind fun x => if x = 0 then some st else none)
    (allowEq : Bool) {D : Defs} {f : Bounds.UB} {s : S}
    (hD : Defs.Valid p D (envOf s)) (hf : Bounds.Holds (envOf s) f) (msg : String) :
    ∀ (fuel : Nat) (c : Expr),
      runL step (splitAssertWith allowEq D f msg fuel c) s = step s (.assert c msg)
  | 0, c => by rw [splitAssertWith, runL_singleton]
  | fuel + 1, c => by
      have hres : step s (.assert c msg) = step s (.assert (D.resolve c) msg) := by
        simp only [hc, Defs.resolve_eval hD c]
      unfold splitAssertWith
      split
      · rename_i a b hsp
        rw [asAssertSplit_true hsp] at hres
        rw [runL_append, splitAssertWith_runL hc hcz allowEq hD hf msg fuel a, hres, ← step_select_and hc s a b msg]
        cases h1' : step s (.assert a msg) with
        | none => rfl
        | some s1 =>
            have hs1 : s1 = s := by
              rw [hc] at h1'
              simp only [Option.bind_eq_some_iff] at h1'
              obtain ⟨_, _, _, _, hif⟩ := h1'
              split at hif <;> cases hif; rfl
            subst hs1
            simp only [Option.bind_some]
            exact splitAssertWith_runL hc hcz allowEq hD hf msg fuel b
      · rename_i a b hsp
        rw [asAssertSplit_false hsp] at hres
        simp only [runL]
        rw [hres, ← step_select_not hc hcz s a b msg]
        cases h1' : step s (.constrain a .zero) with
        | none => rfl
        | some s1 =>
            have hs1 : s1 = s := by
              rw [hcz] at h1'
              simp only [Option.bind_eq_some_iff] at h1'
              obtain ⟨_, _, hif⟩ := h1'
              split at hif <;> cases hif; rfl
            subst hs1
            simp only [Option.bind_some]
            by_cases hbeq : (b == .const 1) = true
            · simp [hbeq, runL]
            · simp only [hbeq]
              exact splitAssertWith_runL hc hcz allowEq hD hf msg fuel b
      · rw [hres]
        split
        · rename_i a b hlo
          rw [asAssertLower_eq hlo, runL_singleton]
          exact step_assert_eq hc hcz msg
        · rename_i g body hlo
          have hcb := asAssertLower_guarded hlo
          have heqb : step s (.assert (.select g body (.const 1)) msg) =
              step s (.assert (.select g (D.resolve body) (.const 1)) msg) := by
            simp only [hc, Expr.eval, Defs.resolve_eval hD body]
          split
          · rename_i a b hbody
            rw [hcb, heqb, asGuardedBody_eq hbody, runL_singleton]
            exact step_guarded_eq hc hcz hf msg
          · rename_i a b hbody
            split
            · next hchk =>
              simp only [Bool.and_eq_true] at hchk
              rw [hcb, heqb, asGuardedBody_and hbody, runL_append,
                splitAssertWith_runL hc hcz allowEq hD hf msg fuel (.select g a (.const 1)),
                ← step_guarded_and hc hf hchk.2 msg]
              cases h1' : step s (.assert (.select g a (.const 1)) msg) with
              | none => rfl
              | some s1 =>
                  have hs1 : s1 = s := by
                    rw [hc] at h1'
                    simp only [Option.bind_eq_some_iff] at h1'
                    obtain ⟨_, _, _, _, hif⟩ := h1'
                    split at hif <;> cases hif; rfl
                  subst hs1
                  simp only [Option.bind_some]
                  exact splitAssertWith_runL hc hcz allowEq hD hf msg fuel (.select g b (.const 1))
            · rw [runL_singleton, hres]
          · rename_i a hbody
            split
            · next ha =>
              rw [hcb, heqb, asGuardedBody_not hbody, runL_singleton]
              exact step_guarded_not hc hcz hf ha msg
            · rw [runL_singleton, hres]
          · rw [runL_singleton, hres]
        · rename_i g body hlo
          have hcb := asAssertLower_negGuarded hlo
          have heqb : step s (.assert (.select g (.const 1) body) msg) =
              step s (.assert (.select g (.const 1) (D.resolve body)) msg) := by
            simp only [hc, Expr.eval, Defs.resolve_eval hD body]
          split
          · rename_i a b hbody
            rw [hcb, heqb, asGuardedBody_eq hbody, runL_singleton]
            exact step_negGuarded_eq hc hcz msg
          · rename_i a b hbody
            split
            · next hchk =>
              simp only [Bool.and_eq_true] at hchk
              rw [hcb, heqb, asGuardedBody_and hbody, runL_append,
                splitAssertWith_runL hc hcz allowEq hD hf msg fuel (.select g (.const 1) a),
                ← step_negGuarded_and hc hf hchk.2 msg]
              cases h1' : step s (.assert (.select g (.const 1) a) msg) with
              | none => rfl
              | some s1 =>
                  have hs1 : s1 = s := by
                    rw [hc] at h1'
                    simp only [Option.bind_eq_some_iff] at h1'
                    obtain ⟨_, _, _, _, hif⟩ := h1'
                    split at hif <;> cases hif; rfl
                  subst hs1
                  simp only [Option.bind_some]
                  exact splitAssertWith_runL hc hcz allowEq hD hf msg fuel (.select g (.const 1) b)
            · rw [runL_singleton, hres]
          · rename_i a hbody
            split
            · next ha =>
              rw [hcb, heqb, asGuardedBody_not hbody, runL_singleton]
              exact step_negGuarded_not hc hcz hf ha msg
            · rw [runL_singleton, hres]
          · rw [runL_singleton, hres]
        · rw [runL_singleton, hres]

end Helpers

private theorem exec_assert_eq (p : Prims) (s : RunState) (c : Expr) (msg : String) :
    Stmt.exec p s (.assert c msg) =
      (c.eval p s.env).bind fun x => (asBool x).bind fun b => if b then some s else none := rfl

private theorem exec_constrain_zero (p : Prims) (s : RunState) (e : Expr) :
    Stmt.exec p s (.constrain e .zero) =
      (e.eval p s.env).bind fun x => if x = 0 then some s else none := by
  simp [Stmt.exec, Range.holds]

private theorem step_assert_eq' {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (s : Exec.State ω σ) (c : Expr) (msg : String) :
    Exec.step p O s (.assert c msg) =
      (c.eval p s.env).bind fun x => (asBool x).bind fun b => if b then some s else none := rfl

private theorem step_constrain_zero' {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (s : Exec.State ω σ) (e : Expr) :
    Exec.step p O s (.constrain e .zero) =
      (e.eval p s.env).bind fun x => if x = 0 then some s else none := by
  simp [Exec.step, Range.holds]

private theorem splitAssertWith_exec (p : Prims) (allowEq : Bool) {D : Defs} {f : Bounds.UB} {s : RunState}
    (hD : Defs.Valid p D s.env) (hf : Bounds.Holds s.env f) (msg : String)
    (fuel : Nat) (c : Expr) :
    execAll p (splitAssertWith allowEq D f msg fuel c) s = (Stmt.assert c msg).exec p s := by
  rw [execAll_eq_runL]
  exact splitAssertWith_runL (exec_assert_eq p) (exec_constrain_zero p) allowEq hD hf msg fuel c

private theorem splitAssertWith_step {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (allowEq : Bool) {D : Defs} {f : Bounds.UB} {s : Exec.State ω σ}
    (hD : Defs.Valid p D s.env) (hf : Bounds.Holds s.env f) (msg : String)
    (fuel : Nat) (c : Expr) :
    Exec.steps p O (splitAssertWith allowEq D f msg fuel c) s = Exec.step p O s (.assert c msg) := by
  rw [steps_eq_runL]
  exact splitAssertWith_runL (step_assert_eq' p O) (step_constrain_zero' p O) allowEq hD hf msg fuel c

private theorem assertSplitGoWith_exec (p : Prims) (allowEq : Bool) :
    ∀ (D : Defs) (f : Bounds.UB) (L : List Stmt) (s : RunState),
      Defs.Valid p D s.env → Bounds.Holds s.env f →
        execAll p (assertSplitGoWith allowEq D f L) s = execAll p L s
  | _, _, [], _, _, _ => rfl
  | D, f, .assert c msg :: rest, s, hD, hf => by
      simp only [assertSplitGoWith, execAll_append,
        splitAssertWith_exec p allowEq hD hf msg splitAssertFuel c, execAll, Option.bind_eq_bind]
      cases h : (Stmt.assert c msg).exec p s with
      | none => rfl
      | some s' =>
          have hs' : s = s' := by
            simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨_, _, _, _, hif⟩ := h
            split at hif
            · cases hif; rfl
            · cases hif
          rcases hs' with rfl
          exact assertSplitGoWith_exec p allowEq D (Bounds.stmt f (.assert c msg)).2 rest s hD
            ((Bounds.stmt_exec p hf (.assert c msg)).2 s h)
  | D, f, .bind v hint e :: rest, st, hD, hf => by
      simp only [assertSplitGoWith, execAll, Option.bind_eq_bind]
      cases h : (Stmt.bind v hint e).exec p st with
      | none => rfl
      | some st' =>
          exact assertSplitGoWith_exec p allowEq (D.after (.bind v hint e))
            (Bounds.stmt f (.bind v hint e)).2 rest st'
            (Defs.valid_after (exec_stepOK p) hD h)
            ((Bounds.stmt_exec p hf (.bind v hint e)).2 st' h)
  | D, f, .constrain e r :: rest, st, hD, hf => by
      simp only [assertSplitGoWith, execAll, Option.bind_eq_bind]
      cases h : (Stmt.constrain e r).exec p st with
      | none => rfl
      | some st' =>
          exact assertSplitGoWith_exec p allowEq (D.after (.constrain e r))
            (Bounds.stmt f (.constrain e r)).2 rest st'
            (Defs.valid_after (exec_stepOK p) hD h)
            ((Bounds.stmt_exec p hf (.constrain e r)).2 st' h)
  | D, f, .witness g n args outs shape :: rest, st, hD, hf => by
      simp only [assertSplitGoWith, execAll, Option.bind_eq_bind]
      cases h : (Stmt.witness g n args outs shape).exec p st with
      | none => rfl
      | some st' =>
          exact assertSplitGoWith_exec p allowEq (D.after (.witness g n args outs shape))
            (Bounds.stmt f (.witness g n args outs shape)).2 rest st'
            (Defs.valid_after (exec_stepOK p) hD h)
            ((Bounds.stmt_exec p hf (.witness g n args outs shape)).2 st' h)
  | D, f, .ledger g r ops :: rest, st, hD, hf => by
      simp only [assertSplitGoWith, execAll, Option.bind_eq_bind]
      cases h : (Stmt.ledger g r ops).exec p st with
      | none => rfl
      | some st' =>
          exact assertSplitGoWith_exec p allowEq (D.after (.ledger g r ops))
            (Bounds.stmt f (.ledger g r ops)).2 rest st'
            (Defs.valid_after (exec_stepOK p) hD h)
            ((Bounds.stmt_exec p hf (.ledger g r ops)).2 st' h)

private theorem steps_append {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (xs ys : List Stmt) (s : Exec.State ω σ),
      Exec.steps p O (xs ++ ys) s = (Exec.steps p O xs s).bind (Exec.steps p O ys)
  | [], _, _ => rfl
  | x :: xs, ys, s => by
      simp only [List.cons_append, Exec.steps, Option.bind_eq_bind]
      cases Exec.step p O s x with
      | none => rfl
      | some s' => exact steps_append p O xs ys s'

private theorem assertSplitGoWith_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) (allowEq : Bool) :
    ∀ (D : Defs) (f : Bounds.UB) (L : List Stmt) (s : Exec.State ω σ),
      Defs.Valid p D s.env → Bounds.Holds s.env f →
        Exec.steps p O (assertSplitGoWith allowEq D f L) s = Exec.steps p O L s
  | _, _, [], _, _, _ => rfl
  | D, f, .assert c msg :: rest, s, hD, hf => by
      simp only [assertSplitGoWith, steps_append,
        splitAssertWith_step p O allowEq hD hf msg splitAssertFuel c, Exec.steps, Option.bind_eq_bind]
      cases h : Exec.step p O s (.assert c msg) with
      | none => rfl
      | some s' =>
          have hs' : s = s' := by
            simp only [Exec.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨_, _, _, _, hif⟩ := h
            split at hif
            · cases hif; rfl
            · cases hif
          rcases hs' with rfl
          exact assertSplitGoWith_steps p O allowEq D (Bounds.stmt f (.assert c msg)).2 rest s hD
            ((Bounds.stmt_step p O hf (.assert c msg)).2 s h)
  | D, f, .bind v hint e :: rest, st, hD, hf => by
      simp only [assertSplitGoWith, Exec.steps, Option.bind_eq_bind]
      cases h : Exec.step p O st (.bind v hint e) with
      | none => rfl
      | some st' =>
          exact assertSplitGoWith_steps p O allowEq (D.after (.bind v hint e))
            (Bounds.stmt f (.bind v hint e)).2 rest st'
            (Defs.valid_after (step_stepOK p O) hD h)
            ((Bounds.stmt_step p O hf (.bind v hint e)).2 st' h)
  | D, f, .constrain e r :: rest, st, hD, hf => by
      simp only [assertSplitGoWith, Exec.steps, Option.bind_eq_bind]
      cases h : Exec.step p O st (.constrain e r) with
      | none => rfl
      | some st' =>
          exact assertSplitGoWith_steps p O allowEq (D.after (.constrain e r))
            (Bounds.stmt f (.constrain e r)).2 rest st'
            (Defs.valid_after (step_stepOK p O) hD h)
            ((Bounds.stmt_step p O hf (.constrain e r)).2 st' h)
  | D, f, .witness g n args outs shape :: rest, st, hD, hf => by
      simp only [assertSplitGoWith, Exec.steps, Option.bind_eq_bind]
      cases h : Exec.step p O st (.witness g n args outs shape) with
      | none => rfl
      | some st' =>
          exact assertSplitGoWith_steps p O allowEq (D.after (.witness g n args outs shape))
            (Bounds.stmt f (.witness g n args outs shape)).2 rest st'
            (Defs.valid_after (step_stepOK p O) hD h)
            ((Bounds.stmt_step p O hf (.witness g n args outs shape)).2 st' h)
  | D, f, .ledger g r ops :: rest, st, hD, hf => by
      simp only [assertSplitGoWith, Exec.steps, Option.bind_eq_bind]
      cases h : Exec.step p O st (.ledger g r ops) with
      | none => rfl
      | some st' =>
          exact assertSplitGoWith_steps p O allowEq (D.after (.ledger g r ops))
            (Bounds.stmt f (.ledger g r ops)).2 rest st'
            (Defs.valid_after (step_stepOK p O) hD h)
            ((Bounds.stmt_step p O hf (.ledger g r ops)).2 st' h)

theorem Circuit.assertSplit_run (p : Prims) (c : Circuit) (inputs priv pub : List Fr) :
    c.assertSplit.run p inputs priv pub = c.run p inputs priv pub := by
  simp only [Circuit.run, Circuit.assertSplit, List.toList_toArray, Option.bind_eq_bind]
  cases bindInputs (fun _ => 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      rw [assertSplitGoWith_exec p false [] [] c.body.toList _ (Defs.valid_nil p _) (Bounds.holds_nil _)]

theorem Circuit.assertSplit_exec {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) (c : Circuit)
    (inputs : List Fr) (private_ : ω) (ledger : σ) :
    Exec.run p O c.assertSplit inputs private_ ledger = Exec.run p O c inputs private_ ledger := by
  simp only [Exec.run, Circuit.assertSplit, List.toList_toArray, Option.bind_eq_bind]
  cases bindInputs (fun _ => 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      rw [assertSplitGoWith_steps p O false [] [] c.body.toList _ (Defs.valid_nil p _) (Bounds.holds_nil _)]

theorem Circuit.assertSplitMax_run (p : Prims) (c : Circuit) (inputs priv pub : List Fr) :
    c.assertSplitMax.run p inputs priv pub = c.run p inputs priv pub := by
  simp only [Circuit.run, Circuit.assertSplitMax, List.toList_toArray, Option.bind_eq_bind]
  cases bindInputs (fun _ => 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      rw [assertSplitGoWith_exec p true [] [] c.body.toList _ (Defs.valid_nil p _) (Bounds.holds_nil _)]

theorem Circuit.assertSplitMax_exec {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) (c : Circuit)
    (inputs : List Fr) (private_ : ω) (ledger : σ) :
    Exec.run p O c.assertSplitMax inputs private_ ledger = Exec.run p O c inputs private_ ledger := by
  simp only [Exec.run, Circuit.assertSplitMax, List.toList_toArray, Option.bind_eq_bind]
  cases bindInputs (fun _ => 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      rw [assertSplitGoWith_steps p O true [] [] c.body.toList _ (Defs.valid_nil p _) (Bounds.holds_nil _)]

/-- `Circuit.assertSplit` is sound for every choice of hash functions and oracles. -/
theorem Circuit.assertSplit_sound : Pass.Sound Circuit.assertSplit :=
  ⟨fun p c i pr pu => by rw [Circuit.assertSplit_run],
   fun p O c i w l => by rw [Circuit.assertSplit_exec]⟩

/-- `Circuit.assertSplitMax` is sound for every choice of hash functions and oracles. -/
theorem Circuit.assertSplitMax_sound : Pass.Sound Circuit.assertSplitMax :=
  ⟨fun p c i pr pu => by rw [Circuit.assertSplitMax_run],
   fun p O c i w l => by rw [Circuit.assertSplitMax_exec]⟩

private theorem splitAssertWith_ledgerProblem (allowEq : Bool) (D : Defs) (f : Bounds.UB) (msg : String) :
    ∀ (fuel : Nat) (c : Expr) (s : Stmt), s ∈ splitAssertWith allowEq D f msg fuel c → s.ledgerProblem = none
  | 0, _, s, hs => by simp [splitAssertWith] at hs; subst hs; rfl
  | fuel + 1, c, s, hs => by
      unfold splitAssertWith at hs
      split at hs
      · simp only [List.mem_append] at hs
        rcases hs with h1 | h2
        · exact splitAssertWith_ledgerProblem allowEq D f msg fuel _ s h1
        · exact splitAssertWith_ledgerProblem allowEq D f msg fuel _ s h2
      · simp only [List.mem_cons] at hs
        rcases hs with rfl | h2
        · rfl
        · split at h2
          · simp at h2
          · exact splitAssertWith_ledgerProblem allowEq D f msg fuel _ s h2
      · split at hs
        · simp at hs; subst hs; rfl
        · split at hs
          · simp at hs; subst hs; rfl
          · split at hs
            · simp only [List.mem_append] at hs
              rcases hs with h1 | h2
              · exact splitAssertWith_ledgerProblem allowEq D f msg fuel _ s h1
              · exact splitAssertWith_ledgerProblem allowEq D f msg fuel _ s h2
            · simp at hs; subst hs; rfl
          · split at hs <;> simp at hs <;> subst hs <;> rfl
          · simp at hs; subst hs; rfl
        · split at hs
          · simp at hs; subst hs; rfl
          · split at hs
            · simp only [List.mem_append] at hs
              rcases hs with h1 | h2
              · exact splitAssertWith_ledgerProblem allowEq D f msg fuel _ s h1
              · exact splitAssertWith_ledgerProblem allowEq D f msg fuel _ s h2
            · simp at hs; subst hs; rfl
          · split at hs <;> simp at hs <;> subst hs <;> rfl
          · simp at hs; subst hs; rfl
        · simp at hs; subst hs; rfl

private theorem assertSplitGoWith_ledgerProblem (allowEq : Bool) :
    ∀ (D : Defs) (f : Bounds.UB) (L : List Stmt),
      (∀ s ∈ L, s.ledgerProblem = none) → ∀ s ∈ assertSplitGoWith allowEq D f L, s.ledgerProblem = none
  | _, _, [], _ => by simp [assertSplitGoWith]
  | D, f, .assert c msg :: rest, h => by
      intro s hs
      simp only [assertSplitGoWith, List.mem_append] at hs
      rcases hs with h1 | h2
      · exact splitAssertWith_ledgerProblem allowEq D f msg splitAssertFuel c s h1
      · exact assertSplitGoWith_ledgerProblem allowEq D _ rest (fun t ht => h t (List.mem_cons_of_mem _ ht)) s h2
  | D, f, .bind v hint e :: rest, h => by
      intro s hs
      simp only [assertSplitGoWith, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact h _ (List.mem_cons_self ..)
      · exact assertSplitGoWith_ledgerProblem allowEq _ _ rest (fun t ht => h t (List.mem_cons_of_mem _ ht)) s hs
  | D, f, .constrain e r :: rest, h => by
      intro s hs
      simp only [assertSplitGoWith, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact h _ (List.mem_cons_self ..)
      · exact assertSplitGoWith_ledgerProblem allowEq _ _ rest (fun t ht => h t (List.mem_cons_of_mem _ ht)) s hs
  | D, f, .witness g n args outs shape :: rest, h => by
      intro s hs
      simp only [assertSplitGoWith, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact h _ (List.mem_cons_self ..)
      · exact assertSplitGoWith_ledgerProblem allowEq _ _ rest (fun t ht => h t (List.mem_cons_of_mem _ ht)) s hs
  | D, f, .ledger g r ops :: rest, h => by
      intro s hs
      simp only [assertSplitGoWith, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact h _ (List.mem_cons_self ..)
      · exact assertSplitGoWith_ledgerProblem allowEq _ _ rest (fun t ht => h t (List.mem_cons_of_mem _ ht)) s hs

theorem Circuit.assertSplit_checkLedger (c : Circuit) (h : c.checkLedger = .ok ()) :
    c.assertSplit.checkLedger = .ok () := by
  simp only [Circuit.checkLedger, Circuit.assertSplit, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  exact assertSplitGoWith_ledgerProblem false [] [] _ h

theorem Circuit.assertSplitMax_checkLedger (c : Circuit) (h : c.checkLedger = .ok ()) :
    c.assertSplitMax.checkLedger = .ok () := by
  simp only [Circuit.checkLedger, Circuit.assertSplitMax, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  exact assertSplitGoWith_ledgerProblem true [] [] _ h

end Damp.IR
