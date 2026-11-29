/-
Soundness of `Circuit.boolFold` (`Damp/Optimize/BoolFold.lean`).

* `BoolFold.rw_eval`: normalizing bit equalities and negations preserves `Expr.eval`
  (failures included) for every `Prims` when `Defs.Valid p D env` and `Bounds.Holds env f`.
* `Circuit.boolFold_sound : Pass.Sound Circuit.boolFold`.
* `Circuit.boolFold_checkLedger : Pass.KeepsLedger Circuit.boolFold`.
-/
import Damp.Optimize.BoolFold
import Damp.Proofs.FieldDomain
import Damp.Proofs.Optimize.Bounds
import Damp.Proofs.Optimize.MergeChecks
import Damp.Proofs.Optimize.Algebra
import Damp.Proofs.Optimize.AssertZero
import Damp.Proofs.Optimize.SoundFor

namespace Damp.IR
namespace BoolFold
open Damp.Zkir (Prims)

private theorem fr_one_ne_zero : (1 : Fr) ≠ 0 := by decide
private theorem fr_zero_ne_one : (0 : Fr) ≠ 1 := by decide
private theorem asBool_zero : asBool 0 = some false := by simp [asBool]
private theorem asBool_one : asBool 1 = some true := by simp [asBool, fr_one_ne_zero]

private theorem isNegOneInt_spec {k : Int} (h : isNegOneInt k = true) :
    Fr.ofInt k = -(1 : Fr) := by
  simpa [isNegOneInt] using h

private theorem fr_sub_one_eq_zero {v : Fr} : v + (-(1 : Fr)) = 0 ↔ v = 1 := by
  constructor
  · intro h
    calc v = (v + -(1 : Fr)) + 1 := by rw [Algebra.fr_add_assoc, Algebra.fr_neg_add, Fr.add_zero]
      _ = 0 + 1 := by rw [h]
      _ = 1 := Fr.zero_add 1
  · intro rfl; exact Algebra.fr_neg_add 1

private theorem asSubOne_add_spec (p : Prims) (env : Env) (a b x : Expr)
    (h : (match b with
      | .const k => if isNegOneInt k then some a else none
      | _ => match a with | .const k => if isNegOneInt k then some b else none | _ => none) = some x) :
    ((Expr.add a b).eval p env = none ∧ x.eval p env = none) ∨
      (∃ v, x.eval p env = some v ∧ (Expr.add a b).eval p env = some (v + (-(1 : Fr)))) := by
  cases b with
  | const k =>
      simp only at h
      split at h
      · next hk =>
        have hk' := isNegOneInt_spec hk
        cases hx : Expr.eval p env x with
        | none =>
            left; refine ⟨?_, rfl⟩
            cases h; simp [hx]
        | some v =>
            right; refine ⟨v, rfl, ?_⟩
            cases h; simp [hx, hk']
      · cases h
  | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
  | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
      cases a with
      | const k =>
          simp only at h
          split at h
          · next hk =>
            have hk' := isNegOneInt_spec hk
            simp only [Option.some.injEq] at h
            cases hx : Expr.eval p env x with
            | none =>
                left; refine ⟨?_, rfl⟩
                rw [h]; simp [hx]
            | some v =>
                right; refine ⟨v, rfl, ?_⟩
                rw [h]
                simp only [Expr.eval_const, Expr.eval_add, Option.bind_eq_bind, Option.bind_some,
                    Option.pure_def, hx, hk']
                rw [Algebra.fr_add_comm]
          · cases h
      | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
      | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ => cases h

private theorem asSubOne_spec (p : Prims) {D : Defs} {env : Env} (hd : Defs.Valid p D env)
    {e x : Expr} (h : asSubOne? D e = some x) :
    (e.eval p env = none ∧ x.eval p env = none) ∨
      (∃ v, x.eval p env = some v ∧ e.eval p env = some (v + (-(1 : Fr)))) := by
  unfold asSubOne? at h
  have hev := Defs.resolve_eval hd e
  cases hres : D.resolve e with
  | add a b =>
      rw [hres] at h hev
      rw [← hev]
      refine asSubOne_add_spec p env a b x ?_
      cases b with
      | const _ => exact h
      | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
      | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
          cases a <;> exact h
  | var _ | const _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
  | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
      rw [hres] at h; cases h

private theorem asEqConst_eq_spec (p : Prims) (env : Env) (a b x : Expr) (target : Fr)
    (h : (match b with
      | .const k => if Fr.ofInt k == target then some a else none
      | _ => match a with | .const k => if Fr.ofInt k == target then some b else none | _ => none) = some x) :
    ((Expr.eq a b).eval p env = none ∧ x.eval p env = none) ∨
      (∃ v, x.eval p env = some v ∧ (Expr.eq a b).eval p env = some (Fr.ofBool (decide (v = target)))) := by
  cases b with
  | const k =>
      simp only at h
      split at h
      · next hk =>
        have hk' : Fr.ofInt k = target := by simpa using hk
        cases hx : Expr.eval p env x with
        | none =>
            left; refine ⟨?_, rfl⟩
            cases h; simp [hx]
        | some v =>
            right; refine ⟨v, rfl, ?_⟩
            cases h; simp [hx, hk']
      · cases h
  | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
  | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
      cases a with
      | const k =>
          simp only at h
          split at h
          · next hk =>
            have hk' : Fr.ofInt k = target := by simpa using hk
            simp only [Option.some.injEq] at h
            cases hx : Expr.eval p env x with
            | none =>
                left; refine ⟨?_, rfl⟩
                rw [h]; simp [hx]
            | some v =>
                right; refine ⟨v, rfl, ?_⟩
                rw [h]; simp [hx, hk', eq_comm]
          · cases h
      | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
      | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ => cases h

private theorem asEqConst_spec (p : Prims) {D : Defs} {env : Env} (hd : Defs.Valid p D env)
    {e x : Expr} {target : Fr} (h : asEqConst? D e target = some x) :
    (e.eval p env = none ∧ x.eval p env = none) ∨
      (∃ v, x.eval p env = some v ∧ e.eval p env = some (Fr.ofBool (decide (v = target)))) := by
  unfold asEqConst? at h
  have hev := Defs.resolve_eval hd e
  cases hres : D.resolve e with
  | eq a b =>
      rw [hres] at h hev
      rw [← hev]
      refine asEqConst_eq_spec p env a b x target ?_
      cases b with
      | const _ => exact h
      | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
      | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
          cases a <;> exact h
  | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | select _ _ _
  | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
      rw [hres] at h; cases h

private theorem asBool_ofBool (b : Bool) : asBool (Fr.ofBool b) = some b := by
  cases b <;> simp [Fr.ofBool, asBool_zero, asBool_one]

private theorem bool01_case0 (p : Prims) (env : Env) {c d x : Expr} {k0 : Int} {v : Fr}
    (hk0z : Fr.ofInt k0 = 0) (hc : c.eval p env = some (Fr.ofBool (decide (v = 0))))
    (hd2 : d.eval p env = some (v + -(1 : Fr))) (hx2 : x.eval p env = some v) :
    (Stmt.constrain (c.select (.const k0) d) .zero).exec p { env := env, priv := [], pub := [] } = none ↔
      (Stmt.constrain x .bool).exec p { env := env, priv := [], pub := [] } = none := by
  have he : (c.select (.const k0) d).eval p env = some (if decide (v = 0) then 0 else v + -(1 : Fr)) := by
    simp only [Expr.eval_const, Expr.eval_select, hc, hk0z, hd2, asBool_ofBool,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  simp only [Stmt.exec, he, hx2, Option.bind_eq_bind, Option.bind_some]
  by_cases hv0 : v = 0
  · subst hv0
    simp only [decide_true, ite_true, Range.holds, Bool.true_or]
  · by_cases hv1 : v = 1
    · subst hv1
      simp only [fr_one_ne_zero, decide_false, Bool.false_eq_true, ite_false, Algebra.fr_add_neg,
        Range.holds, decide_true, Bool.or_true]
    · have hm1 : v + -(1 : Fr) ≠ 0 := fun hz => hv1 (fr_sub_one_eq_zero.mp hz)
      have hdec0 : decide (v = 0) = false := decide_eq_false hv0
      have hdec1 : decide (v = 1) = false := decide_eq_false hv1
      have hdecm : decide (v + -(1 : Fr) = 0) = false := decide_eq_false hm1
      simp [hdec0, hdec1, hdecm, Range.holds]

private theorem bool01_case1 (p : Prims) (env : Env) {c x : Expr} {k0 : Int} {v : Fr}
    (hk0z : Fr.ofInt k0 = 0) (hc : c.eval p env = some (Fr.ofBool (decide (v = 1))))
    (hx : x.eval p env = some v) :
    (Stmt.constrain (c.select (.const k0) x) .zero).exec p { env := env, priv := [], pub := [] } = none ↔
      (Stmt.constrain x .bool).exec p { env := env, priv := [], pub := [] } = none := by
  have he : (c.select (.const k0) x).eval p env = some (if decide (v = 1) then 0 else v) := by
    simp only [Expr.eval_const, Expr.eval_select, hc, hk0z, hx, asBool_ofBool, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
  simp only [Stmt.exec, he, hx, Option.bind_eq_bind, Option.bind_some]
  by_cases hv1 : v = 1
  · subst hv1
    simp only [decide_true, ite_true, Range.holds, Bool.or_true]
  · by_cases hv0 : v = 0
    · subst hv0
      simp only [fr_zero_ne_one, decide_false, Bool.false_eq_true, ite_false, Range.holds,
        decide_true, Bool.true_or]
    · have hdec0 : decide (v = 0) = false := decide_eq_false hv0
      have hdec1 : decide (v = 1) = false := decide_eq_false hv1
      simp [hdec0, hdec1, Range.holds]

private theorem constrain_exec_none_iff (p : Prims) (env : Env) {e : Expr} {r : Range} {val : Fr}
    (he : e.eval p env = some val) :
    (Stmt.constrain e r).exec p { env := env, priv := [], pub := [] } = none ↔
      r.holds val = false := by
  simp only [Stmt.exec, he, Option.bind_eq_bind, Option.bind_some]
  cases r.holds val <;> simp

private theorem range_zero_holds_false {w : Fr} (hw : w ≠ 0) : Range.zero.holds w = false := by
  simp [Range.holds, hw]

private theorem bool01_case_add (p : Prims) (env : Env) {s c d x : Expr} {k k1 : Int} {v : Fr}
    (hk : Fr.ofInt k = -(1 : Fr)) (hk1 : Fr.ofInt k1 = 1)
    (hs : s.eval p env = (Expr.select c (.const k1) d).eval p env)
    (hc : c.eval p env = some (Fr.ofBool (decide (v = 0))))
    (hd2 : d.eval p env = some v) (hx2 : x.eval p env = some v) :
    (Stmt.constrain (.add s (.const k)) .zero).exec p { env := env, priv := [], pub := [] } = none ↔
      (Stmt.constrain x .bool).exec p { env := env, priv := [], pub := [] } = none := by
  have hsel : (Expr.select c (.const k1) d).eval p env =
      some (if decide (v = 0) then (1 : Fr) else v) := by
    simp only [Expr.eval_const, Expr.eval_select, hc, hk1, hd2, asBool_ofBool, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
  have he : (Expr.add s (.const k)).eval p env =
      some ((if decide (v = 0) then (1 : Fr) else v) + -(1 : Fr)) := by
    rw [Expr.eval_add, hs, hsel]
    simp only [Expr.eval_const, hk, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rw [constrain_exec_none_iff p env he, constrain_exec_none_iff p env hx2]
  have hz : (1 : Fr) + -(1 : Fr) = 0 := Algebra.fr_add_neg 1
  by_cases hv0 : v = 0
  · subst hv0
    have h1 : (if decide ((0 : Fr) = 0) then (1 : Fr) else 0) + -(1 : Fr) = 0 := by
      simp only [decide_true, ite_true, hz]
    rw [h1]
    simp only [Range.holds, decide_true, Bool.true_or]
  · by_cases hv1 : v = 1
    · subst hv1
      have h1 : (if decide ((1 : Fr) = 0) then (1 : Fr) else 1) + -(1 : Fr) = 0 := by
        simp only [fr_one_ne_zero, decide_false, Bool.false_eq_true, ite_false, hz]
      rw [h1]
      simp only [Range.holds, decide_true, Bool.or_true]
    · have hm1 : v + -(1 : Fr) ≠ 0 := fun h => hv1 (fr_sub_one_eq_zero.mp h)
      have h1 : (if decide (v = 0) then (1 : Fr) else v) + -(1 : Fr) = v + -(1 : Fr) := by
        simp only [decide_eq_false hv0, Bool.false_eq_true, ite_false]
      rw [h1, range_zero_holds_false hm1]
      simp only [Range.holds, decide_eq_false hv0, decide_eq_false hv1, Bool.false_or]

private theorem matchAddBool01_spec (p : Prims) {D : Defs} {env : Env} (hd : Defs.Valid p D env)
    {s x : Expr} {k : Int} (hm : matchAddBool01 D s k = some x) :
    (Stmt.constrain (.add s (.const k)) .zero).exec p { env, priv := [], pub := [] } = none ↔
      (Stmt.constrain x .bool).exec p { env, priv := [], pub := [] } = none := by
  unfold matchAddBool01 at hm
  by_cases hneg : isNegOneInt k = true
  · simp only [hneg, Bool.not_true, Bool.false_eq_true, ite_false] at hm
    have hk := isNegOneInt_spec hneg
    have hsev := Defs.resolve_eval hd s
    cases hres : D.resolve s with
    | select c a d =>
        rw [hres] at hm hsev
        cases a with
        | const k1 =>
            simp only at hm
            split at hm
            · cases hm
            · next hk1n =>
              have hk1 : Fr.ofInt k1 = 1 := by
                by_cases h1 : Fr.ofInt k1 = 1
                · exact h1
                · exact False.elim (hk1n (bne_iff_ne.mpr h1))
              cases heq0 : asEqConst? D c 0 with
              | none => rw [heq0] at hm; cases hm
              | some x0 =>
                  rw [heq0] at hm
                  dsimp only at hm
                  split at hm
                  · next heqd =>
                    cases hm
                    have hd_eval : d.eval p env = x.eval p env := by
                      simp only [Bool.or_eq_true, beq_iff_eq] at heqd
                      rcases heqd with rfl | hrs
                      · rfl
                      · rw [← Defs.resolve_eval hd d, hrs, Defs.resolve_eval hd x]
                    have h1 := asEqConst_spec p hd heq0
                    rcases h1 with ⟨hc, hx⟩ | ⟨v, hx, hc⟩
                    · have hdn : d.eval p env = none := by rw [hd_eval, hx]
                      simp [Stmt.exec, hsev.symm, hc, hdn, hx]
                    · have hd2 : d.eval p env = some v := hd_eval.trans hx
                      exact bool01_case_add p env hk hk1 hsev.symm hc hd2 hx
                  · cases hm
        | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
        | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
            simp at hm
    | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _
    | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
        rw [hres] at hm; cases hm
  · simp [hneg] at hm

theorem matchBool01_spec (p : Prims) {D : Defs} {env : Env} (hd : Defs.Valid p D env)
    {e x : Expr} (hm : matchBool01 D e = some x) :
    (Stmt.constrain e .zero).exec p { env, priv := [], pub := [] } = none ↔
      (Stmt.constrain x .bool).exec p { env, priv := [], pub := [] } = none := by
  unfold matchBool01 at hm
  have hev := Defs.resolve_eval hd e
  cases hres : D.resolve e with
  | select c a d =>
      rw [hres] at hm hev
      cases a with
      | const k0 =>
          simp only at hm
          split at hm
          · cases hm
          · next hk0 =>
            have hk0z : Fr.ofInt k0 = 0 := by
              by_cases hz : Fr.ofInt k0 = 0
              · exact hz
              · exact False.elim (hk0 (bne_iff_ne.mpr hz))
            cases heq0 : asEqConst? D c 0 with
            | some x0 =>
                rw [heq0] at hm
                cases hsub : asSubOne? D d with
                | some x' =>
                    rw [hsub] at hm
                    simp only at hm
                    split at hm
                    · next hxx =>
                      cases hm
                      have hxe : x' = x := (beq_iff_eq.mp hxx).symm
                      subst hxe
                      have h1 := asEqConst_spec p hd heq0
                      have h2 := asSubOne_spec p hd hsub
                      rcases h1 with ⟨hc, hx⟩ | ⟨v, hx, hc⟩ <;> rcases h2 with ⟨hdn, hx2⟩ | ⟨v2, hx2, hd2⟩
                      · simp [Stmt.exec, ← hev, hc, hx]
                      · rw [hx] at hx2; cases hx2
                      · rw [hx2] at hx; cases hx
                      · rw [hx2] at hx; cases hx
                        exact (by simpa [Stmt.exec, hev] using
                          bool01_case0 p env hk0z hc hd2 hx2)
                    · cases hm
                | none =>
                    rw [hsub] at hm
                    cases heq1 : asEqConst? D c 1 with
                    | some x1 =>
                        rw [heq1] at hm
                        simp only at hm
                        split at hm
                        · next hdx =>
                          cases hm
                          have rflx : d = x := beq_iff_eq.mp hdx
                          subst rflx
                          have h1 := asEqConst_spec p hd heq1
                          rcases h1 with ⟨hc, hx⟩ | ⟨v, hx, hc⟩
                          · simp [Stmt.exec, ← hev, hc, hx]
                          · exact (by simpa [Stmt.exec, hev] using
                              bool01_case1 p env hk0z hc hx)
                        · cases hm
                    | none => rw [heq1] at hm; cases hm
            | none =>
                rw [heq0] at hm
                cases heq1 : asEqConst? D c 1 with
                | some x1 =>
                    rw [heq1] at hm
                    simp only at hm
                    split at hm
                    · next hdx =>
                      cases hm
                      have rflx : d = x := beq_iff_eq.mp hdx
                      subst rflx
                      have h1 := asEqConst_spec p hd heq1
                      rcases h1 with ⟨hc, hx⟩ | ⟨v, hx, hc⟩
                      · simp [Stmt.exec, ← hev, hc, hx]
                      · exact (by simpa [Stmt.exec, hev] using
                          bool01_case1 p env hk0z hc hx)
                    · cases hm
                | none => rw [heq1] at hm; cases hm
      | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
      | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
          simp at hm
  | add a b =>
      rw [hres] at hm hev
      have hcomm : (Expr.add a b).eval p env = (Expr.add b a).eval p env := by
        cases ha : a.eval p env <;> cases hb : b.eval p env <;>
          simp [ha, hb, Algebra.fr_add_comm]
      cases b with
      | const k =>
          have hspec := matchAddBool01_spec p hd hm
          simpa [Stmt.exec, ← hev] using hspec
      | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
      | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
          cases a with
          | const k =>
              have hspec := matchAddBool01_spec p hd hm
              simpa [Stmt.exec, ← hev, hcomm] using hspec
          | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
          | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
              simp at hm
  | var _ | const _ | mul _ _ | neg _ | lt _ _ _ | eq _ _
  | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
      rw [hres] at hm; cases hm

private theorem rwEq_foldConst (p : Prims) {env : Env} {f : Bounds.UB} (hf : Bounds.Holds env f)
    (e : Expr) (he : Bounds.isBit f e = true) (k : Int) :
    (if Fr.ofInt k == 1 then e else if Fr.ofInt k == 0 then Expr.select e (.const 0) (.const 1)
     else Expr.eq e (.const k)).eval p env = (Expr.eq e (.const k)).eval p env := by
  cases hve : e.eval p env with
  | none =>
      by_cases hk1 : Fr.ofInt k = 1 <;> by_cases hk0 : Fr.ofInt k = 0
      · exact absurd (hk1.symm.trans hk0) fr_one_ne_zero
      · simp [hk1, hve]
      · simp [hk0, fr_zero_ne_one, hve]
      · simp [hk1, hk0, hve]
  | some v =>
      rcases Bounds.isBit_spec p hf he hve with rfl | rfl <;>
        by_cases hk1 : Fr.ofInt k = 1 <;> by_cases hk0 : Fr.ofInt k = 0
      · exact absurd (hk1.symm.trans hk0) fr_one_ne_zero
      · simp [hk1, hve, Fr.ofBool]
      · simp [hk0, fr_zero_ne_one, hve, asBool_zero, Fr.ofInt_one, Fr.ofBool]
      · simp [hk1, hk0, hve]
      · exact absurd (hk1.symm.trans hk0) fr_one_ne_zero
      · simp [hk1, hve, Fr.ofBool]
      · simp [hk0, fr_zero_ne_one, fr_one_ne_zero, hve, asBool_one, Fr.ofInt_zero, Fr.ofBool]
      · simp [hk1, hk0, hve]

theorem rwEq_eval (p : Prims) {env : Env} {f : Bounds.UB} (hf : Bounds.Holds env f) (a b : Expr) :
    (rwEq f a b).eval p env = (Expr.eq a b).eval p env := by
  have hcomm : (Expr.eq a b).eval p env = (Expr.eq b a).eval p env := by
    cases ha : a.eval p env <;> cases hb : b.eval p env <;> simp [ha, hb, eq_comm]
  have rwEq_foldConstRev : ∀ (k : Int) (e : Expr) (he : Bounds.isBit f e = true),
      (if Fr.ofInt k == 1 then e else if Fr.ofInt k == 0 then Expr.select e (.const 0) (.const 1)
       else Expr.eq (.const k) e).eval p env = (Expr.eq e (.const k)).eval p env := by
    intro k e he
    by_cases hk1 : Fr.ofInt k = 1 <;> by_cases hk0 : Fr.ofInt k = 0
    · exfalso; exact fr_one_ne_zero (hk1.symm.trans hk0)
    · have := rwEq_foldConst p hf e he k; simpa [hk1, hk0] using this
    · have := rwEq_foldConst p hf e he k; simpa [hk1, hk0] using this
    · simp only [hk1, hk0, beq_iff_eq, ite_false]
      cases e.eval p env <;> simp [eq_comm]
  cases b with
  | const k =>
      simp only [rwEq]
      split
      · next hb => exact rwEq_foldConst p hf a hb k
      · rfl
  | _ =>
      cases a with
      | const k =>
          simp only [rwEq]
          split
          · next hb => exact (rwEq_foldConstRev k _ hb).trans hcomm.symm
          · rfl
      | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
      | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ => rfl

private theorem rwSelectCore_eval (p : Prims) {env : Env} {f : Bounds.UB} (hf : Bounds.Holds env f)
    {c c0 a b : Expr} {neg : Bool} (hbit : Bounds.isBit f c0 = true)
    (hrel : c.eval p env = (if neg then Expr.select c0 (.const 0) (.const 1) else c0).eval p env) :
    (rwSelectCore c0 neg a b).eval p env = (Expr.select c a b).eval p env := by
  cases neg
  · simp only [Bool.false_eq_true, ite_false] at hrel
    unfold rwSelectCore
    simp only [Bool.false_eq_true, ite_false]
    cases hcv : c0.eval p env <;> cases ha : a.eval p env <;> cases hb : b.eval p env <;>
      simp [hrel, hcv, ha, hb]
  · simp only [ite_true] at hrel
    unfold rwSelectCore
    simp only [ite_true]
    split
    · next h01 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h01
      obtain ⟨rfl, rfl⟩ := h01
      cases hcv : c0.eval p env with
      | none => simp [hrel, hcv]
      | some x =>
          rcases Bounds.isBit_spec p hf hbit hcv with rfl | rfl <;>
            simp [hrel, hcv, asBool_zero, asBool_one, Fr.ofInt_zero, Fr.ofInt_one]
    · cases hcv : c0.eval p env <;> cases ha : a.eval p env <;> cases hb : b.eval p env <;>
        simp [hrel, hcv, ha, hb]
      rename_i x va vb
      rcases Bounds.isBit_spec p hf hbit hcv with rfl | rfl <;>
        simp [asBool_zero, asBool_one, Fr.ofInt_zero, Fr.ofInt_one]

private theorem matchCondExpr_spec (p : Prims) {env : Env} {f : Bounds.UB}
    (hf : Bounds.Holds env f) {e c0 : Expr} {neg : Bool}
    (hm : matchCondExpr? f e = some (c0, neg)) :
    Bounds.isBit f c0 = true ∧
      e.eval p env = (if neg then Expr.select c0 (.const 0) (.const 1) else c0).eval p env := by
  cases e with
  | select a b c =>
      simp only [matchCondExpr?] at hm
      split at hm
      · next hcond =>
        cases hm
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨rfl, rfl⟩, hbit⟩ := hcond
        exact ⟨hbit, rfl⟩
      · cases hm
  | eq a b =>
      have eqConstBit : ∀ (x : Expr) (k : Int),
          (if Bounds.isBit f x then
             if Fr.ofInt k == 0 then some (x, true)
             else if Fr.ofInt k == 1 then some (x, false)
             else none
           else none) = some (c0, neg) →
          Bounds.isBit f c0 = true ∧
            (Expr.eq x (.const k)).eval p env =
              (if neg then Expr.select c0 (.const 0) (.const 1) else c0).eval p env := by
        intro x k hk
        split at hk
        · next hbit =>
          split at hk
          · next hk0 =>
            cases hk
            have hk0' : Fr.ofInt k = 0 := by simpa using hk0
            refine ⟨hbit, ?_⟩
            cases hx : c0.eval p env with
            | none => simp [hx]
            | some v =>
                rcases Bounds.isBit_spec p hf hbit hx with rfl | rfl <;>
                  simp [hx, hk0', asBool_zero, asBool_one, fr_one_ne_zero] <;> rfl
          · split at hk
            · next hk1 =>
              cases hk
              have hk1' : Fr.ofInt k = 1 := by simpa using hk1
              refine ⟨hbit, ?_⟩
              cases hx : c0.eval p env with
              | none => simp [hx]
              | some v =>
                  rcases Bounds.isBit_spec p hf hbit hx with rfl | rfl <;>
                    simp [hx, hk1', fr_zero_ne_one] <;> rfl
            · cases hk
        · cases hk
      have hcomm : (Expr.eq a b).eval p env = (Expr.eq b a).eval p env := by
        cases ha : a.eval p env <;> cases hb : b.eval p env <;> simp [ha, hb, eq_comm]
      cases b with
      | const k =>
          exact eqConstBit a k (by simpa [matchCondExpr?] using hm)
      | _ =>
          cases a with
          | const k =>
              have hr := eqConstBit _ k (by simpa [matchCondExpr?] using hm)
              exact ⟨hr.1, hcomm.trans hr.2⟩
          | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
          | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
              simp [matchCondExpr?] at hm
  | _ => simp [matchCondExpr?] at hm

private theorem isNot_either_eval (p : Prims) {D : Defs} {env : Env} (hd : Defs.Valid p D env)
    {c c2 : Expr} (h : D.isNot c c2 = true ∨ D.isNot c2 c = true)
    {vc : Fr} (hcv : c.eval p env = some vc) (hbit : vc = 0 ∨ vc = 1) :
    ∃ v2 b2, c2.eval p env = some v2 ∧ asBool v2 = some b2 ∧ b2 = decide (vc = 0) := by
  rcases h with h1 | h2
  · have he := isNot_eval hd h1
    rw [hcv] at he
    cases hc2 : c2.eval p env with
    | none => simp [hc2] at he
    | some v2 =>
        simp only [Expr.eval_const, Expr.eval_select, hc2, Option.bind_eq_bind,
            Option.bind_some] at he
        cases hb2 : asBool v2 with
        | none => simp [hb2] at he
        | some b2 =>
            simp only [hb2, Option.bind_some, Option.pure_def, Option.some.injEq] at he
            rcases hbit with rfl | rfl <;> cases b2
            · rw [Fr.ofInt_one] at he
              exact absurd he.symm fr_one_ne_zero
            · exact ⟨v2, true, rfl, hb2, rfl⟩
            · exact ⟨v2, false, rfl, hb2, rfl⟩
            · rw [Fr.ofInt_zero] at he
              exact absurd he.symm fr_zero_ne_one
  · have he := isNot_eval hd h2
    rw [he]
    rcases hbit with rfl | rfl
    · simp [hcv, asBool_zero, Fr.ofInt_one, asBool_one]
    · simp [hcv, asBool_one, Fr.ofInt_zero, asBool_zero, fr_one_ne_zero]

private theorem collapseTrue_eval (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (c a b : Expr) :
    (Expr.select c (collapseTrue D f c a) b).eval p env = (Expr.select c a b).eval p env := by
  unfold collapseTrue
  by_cases hbit : Bounds.isBit f c = true
  · simp only [hbit, ite_true]
    have haev := Defs.resolve_eval hd a
    cases hares : D.resolve a with
    | select c2 t2 e2 =>
        have haeq : a.eval p env = (Expr.select c2 t2 e2).eval p env := by rw [← haev, hares]
        dsimp only []
        by_cases hsame : ((c == c2 || D.resolve c == D.resolve c2) && Bounds.totalB f e2) = true
        · simp only [hsame, ite_true]
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsame
          obtain ⟨hcc, he2t⟩ := hsame
          have hc2e : c2.eval p env = c.eval p env := by
            rcases hcc with rfl | hrs
            · rfl
            · rw [← Defs.resolve_eval hd c2, ← hrs, Defs.resolve_eval hd c]
          obtain ⟨ve2, hve2⟩ := Bounds.totalB_eval p hf e2 he2t
          cases hc : c.eval p env with
          | none => simp [hc]
          | some vc =>
              have hbv := Bounds.isBit_spec p hf hbit hc
              simp only [Expr.eval_select, hc, haeq, hc2e, hve2, Option.bind_eq_bind,
                  Option.bind_some]
              cases ht2 : t2.eval p env <;> cases hb : b.eval p env <;>
                rcases hbv with rfl | rfl <;>
                simp [asBool_zero, asBool_one, Option.pure_def]
        · simp only [hsame, Bool.false_eq_true, ite_false]
          by_cases hneg : ((D.isNot c c2 || D.isNot c2 c) && Bounds.totalB f t2) = true
          · simp only [hneg, ite_true]
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hneg
            obtain ⟨hcn, ht2t⟩ := hneg
            obtain ⟨vt2, hvt2⟩ := Bounds.totalB_eval p hf t2 ht2t
            cases hc : c.eval p env with
            | none => simp [hc]
            | some vc =>
                have hbv := Bounds.isBit_spec p hf hbit hc
                obtain ⟨v2, b2, hc2e, hb2, hbeq⟩ := isNot_either_eval p hd hcn hc hbv
                simp only [Expr.eval_select, hc, haeq, hc2e, hb2, hvt2, Option.bind_eq_bind,
                    Option.bind_some]
                cases he2 : e2.eval p env <;> cases hb : b.eval p env <;>
                  rcases hbv with rfl | rfl <;> subst hbeq <;>
                  simp [asBool_zero, asBool_one, fr_one_ne_zero, Option.pure_def]
          · simp [hneg]
    | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _
    | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ => rfl
  · simp [hbit]

private theorem collapseFalse_eval (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (c a b : Expr) :
    (Expr.select c a (collapseFalse D f c b)).eval p env = (Expr.select c a b).eval p env := by
  unfold collapseFalse
  by_cases hbit : Bounds.isBit f c = true
  · simp only [hbit, ite_true]
    have hbev := Defs.resolve_eval hd b
    cases hbres : D.resolve b with
    | select c2 t2 e2 =>
        have hbeq : b.eval p env = (Expr.select c2 t2 e2).eval p env := by rw [← hbev, hbres]
        dsimp only []
        by_cases hsame : ((c == c2 || D.resolve c == D.resolve c2) && Bounds.totalB f t2) = true
        · simp only [hsame, ite_true]
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsame
          obtain ⟨hcc, ht2t⟩ := hsame
          have hc2e : c2.eval p env = c.eval p env := by
            rcases hcc with rfl | hrs
            · rfl
            · rw [← Defs.resolve_eval hd c2, ← hrs, Defs.resolve_eval hd c]
          obtain ⟨vt2, hvt2⟩ := Bounds.totalB_eval p hf t2 ht2t
          cases hc : c.eval p env with
          | none => simp [hc]
          | some vc =>
              have hbv := Bounds.isBit_spec p hf hbit hc
              simp only [Expr.eval_select, hc, hbeq, hc2e, hvt2, Option.bind_eq_bind,
                  Option.bind_some]
              cases he2 : e2.eval p env <;> cases ha : a.eval p env <;>
                rcases hbv with rfl | rfl <;>
                simp [asBool_zero, asBool_one, Option.pure_def]
        · simp only [hsame, Bool.false_eq_true, ite_false]
          by_cases hneg : ((D.isNot c c2 || D.isNot c2 c) && Bounds.totalB f e2) = true
          · simp only [hneg, ite_true]
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hneg
            obtain ⟨hcn, he2t⟩ := hneg
            obtain ⟨ve2, hve2⟩ := Bounds.totalB_eval p hf e2 he2t
            cases hc : c.eval p env with
            | none => simp [hc]
            | some vc =>
                have hbv := Bounds.isBit_spec p hf hbit hc
                obtain ⟨v2, b2, hc2e, hb2, hbeq2⟩ := isNot_either_eval p hd hcn hc hbv
                simp only [Expr.eval_select, hc, hbeq, hc2e, hb2, hve2, Option.bind_eq_bind,
                    Option.bind_some]
                cases ht2 : t2.eval p env <;> cases ha : a.eval p env <;>
                  rcases hbv with rfl | rfl <;> subst hbeq2 <;>
                  simp [asBool_zero, asBool_one, fr_one_ne_zero, Option.pure_def]
          · simp [hneg]
    | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _
    | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ => rfl
  · simp [hbit]

private theorem factorCommOp_eval (p : Prims) (env : Env)
    {mk : Expr → Expr → Expr} {fn : Fr → Fr → Fr}
    (heval : ∀ u v : Expr, (mk u v).eval p env = do let vu ← u.eval p env; let vv ← v.eval p env; pure (fn vu vv))
    (hcomm : ∀ u v : Fr, fn u v = fn v u)
    (c x1 x2 y1 y2 : Expr) :
    (factorCommOp c mk x1 x2 y1 y2 (.select c (mk x1 x2) (mk y1 y2))).eval p env =
      (Expr.select c (mk x1 x2) (mk y1 y2)).eval p env := by
  unfold factorCommOp
  by_cases h22 : (x2 == y2) = true
  · simp only [h22, ite_true]
    have he2 : x2.eval p env = y2.eval p env := by rw [beq_iff_eq.mp h22]
    rw [heval (.select c x1 y1) x2]
    simp only [Expr.eval_select, heval x1 x2, heval y1 y2, ← he2, Option.bind_eq_bind,
        Option.pure_def]
    cases hc : c.eval p env with
    | none => simp
    | some cv =>
        simp only [Option.bind_some]
        cases hb : asBool cv with
        | none =>
            simp only [Option.bind_none]
            cases x1.eval p env <;> cases y1.eval p env <;> cases x2.eval p env <;> simp
        | some cb =>
            simp only [Option.bind_some]
            cases hx1 : x1.eval p env <;> cases hy1 : y1.eval p env <;> cases hx2 : x2.eval p env <;>
              cases cb <;> simp
  · by_cases h11 : (x1 == y1) = true
    · simp only [h22, h11, Bool.false_eq_true, ite_false, ite_true]
      have he1 : x1.eval p env = y1.eval p env := by rw [beq_iff_eq.mp h11]
      rw [heval x1 (.select c x2 y2)]
      simp only [Expr.eval_select, heval x1 x2, heval y1 y2, ← he1, Option.bind_eq_bind,
          Option.pure_def]
      cases hc : c.eval p env with
      | none =>
          simp only [Option.bind_none]
          cases x1.eval p env <;> simp
      | some cv =>
          simp only [Option.bind_some]
          cases hb : asBool cv with
          | none =>
              simp only [Option.bind_none]
              cases x1.eval p env <;> cases x2.eval p env <;> cases y2.eval p env <;> simp
          | some cb =>
              simp only [Option.bind_some]
              cases hx1 : x1.eval p env <;> cases hx2 : x2.eval p env <;> cases hy2 : y2.eval p env <;>
                cases cb <;> simp
    · by_cases h12 : (x1 == y2) = true
      · simp only [h22, h11, h12, Bool.false_eq_true, ite_false, ite_true]
        have he12 : x1.eval p env = y2.eval p env := by rw [beq_iff_eq.mp h12]
        rw [heval (.select c x2 y1) x1]
        simp only [Expr.eval_select, heval x1 x2, heval y1 y2, ← he12, Option.bind_eq_bind,
            Option.pure_def]
        cases hc : c.eval p env with
        | none => simp
        | some cv =>
            simp only [Option.bind_some]
            cases hb : asBool cv with
            | none =>
                simp only [Option.bind_none]
                cases x1.eval p env <;> cases x2.eval p env <;> cases y1.eval p env <;> simp
            | some cb =>
                simp only [Option.bind_some]
                cases hx1 : x1.eval p env <;> cases hx2 : x2.eval p env <;> cases hy1 : y1.eval p env <;>
                  cases cb <;> simp [hcomm]
      · by_cases h21 : (x2 == y1) = true
        · simp only [h22, h11, h12, h21, Bool.false_eq_true, ite_false, ite_true]
          have he21 : x2.eval p env = y1.eval p env := by rw [beq_iff_eq.mp h21]
          rw [heval (.select c x1 y2) x2]
          simp only [Expr.eval_select, heval x1 x2, heval y1 y2, ← he21, Option.bind_eq_bind,
              Option.pure_def]
          cases hc : c.eval p env with
          | none => simp
          | some cv =>
              simp only [Option.bind_some]
              cases hb : asBool cv with
              | none =>
                  simp only [Option.bind_none]
                  cases x1.eval p env <;> cases x2.eval p env <;> cases y2.eval p env <;> simp
              | some cb =>
                  simp only [Option.bind_some]
                  cases hx1 : x1.eval p env <;> cases hx2 : x2.eval p env <;> cases hy2 : y2.eval p env <;>
                    cases cb <;> simp [hcomm]
        · simp only [h22, h11, h12, h21, Bool.false_eq_true, ite_false]

private theorem factorSelect_eval (p : Prims) (env : Env) (c a b : Expr) :
    (factorSelect c a b).eval p env = (Expr.select c a b).eval p env := by
  cases a with
  | add x1 x2 =>
      cases b with
      | add y1 y2 =>
          exact factorCommOp_eval p env (fn := (· + ·)) (fun u v => by simp) Algebra.fr_add_comm c ..
      | _ => rfl
  | mul x1 x2 =>
      cases b with
      | mul y1 y2 =>
          exact factorCommOp_eval p env (fn := (· * ·)) (fun u v => by simp) Algebra.fr_mul_comm c ..
      | _ => rfl
  | neg x =>
      cases b with
      | neg y =>
          simp only [factorSelect, Expr.eval_neg, Expr.eval_select, Option.bind_eq_bind,
              Option.pure_def]
          cases c.eval p env with
          | none => simp
          | some cv =>
              simp only [Option.bind_some]
              cases asBool cv with
              | none =>
                  simp only [Option.bind_none]
                  cases x.eval p env <;> cases y.eval p env <;> simp
              | some cb =>
                  simp only [Option.bind_some]
                  cases x.eval p env <;> cases y.eval p env <;> cases cb <;> simp
      | _ => rfl
  | eq x1 x2 =>
      cases b with
      | eq y1 y2 =>
          exact factorCommOp_eval p env (fn := fun vx vy => Fr.ofBool (decide (vx = vy)))
            (fun u v => by simp) (fun u v => by simp [eq_comm]) c ..
      | _ => rfl
  | _ => rfl

private theorem factorResult_eval (p : Prims) (env : Env) (e : Expr) :
    (factorResult e).eval p env = e.eval p env := by
  cases e with
  | select c a b => exact factorSelect_eval p env c a b
  | _ => rfl

private theorem matchEqSelect_eval (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {c a b e : Expr}
    (h : matchEqSelect? D f c a b = some e) :
    (Expr.select c a b).eval p env = e.eval p env := by
  unfold matchEqSelect? at h
  split at h
  · cases h
  · next htot =>
      have htb : Bounds.totalB f a = true := by
        cases htb0 : Bounds.totalB f a <;> simp_all
      obtain ⟨va, hva⟩ := Bounds.totalB_eval p hf a htb
      cases hcres : D.resolve c with
      | eq u v =>
          rw [hcres] at h
          dsimp only at h
          split at h
          · next heqs =>
              simp only [Option.some.injEq] at h
              subst h
              have hcu : c.eval p env = (Expr.eq u v).eval p env := by
                rw [← Defs.resolve_eval hd c, hcres]
              have hu_eval : u.eval p env = (D.resolve u).eval p env := (Defs.resolve_eval hd u).symm
              have hv_eval : v.eval p env = (D.resolve v).eval p env := (Defs.resolve_eval hd v).symm
              have ha_eval : a.eval p env = (D.resolve a).eval p env := (Defs.resolve_eval hd a).symm
              have hb_eval : b.eval p env = (D.resolve b).eval p env := (Defs.resolve_eval hd b).symm
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at heqs
              rcases heqs with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hua : u.eval p env = a.eval p env := by rw [hu_eval, h1, ← ha_eval]
                have hvb : v.eval p env = b.eval p env := by rw [hv_eval, h2, ← hb_eval]
                cases hb_ev : b.eval p env with
                | none => simp [hcu, hua, hvb, hb_ev]
                | some vb =>
                    simp only [Expr.eval_eq, Expr.eval_select, hcu, hua, hvb, hva, hb_ev]
                    by_cases hcond : va = vb
                    · subst hcond; simp [Fr.ofBool, asBool_one]
                    · simp [Fr.ofBool, hcond, asBool_zero]
              · have hub : u.eval p env = b.eval p env := by rw [hu_eval, h1, ← hb_eval]
                have hva' : v.eval p env = a.eval p env := by rw [hv_eval, h2, ← ha_eval]
                cases hb_ev : b.eval p env with
                | none => simp [hcu, hub, hva', hb_ev]
                | some vb =>
                    simp only [Expr.eval_eq, Expr.eval_select, hcu, hub, hva', hva, hb_ev]
                    by_cases hcond : vb = va
                    · subst hcond; simp [Fr.ofBool, asBool_one]
                    · simp [Fr.ofBool, hcond, asBool_zero]
          · cases h
      | _ => rw [hcres] at h; cases h

theorem rwSelect_eval (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (c a b : Expr) :
    (rwSelect D f c a b).eval p env = (Expr.select c a b).eval p env := by
  have hcol : (Expr.select c (collapseTrue D f c a) (collapseFalse D f c b)).eval p env =
      (Expr.select c a b).eval p env :=
    (collapseFalse_eval p hd hf c (collapseTrue D f c a) b).trans (collapseTrue_eval p hd hf c a b)
  unfold rwSelect
  dsimp only
  cases heqs : matchEqSelect? D f c (collapseTrue D f c a) (collapseFalse D f c b) with
  | some e => exact (matchEqSelect_eval p hd hf heqs).symm.trans hcol
  | none =>
      cases h1 : matchCondExpr? f c with
      | some p1 =>
          obtain ⟨hbit, hrel⟩ := matchCondExpr_spec p hf h1
          rw [factorResult_eval]
          exact (rwSelectCore_eval p hf hbit hrel).trans hcol
      | none =>
          cases h2 : matchCondExpr? f (D.resolve c) with
          | some p2 =>
              obtain ⟨hbit, hrel⟩ := matchCondExpr_spec p hf h2
              rw [factorResult_eval]
              exact (rwSelectCore_eval p hf hbit ((Defs.resolve_eval hd c).symm.trans hrel)).trans hcol
          | none =>
              rw [factorSelect_eval]
              exact hcol

mutual
theorem rw_eval (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) :
    ∀ e : Expr, (rw D f e).eval p env = e.eval p env
  | .var _ | .const _ | .invalid _ | .zop _ _ => rfl
  | .add a b => by simp only [rw, Expr.eval_add, rw_eval p hd hf a, rw_eval p hd hf b]
  | .mul a b => by simp only [rw, Expr.eval_mul, rw_eval p hd hf a, rw_eval p hd hf b]
  | .neg a => by simp only [rw, Expr.eval_neg, rw_eval p hd hf a]
  | .lt bits a b => by simp only [rw, Expr.eval_lt, rw_eval p hd hf a, rw_eval p hd hf b]
  | .eq a b => by
      simp only [rw]
      rw [rwEq_eval p hf]
      simp only [Expr.eval_eq, rw_eval p hd hf a, rw_eval p hd hf b]
  | .select c a b => by
      simp only [rw]
      rw [rwSelect_eval p hd hf]
      simp only [Expr.eval_select, rw_eval p hd hf c, rw_eval p hd hf a, rw_eval p hd hf b]
  | .hash xs => by simp only [rw, Expr.eval_hash, rwList_eval p hd hf xs]
  | .phash h al xs => by simp only [rw, Expr.eval_phash, rwList_eval p hd hf xs]
  | .divmod q bits a => by simp only [rw, Expr.eval_divmod, rw_eval p hd hf a]
  | .disclose a => by simp only [rw, Expr.eval_disclose, rw_eval p hd hf a]

theorem rwList_eval (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) :
    ∀ xs : List Expr, Expr.evalList p env (rwList D f xs) = Expr.evalList p env xs
  | [] => rfl
  | x :: xs => by simp only [rwList, Expr.evalList, rw_eval p hd hf x, rwList_eval p hd hf xs]
end

theorem evalList_rw (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) :
    ∀ xs : List Expr, Expr.evalList p env (xs.map (rw D f)) = Expr.evalList p env xs
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, Expr.evalList, rw_eval p hd hf x,
      evalList_rw p hd hf xs]

private theorem rw_const (D : Defs) (f : Bounds.UB) (k : Int) : rw D f (.const k) = .const k := rfl

private theorem forgetDefs_valid (p : Prims) {D : Defs} {env env' : Env} (rs : List Var)
    (hd : Defs.Valid p D env) (hag : ∀ w, w ∉ rs → env' w = env w) :
    Defs.Valid p (forgetDefs rs D) env' := by
  intro v e hmem
  simp only [forgetDefs, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true] at hmem
  obtain ⟨hmemD, hvr, hers⟩ := hmem
  have hvn : v ∉ rs := by simpa using hvr
  rw [Expr.eval_var, hag v hvn, ← Expr.eval_var]
  have hev : e.eval p env' = e.eval p env := by
    apply Expr.eval_congr_vars p e
    intro w hw
    exact hag w (by simpa using hers w hw)
  rw [hev]
  exact hd v e hmemD

private theorem forgetUB_holds {env env' : Env} (rs : List Var) {f : Bounds.UB}
    (hf : Bounds.Holds env f) (hag : ∀ w, w ∉ rs → env' w = env w) :
    Bounds.Holds env' (forgetUB rs f) := by
  intro v x hmem
  simp only [forgetUB, List.mem_filter, Bool.not_eq_true'] at hmem
  rw [hag v (by simpa using hmem.2)]
  exact hf v x hmem.1

private theorem readAll_preserves_not_mem (active : Bool) :
    ∀ (rs : List Var) (env : Env) (pub : List Fr) {env' pub'},
      readAll active env (rs.map fun v => (v, none)) pub = some (env', pub') →
      ∀ w, w ∉ rs → env' w = env w
  | [], env, pub, env', pub', h, _, _ => by cases h; rfl
  | r :: rs, env, pub, env', pub', h, w, hw => by
      simp only [List.map_cons, readAll, Option.bind_eq_bind] at h
      cases h1 : Zkir.readOne active pub with
      | none => simp [h1] at h
      | some res =>
          simp only [h1, Option.bind_some] at h
          have hne : w ≠ r := fun heq => hw (heq ▸ List.mem_cons_self ..)
          have hrest := readAll_preserves_not_mem active rs (env.set r res.1) res.2 h w
            (fun hm => hw (List.mem_cons_of_mem _ hm))
          simpa [Env.set, hne] using hrest

private theorem assign_preserves_not_mem :
    ∀ (rs : List Var) (env : Env) (vals : List Fr) {env'},
      Exec.assign env (rs.map fun v => (v, none)) vals = some env' →
      ∀ w, w ∉ rs → env' w = env w
  | [], env, [], env', h, _, _ => by cases h; rfl
  | [], _, _ :: _, _, h, _, _ => by cases h
  | _ :: _, _, [], _, h, _, _ => by cases h
  | r :: rs, env, x :: xs, env', h, w, hw => by
      simp only [List.map_cons, Exec.assign] at h
      have hne : w ≠ r := fun heq => hw (heq ▸ List.mem_cons_self ..)
      have hrest := assign_preserves_not_mem rs (env.set r x) xs h w
        (fun hm => hw (List.mem_cons_of_mem _ hm))
      simpa [Env.set, hne] using hrest

private theorem rwOp_encode_eval (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (op : Impact.Op Expr) :
    Expr.evalList p env ((rwOp D f op).encode Expr.const) = Expr.evalList p env (op.encode Expr.const) := by
  cases op with
  | popeq c al r => rfl
  | lt | eq | type | size | and | or | neg | log | root | pop | addi _ | subi _ | push _ _
  | pushNull _ | rem _ | dup _ | swap _ | idx _ _ _ | ins _ _ | pushState _ _ | branch _
  | jmp _ | add | sub | member | ckpt | concat _ | idxStack _ | concatCached _ =>
      dsimp only [rwOp]
      rw [Op.encode_map (rw D f) (rw_const D f), evalList_rw p hd hf]

private theorem ledgerGroups_rwOp (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (active : Bool) :
    ∀ ops : List (Impact.Op Expr),
      ledgerGroups p env active (ops.map (rwOp D f)) = ledgerGroups p env active ops
  | [] => rfl
  | op :: ops => by
      simp only [List.map_cons, ledgerGroups, rwOp_encode_eval p hd hf op,
        ledgerGroups_rwOp p hd hf active ops]

private theorem forgetDefs_self_valid (p : Prims) {D : Defs} {env : Env} (rs : List Var)
    (hd : Defs.Valid p D env) : Defs.Valid p (forgetDefs rs D) env := by
  intro v e hmem
  simp only [forgetDefs, List.mem_filter, Bool.and_eq_true] at hmem
  exact hd v e hmem.1

private theorem forgetUB_self_holds {env : Env} (rs : List Var) {f : Bounds.UB}
    (hf : Bounds.Holds env f) : Bounds.Holds env (forgetUB rs f) := by
  intro v x hmem
  simp only [forgetUB, List.mem_filter] at hmem
  exact hf v x hmem.1

private theorem request_rwOp (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) :
    ∀ ops : List (Impact.Op Expr),
      Exec.request p env (ops.map (rwOp D f)) = Exec.request p env ops
  | [] => rfl
  | op :: ops => by
      have hop : (rwOp D f op).mapM (Expr.eval p env) = op.mapM (Expr.eval p env) := by
        cases op with
        | popeq _ _ _ => rfl
        | lt | eq | type | size | and | or | neg | log | root | pop | addi _ | subi _ | push _ _
        | pushNull _ | rem _ | dup _ | swap _ | idx _ _ _ | ins _ _ | pushState _ _ | branch _
        | jmp _ | add | sub | member | ckpt | concat _ | idxStack _ | concatCached _ =>
            exact Exec.Op.mapM_map (rw D f) (Expr.eval p env) (Expr.eval p env) (rw_eval p hd hf) _
      simp only [List.map_cons, Exec.request, Option.bind_eq_bind, hop]
      cases op.mapM (Expr.eval p env) with
      | none => rfl
      | some v =>
          simp only [Option.bind_some, request_rwOp p hd hf ops]

private theorem map_decide_zero_iff {o1 o2 : Option Fr} {x v : Fr}
    (h : o1.map (fun a => decide (a = 0)) = o2.map (fun b => decide (b = 1)))
    (h1 : o1 = some x) (h2 : o2 = some v) : x = 0 ↔ v = 1 := by
  rw [h1, h2] at h
  simp only [Option.map_some, Option.some.injEq] at h
  exact decide_eq_decide.mp h

private theorem orEqDiff_spec (p : Prims) {D : Defs} {env : Env} (hd : Defs.Valid p D env) :
    ∀ fuel e d, orEqDiff? D fuel e = some d →
      ((d.eval p env).map (fun x => decide (x = 0)) =
        (e.eval p env).map (fun x => decide (x = 1))) ∧
      (∀ v, e.eval p env = some v → v = 0 ∨ v = 1)
  | 0, _, _, h => by simp [orEqDiff?] at h
  | fuel + 1, e, d, h => by
      unfold orEqDiff? at h
      have hres := Defs.resolve_eval hd e
      cases hde : D.resolve e with
      | eq a b =>
          rw [hde] at h hres
          simp only [Option.some.injEq] at h
          subst h
          have heq := eqDiff_zero p env a b
          rw [← hres]
          constructor
          · rw [heq]
            cases ha : a.eval p env with
            | none => simp [ha]
            | some xa =>
                cases hb : b.eval p env with
                | none => simp [ha, hb]
                | some xb =>
                    by_cases hxy : xa = xb <;>
                      simp [ha, hb, hxy, Fr.ofBool, fr_zero_ne_one]
          · intro v hv
            simp only [Expr.eval_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
            obtain ⟨xa, _, xb, _, hv'⟩ := hv
            injection hv' with hv''
            subst hv''
            by_cases hxy : xa = xb <;> simp [Fr.ofBool, hxy]
      | select lhs kc rhs =>
          rw [hde] at h hres
          cases kc with
          | const k =>
              simp only at h
              split at h
              · next hk =>
                have hk1 : Fr.ofInt k = 1 := beq_iff_eq.mp hk
                cases hd1 : orEqDiff? D fuel lhs with
                | none => simp [hd1] at h
                | some d1 =>
                    cases hd2 : orEqDiff? D fuel rhs with
                    | none => simp [hd1, hd2] at h
                    | some d2 =>
                        simp [hd1, hd2] at h
                        subst h
                        obtain ⟨h1m, h1b⟩ := orEqDiff_spec p hd fuel lhs d1 hd1
                        obtain ⟨h2m, h2b⟩ := orEqDiff_spec p hd fuel rhs d2 hd2
                        rw [← hres]
                        cases hl : lhs.eval p env <;> cases hxd1 : d1.eval p env
                        · simp [hl, hxd1]
                        · simp [hl, hxd1] at h1m
                        · simp [hl, hxd1] at h1m
                        · rename_i vl xd1
                          rcases h1b vl hl with rfl | rfl
                          · cases hr : rhs.eval p env <;> cases hxd2 : d2.eval p env
                            · simp [hl, hr, hxd1, hxd2, hk1]
                            · simp [hr, hxd2] at h2m
                            · simp [hr, hxd2] at h2m
                            · rename_i vr xd2
                              rcases h2b vr hr with rfl | rfl
                              · have hm1 := map_decide_zero_iff h1m hxd1 hl
                                have hm2 := map_decide_zero_iff h2m hxd2 hr
                                have hne1 : xd1 ≠ 0 := fun h0 => fr_zero_ne_one (hm1.mp h0)
                                have hne2 : xd2 ≠ 0 := fun h0 => fr_zero_ne_one (hm2.mp h0)
                                have hmulne : xd1 * xd2 ≠ 0 := fun hm0 => by
                                  rcases Fr.mul_eq_zero hm0 with h0 | h0 <;> simp_all
                                constructor
                                · simp [hl, hr, hxd1, hxd2, asBool_zero, hmulne, fr_zero_ne_one,
                                    hk1]
                                · intro v hv
                                  simp [hl, hr, asBool_zero, hk1] at hv
                                  subst hv; exact Or.inl rfl
                              · have hm2 := map_decide_zero_iff h2m hxd2 hr
                                have hxd2_0 : xd2 = 0 := hm2.mpr rfl
                                constructor
                                · simp [hl, hr, hxd1, hxd2, hxd2_0, Fr.mul_zero, asBool_zero, hk1]
                                · intro v hv
                                  simp [hl, hr, asBool_zero, hk1] at hv
                                  subst hv; exact Or.inr rfl
                          · cases hr : rhs.eval p env <;> cases hxd2 : d2.eval p env
                            · simp [hl, hr, hxd1, hxd2]
                            · simp [hr, hxd2] at h2m
                            · simp [hr, hxd2] at h2m
                            · rename_i vr xd2
                              have hm1 := map_decide_zero_iff h1m hxd1 hl
                              have hxd1_0 : xd1 = 0 := hm1.mpr rfl
                              constructor
                              · simp [hl, hr, hxd1, hxd2, hxd1_0, Fr.zero_mul, asBool_one, hk1]
                              · intro v hv
                                simp [hl, hr, asBool_one, hk1] at hv
                                subst hv; exact Or.inr rfl
              · cases h
          | _ => simp at h
      | _ => rw [hde] at h; cases h

private theorem select_neg_guard_cond {p : Prims} {env : Env} {lhs rhs prod : Expr} {k : Int}
    (hk1 : Fr.ofInt k = 1)
    (hpm : (prod.eval p env).map (fun x => decide (x = 0)) =
      (rhs.eval p env).map (fun x => decide (x = 1)))
    (hpb : ∀ v, rhs.eval p env = some v → v = 0 ∨ v = 1) :
    ((Expr.select lhs (.const 0) prod).eval p env).map (fun x => Range.holds x .zero) =
      ((Expr.select lhs (.const k) rhs).eval p env).bind asBool := by
  cases hl : lhs.eval p env with
  | none => simp [hl]
  | some vl =>
      cases hr : rhs.eval p env <;> cases hp : prod.eval p env
      · simp [hl, hr, hp]
      · simp [hr, hp] at hpm
      · simp [hr, hp] at hpm
      · rename_i vr vp
        cases hbl : asBool vl with
        | none => simp [hl, hr, hp, hbl]
        | some b =>
            cases b
            · rcases hpb vr hr with rfl | rfl
              · have hm := map_decide_zero_iff hpm hp hr
                have hpne : vp ≠ 0 := fun h0 => fr_zero_ne_one (hm.mp h0)
                simp [hl, hr, hp, hbl, Range.holds, Fr.ofInt_zero, hpne, asBool_zero, hk1]
              · have hm := map_decide_zero_iff hpm hp hr
                have hp0 : vp = 0 := hm.mpr rfl
                simp [hl, hr, hp, hbl, hp0, Range.holds, Fr.ofInt_zero, asBool_one, hk1]
            · simp [hl, hr, hp, hbl, Range.holds, Fr.ofInt_zero, asBool_one, hk1]

private theorem select_pos_guard_cond {p : Prims} {env : Env} {f : Bounds.UB}
    (hf : Bounds.Holds env f) {lhs rhs prod : Expr} {k : Int} (hk1 : Fr.ofInt k = 1)
    (hpm : (prod.eval p env).map (fun x => decide (x = 0)) =
      (rhs.eval p env).map (fun x => decide (x = 1)))
    (hpb : ∀ v, rhs.eval p env = some v → v = 0 ∨ v = 1) :
    ((if Bounds.isBit f lhs then Expr.mul lhs prod else Expr.select lhs prod (.const 0)).eval p env).map
        (fun x => Range.holds x .zero) =
      ((Expr.select lhs rhs (.const k)).eval p env).bind asBool := by
  split
  · next hbit =>
    cases hl : lhs.eval p env with
    | none => simp [hl]
    | some vl =>
        rcases Bounds.isBit_spec p hf hbit hl with rfl | rfl
        · cases hr : rhs.eval p env <;> cases hp : prod.eval p env
          · simp [hl, hr, hp]
          · simp [hr, hp] at hpm
          · simp [hr, hp] at hpm
          · simp [hl, hr, hp, Range.holds, Fr.zero_mul, asBool_zero, asBool_one, hk1]
        · cases hr : rhs.eval p env <;> cases hp : prod.eval p env
          · simp [hl, hr, hp]
          · simp [hr, hp] at hpm
          · simp [hr, hp] at hpm
          · rename_i vr vp
            rcases hpb vr hr with rfl | rfl
            · have hm := map_decide_zero_iff hpm hp hr
              have hpne : vp ≠ 0 := fun h0 => fr_zero_ne_one (hm.mp h0)
              simp [hl, hr, hp, Range.holds, Fr.one_mul, hpne, asBool_zero, asBool_one, hk1]
            · have hm := map_decide_zero_iff hpm hp hr
              have hp0 : vp = 0 := hm.mpr rfl
              simp [hl, hr, hp, hp0, Range.holds, Fr.one_mul, asBool_one, hk1]
  · cases hl : lhs.eval p env with
    | none => simp [hl]
    | some vl =>
        cases hr : rhs.eval p env <;> cases hp : prod.eval p env
        · simp [hl, hr, hp]
        · simp [hr, hp] at hpm
        · simp [hr, hp] at hpm
        · rename_i vr vp
          cases hbl : asBool vl with
          | none => simp [hl, hr, hp, hbl]
          | some b =>
              cases b
              · simp [hl, hr, hp, hbl, Range.holds, Fr.ofInt_zero, asBool_one, hk1]
              · rcases hpb vr hr with rfl | rfl
                · have hm := map_decide_zero_iff hpm hp hr
                  have hpne : vp ≠ 0 := fun h0 => fr_zero_ne_one (hm.mp h0)
                  simp [hl, hr, hp, hbl, Range.holds, Fr.ofInt_zero, hpne, asBool_zero, hk1]
                · have hm := map_decide_zero_iff hpm hp hr
                  have hp0 : vp = 0 := hm.mpr rfl
                  simp [hl, hr, hp, hbl, hp0, Range.holds, Fr.ofInt_zero, asBool_one, hk1]

private theorem matchOrEq_cond (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {c e' : Expr}
    (hm : matchOrEq D f c = some e') :
    (e'.eval p env).map (fun x => Range.holds x .zero) = (c.eval p env).bind asBool := by
  have hres := Defs.resolve_eval hd c
  rw [← hres]
  unfold matchOrEq at hm
  split at hm
  · next lhs k rhs hdc =>
    rw [hdc]
    split at hm
    · next hk =>
      have hk1 : Fr.ofInt k = 1 := beq_iff_eq.mp hk
      cases hd1 : orEqDiff? D 6 lhs with
      | some d1 =>
          cases hd2 : orEqDiff? D 6 rhs with
          | some d2 =>
              simp only [hd1, hd2, Option.some.injEq] at hm
              subst hm
              obtain ⟨h1m, h1b⟩ := orEqDiff_spec p hd 6 lhs d1 hd1
              obtain ⟨h2m, h2b⟩ := orEqDiff_spec p hd 6 rhs d2 hd2
              cases hl : lhs.eval p env <;> cases hxd1 : d1.eval p env
              · simp [hl, hxd1]
              · simp [hl, hxd1] at h1m
              · simp [hl, hxd1] at h1m
              · rename_i vl xd1
                rcases h1b vl hl with rfl | rfl
                · cases hr : rhs.eval p env <;> cases hxd2 : d2.eval p env
                  · simp [hl, hr, hxd1, hxd2]
                  · simp [hr, hxd2] at h2m
                  · simp [hr, hxd2] at h2m
                  · rename_i vr xd2
                    rcases h2b vr hr with rfl | rfl
                    · have hm1 := map_decide_zero_iff h1m hxd1 hl
                      have hm2 := map_decide_zero_iff h2m hxd2 hr
                      have hne1 : xd1 ≠ 0 := fun h0 => fr_zero_ne_one (hm1.mp h0)
                      have hne2 : xd2 ≠ 0 := fun h0 => fr_zero_ne_one (hm2.mp h0)
                      have hmulne : xd1 * xd2 ≠ 0 := fun hm0 => by
                        rcases Fr.mul_eq_zero hm0 with h0 | h0 <;> simp_all
                      simp [hl, hr, hxd1, hxd2, Range.holds, hmulne, asBool_zero, hk1]
                    · have hm2 := map_decide_zero_iff h2m hxd2 hr
                      have hxd2_0 : xd2 = 0 := hm2.mpr rfl
                      simp [hl, hr, hxd1, hxd2, hxd2_0, Range.holds, Fr.mul_zero, asBool_zero,
                          asBool_one, hk1]
                · cases hr : rhs.eval p env <;> cases hxd2 : d2.eval p env
                  · simp [hl, hr, hxd1, hxd2]
                  · simp [hr, hxd2] at h2m
                  · simp [hr, hxd2] at h2m
                  · rename_i vr xd2
                    have hm1 := map_decide_zero_iff h1m hxd1 hl
                    have hxd1_0 : xd1 = 0 := hm1.mpr rfl
                    simp [hl, hr, hxd1, hxd2, hxd1_0, Range.holds, Fr.zero_mul, asBool_one, hk1]
          | none => simp [hd1, hd2] at hm
      | none =>
          cases hd2 : orEqDiff? D 6 rhs with
          | none => simp [hd1, hd2] at hm
          | some prod =>
              simp only [hd1, hd2] at hm
              split at hm
              · simp only [Option.some.injEq] at hm
                subst hm
                obtain ⟨hpm, hpb⟩ := orEqDiff_spec p hd 6 rhs prod hd2
                exact select_neg_guard_cond hk1 hpm hpb
              · cases hm
    · cases hm
  · next g body k _ hdc =>
    rw [hdc]
    split at hm
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hk1 : Fr.ofInt k = 1 := hcond.1
      cases hdp : orEqDiff? D 6 body with
      | none => simp [hdp] at hm
      | some prod =>
          simp only [hdp, Option.some.injEq] at hm
          subst hm
          obtain ⟨hpm, hpb⟩ := orEqDiff_spec p hd 6 body prod hdp
          exact select_pos_guard_cond hf hk1 hpm hpb
    · cases hm
  · cases hm

private theorem matchOrEq_exec (p : Prims) {D : Defs} {f : Bounds.UB} {s : RunState}
    (hd : Defs.Valid p D s.env) (hf : Bounds.Holds s.env f) {c e' : Expr} (msg : String)
    (hm : matchOrEq D f c = some e') :
    (Stmt.constrain (rw D f e') .zero).exec p s = (Stmt.assert c msg).exec p s := by
  have hc := matchOrEq_cond p hd hf hm
  simp only [Stmt.exec, rw_eval p hd hf, Option.bind_eq_bind]
  cases he : e'.eval p s.env <;> cases hce : c.eval p s.env
  · rfl
  · rename_i cv
    cases hbv : asBool cv with
    | none => simp [hbv]
    | some b => simp [he, hce, hbv] at hc
  · simp [he, hce] at hc
  · rename_i xv cv
    simp only [he, hce, Option.map_some, Option.bind_some] at hc
    cases hbv : asBool cv with
    | none => simp [hbv] at hc
    | some b =>
        simp only [hbv, Option.some.injEq] at hc
        by_cases hzv : Range.holds xv .zero = true
        · have hb : b = true := by rw [← hc, hzv]
          simp [hzv, hb, hbv]
        · have hb : b = false := by
            have : (Range.holds xv .zero) = false := Bool.eq_false_iff.mpr hzv
            rw [← hc, this]
          simp [hzv, hb, hbv]

private theorem matchOrEq_step {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {D : Defs} {f : Bounds.UB} {s : Exec.State ω σ}
    (hd : Defs.Valid p D s.env) (hf : Bounds.Holds s.env f) {c e' : Expr} (msg : String)
    (hm : matchOrEq D f c = some e') :
    Exec.step p O s (.constrain (rw D f e') .zero) = Exec.step p O s (.assert c msg) := by
  have hc := matchOrEq_cond p hd hf hm
  simp only [Exec.step, rw_eval p hd hf, Option.bind_eq_bind]
  cases he : e'.eval p s.env <;> cases hce : c.eval p s.env
  · rfl
  · rename_i cv
    cases hbv : asBool cv with
    | none => simp [hbv]
    | some b => simp [he, hce, hbv] at hc
  · simp [he, hce] at hc
  · rename_i xv cv
    simp only [he, hce, Option.map_some, Option.bind_some] at hc
    cases hbv : asBool cv with
    | none => simp [hbv] at hc
    | some b =>
        simp only [hbv, Option.some.injEq] at hc
        by_cases hzv : Range.holds xv .zero = true
        · have hb : b = true := by rw [← hc, hzv]
          simp [hzv, hb, hbv]
        · have hb : b = false := by
            have : (Range.holds xv .zero) = false := Bool.eq_false_iff.mpr hzv
            rw [← hc, this]
          simp [hzv, hb, hbv]

private theorem asNotExpr_eval (p : Prims) {D : Defs} {env : Env} (hd : Defs.Valid p D env)
    {t x : Expr} (h : asNotExpr? D t = some x) :
    t.eval p env = (x.select (.const 0) (.const 1)).eval p env := by
  unfold asNotExpr? at h
  rw [← Defs.resolve_eval hd t]
  cases ht : D.resolve t with
  | select gx a b =>
      rw [ht] at h
      cases a <;> cases b <;> try (simp at h; done)
      rename_i k0 k1
      dsimp only at h
      split at h
      · next hk =>
        simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at h hk
        subst h
        simp [hk.1, hk.2, Fr.ofInt_zero, Fr.ofInt_one]
      · cases h
  | _ => rw [ht] at h; simp at h

private theorem gnz_arm_cond (p : Prims) {D : Defs} {f : Bounds.UB} {env : Env}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {g t x : Expr} {k : Int} (pos : Bool)
    (hk0 : Fr.ofInt k = 0) (hnot : asNotExpr? D t = some x)
    (hg : Bounds.isBit f g = true) (hx : Bounds.isBit f x = true) :
    ((Expr.select g (if pos then x else .const 1) (if pos then .const 1 else x)).eval p env).bind asBool =
      ((Expr.select g (if pos then t else .const k) (if pos then .const k else t)).eval p env).map
        Range.zero.holds := by
  have htev := asNotExpr_eval p hd hnot
  cases pos
  · simp only [Bool.false_eq_true, ite_false, Expr.eval_const, Expr.eval_select, htev, hk0,
      Fr.ofInt_zero, Fr.ofInt_one, Option.bind_eq_bind, Option.bind_some]
    cases hge : g.eval p env with
    | none => cases x.eval p env <;> simp
    | some vg =>
        cases hxe : x.eval p env with
        | none => cases asBool vg <;> simp
        | some vx =>
            rcases Bounds.isBit_spec p hf hg hge with rfl | rfl <;>
            rcases Bounds.isBit_spec p hf hx hxe with rfl | rfl <;>
              simp [asBool_zero, asBool_one, fr_one_ne_zero, Range.holds]
  · simp only [ite_true, Expr.eval_const, Expr.eval_select, htev, hk0, Fr.ofInt_zero, Fr.ofInt_one,
      Option.bind_eq_bind, Option.bind_some]
    cases hge : g.eval p env with
    | none => cases x.eval p env <;> simp
    | some vg =>
        cases hxe : x.eval p env with
        | none => cases asBool vg <;> simp
        | some vx =>
            rcases Bounds.isBit_spec p hf hg hge with rfl | rfl <;>
            rcases Bounds.isBit_spec p hf hx hxe with rfl | rfl <;>
              simp [asBool_zero, asBool_one, fr_one_ne_zero, Range.holds]

private theorem matchGuardedNotZero_cond (p : Prims) {D : Defs} {f : Bounds.UB} {env : Env}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {e c' : Expr}
    (hm : matchGuardedNotZero D f e = some c') :
    (c'.eval p env).bind asBool = (e.eval p env).map Range.zero.holds := by
  unfold matchGuardedNotZero at hm
  rw [← Defs.resolve_eval hd e]
  cases he : D.resolve e with
  | select g a b =>
      rw [he] at hm
      cases a with
      | const k =>
          dsimp only at hm
          split at hm
          · next hk0 =>
            have hk0' : Fr.ofInt k = 0 := by simpa using hk0
            cases hnot : asNotExpr? D b with
            | none => simp [hnot] at hm
            | some x =>
                simp only [hnot] at hm
                split at hm
                · next hbits =>
                  simp only [Bool.and_eq_true] at hbits
                  simp only [Option.some.injEq] at hm
                  subst hm
                  exact gnz_arm_cond p hd hf false hk0' hnot hbits.1 hbits.2
                · cases hm
          · cases hm
      | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
      | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
          cases b with
          | const k =>
              dsimp only at hm
              split at hm
              · next hk0 =>
                have hk0' : Fr.ofInt k = 0 := by simpa using hk0
                split at hm
                · next x hnot =>
                  split at hm
                  · next hbits =>
                    simp only [Bool.and_eq_true] at hbits
                    simp only [Option.some.injEq] at hm
                    subst hm
                    exact gnz_arm_cond p hd hf true hk0' hnot hbits.1 hbits.2
                  · cases hm
                · cases hm
              · cases hm
          | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
          | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
              simp at hm
  | _ => rw [he] at hm; simp at hm

private theorem matchGuardedNotZero_exec (p : Prims) {D : Defs} {f : Bounds.UB} {s : RunState}
    (hd : Defs.Valid p D s.env) (hf : Bounds.Holds s.env f) {e c' : Expr}
    (hm : matchGuardedNotZero D f e = some c') :
    (Stmt.assert (rw D f c') "").exec p s = (Stmt.constrain e .zero).exec p s := by
  have hc := matchGuardedNotZero_cond p hd hf hm
  simp only [Stmt.exec, rw_eval p hd hf, Option.bind_eq_bind]
  cases hc' : c'.eval p s.env <;> cases he : e.eval p s.env
  · rfl
  · rename_i ev
    cases hev : Range.zero.holds ev <;> simp [hc', he] at hc
  · simp only [hc', he, Option.bind_some, Option.map_none] at hc
    simp [hc]
  · rename_i cv ev
    simp only [hc', he, Option.bind_some, Option.map_some] at hc
    cases hbv : asBool cv with
    | none => simp [hbv] at hc
    | some b =>
        simp only [hbv, Option.some.injEq] at hc
        subst hc
        cases Range.zero.holds ev <;> simp [hbv]

private theorem matchGuardedNotZero_step {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {D : Defs} {f : Bounds.UB} {s : Exec.State ω σ}
    (hd : Defs.Valid p D s.env) (hf : Bounds.Holds s.env f) {e c' : Expr}
    (hm : matchGuardedNotZero D f e = some c') :
    Exec.step p O s (.assert (rw D f c') "") = Exec.step p O s (.constrain e .zero) := by
  have hc := matchGuardedNotZero_cond p hd hf hm
  simp only [Exec.step, rw_eval p hd hf, Option.bind_eq_bind]
  cases hc' : c'.eval p s.env <;> cases he : e.eval p s.env
  · rfl
  · rename_i ev
    cases hev : Range.zero.holds ev <;> simp [hc', he] at hc
  · simp only [hc', he, Option.bind_some, Option.map_none] at hc
    simp [hc]
  · rename_i cv ev
    simp only [hc', he, Option.bind_some, Option.map_some] at hc
    cases hbv : asBool cv with
    | none => simp [hbv] at hc
    | some b =>
        simp only [hbv, Option.some.injEq] at hc
        subst hc
        cases Range.zero.holds ev <;> simp [hbv]

private theorem constrain_exec_eq_bool (p : Prims) {D : Defs} {s : RunState}
    (hd : Defs.Valid p D s.env) {e x : Expr} (hm : matchBool01 D e = some x) :
    (Stmt.constrain x .bool).exec p s = (Stmt.constrain e .zero).exec p s := by
  have hiff := matchBool01_spec p hd hm
  simp only [Stmt.exec, Option.bind_eq_bind] at hiff ⊢
  cases hxe : x.eval p s.env <;> cases hee : e.eval p s.env
  · rfl
  · rename_i ev
    by_cases hzv : Range.zero.holds ev = true
    · have h := hiff.mpr (by rw [hxe]; rfl)
      rw [hee] at h
      simp [hzv] at h
    · simp [hzv]
  · rename_i xv
    by_cases hbv : Range.bool.holds xv = true
    · have h := hiff.mp (by rw [hee]; rfl)
      rw [hxe] at h
      simp [hbv] at h
    · simp [hbv]
  · rename_i xv ev
    by_cases hbv : Range.bool.holds xv = true <;> by_cases hzv : Range.zero.holds ev = true
    · simp [hbv, hzv]
    · have h := hiff.mp (by rw [hee]; simp [hzv])
      rw [hxe] at h
      simp [hbv] at h
    · have h := hiff.mpr (by rw [hxe]; simp [hbv])
      rw [hee] at h
      simp [hzv] at h
    · simp [hbv, hzv]

theorem stmt_exec (p : Prims) {D : Defs} {f : Bounds.UB} {s : RunState}
    (hd : Defs.Valid p D s.env) (hf : Bounds.Holds s.env f) (st : Stmt) :
    (stmt D f st).1.exec p s = st.exec p s ∧
      ∀ s', (stmt D f st).1.exec p s = some s' →
        Defs.Valid p (stmt D f st).2.1 s'.env ∧ Bounds.Holds s'.env (stmt D f st).2.2 := by
  have hdv : ∀ (st1 : Stmt) s', st1.exec p s = some s' → Defs.Valid p (D.after st1) s'.env :=
    fun st1 s' h => Defs.valid_after (exec_stepOK p) hd h
  cases st with
  | bind v hint e =>
      exact ⟨by simp [stmt, Stmt.exec, rw_eval p hd hf],
        fun s' h => ⟨hdv _ s' h, (Bounds.stmt_exec p hf _).2 s' h⟩⟩
  | assert c msg =>
      simp only [stmt]
      cases hm : matchOrEq D f c with
      | some e' =>
          dsimp only []
          have heq := matchOrEq_exec p hd hf msg hm
          refine ⟨heq, fun s' h => ?_⟩
          have hs0 : (Stmt.assert c msg).exec p s = some s' := heq.symm.trans h
          exact ⟨hdv _ s' hs0, (Bounds.stmt_exec p hf _).2 s' hs0⟩
      | none =>
          dsimp only []
          exact ⟨by simp [Stmt.exec, rw_eval p hd hf],
            fun s' h => by
              have hs0 : (Stmt.assert c msg).exec p s = some s' := by
                simpa [Stmt.exec, rw_eval p hd hf] using h
              exact ⟨hdv _ s' hs0, (Bounds.stmt_exec p hf _).2 s' hs0⟩⟩
  | constrain e r =>
      by_cases hrz : r = .zero
      · subst hrz
        simp only [stmt]
        cases hm : matchBool01 D e with
        | some x =>
            dsimp only []
            have hrw : (Stmt.constrain (rw D f x) .bool).exec p s =
                (Stmt.constrain x .bool).exec p s := by
              simp [Stmt.exec, rw_eval p hd hf]
            have heq := hrw.trans (constrain_exec_eq_bool p hd hm)
            refine ⟨heq, fun s' h => ?_⟩
            have hb := (Bounds.stmt_exec p hf (Stmt.constrain (rw D f x) .bool)).2 s' h
            have hd' := hdv (Stmt.constrain (rw D f x) .bool) s' h
            exact ⟨hd', hb⟩
        | none =>
            dsimp only []
            cases hm2 : matchGuardedNotZero D f e with
            | some c' =>
                dsimp only []
                have heq := matchGuardedNotZero_exec p hd hf hm2
                refine ⟨heq, fun s' h => ?_⟩
                have hs0 : (Stmt.constrain e .zero).exec p s = some s' := heq.symm.trans h
                exact ⟨hdv _ s' hs0, (Bounds.stmt_exec p hf _).2 s' hs0⟩
            | none =>
                dsimp only []
                refine ⟨by simp [Stmt.exec, rw_eval p hd hf], fun s' h => ?_⟩
                have hs0 : (Stmt.constrain e .zero).exec p s = some s' := by
                  simpa [Stmt.exec, rw_eval p hd hf] using h
                exact ⟨hdv _ s' hs0, (Bounds.stmt_exec p hf _).2 s' hs0⟩
      · have hst : stmt D f (.constrain e r) =
            (.constrain (rw D f e) r, D.after (.constrain e r), (Bounds.stmt f (.constrain e r)).2) := by
          cases r with
          | zero => exact absurd rfl hrz
          | bool => rfl
          | bits _ => rfl
          | below _ _ => rfl
        rw [hst]
        refine ⟨by simp [Stmt.exec, rw_eval p hd hf], fun s' h => ?_⟩
        have hs0 : (Stmt.constrain e r).exec p s = some s' := by
          simpa [Stmt.exec, rw_eval p hd hf] using h
        exact ⟨hdv _ s' hs0, (Bounds.stmt_exec p hf _).2 s' hs0⟩
  | witness g name args outs shape =>
      have hexec : (stmt D f (.witness g name args outs shape)).1.exec p s =
          (Stmt.witness g name args outs shape).exec p s := by
        simp only [stmt, Stmt.exec, rw_eval p hd hf g]
      refine ⟨hexec, fun s' h => ?_⟩
      have hs0 := hexec.symm.trans h
      exact ⟨hdv _ s' hs0, (Bounds.stmt_exec p hf _).2 s' hs0⟩
  | ledger g rs ops =>
      have hexec : (stmt D f (.ledger g rs ops)).1.exec p s = (Stmt.ledger g rs ops).exec p s := by
        simp only [stmt]
        split
        · have hemp : (ops.map (rwOp (forgetDefs rs D) (forgetUB rs f))).isEmpty = ops.isEmpty := by
            cases ops <;> rfl
          simp only [Stmt.exec, rw_eval p hd hf g, hemp, Option.bind_eq_bind]
          cases g.eval p s.env with
          | none => rfl
          | some gv =>
              simp only [Option.bind_some]
              split
              · rfl
              · cases asBool gv with
                | none => rfl
                | some act =>
                    simp only [Option.bind_some]
                    cases hr : readAll act s.env (rs.map fun v => (v, none)) s.pub with
                    | none => rfl
                    | some rp =>
                        have hag := readAll_preserves_not_mem act rs s.env s.pub hr
                        have hdv' := forgetDefs_valid p rs hd hag
                        have hfb' := forgetUB_holds rs hf hag
                        simp only [Option.bind_some, ledgerGroups_rwOp p hdv' hfb' act ops]
        · rfl
      refine ⟨hexec, fun s' h => ?_⟩
      have hs0 := hexec.symm.trans h
      exact ⟨hdv _ s' hs0, (Bounds.stmt_exec p hf _).2 s' hs0⟩
  | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
      exact ⟨rfl, fun s' h => ⟨hdv _ s' h, (Bounds.stmt_exec p hf _).2 s' h⟩⟩

theorem stmts_exec (p : Prims) : ∀ (D : Defs) (f : Bounds.UB) (l : List Stmt) (s : RunState),
    Defs.Valid p D s.env → Bounds.Holds s.env f → execAll p (stmts D f l).1 s = execAll p l s
  | _, _, [], _, _, _ => rfl
  | D, f, st :: rest, s, hd, hf => by
      obtain ⟨h1, h2⟩ := stmt_exec p hd hf st
      simp only [stmts, execAll, h1, Option.bind_eq_bind]
      cases h : st.exec p s with
      | none => rfl
      | some s' =>
          have hs' := h2 s' (h1.trans h)
          exact stmts_exec p (stmt D f st).2.1 (stmt D f st).2.2 rest s' hs'.1 hs'.2

theorem stmts_final_exec (p : Prims) : ∀ (D : Defs) (f : Bounds.UB) (l : List Stmt) (s s' : RunState),
    Defs.Valid p D s.env → Bounds.Holds s.env f → execAll p l s = some s' →
      Defs.Valid p (stmts D f l).2.1 s'.env ∧ Bounds.Holds s'.env (stmts D f l).2.2
  | _, _, [], s, s', hd, hf, h => by cases h; exact ⟨hd, hf⟩
  | D, f, st :: rest, s, s', hd, hf, h => by
      simp only [execAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, h⟩ := h
      obtain ⟨h1', h2⟩ := stmt_exec p hd hf st
      have hs1 := h2 s1 (h1'.trans h1)
      exact stmts_final_exec p _ _ rest s1 s' hs1.1 hs1.2 h

theorem stmt_step {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) {D : Defs} {f : Bounds.UB}
    {s : Exec.State ω σ} (hd : Defs.Valid p D s.env) (hf : Bounds.Holds s.env f) (st : Stmt) :
    Exec.step p O s (stmt D f st).1 = Exec.step p O s st ∧
      ∀ s', Exec.step p O s (stmt D f st).1 = some s' →
        Defs.Valid p (stmt D f st).2.1 s'.env ∧ Bounds.Holds s'.env (stmt D f st).2.2 := by
  have hdv : ∀ (st1 : Stmt) s', Exec.step p O s st1 = some s' → Defs.Valid p (D.after st1) s'.env :=
    fun st1 s' h => Defs.valid_after (step_stepOK p O) hd h
  have hce : ∀ e x, matchBool01 D e = some x →
      Exec.step p O s (Stmt.constrain (rw D f x) .bool) = Exec.step p O s (Stmt.constrain e .zero) := by
    intro e x hm
    have hrun := constrain_exec_eq_bool p hd (s := s.toRun) hm
    have hloc1 : Exec.Stmt.isLocal (Stmt.constrain (rw D f x) .bool) = true := rfl
    have hloc2 : Exec.Stmt.isLocal (Stmt.constrain e .zero) = true := rfl
    have h1 : (Stmt.constrain (rw D f x) .bool).exec p s.toRun =
        (Stmt.constrain x .bool).exec p s.toRun := by
      have hev : (rw D f x).eval p s.toRun.env = x.eval p s.toRun.env := rw_eval p hd hf x
      simp only [Stmt.exec, hev]
    simp only [Exec.step_local p O hloc1, Exec.step_local p O hloc2, h1, hrun]
  cases st with
  | bind v hint e =>
      exact ⟨by simp [stmt, Exec.step, rw_eval p hd hf],
        fun s' h => ⟨hdv _ s' h, (Bounds.stmt_step p O hf _).2 s' h⟩⟩
  | assert c msg =>
      simp only [stmt]
      cases hm : matchOrEq D f c with
      | some e' =>
          dsimp only []
          have heq := matchOrEq_step p O hd hf msg hm
          refine ⟨heq, fun s' h => ?_⟩
          have hs0 : Exec.step p O s (Stmt.assert c msg) = some s' := heq.symm.trans h
          exact ⟨hdv _ s' hs0, (Bounds.stmt_step p O hf _).2 s' hs0⟩
      | none =>
          dsimp only []
          exact ⟨by simp [Exec.step, rw_eval p hd hf],
            fun s' h => by
              have hs0 : Exec.step p O s (Stmt.assert c msg) = some s' := by
                simpa [Exec.step, rw_eval p hd hf] using h
              exact ⟨hdv _ s' hs0, (Bounds.stmt_step p O hf _).2 s' hs0⟩⟩
  | constrain e r =>
      by_cases hrz : r = .zero
      · subst hrz
        simp only [stmt]
        cases hm : matchBool01 D e with
        | some x =>
            dsimp only []
            refine ⟨hce e x hm, fun s' h => ?_⟩
            exact ⟨hdv _ s' h, (Bounds.stmt_step p O hf _).2 s' h⟩
        | none =>
            dsimp only []
            cases hm2 : matchGuardedNotZero D f e with
            | some c' =>
                dsimp only []
                have heq := matchGuardedNotZero_step p O hd hf hm2
                refine ⟨heq, fun s' h => ?_⟩
                have hs0 : Exec.step p O s (Stmt.constrain e .zero) = some s' := heq.symm.trans h
                exact ⟨hdv _ s' hs0, (Bounds.stmt_step p O hf _).2 s' hs0⟩
            | none =>
                dsimp only []
                refine ⟨by simp [Exec.step, rw_eval p hd hf], fun s' h => ?_⟩
                have hs0 : Exec.step p O s (Stmt.constrain e .zero) = some s' := by
                  simpa [Exec.step, rw_eval p hd hf] using h
                exact ⟨hdv _ s' hs0, (Bounds.stmt_step p O hf _).2 s' hs0⟩
      · have hst : stmt D f (.constrain e r) =
            (.constrain (rw D f e) r, D.after (.constrain e r), (Bounds.stmt f (.constrain e r)).2) := by
          cases r with
          | zero => exact absurd rfl hrz
          | bool => rfl
          | bits _ => rfl
          | below _ _ => rfl
        rw [hst]
        refine ⟨by simp [Exec.step, rw_eval p hd hf], fun s' h => ?_⟩
        have hs0 : Exec.step p O s (Stmt.constrain e r) = some s' := by
          simpa [Exec.step, rw_eval p hd hf] using h
        exact ⟨hdv _ s' hs0, (Bounds.stmt_step p O hf _).2 s' hs0⟩
  | witness g name args outs shape =>
      have hargs : Expr.evalList p s.env (args.map (rw D f)) = Expr.evalList p s.env args := by
        induction args with
        | nil => rfl
        | cons a rest ih => simp only [List.map_cons, Expr.evalList, rw_eval p hd hf a, ih]
      have hstep : Exec.step p O s (stmt D f (.witness g name args outs shape)).1 =
          Exec.step p O s (.witness g name args outs shape) := by
        simp only [stmt, Exec.step, rw_eval p hd hf g, hargs]
      refine ⟨hstep, fun s' h => ?_⟩
      have hs0 := hstep.symm.trans h
      exact ⟨hdv _ s' hs0, (Bounds.stmt_step p O hf _).2 s' hs0⟩
  | ledger g rs ops =>
      have hstep : Exec.step p O s (stmt D f (.ledger g rs ops)).1 =
          Exec.step p O s (.ledger g rs ops) := by
        simp only [stmt]
        split
        · have hemp : (ops.map (rwOp (forgetDefs rs D) (forgetUB rs f))).isEmpty = ops.isEmpty := by
            cases ops <;> rfl
          have hd0 := forgetDefs_self_valid p rs hd
          have hf0 := forgetUB_self_holds rs hf
          simp only [Exec.step, rw_eval p hd hf g, hemp, request_rwOp p hd0 hf0,
              Option.bind_eq_bind]
          cases g.eval p s.env with
          | none => rfl
          | some gv =>
              simp only [Option.bind_some]
              split
              · rfl
              · cases asBool gv with
                | none => rfl
                | some act =>
                    cases act with
                    | false =>
                        cases ha : Exec.assign s.env (rs.map fun v => (v, none)) (rs.map fun _ => 0) with
                        | none => rfl
                        | some env' =>
                            have hag := assign_preserves_not_mem rs s.env _ ha
                            have hdv' := forgetDefs_valid p rs hd hag
                            have hfb' := forgetUB_holds rs hf hag
                            simp only [Bool.false_eq_true, ite_false, Option.bind_some,
                              ledgerGroups_rwOp p hdv' hfb' false ops]
                    | true =>
                        cases hreq : Exec.request p s.env ops with
                        | none => rfl
                        | some req =>
                            simp only [Option.bind_some]
                            cases hle : O.ledger req s.ledger with
                            | none => rfl
                            | some res =>
                                simp only [Option.bind_some]
                                cases ha : Exec.assign s.env (rs.map fun v => (v, none)) res.1 with
                                | none => rfl
                                | some env' =>
                                    have hag := assign_preserves_not_mem rs s.env _ ha
                                    have hdv' := forgetDefs_valid p rs hd hag
                                    have hfb' := forgetUB_holds rs hf hag
                                    simp only [ite_true, Option.bind_some,
                                      ledgerGroups_rwOp p hdv' hfb' true ops]
        · rfl
      refine ⟨hstep, fun s' h => ?_⟩
      have hs0 := hstep.symm.trans h
      exact ⟨hdv _ s' hs0, (Bounds.stmt_step p O hf _).2 s' hs0⟩
  | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
      exact ⟨rfl, fun s' h => ⟨hdv _ s' h, (Bounds.stmt_step p O hf _).2 s' h⟩⟩

theorem stmts_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (D : Defs) (f : Bounds.UB) (l : List Stmt) (s : Exec.State ω σ),
      Defs.Valid p D s.env → Bounds.Holds s.env f →
        Exec.steps p O (stmts D f l).1 s = Exec.steps p O l s
  | _, _, [], _, _, _ => rfl
  | D, f, st :: rest, s, hd, hf => by
      obtain ⟨h1, h2⟩ := stmt_step p O hd hf st
      simp only [stmts, Exec.steps, h1, Option.bind_eq_bind]
      cases h : Exec.step p O s st with
      | none => rfl
      | some s' =>
          have hs' := h2 s' (h1.trans h)
          exact stmts_steps p O _ _ rest s' hs'.1 hs'.2

theorem stmts_final_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (D : Defs) (f : Bounds.UB) (l : List Stmt) (s s' : Exec.State ω σ),
      Defs.Valid p D s.env → Bounds.Holds s.env f → Exec.steps p O l s = some s' →
        Defs.Valid p (stmts D f l).2.1 s'.env ∧ Bounds.Holds s'.env (stmts D f l).2.2
  | _, _, [], s, s', hd, hf, h => by cases h; exact ⟨hd, hf⟩
  | D, f, st :: rest, s, s', hd, hf, h => by
      simp only [Exec.steps, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, h⟩ := h
      obtain ⟨h1', h2⟩ := stmt_step p O hd hf st
      have hs1 := h2 s1 (h1'.trans h1)
      exact stmts_final_steps p O _ _ rest s1 s' hs1.1 hs1.2 h

theorem stmts_ledgerProblem : ∀ (D : Defs) (f : Bounds.UB) (l : List Stmt),
    (∀ s ∈ l, s.ledgerProblem = none) → ∀ s ∈ (stmts D f l).1, s.ledgerProblem = none
  | _, _, [], _ => by simp [stmts]
  | D, f, st :: rest, h => by
      intro s hs
      simp only [stmts, List.mem_cons] at hs
      rcases hs with rfl | hs
      · have hst := h st (List.mem_cons_self ..)
        cases st with
        | bind _ _ _ => exact hst
        | assert _ _ =>
            simp only [stmt]
            split <;> rfl
        | witness _ _ _ _ _ => rfl
        | ledger g rs ops =>
            simp only [stmt]
            split
            · next hok =>
              simp only [Stmt.ledgerProblem]
              exact Option.isNone_iff_eq_none.mp hok
            · exact hst
        | constrain e r =>
            cases r with
            | zero =>
                simp only [stmt]
                split
                · rfl
                · split <;> rfl
            | _ => rfl
        | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ => exact hst
      · exact stmts_ledgerProblem _ _ rest (fun t ht => h t (List.mem_cons_of_mem _ ht)) s hs

end BoolFold

open Damp.Zkir (Prims)

theorem Circuit.boolFold_run (p : Prims) (c : Circuit) (inputs priv pub : List Fr) :
    c.boolFold.run p inputs priv pub = c.run p inputs priv pub := by
  simp only [Circuit.run, Circuit.boolFold, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      have h0 := Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb
      simp only [Option.bind_some]
      rw [BoolFold.stmts_exec p [] _ _ _ (Defs.valid_nil p _) h0]
      cases h : execAll p c.body.toList { env := env0, priv, pub } with
      | none => rfl
      | some s' =>
          simp only [Option.bind_some]
          have hfin := BoolFold.stmts_final_exec p [] _ _ _ _ (Defs.valid_nil p _) h0 h
          rw [Circuit.mapNativeOutputs,
              evalOutputs_mapNativeOutputs p _ _ (BoolFold.rw_eval p hfin.1 hfin.2)]

theorem Circuit.boolFold_exec {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) (c : Circuit)
    (inputs : List Fr) (private_ : ω) (ledger : σ) :
    Exec.run p O c.boolFold inputs private_ ledger = Exec.run p O c inputs private_ ledger := by
  simp only [Exec.run, Circuit.boolFold, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      have h0 := Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb
      simp only [Option.bind_some]
      rw [BoolFold.stmts_steps p O [] _ _ _ (Defs.valid_nil p _) h0]
      cases h : Exec.steps p O c.body.toList { env := env0, private_, ledger } with
      | none => rfl
      | some s' =>
          simp only [Option.bind_some]
          have hfin := BoolFold.stmts_final_steps p O [] _ _ _ _ (Defs.valid_nil p _) h0 h
          rw [Circuit.mapNativeOutputs,
              evalOutputs_mapNativeOutputs p _ _ (BoolFold.rw_eval p hfin.1 hfin.2)]

/-- `Circuit.boolFold` is sound for all hash implementations and oracles. -/
theorem Circuit.boolFold_sound : Pass.Sound Circuit.boolFold :=
  ⟨fun p c i pr pu => by rw [Circuit.boolFold_run],
   fun p O c i w l => by rw [Circuit.boolFold_exec]⟩

/-- `Circuit.boolFold` preserves ledger well-formedness. -/
theorem Circuit.boolFold_checkLedger (c : Circuit) (h : c.checkLedger = .ok ()) :
    c.boolFold.checkLedger = .ok () := by
  simp only [Circuit.checkLedger, Circuit.boolFold, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  exact BoolFold.stmts_ledgerProblem [] _ _ h

end Damp.IR
