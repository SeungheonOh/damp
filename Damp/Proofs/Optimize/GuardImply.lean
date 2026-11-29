/-
Soundness and ledger well-formedness of `Circuit.guardImply`
(`Damp/Optimize/GuardImply.lean`, `Pass.Sound`, `Pass.KeepsLedger`).
-/
import Damp.Optimize.GuardImply
import Damp.Proofs.Optimize.Bounds
import Damp.Proofs.Optimize.MergeChecks
import Damp.Proofs.Optimize.HashRanges
import Damp.Proofs.Optimize.Algebra

namespace Damp.IR
namespace GuardImply
open Damp.Zkir (Prims)

private theorem fr_one_ne_zero : (1 : Fr) ≠ 0 := by decide
private theorem asBool_zero : asBool 0 = some false := by simp [asBool]
private theorem asBool_one : asBool 1 = some true := by simp [asBool, fr_one_ne_zero]

private theorem asBool_eq_true_iff {v : Fr} : asBool v = some true ↔ v = 1 := by
  unfold asBool
  by_cases h0 : v = 0
  · subst h0; simp [Fr.zero_ne_one]
  · by_cases h1 : v = 1
    · subst h1; simp [fr_one_ne_zero]
    · simp [h0, h1]

private theorem fr_add_neg_eq_zero {a b : Fr} (h : a + -b = 0) : a = b := by
  calc a = (a + -b) + b := by rw [Algebra.fr_add_assoc, Algebra.fr_neg_add, Fr.add_zero]
    _ = 0 + b := by rw [h]
    _ = b := Fr.zero_add b

private theorem fr_neg_add_eq_zero {a b : Fr} (h : -a + b = 0) : a = b :=
  (fr_add_neg_eq_zero (by rw [Algebra.fr_add_comm]; exact h)).symm

private theorem fr_neg_neg (x : Fr) : -(-x) = x :=
  (fr_add_neg_eq_zero (Algebra.fr_neg_add (-x)))

private theorem exec_stepOK (p : Prims) : StepOK p (fun st : RunState => st.env) (fun st t => t.exec p st) :=
  Damp.IR.exec_stepOK p

private theorem step_stepOK {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    StepOK p (fun st : Exec.State ω σ => st.env) (fun st t => Exec.step p O st t) :=
  Damp.IR.step_stepOK p O

/-- Semantic invariant for `Implies`. -/
def Implies.Valid (p : Prims) (env : Env) (imp : Implies) : Prop :=
  ∀ x ∈ imp, x.1.eval p env = some 1 → ∃ v, x.2.1.eval p env = some v ∧ x.2.2.eval p env = some v

private theorem hasImply_spec {p : Prims} {env : Env} {imp : Implies} {g a b : Expr}
    (h : hasImply imp g a b = true) (hv : Implies.Valid p env imp) (hg : g.eval p env = some 1) :
    ∃ v, a.eval p env = some v ∧ b.eval p env = some v := by
  simp only [hasImply, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨g', x, y⟩, hmem, ⟨rfl, hxy⟩⟩
  have ⟨v, hx, hy⟩ := hv _ hmem hg
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨v, hx, hy⟩
  · exact ⟨v, hy, hx⟩

private theorem isNot_eval {p : Prims} {D : Defs} {env : Env} (hd : Defs.Valid p D env)
    {a b : Expr} (hn : D.isNot a b = true) :
    a.eval p env = (Expr.select b (.const 0) (.const 1)).eval p env := by
  simp only [Defs.isNot, beq_iff_eq] at hn
  rw [← Defs.resolve_eval hd a, hn]

private theorem hasImplyNeg_spec {p : Prims} {D : Defs} {env : Env} {imp : Implies} {c a b : Expr}
    (hd : Defs.Valid p D env) (hv : Implies.Valid p env imp)
    (h : hasImplyNeg D imp c a b = true) (hc0 : c.eval p env = some 0) :
    ∃ v, a.eval p env = some v ∧ b.eval p env = some v := by
  simp only [hasImplyNeg, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨g', x, y⟩, hmem, ⟨hnot, hxy⟩⟩
  have hg1 : g'.eval p env = some 1 := by
    rcases hnot with hn | hn
    · have he := isNot_eval hd hn
      rw [hc0] at he
      simp only [Expr.eval_select, Expr.eval_const, Fr.ofInt_zero, Fr.ofInt_one, Option.bind_eq_bind, Option.pure_def] at he
      cases hg : g'.eval p env with
      | none => simp [hg] at he
      | some vg =>
          simp only [hg, Option.bind_some] at he
          cases hab : asBool vg with
          | none => simp [hab] at he
          | some bv =>
              cases bv with
              | false => simp [hab] at he; exact absurd he.symm fr_one_ne_zero
              | true => exact congrArg some (asBool_eq_true_iff.mp hab)
    · have he := isNot_eval hd hn
      simp only [Expr.eval_select, Expr.eval_const, hc0, asBool_zero, Fr.ofInt_zero, Fr.ofInt_one, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def] at he
      exact he
  have ⟨v, hx, hy⟩ := hv _ hmem hg1
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨v, hx, hy⟩
  · exact ⟨v, hy, hx⟩

private theorem forgetImplies_valid {p : Prims} {env env' : Env} {vs : List Var} {imp : Implies}
    (hag : ∀ u, u ∉ vs → env' u = env u) (hv : Implies.Valid p env imp) :
    Implies.Valid p env' (forgetImplies vs imp) := by
  intro ⟨g, a, b⟩ hmem hg
  simp only [forgetImplies, List.mem_filter, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true'] at hmem
  rcases hmem with ⟨hmem, ⟨hvg, hva⟩, hvb⟩
  have hg1 : g.eval p env = some 1 := by
    rw [← Expr.eval_congr_vars p g (fun u hu => hag u (by simpa using hvg u hu))]
    exact hg
  obtain ⟨v, ha, hb⟩ := hv (g, a, b) hmem hg1
  refine ⟨v, ?_, ?_⟩
  · rw [Expr.eval_congr_vars p a (fun u hu => hag u (by simpa using hva u hu))]; exact ha
  · rw [Expr.eval_congr_vars p b (fun u hu => hag u (by simpa using hvb u hu))]; exact hb

private theorem matchNegPair_eval (p : Prims) {D : Defs} {env : Env} (hd : Defs.Valid p D env)
    {a nb x y : Expr} (h : matchNegPair D a nb = some (x, y)) :
    x = a ∧ ((nb.eval p env = none ∧ y.eval p env = none) ∨
      ∃ v, y.eval p env = some v ∧ nb.eval p env = some (-v)) := by
  unfold matchNegPair at h
  have hnb := Defs.resolve_eval hd nb
  cases hres : D.resolve nb with
  | neg b =>
      rw [hres] at h hnb
      cases h
      refine ⟨rfl, ?_⟩
      cases hy : y.eval p env with
      | none => left; exact ⟨by simpa [hy] using hnb.symm, rfl⟩
      | some v => right; exact ⟨v, rfl, by simpa [hy] using hnb.symm⟩
  | const nk =>
      rw [hres] at h hnb
      cases h
      refine ⟨rfl, Or.inr ⟨- Fr.ofInt nk, canon_eval p env _, ?_⟩⟩
      simpa [fr_neg_neg] using hnb.symm
  | var _ | add _ _ | mul _ _ | lt _ _ _ | eq _ _ | select _ _ _
  | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
      rw [hres] at h; cases h

private theorem matchSub_spec (p : Prims) {D : Defs} {env : Env} (hd : Defs.Valid p D env)
    {d a b : Expr} (hm : matchSub? D d = some (a, b)) (hz : d.eval p env = some 0) :
    ∃ v, a.eval p env = some v ∧ b.eval p env = some v := by
  have hd_ev := Defs.resolve_eval hd d
  rw [hz] at hd_ev
  cases hres : D.resolve d with
  | add p1 p2 =>
      rw [hres] at hd_ev
      simp only [matchSub?, hres] at hm
      cases h1 : matchNegPair D p1 p2 with
      | some res =>
          rw [h1] at hm
          cases hm
          obtain ⟨rfl, hnb⟩ := matchNegPair_eval p hd h1
          simp only [Expr.eval_add, Option.bind_eq_bind] at hd_ev
          cases hp1 : a.eval p env with
          | none => simp [hp1] at hd_ev
          | some v1 =>
              rcases hnb with ⟨hnb_none, _⟩ | ⟨vb, hy, hnb_some⟩
              · simp [hp1, hnb_none] at hd_ev
              · simp only [hp1, hnb_some, Option.bind_some, Option.pure_def, Option.some.injEq] at hd_ev
                obtain rfl := fr_add_neg_eq_zero hd_ev
                exact ⟨v1, rfl, hy⟩
      | none =>
          rw [h1] at hm
          cases h2 : matchNegPair D p2 p1 with
          | none => rw [h2] at hm; cases hm
          | some res =>
              rw [h2] at hm
              cases hm
              obtain ⟨rfl, hnb⟩ := matchNegPair_eval p hd h2
              simp only [Expr.eval_add, Option.bind_eq_bind] at hd_ev
              cases hp2 : a.eval p env with
              | none => simp [hp2] at hd_ev
              | some v2 =>
                  rcases hnb with ⟨hnb_none, _⟩ | ⟨va, hy, hnb_some⟩
                  · simp [hnb_none] at hd_ev
                  · simp only [hp2, hnb_some, Option.bind_some, Option.pure_def, Option.some.injEq] at hd_ev
                    obtain rfl := fr_neg_add_eq_zero hd_ev
                    exact ⟨va, rfl, hy⟩
  | var _ | const _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
  | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
      simp only [matchSub?, hres] at hm; cases hm

private theorem matchSelSub_spec (p : Prims) {D : Defs} {env : Env} (hd : Defs.Valid p D env)
    {s nb g a b : Expr} (hm : matchSelSub? D s nb = some (g, a, b))
    (hz : (Expr.add s nb).eval p env = some 0) (hg : g.eval p env = some 1) :
    ∃ v, a.eval p env = some v ∧ b.eval p env = some v := by
  have hs_ev := Defs.resolve_eval hd s
  have hnb_ev := Defs.resolve_eval hd nb
  cases hres : D.resolve s with
  | select g' a' b' =>
      rw [hres] at hs_ev
      cases hrnb : D.resolve nb with
      | neg b2 =>
          rw [hrnb] at hnb_ev
          simp only [matchSelSub?, hres, hrnb] at hm
          split at hm
          · next hbb =>
            cases hm
            simp only [Expr.eval_add, Expr.eval_select, ← hs_ev, hg, asBool_one, Option.bind_eq_bind, Option.bind_some] at hz
            cases ha : a.eval p env with
            | none => simp [ha] at hz
            | some va =>
                cases hb : b.eval p env with
                | none => simp [ha, hb] at hz
                | some vb =>
                    have hb2 : b2.eval p env = some vb := by
                      rcases Bool.or_eq_true _ _ |>.mp hbb with heq | hres_eq
                      · rw [beq_iff_eq.mp heq] at hb; exact hb
                      · have h1 := Defs.resolve_eval hd b
                        have h2 := Defs.resolve_eval hd b2
                        rw [beq_iff_eq.mp hres_eq] at h1
                        rw [← h2, h1, hb]
                    have hnb2 : nb.eval p env = some (-vb) := by
                      simpa [hb2] using hnb_ev.symm
                    simp only [ha, hb, ite_true, Option.bind_some, hnb2, Option.pure_def,
                      Option.some.injEq] at hz
                    obtain rfl := fr_add_neg_eq_zero hz
                    exact ⟨va, rfl, rfl⟩
          · cases hm
      | const nk =>
          rw [hrnb] at hnb_ev
          cases hrb : D.resolve b' with
          | const k =>
              simp only [matchSelSub?, hres, hrnb, hrb] at hm
              split at hm
              · next hk =>
                cases hm
                have hbv := Defs.resolve_eval hd b
                rw [hrb] at hbv
                have hbe : b.eval p env = some (Fr.ofInt k) := by simpa using hbv.symm
                have hnbe : nb.eval p env = some (Fr.ofInt nk) := by simpa using hnb_ev.symm
                simp only [Expr.eval_add, Expr.eval_select, ← hs_ev, hg, asBool_one, hbe, hnbe, Option.bind_eq_bind,
                  Option.bind_some, Option.pure_def] at hz
                cases ha : a.eval p env with
                | none => simp [ha] at hz
                | some va =>
                    simp only [ha, ite_true, Option.bind_some, Option.some.injEq] at hz
                    have hnk : Fr.ofInt nk = -(Fr.ofInt k) := by
                      have hsum : Fr.ofInt k + Fr.ofInt nk = 0 := by simpa using hk
                      have := congrArg (fun z => -Fr.ofInt k + z) hsum
                      simpa [← Algebra.fr_add_assoc, Algebra.fr_neg_add, Fr.zero_add, Fr.add_zero] using this
                    rw [hnk] at hz
                    obtain rfl := fr_add_neg_eq_zero hz
                    exact ⟨Fr.ofInt k, rfl, hbe⟩
              · cases hm
          | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
          | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
              simp only [matchSelSub?, hres, hrnb, hrb] at hm; cases hm
      | var _ | add _ _ | mul _ _ | lt _ _ _ | eq _ _ | select _ _ _
      | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
          simp only [matchSelSub?, hres, hrnb] at hm; cases hm
  | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _
  | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
      simp only [matchSelSub?, hres] at hm; cases hm

private theorem extractFacts_exec (p : Prims) {D : Defs} {s s' : RunState}
    (hd : Defs.Valid p D s.env) (st : Stmt) (hst : st.exec p s = some s') :
    Implies.Valid p s'.env (extractFacts D st) := by
  intro x hmem hg1
  cases st with
  | constrain e r =>
      cases r with
      | zero =>
          have hkeep : s'.env = s.env := by
            simp only [Stmt.exec, Option.bind_eq_bind] at hst
            cases he : e.eval p s.env with
            | none => simp [he] at hst
            | some ev => simp only [he, Option.bind_some] at hst; split at hst <;> simp_all
          rw [hkeep] at hg1 ⊢
          have he0 : e.eval p s.env = some 0 := by
            simp only [Stmt.exec, Option.bind_eq_bind] at hst
            cases he : e.eval p s.env with
            | none => simp [he] at hst
            | some ev =>
                simp only [he, Option.bind_some] at hst
                split at hst
                · next hr =>
                  have hv0 : ev = 0 := by simpa [Range.holds] using hr
                  subst hv0; rfl
                · cases hst
          have hde := Defs.resolve_eval hd e
          rw [he0] at hde
          simp only [extractFacts] at hmem
          cases hres : D.resolve e with
          | add p1 p2 =>
              rw [hres] at hmem hde
              dsimp only at hmem
              cases h1 : matchSelSub? D p1 p2 with
              | some r1 =>
                  rw [h1] at hmem
                  simp only [List.mem_singleton] at hmem
                  subst hmem
                  exact matchSelSub_spec p hd h1 hde hg1
              | none =>
                  rw [h1] at hmem
                  cases h2 : matchSelSub? D p2 p1 with
                  | none => rw [h2] at hmem; cases hmem
                  | some r2 =>
                      rw [h2] at hmem
                      simp only [List.mem_singleton] at hmem
                      subst hmem
                      have hcomm : (Expr.add p2 p1).eval p s.env = some 0 := by
                        simp only [Expr.eval_add, Option.bind_eq_bind, Option.pure_def] at hde ⊢
                        cases hp1 : p1.eval p s.env <;> cases hp2 : p2.eval p s.env
                        · simp [hp1] at hde
                        · simp [hp1] at hde
                        · simp [hp1, hp2] at hde
                        · simp only [hp1, hp2, Option.bind_some, Option.some.injEq] at hde ⊢
                          rw [Algebra.fr_add_comm]; exact hde
                      exact matchSelSub_spec p hd h2 hcomm hg1
          | mul p1 p2 =>
              rw [hres] at hmem hde
              dsimp only at hmem
              cases h1 : matchSub? D p2 with
              | some ab =>
                  obtain ⟨a, b⟩ := ab
                  rw [h1] at hmem
                  simp only [List.mem_singleton] at hmem
                  subst hmem
                  simp only [Expr.eval_mul, hg1, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hde
                  cases hp2 : p2.eval p s.env with
                  | none => simp [hp2] at hde
                  | some v2 =>
                      simp only [hp2, Option.bind_some, Option.some.injEq, Fr.one_mul] at hde
                      exact matchSub_spec p hd h1 (by rw [hp2, hde])
              | none =>
                  rw [h1] at hmem
                  cases h2 : matchSub? D p1 with
                  | none => rw [h2] at hmem; cases hmem
                  | some ab =>
                      obtain ⟨a, b⟩ := ab
                      rw [h2] at hmem
                      simp only [List.mem_singleton] at hmem
                      subst hmem
                      simp only [Expr.eval_mul, hg1, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hde
                      cases hp1 : p1.eval p s.env with
                      | none => simp [hp1] at hde
                      | some v1 =>
                          simp only [hp1, Option.bind_some, Option.some.injEq, Fr.mul_one] at hde
                          exact matchSub_spec p hd h2 (by rw [hp1, hde])
          | select g d k0 =>
              rw [hres] at hmem hde
              cases k0 with
              | const kc =>
                  dsimp only at hmem
                  split at hmem
                  · next hkz =>
                    have hk0 : Fr.ofInt kc = 0 := by simpa using hkz
                    cases hm : matchSub? D d with
                    | none => rw [hm] at hmem; cases hmem
                    | some ab =>
                        obtain ⟨a, b⟩ := ab
                        rw [hm] at hmem
                        simp only [List.mem_singleton] at hmem
                        subst hmem
                        simp only [Expr.eval_select, Expr.eval_const, hg1, asBool_one, hk0, Option.bind_eq_bind,
                          Option.bind_some] at hde
                        cases hd0 : d.eval p s.env with
                        | none => simp [hd0] at hde
                        | some vd =>
                            simp only [hd0, ite_true, Option.bind_some, Option.pure_def,
                              Option.some.injEq] at hde
                            exact matchSub_spec p hd hm (by rw [hd0, hde])
                  · cases hmem
              | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
              | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
                  cases hmem
          | var _ | const _ | neg _ | lt _ _ _ | eq _ _
          | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
              rw [hres] at hmem; cases hmem
      | bool | bits _ | below _ _ => simp [extractFacts] at hmem
  | assert e msg =>
      have hkeep : s'.env = s.env := by
        simp only [Stmt.exec, Option.bind_eq_bind] at hst
        cases he : e.eval p s.env with
        | none => simp [he] at hst
        | some ev =>
            simp only [he, Option.bind_some] at hst
            cases hb : asBool ev with
            | none => simp [hb] at hst
            | some b => cases b <;> simp_all
      have he1 : e.eval p s.env = some 1 := by
        simp only [Stmt.exec, Option.bind_eq_bind] at hst
        cases he : e.eval p s.env with
        | none => simp [he] at hst
        | some ev =>
            simp only [he, Option.bind_some] at hst
            cases hb : asBool ev with
            | none => simp [hb] at hst
            | some b =>
                cases b
                · simp [hb] at hst
                · have hbe := asBool_eq_true_iff.mp hb; subst hbe; rfl
      rw [hkeep] at hg1 ⊢
      have hde := Defs.resolve_eval hd e
      rw [he1] at hde
      simp only [extractFacts] at hmem
      cases hres : D.resolve e with
      | select g c k1 =>
          rw [hres] at hmem hde
          cases k1 with
          | const kc =>
              dsimp only at hmem
              split at hmem
              · next hk1 =>
                have hk1' : Fr.ofInt kc = 1 := by simpa using hk1
                cases hae : asEq? D c with
                | none => rw [hae] at hmem; cases hmem
                | some ab =>
                    obtain ⟨a, b⟩ := ab
                    rw [hae] at hmem
                    simp only [List.mem_singleton] at hmem
                    subst hmem
                    unfold asEq? at hae
                    have hce := Defs.resolve_eval hd c
                    cases hrc : D.resolve c with
                    | eq lhs rhs =>
                        rw [hrc] at hae hce
                        cases hae
                        simp only [Expr.eval_select, Expr.eval_const, hg1, asBool_one, hk1', Option.bind_eq_bind,
                          Option.bind_some] at hde
                        cases hcv : c.eval p s.env with
                        | none => simp [hcv] at hde
                        | some cv =>
                            simp only [hcv, ite_true, Option.bind_some, Option.pure_def,
                              Option.some.injEq] at hde
                            rw [hcv, hde] at hce
                            simp only [Expr.eval_eq, Option.bind_eq_bind, Option.pure_def] at hce
                            cases ha : a.eval p s.env with
                            | none => simp [ha] at hce
                            | some va =>
                                cases hb : b.eval p s.env with
                                | none => simp [ha, hb] at hce
                                | some vb =>
                                    simp only [ha, hb, Option.bind_some, Option.some.injEq] at hce
                                    by_cases heq : va = vb
                                    · subst heq; exact ⟨va, rfl, rfl⟩
                                    · have hf0 : Fr.ofBool (decide (va = vb)) = 0 := by simp [heq]; rfl
                                      rw [hf0] at hce
                                      exact absurd hce.symm fr_one_ne_zero
                    | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | select _ _ _
                    | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
                        rw [hrc] at hae; cases hae
              · cases hmem
          | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
          | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
              cases hmem
      | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _
      | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
          rw [hres] at hmem; cases hmem
  | bind _ _ _ | witness _ _ _ _ _ | ledger _ _ _ | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _
    | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ => simp [extractFacts] at hmem

private theorem asEq_eval (p : Prims) {D : Defs} {env : Env} (hd : Defs.Valid p D env)
    {e lhs rhs : Expr} (h : asEq? D e = some (lhs, rhs)) :
    e.eval p env = (Expr.eq lhs rhs).eval p env := by
  unfold asEq? at h
  have hev := Defs.resolve_eval hd e
  cases hres : D.resolve e with
  | eq a b => rw [hres] at h hev; cases h; exact hev.symm
  | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | select _ _ _
  | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
      rw [hres] at h; cases h

private theorem isZeroExpr_eval (p : Prims) {D : Defs} {env : Env} (hd : Defs.Valid p D env)
    {e : Expr} (h : isZeroExpr D e = true) : e.eval p env = some 0 := by
  unfold isZeroExpr at h
  have hev := Defs.resolve_eval hd e
  cases hres : D.resolve e with
  | const k =>
      rw [hres] at h hev
      have hk : Fr.ofInt k = 0 := by simpa using h
      simpa [hk] using hev.symm
  | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
  | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
      rw [hres] at h; cases h

private theorem mulEqFold_eval (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {imp : Implies}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (himp : Implies.Valid p env imp)
    {g eqe res : Expr} (h : foldMulEq D f imp g eqe = some res) :
    res.eval p env = (Expr.mul g eqe).eval p env ∧ res.eval p env = (Expr.mul eqe g).eval p env := by
  unfold foldMulEq at h
  split at h
  · next hbit =>
    cases hae : asEq? D eqe with
    | none => rw [hae] at h; cases h
    | some ab =>
        obtain ⟨lhs, rhs⟩ := ab
        rw [hae] at h
        by_cases hc : (Bounds.totalB f lhs && Bounds.totalB f rhs && hasImply imp g lhs rhs) = true
        · simp only [hc, ite_true, Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true] at hc
          obtain ⟨⟨hl, hr⟩, hi⟩ := hc
          have hce := asEq_eval p hd hae
          obtain ⟨vl, hvl⟩ := Bounds.totalB_eval p hf lhs hl
          obtain ⟨vr, hvr⟩ := Bounds.totalB_eval p hf rhs hr
          cases hg : g.eval p env with
          | none =>
              have hnone : eqe.eval p env = some (Fr.ofBool (decide (vl = vr))) := by
                rw [hce]; simp [Expr.eval_eq, hvl, hvr]
              exact ⟨by simp [Expr.eval_mul, hg], by simp [Expr.eval_mul, hnone, hg]⟩
          | some vg =>
              rcases Bounds.isBit_spec p hf hbit hg with rfl | rfl
              · have hsome : eqe.eval p env = some (Fr.ofBool (decide (vl = vr))) := by
                  rw [hce]; simp [Expr.eval_eq, hvl, hvr]
                exact ⟨by simp [Expr.eval_mul, hg, hsome, Fr.zero_mul],
                  by simp [Expr.eval_mul, hg, hsome, Fr.mul_zero]⟩
              · obtain ⟨v, hl', hr'⟩ := hasImply_spec hi himp hg
                rw [hvl] at hl'; rw [hvr] at hr'
                cases hl'; cases hr'
                have hsome : eqe.eval p env = some 1 := by
                  rw [hce]; simp [Expr.eval_eq, hvl, hvr, Fr.ofBool]
                exact ⟨by simp [Expr.eval_mul, hg, hsome, Fr.one_mul],
                  by simp [Expr.eval_mul, hg, hsome, Fr.mul_one]⟩
        · simp [hc] at h
  · cases h

private theorem selectEq_fold_c (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {imp : Implies}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (himp : Implies.Valid p env imp)
    {c g b lhs rhs : Expr} (hb0 : isZeroExpr D b = true) (hce : asEq? D c = some (lhs, rhs))
    (hbit : Bounds.isBit f g = true) (hl : Bounds.totalB f lhs = true) (hr : Bounds.totalB f rhs = true)
    (hi : hasImply imp g lhs rhs = true) :
    g.eval p env = (Expr.select c g b).eval p env := by
  have hbe := isZeroExpr_eval p hd hb0
  have heq := asEq_eval p hd hce
  obtain ⟨vl, hvl⟩ := Bounds.totalB_eval p hf lhs hl
  obtain ⟨vr, hvr⟩ := Bounds.totalB_eval p hf rhs hr
  cases hg : g.eval p env with
  | none =>
      have hc0 : c.eval p env = some (Fr.ofBool (decide (vl = vr))) := by
        rw [heq]; simp [Expr.eval_eq, hvl, hvr]
      simp [Expr.eval_select, hc0, hg]
  | some vg =>
      rcases Bounds.isBit_spec p hf hbit hg with rfl | rfl
      · have hc0 : c.eval p env = some (Fr.ofBool (decide (vl = vr))) := by
          rw [heq]; simp [Expr.eval_eq, hvl, hvr]
        have hbool : asBool (Fr.ofBool (decide (vl = vr))) = some (decide (vl = vr)) := by
          by_cases heqv : vl = vr
          · subst heqv; simp [Fr.ofBool, asBool_one]
          · simp [heqv, Fr.ofBool, asBool_zero]
        simp only [Expr.eval_select, hc0, hbool, hg, hbe, Option.bind_eq_bind, Option.bind_some]
        split <;> rfl
      · obtain ⟨v, hl', hr'⟩ := hasImply_spec hi himp hg
        rw [hvl] at hl'; rw [hvr] at hr'
        cases hl'; cases hr'
        have hc1 : c.eval p env = some 1 := by
          rw [heq]; simp [Expr.eval_eq, hvl, hvr, Fr.ofBool]
        simp [Expr.eval_select, hc1, asBool_one, hg, hbe]

private theorem selectEq_fold_a (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {imp : Implies}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (himp : Implies.Valid p env imp)
    {g a b lhs rhs : Expr} (hb0 : isZeroExpr D b = true) (hae : asEq? D a = some (lhs, rhs))
    (hbit : Bounds.isBit f g = true) (hl : Bounds.totalB f lhs = true) (hr : Bounds.totalB f rhs = true)
    (hi : hasImply imp g lhs rhs = true) :
    g.eval p env = (Expr.select g a b).eval p env := by
  have hbe := isZeroExpr_eval p hd hb0
  have heq := asEq_eval p hd hae
  obtain ⟨vl, hvl⟩ := Bounds.totalB_eval p hf lhs hl
  obtain ⟨vr, hvr⟩ := Bounds.totalB_eval p hf rhs hr
  cases hg : g.eval p env with
  | none => simp [Expr.eval_select, hg]
  | some vg =>
      rcases Bounds.isBit_spec p hf hbit hg with rfl | rfl
      · have ha0 : a.eval p env = some (Fr.ofBool (decide (vl = vr))) := by
          rw [heq]; simp [Expr.eval_eq, hvl, hvr]
        simp [Expr.eval_select, hg, asBool_zero, ha0, hbe]
      · obtain ⟨v, hl', hr'⟩ := hasImply_spec hi himp hg
        rw [hvl] at hl'; rw [hvr] at hr'
        cases hl'; cases hr'
        have ha1 : a.eval p env = some 1 := by
          rw [heq]; simp [Expr.eval_eq, hvl, hvr, Fr.ofBool]
        simp [Expr.eval_select, hg, asBool_one, ha1, hbe]

private theorem select_imply_eval (p : Prims) {env : Env} {f : Bounds.UB} {imp : Implies}
    (hf : Bounds.Holds env f) (himp : Implies.Valid p env imp)
    {c a b : Expr} (hbit : Bounds.isBit f c = true) (htc : Bounds.totalB f c = true)
    (hta : Bounds.totalB f a = true) (htb : Bounds.totalB f b = true)
    (hi : hasImply imp c a b = true) :
    b.eval p env = (Expr.select c a b).eval p env := by
  obtain ⟨vc, hvc⟩ := Bounds.totalB_eval p hf c htc
  obtain ⟨va, hva⟩ := Bounds.totalB_eval p hf a hta
  obtain ⟨vb, hvb⟩ := Bounds.totalB_eval p hf b htb
  rcases Bounds.isBit_spec p hf hbit hvc with rfl | rfl
  · simp [Expr.eval_select, hvc, asBool_zero, hva, hvb]
  · obtain ⟨v, hl', hr'⟩ := hasImply_spec hi himp hvc
    rw [hva] at hl'; rw [hvb] at hr'
    cases hl'; cases hr'
    simp [Expr.eval_select, hvc, asBool_one, hva, hvb]

private theorem select_implyNeg_eval (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {imp : Implies}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (himp : Implies.Valid p env imp)
    {c a b : Expr} (hbit : Bounds.isBit f c = true) (htc : Bounds.totalB f c = true)
    (hta : Bounds.totalB f a = true) (htb : Bounds.totalB f b = true)
    (hi : hasImplyNeg D imp c a b = true) :
    a.eval p env = (Expr.select c a b).eval p env := by
  obtain ⟨vc, hvc⟩ := Bounds.totalB_eval p hf c htc
  obtain ⟨va, hva⟩ := Bounds.totalB_eval p hf a hta
  obtain ⟨vb, hvb⟩ := Bounds.totalB_eval p hf b htb
  rcases Bounds.isBit_spec p hf hbit hvc with rfl | rfl
  · obtain ⟨v, hl', hr'⟩ := hasImplyNeg_spec hd himp hi hvc
    rw [hva] at hl'; rw [hvb] at hr'
    cases hl'; cases hr'
    simp [Expr.eval_select, hvc, asBool_zero, hva, hvb]
  · simp [Expr.eval_select, hvc, asBool_one, hva, hvb]

mutual
theorem rwExpr_eval (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {imp : Implies}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (himp : Implies.Valid p env imp) :
    ∀ e : Expr, (rwExpr D f imp e).eval p env = e.eval p env
  | .const _ => rfl
  | .invalid _ | .zop _ _ => rfl
  | .var v => by
      simp only [rwExpr]
      have hdv := Defs.resolve_eval hd (.var v)
      cases hres : D.resolve (.var v) with
      | var u => rw [hres] at hdv; exact hdv
      | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
      | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ => rfl
  | .add a b => by
      simp only [rwExpr, Expr.eval_add, rwExpr_eval p hd hf himp a, rwExpr_eval p hd hf himp b]
  | .mul a b => by
      dsimp only [rwExpr]
      have ha := rwExpr_eval p hd hf himp a
      have hb := rwExpr_eval p hd hf himp b
      cases h1 : foldMulEq D f imp (rwExpr D f imp a) (rwExpr D f imp b) with
      | some g =>
          dsimp only []
          have hm := (mulEqFold_eval p hd hf himp h1).1
          simpa [ha, hb] using hm
      | none =>
          dsimp only []
          cases h2 : foldMulEq D f imp (rwExpr D f imp b) (rwExpr D f imp a) with
          | some g =>
              dsimp only []
              have hm := (mulEqFold_eval p hd hf himp h2).2
              simpa [ha, hb] using hm
          | none =>
              simp only [Expr.eval_mul, ha, hb]
  | .neg a => by simp only [rwExpr, Expr.eval_neg, rwExpr_eval p hd hf himp a]
  | .lt bits a b => by
      simp only [rwExpr, Expr.eval_lt, rwExpr_eval p hd hf himp a, rwExpr_eval p hd hf himp b]
  | .eq a b => by
      simp only [rwExpr, Expr.eval_eq, rwExpr_eval p hd hf himp a, rwExpr_eval p hd hf himp b]
  | .select c a b => by
      dsimp only [rwExpr]
      have hc := rwExpr_eval p hd hf himp c
      have ha := rwExpr_eval p hd hf himp a
      have hb := rwExpr_eval p hd hf himp b
      have hsel : (Expr.select (rwExpr D f imp c) (rwExpr D f imp a) (rwExpr D f imp b)).eval p env =
          (Expr.select c a b).eval p env := by simp only [Expr.eval_select, hc, ha, hb]
      split
      · next hcond =>
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨⟨⟨hbit, htc⟩, hta⟩, htb⟩, hi⟩ := hcond
        exact (select_imply_eval p hf himp hbit htc hta htb hi).trans hsel
      · split
        · next hcond =>
          simp only [Bool.and_eq_true] at hcond
          obtain ⟨⟨⟨⟨hbit, htc⟩, hta⟩, htb⟩, hi⟩ := hcond
          exact (select_implyNeg_eval p hd hf himp hbit htc hta htb hi).trans hsel
        · split
          · next hb0 =>
            cases hce : asEq? D (rwExpr D f imp c) with
            | some ab =>
                obtain ⟨lhs, rhs⟩ := ab
                dsimp only []
                split
                · next hcond =>
                  simp only [Bool.and_eq_true] at hcond
                  obtain ⟨⟨⟨hbit, hl⟩, hr⟩, hi⟩ := hcond
                  exact (selectEq_fold_c p hd hf himp hb0 hce hbit hl hr hi).trans hsel
                · exact hsel
            | none =>
                dsimp only []
                cases hae : asEq? D (rwExpr D f imp a) with
                | some ab =>
                    obtain ⟨lhs, rhs⟩ := ab
                    dsimp only []
                    split
                    · next hcond =>
                      simp only [Bool.and_eq_true] at hcond
                      obtain ⟨⟨⟨hbit, hl⟩, hr⟩, hi⟩ := hcond
                      exact (selectEq_fold_a p hd hf himp hb0 hae hbit hl hr hi).trans hsel
                    · exact hsel
                | none => exact hsel
          · exact hsel
  | .hash xs => by
      simp only [rwExpr, Expr.eval_hash, rwExprList_eval p hd hf himp xs]
  | .phash h al xs => by
      simp only [rwExpr, Expr.eval_phash, rwExprList_eval p hd hf himp xs]
  | .divmod q bits a => by
      simp only [rwExpr, Expr.eval_divmod, rwExpr_eval p hd hf himp a]
  | .disclose a => by
      simp only [rwExpr, Expr.eval_disclose, rwExpr_eval p hd hf himp a]

theorem rwExprList_eval (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {imp : Implies}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (himp : Implies.Valid p env imp) :
    ∀ xs : List Expr, Expr.evalList p env (rwExprList D f imp xs) = Expr.evalList p env xs
  | [] => rfl
  | x :: xs => by simp only [rwExprList, Expr.evalList, rwExpr_eval p hd hf himp x,
      rwExprList_eval p hd hf himp xs]
end

private theorem matchDoublePair_constrain (p : Prims) {D : Defs} {s : RunState} {f : Bounds.UB}
    (hd : Defs.Valid p D s.env) (hf : Bounds.Holds s.env f) {p1 p2 e' : Expr}
    (hm : matchDoublePair D f p1 p2 = some e') :
    (Stmt.constrain e' .zero).exec p s = (Stmt.constrain (.add p1 p2) .zero).exec p s := by
  unfold matchDoublePair at hm
  have hp1 := Defs.resolve_eval hd p1
  have hp2 := Defs.resolve_eval hd p2
  cases hr1 : D.resolve p1 with
  | select g x sc =>
      rw [hr1] at hm hp1
      cases hr2 : D.resolve p2 with
      | neg s' =>
          rw [hr2] at hm hp2
          dsimp only at hm
          split at hm
          · next hss =>
            cases hrs : D.resolve sc with
            | select g' y k0 =>
                rw [hrs] at hm
                cases k0 with
                | const kc =>
                    dsimp only at hm
                    split at hm
                    · next hcond =>
                      cases hm
                      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                      obtain ⟨⟨rfl, hk⟩, hty⟩ := hcond
                      have hk0 : Fr.ofInt kc = 0 := by simpa using hk
                      have hsc_ev := Defs.resolve_eval hd sc
                      rw [hrs] at hsc_ev
                      have hs_eq : s'.eval p s.env = sc.eval p s.env := by
                        rcases Bool.or_eq_true _ _ |>.mp hss with heq | hres_eq
                        · rw [beq_iff_eq.mp heq]
                        · have h1 := Defs.resolve_eval hd sc
                          have h2 := Defs.resolve_eval hd s'
                          rw [beq_iff_eq.mp hres_eq] at h1
                          rw [← h2, h1]
                      obtain ⟨vy, hvy⟩ := Bounds.totalB_eval p hf y hty
                      simp only [Stmt.exec, Option.bind_eq_bind]
                      rw [show (Expr.add p1 p2).eval p s.env =
                          do let a ← (Expr.select g' x sc).eval p s.env; let b ← (Expr.neg s').eval p s.env; pure (a + b) from by
                        simp only [Expr.eval_add, Expr.eval_neg, Expr.eval_select, ← hp1, ← hp2]]
                      cases hg : g'.eval p s.env with
                      | none => simp [Expr.eval_add, Expr.eval_neg, Expr.eval_select, hg]
                      | some gv =>
                          cases hb : asBool gv with
                          | none => simp [Expr.eval_add, Expr.eval_neg, Expr.eval_select, hg, hb]
                          | some b =>
                              cases b
                              · simp only [Expr.eval_add, Expr.eval_neg, Expr.eval_select, hg, hb, hvy, ite_false, Bool.false_eq_true,
                                  Option.bind_eq_bind, Option.bind_some, Option.pure_def]
                                have hsc0 : sc.eval p s.env = some 0 := by
                                  rw [← hsc_ev]
                                  simp [Expr.eval_select, Expr.eval_const, hg, hb, hvy, hk0]
                                have hs'0 : s'.eval p s.env = some 0 := by rw [hs_eq, hsc0]
                                simp only [hs'0, hsc0, Option.bind_some]
                                cases hx : x.eval p s.env with
                                | none => simp
                                | some vx =>
                                    have hzv1 : Range.zero.holds (vy + -vy) = true := by
                                      simp [Range.holds, Algebra.fr_add_neg]
                                    have hzv2 : Range.zero.holds (0 + -(0 : Fr)) = true := by
                                      simp [Range.holds, Algebra.fr_add_neg]
                                    simp [hzv1, hzv2]
                              · have hsc_y : sc.eval p s.env = some vy := by
                                  rw [← hsc_ev]
                                  simp [Expr.eval_select, Expr.eval_const, hg, hb, hvy, hk0]
                                have hs'_y : s'.eval p s.env = some vy := by rw [hs_eq, hsc_y]
                                simp only [Expr.eval_add, Expr.eval_neg, Expr.eval_select, hg, hb, hvy, hsc_y, hs'_y, ite_true,
                                  Option.bind_eq_bind, Option.bind_some, Option.pure_def]
                    · cases hm
                | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
                | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
                    cases hm
            | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _
            | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
                rw [hrs] at hm; cases hm
          · cases hm
      | var _ | const _ | add _ _ | mul _ _ | lt _ _ _ | eq _ _ | select _ _ _
      | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
          rw [hr2] at hm; cases hm
  | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _
  | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
      rw [hr1] at hm; cases hm

private theorem rwDoubleGuarded_constrain (p : Prims) {D : Defs} {s : RunState} {f : Bounds.UB}
    (hd : Defs.Valid p D s.env) (hf : Bounds.Holds s.env f) (e : Expr) :
    (Stmt.constrain (rwDoubleGuarded D f e) .zero).exec p s = (Stmt.constrain e .zero).exec p s := by
  unfold rwDoubleGuarded
  have hev := Defs.resolve_eval hd e
  have hde : (Stmt.constrain (D.resolve e) .zero).exec p s = (Stmt.constrain e .zero).exec p s := by
    simp only [Stmt.exec, hev]
  cases hres : D.resolve e with
  | add p1 p2 =>
      dsimp only
      cases h1 : matchDoublePair D f p1 p2 with
      | some e' =>
          dsimp only
          have h1' := matchDoublePair_constrain p hd hf h1
          rw [← hde, hres]
          simpa using h1'
      | none =>
          dsimp only
          cases h2 : matchDoublePair D f p2 p1 with
          | none => rfl
          | some e' =>
              dsimp only
              have h2' := matchDoublePair_constrain p hd hf h2
              have hcomm : (Stmt.constrain (.add p2 p1) .zero).exec p s =
                  (Stmt.constrain (.add p1 p2) .zero).exec p s := by
                simp only [Stmt.exec, Expr.eval_add, Option.bind_eq_bind, Option.pure_def]
                cases hp1 : p1.eval p s.env <;> cases hp2 : p2.eval p s.env <;>
                  simp [Algebra.fr_add_comm]
              rw [← hde, hres]
              simpa using h2'.trans hcomm
  | var _ | const _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
  | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ => rfl

private theorem rwSafe_eval_pre (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {imp : Implies}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (himp : Implies.Valid p env imp)
    (rs : List Var) (e : Expr) :
    (rwSafe D f imp rs e).eval p env = e.eval p env := by
  simp only [rwSafe]
  split
  · exact rwExpr_eval p hd hf himp e
  · rfl

private theorem rwSafe_eval_post (p : Prims) {D : Defs} {env env' : Env} {f : Bounds.UB} {imp : Implies}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (himp : Implies.Valid p env imp)
    {rs : List Var} (hag : ∀ u, u ∉ rs → env' u = env u) (e : Expr) :
    (rwSafe D f imp rs e).eval p env' = e.eval p env' := by
  simp only [rwSafe]
  split
  · next hc =>
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
    have h1 : (rwExpr D f imp e).eval p env' = (rwExpr D f imp e).eval p env :=
      Expr.eval_congr_vars p (rwExpr D f imp e) (fun u hu => hag u (by simpa using hc.2 u hu))
    have h2 : e.eval p env' = e.eval p env :=
      Expr.eval_congr_vars p e (fun u hu => hag u (by simpa using hc.1 u hu))
    rw [h1, h2, rwExpr_eval p hd hf himp e]
  · rfl

private theorem rwSafe_const (D : Defs) (f : Bounds.UB) (imp : Implies) (rs : List Var) (k : Int) :
    rwSafe D f imp rs (.const k) = .const k := rfl

private theorem mapM_eval_congr {p : Prims} {env : Env} {φ : Expr → Expr}
    (hφ : ∀ e, (φ e).eval p env = e.eval p env) :
    ∀ xs : List Expr, (xs.map φ).mapM (Expr.eval p env) = xs.mapM (Expr.eval p env)
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, List.mapM_cons, hφ x, mapM_eval_congr hφ xs]

private theorem list_mapM_id {α β : Type} (f : α → β) :
    ∀ xs : List α, Id.run (xs.mapM (m := Id) fun a => pure (f a)) = xs.map f
  | [] => rfl
  | x :: xs => by
      have ih := list_mapM_id f xs
      simp only [List.mapM_cons, Id.run, pure, bind] at ih ⊢
      exact congrArg (f x :: ·) ih

private theorem aligned_map_id (φ : Expr → Expr) (v : Impact.Aligned Expr) :
    Id.run (v.mapM (m := Id) fun e => pure (φ e)) = { align := v.align, vals := v.vals.map φ } := by
  simp only [Impact.Aligned.mapM, Id.run, pure, bind]
  exact congrArg (fun vs => ({ align := v.align, vals := vs } : Impact.Aligned Expr)) (list_mapM_id φ v.vals)

private theorem aligned_mapM_eval_congr {p : Prims} {env : Env} {φ : Expr → Expr}
    (hφ : ∀ e, (φ e).eval p env = e.eval p env) (v : Impact.Aligned Expr) :
    (Id.run (v.mapM (m := Id) (fun e => pure (φ e)))).mapM (Expr.eval p env) = v.mapM (Expr.eval p env) := by
  rw [aligned_map_id]
  simp only [Impact.Aligned.mapM, mapM_eval_congr hφ v.vals]

private theorem evalList_append (p : Prims) (env : Env) :
    ∀ xs ys : List Expr,
      Expr.evalList p env (xs ++ ys) =
        (Expr.evalList p env xs).bind fun a => (Expr.evalList p env ys).map (a ++ ·)
  | [], ys => by simp [Expr.evalList]
  | x :: xs, ys => by
      simp only [List.cons_append, Expr.evalList, Option.bind_eq_bind]
      cases x.eval p env with
      | none => simp
      | some vx =>
          simp only [Option.bind_some, evalList_append p env xs ys]
          cases Expr.evalList p env xs with
          | none => simp
          | some vs => cases Expr.evalList p env ys <;> simp

private theorem evalList_map_congr {p : Prims} {env : Env} {φ : Expr → Expr}
    (hφ : ∀ e, (φ e).eval p env = e.eval p env) :
    ∀ xs : List Expr, Expr.evalList p env (xs.map φ) = Expr.evalList p env xs
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, Expr.evalList, hφ x, evalList_map_congr hφ xs]

mutual
private theorem stateLit_mapM_eval_congr {p : Prims} {env : Env} {φ : Expr → Expr}
    (hφ : ∀ e, (φ e).eval p env = e.eval p env) :
    ∀ v : Impact.StateLit Expr,
      (Id.run (v.mapM (m := Id) (fun e => pure (φ e)))).mapM (Expr.eval p env) = v.mapM (Expr.eval p env)
  | .null => rfl
  | .emptyMap => rfl
  | .emptyMerkleTree _ => rfl
  | .cell a => by
      change (Impact.StateLit.cell (Id.run (a.mapM (m := Id) fun e => pure (φ e)))).mapM (Expr.eval p env) = _
      simp only [Impact.StateLit.mapM, aligned_mapM_eval_congr hφ a]
  | .array es => by
      change (Impact.StateLit.array (Id.run (Impact.StateLit.mapMList (m := Id) (fun e => pure (φ e)) es))).mapM
          (Expr.eval p env) = _
      simp only [Impact.StateLit.mapM, stateLitList_mapM_eval_congr hφ es]

private theorem stateLitList_mapM_eval_congr {p : Prims} {env : Env} {φ : Expr → Expr}
    (hφ : ∀ e, (φ e).eval p env = e.eval p env) :
    ∀ vs : List (Impact.StateLit Expr),
      Impact.StateLit.mapMList (Expr.eval p env)
          (Id.run (Impact.StateLit.mapMList (m := Id) (fun e => pure (φ e)) vs)) =
        Impact.StateLit.mapMList (Expr.eval p env) vs
  | [] => rfl
  | v :: vs => by
      change Impact.StateLit.mapMList (Expr.eval p env)
          (Id.run (v.mapM (m := Id) fun e => pure (φ e)) ::
            Id.run (Impact.StateLit.mapMList (m := Id) (fun e => pure (φ e)) vs)) = _
      simp only [Impact.StateLit.mapMList, stateLit_mapM_eval_congr hφ v,
        stateLitList_mapM_eval_congr hφ vs]
end

private theorem aligned_encode_eval {p : Prims} {env : Env} {φ : Expr → Expr}
    (hφ : ∀ e, (φ e).eval p env = e.eval p env) (v : Impact.Aligned Expr) :
    Expr.evalList p env ((Id.run (v.mapM (m := Id) (fun e => pure (φ e)))).encode Expr.const) =
      Expr.evalList p env (v.encode Expr.const) := by
  rw [aligned_map_id]
  simp only [Impact.Aligned.encode]
  rw [evalList_append, evalList_append, evalList_map_congr hφ]

private theorem stateLitList_map_len {φ : Expr → Expr} :
    ∀ es : List (Impact.StateLit Expr),
      (Id.run (Impact.StateLit.mapMList (m := Id) (fun e => pure (φ e)) es)).length = es.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (stateLitList_map_len rest)

mutual
private theorem stateLit_encode_eval {p : Prims} {env : Env} {φ : Expr → Expr}
    (hφ : ∀ e, (φ e).eval p env = e.eval p env) :
    ∀ v : Impact.StateLit Expr,
      Expr.evalList p env ((Id.run (v.mapM (m := Id) (fun e => pure (φ e)))).encode Expr.const) =
        Expr.evalList p env (v.encode Expr.const)
  | .null => rfl
  | .emptyMap => rfl
  | .emptyMerkleTree _ => rfl
  | .cell a => by
      change Expr.evalList p env
          ((Impact.StateLit.cell (Id.run (a.mapM (m := Id) fun e => pure (φ e)))).encode Expr.const) = _
      simp only [Impact.StateLit.encode, Expr.evalList]
      rw [aligned_encode_eval hφ a]
  | .array es => by
      change Expr.evalList p env
          ((Impact.StateLit.array (Id.run (Impact.StateLit.mapMList (m := Id) (fun e => pure (φ e)) es))).encode
            Expr.const) = _
      simp only [Impact.StateLit.encode, stateLitList_map_len, Expr.evalList, Option.bind_eq_bind]
      rw [stateLitList_encode_eval hφ es]

private theorem stateLitList_encode_eval {p : Prims} {env : Env} {φ : Expr → Expr}
    (hφ : ∀ e, (φ e).eval p env = e.eval p env) :
    ∀ vs : List (Impact.StateLit Expr),
      Expr.evalList p env (Impact.StateLit.encodeList Expr.const
          (Id.run (Impact.StateLit.mapMList (m := Id) (fun e => pure (φ e)) vs))) =
        Expr.evalList p env (Impact.StateLit.encodeList Expr.const vs)
  | [] => rfl
  | v :: vs => by
      change Expr.evalList p env (Impact.StateLit.encodeList Expr.const
          (Id.run (v.mapM (m := Id) fun e => pure (φ e)) ::
            Id.run (Impact.StateLit.mapMList (m := Id) (fun e => pure (φ e)) vs))) = _
      simp only [Impact.StateLit.encodeList]
      rw [evalList_append, evalList_append, stateLit_encode_eval hφ v,
        stateLitList_encode_eval hφ vs]
end

private theorem op_map_mapM_eval {p : Prims} {env : Env} {φ : Expr → Expr}
    (hφ : ∀ e, (φ e).eval p env = e.eval p env) (op : Impact.Op Expr) :
    (op.map φ).mapM (Expr.eval p env) = op.mapM (Expr.eval p env) := by
  cases op with
  | lt | eq | type | size | and | or | neg | log | root | pop
  | add | sub | member | ckpt | pushNull _ | rem _ | dup _ | swap _
  | ins _ _ | branch _ | jmp _ | concat _ | concatCached _ => rfl
  | popeq c a r =>
      change (Impact.Op.popeq c a (Id.run (r.mapM (m := Id) fun e => pure (φ e)))).mapM (Expr.eval p env) = _
      rw [list_mapM_id]
      simp only [Impact.Op.mapM, mapM_eval_congr hφ r]
  | addi i =>
      change (Impact.Op.addi (φ i)).mapM (Expr.eval p env) = _
      simp only [Impact.Op.mapM, hφ i]
  | subi i =>
      change (Impact.Op.subi (φ i)).mapM (Expr.eval p env) = _
      simp only [Impact.Op.mapM, hφ i]
  | push s v =>
      change (Impact.Op.push s (Id.run (v.mapM (m := Id) fun e => pure (φ e)))).mapM (Expr.eval p env) = _
      simp only [Impact.Op.mapM, aligned_mapM_eval_congr hφ v]
  | idx c pp path =>
      change (Impact.Op.idx c pp (Id.run (path.mapM (m := Id) fun a =>
        pure (Id.run (a.mapM (m := Id) fun e => pure (φ e)))))).mapM (Expr.eval p env) = _
      rw [list_mapM_id]
      have hl : (path.map fun a => Id.run (a.mapM (m := Id) fun e => pure (φ e))).mapM
          (Impact.Aligned.mapM (Expr.eval p env)) = path.mapM (Impact.Aligned.mapM (Expr.eval p env)) := by
        induction path with
        | nil => rfl
        | cons a rest ih => simp only [List.map_cons, List.mapM_cons, aligned_mapM_eval_congr hφ a, ih]
      simp only [Impact.Op.mapM]
      rw [hl]
  | pushState s v =>
      change (Impact.Op.pushState s (Id.run (v.mapM (m := Id) fun e => pure (φ e)))).mapM (Expr.eval p env) = _
      simp only [Impact.Op.mapM, stateLit_mapM_eval_congr hφ v]
  | idxStack pre =>
      change (Impact.Op.idxStack (Id.run (pre.mapM (m := Id) fun a =>
        pure (Id.run (a.mapM (m := Id) fun e => pure (φ e)))))).mapM (Expr.eval p env) = _
      rw [list_mapM_id]
      have hl : (pre.map fun a => Id.run (a.mapM (m := Id) fun e => pure (φ e))).mapM
          (Impact.Aligned.mapM (Expr.eval p env)) = pre.mapM (Impact.Aligned.mapM (Expr.eval p env)) := by
        induction pre with
        | nil => rfl
        | cons a rest ih => simp only [List.map_cons, List.mapM_cons, aligned_mapM_eval_congr hφ a, ih]
      simp only [Impact.Op.mapM]
      rw [hl]

private theorem op_map_encode_eval {p : Prims} {env : Env} {φ : Expr → Expr}
    (hφ : ∀ e, (φ e).eval p env = e.eval p env) (op : Impact.Op Expr) :
    Expr.evalList p env ((op.map φ).encode Expr.const) = Expr.evalList p env (op.encode Expr.const) := by
  cases op with
  | lt | eq | type | size | and | or | neg | log | root | pop
  | add | sub | member | ckpt | pushNull _ | rem _ | dup _ | swap _
  | ins _ _ | branch _ | jmp _ | concat _ | concatCached _ => rfl
  | popeq c a r =>
      change Expr.evalList p env ((Impact.Op.popeq c a (Id.run (r.mapM (m := Id) fun e => pure (φ e)))).encode Expr.const) = _
      rw [list_mapM_id]
      simp only [Impact.Op.encode]
      rw [evalList_append, evalList_append, evalList_map_congr hφ r]
  | addi i =>
      change Expr.evalList p env ((Impact.Op.addi (φ i)).encode Expr.const) = _
      simp only [Impact.Op.encode, Expr.evalList, hφ i]
  | subi i =>
      change Expr.evalList p env ((Impact.Op.subi (φ i)).encode Expr.const) = _
      simp only [Impact.Op.encode, Expr.evalList, hφ i]
  | push s v =>
      change Expr.evalList p env ((Impact.Op.push s (Id.run (v.mapM (m := Id) fun e => pure (φ e)))).encode Expr.const) = _
      simp only [Impact.Op.encode, Expr.evalList, Option.bind_eq_bind]
      rw [aligned_encode_eval hφ v]
  | idx c pp path =>
      change Expr.evalList p env ((Impact.Op.idx c pp (Id.run (path.mapM (m := Id) fun a =>
        pure (Id.run (a.mapM (m := Id) fun e => pure (φ e)))))).encode Expr.const) = _
      rw [list_mapM_id]
      simp only [Impact.Op.encode, List.length_map]
      have hl : Expr.evalList p env ((path.map fun a =>
          Id.run (a.mapM (m := Id) (fun e => pure (φ e)))).flatMap (Impact.Aligned.encode Expr.const)) =
          Expr.evalList p env (path.flatMap (Impact.Aligned.encode Expr.const)) := by
        induction path with
        | nil => rfl
        | cons a rest ih =>
            simp only [List.map_cons, List.flatMap_cons]
            rw [evalList_append, evalList_append, aligned_encode_eval hφ a, ih]
      simp only [Expr.evalList]
      rw [hl]
  | pushState s v =>
      change Expr.evalList p env ((Impact.Op.pushState s (Id.run (v.mapM (m := Id) fun e => pure (φ e)))).encode Expr.const) = _
      simp only [Impact.Op.encode, Expr.evalList, Option.bind_eq_bind]
      rw [stateLit_encode_eval hφ v]
  | idxStack pre =>
      change Expr.evalList p env ((Impact.Op.idxStack (Id.run (pre.mapM (m := Id) fun a =>
        pure (Id.run (a.mapM (m := Id) fun e => pure (φ e)))))).encode Expr.const) = _
      rw [list_mapM_id]
      simp only [Impact.Op.encode, List.length_map]
      have hl : Expr.evalList p env (((pre.map fun a =>
          Id.run (a.mapM (m := Id) (fun e => pure (φ e)))).flatMap (Impact.Aligned.encode Expr.const)) ++ [Expr.const (-1)]) =
          Expr.evalList p env ((pre.flatMap (Impact.Aligned.encode Expr.const)) ++ [Expr.const (-1)]) := by
        rw [evalList_append, evalList_append]
        have hpre : Expr.evalList p env ((pre.map fun a =>
            Id.run (a.mapM (m := Id) (fun e => pure (φ e)))).flatMap (Impact.Aligned.encode Expr.const)) =
            Expr.evalList p env (pre.flatMap (Impact.Aligned.encode Expr.const)) := by
          induction pre with
          | nil => rfl
          | cons a rest ih =>
              simp only [List.map_cons, List.flatMap_cons]
              rw [evalList_append, evalList_append, aligned_encode_eval hφ a, ih]
        rw [hpre]
      simp only [List.cons_append, Expr.evalList, hl]

private theorem rwOp_mapM_eval (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {imp : Implies}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (himp : Implies.Valid p env imp)
    (rs : List Var) (op : Impact.Op Expr) :
    (rwOp D f imp rs op).mapM (Expr.eval p env) = op.mapM (Expr.eval p env) := by
  cases op with
  | popeq _ _ _ => rfl
  | _ => exact op_map_mapM_eval (rwSafe_eval_pre p hd hf himp rs) _

private theorem rwOp_encode_eval (p : Prims) {D : Defs} {env env' : Env} {f : Bounds.UB} {imp : Implies}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (himp : Implies.Valid p env imp)
    {rs : List Var} (hag : ∀ u, u ∉ rs → env' u = env u) (op : Impact.Op Expr) :
    Expr.evalList p env' ((rwOp D f imp rs op).encode Expr.const) = Expr.evalList p env' (op.encode Expr.const) := by
  cases op with
  | popeq _ _ _ => rfl
  | _ => exact op_map_encode_eval (rwSafe_eval_post p hd hf himp hag) _

private theorem rwOp_request (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB} {imp : Implies}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (himp : Implies.Valid p env imp)
    (rs : List Var) :
    ∀ ops : List (Impact.Op Expr), Exec.request p env (ops.map (rwOp D f imp rs)) = Exec.request p env ops
  | [] => rfl
  | op :: ops => by
      simp only [List.map_cons, Exec.request, Option.bind_eq_bind,
        rwOp_mapM_eval p hd hf himp rs op, rwOp_request p hd hf himp rs ops]

private theorem rwOp_ledgerGroups (p : Prims) {D : Defs} {env env' : Env} {f : Bounds.UB} {imp : Implies}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (himp : Implies.Valid p env imp)
    {rs : List Var} (hag : ∀ u, u ∉ rs → env' u = env u) (act : Bool) :
    ∀ ops : List (Impact.Op Expr),
      ledgerGroups p env' act (ops.map (rwOp D f imp rs)) = ledgerGroups p env' act ops
  | [] => rfl
  | op :: ops => by
      simp only [List.map_cons, ledgerGroups, Option.bind_eq_bind,
        rwOp_encode_eval p hd hf himp hag op, rwOp_ledgerGroups p hd hf himp hag act ops]

private theorem readAll_keeps_vars {act : Bool} :
    ∀ {outs : List (Var × Option Range)} {env : Env} {stream : List Fr} {env' : Env} {stream' : List Fr},
      readAll act env outs stream = some (env', stream') →
      ∀ u, u ∉ outs.map Prod.fst → env' u = env u
  | [], env, _, _, _, h, u, _ => by cases h; rfl
  | (v, rng) :: rest, env, stream, env', stream', h, u, hu => by
      simp only [List.map_cons, List.mem_cons, not_or] at hu
      simp only [readAll] at h
      cases act with
      | false =>
          simp only [Zkir.readOne, Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.bind_some] at h
          cases rng with
          | none =>
              have ih := readAll_keeps_vars h u hu.2
              rw [ih]; simp [Env.set, hu.1]
          | some r =>
              by_cases hr : r.holds 0
              · simp only [hr, ite_true] at h
                have ih := readAll_keeps_vars h u hu.2
                rw [ih]; simp [Env.set, hu.1]
              · simp [hr] at h
      | true =>
          cases stream with
          | nil => cases h
          | cons x xs =>
              simp only [Zkir.readOne, ite_true, Option.bind_eq_bind, Option.bind_some] at h
              cases rng with
              | none =>
                  have ih := readAll_keeps_vars h u hu.2
                  rw [ih]; simp [Env.set, hu.1]
              | some r =>
                  by_cases hr : r.holds x
                  · simp only [hr, ite_true] at h
                    have ih := readAll_keeps_vars h u hu.2
                    rw [ih]; simp [Env.set, hu.1]
                  · simp [hr] at h

private theorem assign_keeps_vars :
    ∀ {outs : List (Var × Option Range)} {env : Env} {vals : List Fr} {env' : Env},
      Exec.assign env outs vals = some env' →
      ∀ u, u ∉ outs.map Prod.fst → env' u = env u
  | [], env, [], _, h, u, _ => by cases h; rfl
  | [], _, _ :: _, _, h, _, _ => by cases h
  | _ :: _, _, [], _, h, _, _ => by cases h
  | (v, rng) :: rest, env, x :: xs, env', h, u, hu => by
      simp only [List.map_cons, List.mem_cons, not_or] at hu
      simp only [Exec.assign] at h
      cases rng with
      | none =>
          have ih := assign_keeps_vars h u hu.2
          rw [ih]; simp [Env.set, hu.1]
      | some r =>
          by_cases hr : r.holds x
          · simp only [hr, ite_true] at h
            have ih := assign_keeps_vars h u hu.2
            rw [ih]; simp [Env.set, hu.1]
          · simp [hr] at h

private theorem impliedZeroAux_eval (p : Prims) {D : Defs} {env : Env} {imp : Implies}
    (hd : Defs.Valid p D env) (himp : Implies.Valid p env imp) {g : Expr} (hg1 : g.eval p env = some 1) :
    ∀ (fuel : Nat) (e : Expr) {v : Fr},
      impliedZeroAux fuel D imp g e = true → e.eval p env = some v → v = 0
  | 0, _, _, hi, _ => by simp [impliedZeroAux] at hi
  | fuel + 1, .const k, v, hi, hev => by
      simp only [impliedZeroAux, beq_iff_eq] at hi
      simp only [Expr.eval_const, Option.some.injEq] at hev
      exact hev ▸ hi
  | fuel + 1, .add a b, v, hi, hev => by
      simp only [impliedZeroAux, Bool.or_eq_true] at hi
      simp only [Expr.eval_add, Option.bind_eq_bind, Option.pure_def] at hev
      cases ha : a.eval p env with
      | none => simp [ha] at hev
      | some va =>
          cases hb : b.eval p env with
          | none => simp [ha, hb] at hev
          | some vb =>
              simp only [ha, hb, Option.bind_some, Option.some.injEq] at hev
              have checkPair : ∀ {p1 p2 : Expr} {vp1 vp2 : Fr},
                  p1.eval p env = some vp1 → p2.eval p env = some vp2 →
                  (match matchNegPair D p1 p2 with
                   | some (x, y) => x == y || hasImply imp g x y
                   | none => false) = true →
                  vp1 + vp2 = 0 := by
                intro p1 p2 vp1 vp2 hp1 hp2 hmp
                cases hm : matchNegPair D p1 p2 with
                | none => rw [hm] at hmp; simp at hmp
                | some xy =>
                    obtain ⟨x, y⟩ := xy
                    rw [hm] at hmp
                    obtain ⟨rfl, hnb⟩ := matchNegPair_eval p hd hm
                    rcases hnb with ⟨hnb_none, _⟩ | ⟨vy, hy, hnb_some⟩
                    · rw [hp2] at hnb_none; cases hnb_none
                    · have hvy : vp2 = -vy := by rw [hp2] at hnb_some; exact Option.some.inj hnb_some
                      have hxy : vp1 = vy := by
                        rcases Bool.or_eq_true _ _ |>.mp hmp with heq | hi'
                        · have h1 : x.eval p env = some vy := by rw [beq_iff_eq.mp heq]; exact hy
                          exact Option.some.inj (hp1.symm.trans h1)
                        · obtain ⟨v', hx', hy'⟩ := hasImply_spec hi' himp hg1
                          have h1 : vp1 = v' := Option.some.inj (hp1.symm.trans hx')
                          have h2 : vy = v' := Option.some.inj (hy.symm.trans hy')
                          rw [h1, h2]
                      rw [hxy, hvy, Algebra.fr_add_neg]
              rcases hi with h1 | h2
              · exact hev ▸ checkPair ha hb h1
              · rw [← hev, Algebra.fr_add_comm]; exact checkPair hb ha h2
  | fuel + 1, .mul a b, v, hi, hev => by
      simp only [impliedZeroAux, Bool.or_eq_true] at hi
      simp only [Expr.eval_mul, Option.bind_eq_bind, Option.pure_def] at hev
      cases ha : a.eval p env with
      | none => simp [ha] at hev
      | some va =>
          cases hb : b.eval p env with
          | none => simp [ha, hb] at hev
          | some vb =>
              simp only [ha, hb, Option.bind_some, Option.some.injEq] at hev
              rcases hi with ha' | hb'
              · rw [← hev, impliedZeroAux_eval p hd himp hg1 fuel a ha' ha, Fr.zero_mul]
              · rw [← hev, impliedZeroAux_eval p hd himp hg1 fuel b hb' hb, Fr.mul_zero]
  | fuel + 1, .var u, v, hi, hev => by
      simp only [impliedZeroAux] at hi
      have hres := Defs.resolve_eval hd (.var u)
      cases hr : D.resolve (.var u) with
      | var _ => rw [hr] at hi; simp at hi
      | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
      | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
          rw [hr] at hi hres
          exact impliedZeroAux_eval p hd himp hg1 fuel _ hi (hres.trans hev)
  | _ + 1, .neg _, _, hi, _ | _ + 1, .lt _ _ _, _, hi, _ | _ + 1, .eq _ _, _, hi, _
  | _ + 1, .select _ _ _, _, hi, _ | _ + 1, .hash _, _, hi, _ | _ + 1, .phash _ _ _, _, hi, _
  | _ + 1, .divmod _ _ _, _, hi, _ | _ + 1, .disclose _, _, hi, _ | _ + 1, .invalid _, _, hi, _ => by
      simp [impliedZeroAux] at hi

private theorem impliedZeroNegAux_eval (p : Prims) {D : Defs} {env : Env} {imp : Implies}
    (hd : Defs.Valid p D env) (himp : Implies.Valid p env imp) {g : Expr} (hg0 : g.eval p env = some 0) :
    ∀ (fuel : Nat) (e : Expr) {v : Fr},
      impliedZeroNegAux fuel D imp g e = true → e.eval p env = some v → v = 0
  | 0, _, _, hi, _ => by simp [impliedZeroNegAux] at hi
  | fuel + 1, .const k, v, hi, hev => by
      simp only [impliedZeroNegAux, beq_iff_eq] at hi
      simp only [Expr.eval_const, Option.some.injEq] at hev
      exact hev ▸ hi
  | fuel + 1, .add a b, v, hi, hev => by
      simp only [impliedZeroNegAux, Bool.or_eq_true] at hi
      simp only [Expr.eval_add, Option.bind_eq_bind, Option.pure_def] at hev
      cases ha : a.eval p env with
      | none => simp [ha] at hev
      | some va =>
          cases hb : b.eval p env with
          | none => simp [ha, hb] at hev
          | some vb =>
              simp only [ha, hb, Option.bind_some, Option.some.injEq] at hev
              have checkPair : ∀ {p1 p2 : Expr} {vp1 vp2 : Fr},
                  p1.eval p env = some vp1 → p2.eval p env = some vp2 →
                  (match matchNegPair D p1 p2 with
                   | some (x, y) => x == y || hasImplyNeg D imp g x y
                   | none => false) = true →
                  vp1 + vp2 = 0 := by
                intro p1 p2 vp1 vp2 hp1 hp2 hmp
                cases hm : matchNegPair D p1 p2 with
                | none => rw [hm] at hmp; simp at hmp
                | some xy =>
                    obtain ⟨x, y⟩ := xy
                    rw [hm] at hmp
                    obtain ⟨rfl, hnb⟩ := matchNegPair_eval p hd hm
                    rcases hnb with ⟨hnb_none, _⟩ | ⟨vy, hy, hnb_some⟩
                    · rw [hp2] at hnb_none; cases hnb_none
                    · have hvy : vp2 = -vy := by rw [hp2] at hnb_some; exact Option.some.inj hnb_some
                      have hxy : vp1 = vy := by
                        rcases Bool.or_eq_true _ _ |>.mp hmp with heq | hi'
                        · have h1 : x.eval p env = some vy := by rw [beq_iff_eq.mp heq]; exact hy
                          exact Option.some.inj (hp1.symm.trans h1)
                        · obtain ⟨v', hx', hy'⟩ := hasImplyNeg_spec hd himp hi' hg0
                          have h1 : vp1 = v' := Option.some.inj (hp1.symm.trans hx')
                          have h2 : vy = v' := Option.some.inj (hy.symm.trans hy')
                          rw [h1, h2]
                      rw [hxy, hvy, Algebra.fr_add_neg]
              rcases hi with h1 | h2
              · exact hev ▸ checkPair ha hb h1
              · rw [← hev, Algebra.fr_add_comm]; exact checkPair hb ha h2
  | fuel + 1, .mul a b, v, hi, hev => by
      simp only [impliedZeroNegAux, Bool.or_eq_true] at hi
      simp only [Expr.eval_mul, Option.bind_eq_bind, Option.pure_def] at hev
      cases ha : a.eval p env with
      | none => simp [ha] at hev
      | some va =>
          cases hb : b.eval p env with
          | none => simp [ha, hb] at hev
          | some vb =>
              simp only [ha, hb, Option.bind_some, Option.some.injEq] at hev
              rcases hi with ha' | hb'
              · rw [← hev, impliedZeroNegAux_eval p hd himp hg0 fuel a ha' ha, Fr.zero_mul]
              · rw [← hev, impliedZeroNegAux_eval p hd himp hg0 fuel b hb' hb, Fr.mul_zero]
  | fuel + 1, .var u, v, hi, hev => by
      simp only [impliedZeroNegAux] at hi
      have hres := Defs.resolve_eval hd (.var u)
      cases hr : D.resolve (.var u) with
      | var _ => rw [hr] at hi; simp at hi
      | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
      | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
          rw [hr] at hi hres
          exact impliedZeroNegAux_eval p hd himp hg0 fuel _ hi (hres.trans hev)
  | _ + 1, .neg _, _, hi, _ | _ + 1, .lt _ _ _, _, hi, _ | _ + 1, .eq _ _, _, hi, _
  | _ + 1, .select _ _ _, _, hi, _ | _ + 1, .hash _, _, hi, _ | _ + 1, .phash _ _ _, _, hi, _
  | _ + 1, .divmod _ _ _, _, hi, _ | _ + 1, .disclose _, _, hi, _ | _ + 1, .invalid _, _, hi, _ => by
      simp [impliedZeroNegAux] at hi

private theorem eval_add_neg_self (p : Prims) (env : Env) (t : Expr) {w : Fr}
    (h : t.eval p env = some w) : (Expr.add t (.neg t)).eval p env = some 0 := by
  rw [Expr.eval_add, Expr.eval_neg, h]; simp [Algebra.fr_add_neg]

private theorem eval_neg_add_self (p : Prims) (env : Env) (t : Expr) {w : Fr}
    (h : t.eval p env = some w) : (Expr.add (.neg t) t).eval p env = some 0 := by
  rw [Expr.eval_add, Expr.eval_neg, h]; simp [Algebra.fr_neg_add]

private theorem isTautZero_eval (p : Prims) {f : Bounds.UB} {env : Env}
    (hf : Bounds.Holds env f) {e : Expr} (ht : isTautZero f e = true) :
    e.eval p env = some 0 := by
  cases e with
  | const k =>
      simp only [isTautZero, beq_iff_eq] at ht
      change some (Fr.ofInt k) = some 0
      rw [ht]
  | add a b =>
      cases b with
      | neg b' =>
          simp only [isTautZero, Bool.and_eq_true, beq_iff_eq] at ht
          obtain ⟨rfl, htot⟩ := ht
          obtain ⟨v, hv⟩ := Bounds.totalB_eval p hf a htot
          exact eval_add_neg_self p env a hv
      | var _ | const _ | add _ _ | mul _ _ | lt _ _ _ | eq _ _ | select _ _ _
      | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
          cases a with
          | neg a' =>
              simp only [isTautZero, Bool.and_eq_true, beq_iff_eq] at ht
              obtain ⟨rfl, htot⟩ := ht
              obtain ⟨v, hv⟩ := Bounds.totalB_eval p hf _ htot
              exact eval_neg_add_self p env _ hv
          | _ => simp [isTautZero] at ht
  | var _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
  | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
      simp [isTautZero] at ht

private def optStmtList : Option Stmt → List Stmt
  | some s => [s]
  | none => []

private theorem rwZeroSel_eval (p : Prims) {D : Defs} {f : Bounds.UB} {imp : Implies} {env : Env}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (himp : Implies.Valid p env imp)
    (e1' : Expr) :
    (rwZeroSel D f imp e1').eval p env = e1'.eval p env := by
  cases e1' with
  | select g a b =>
      dsimp only [rwZeroSel]
      by_cases hgt : (Bounds.isBit f g && Bounds.totalB f g) = true
      · simp only [hgt, ite_true]
        obtain ⟨hbit, htotg⟩ := Bool.and_eq_true _ _ |>.mp hgt
        obtain ⟨vg, hvg⟩ := Bounds.totalB_eval p hf g htotg
        have hvb := Bounds.isBit_spec p hf hbit hvg
        by_cases hc1 : (isZeroExpr D a && Bounds.totalB f b && impliedZero D imp g b) = true
        · simp only [hc1, ite_true]
          simp only [Bool.and_eq_true] at hc1
          obtain ⟨⟨hza, htotb⟩, himpb⟩ := hc1
          have ha0 := isZeroExpr_eval p hd hza
          obtain ⟨vb, hvb_val⟩ := Bounds.totalB_eval p hf b htotb
          rcases hvb with rfl | rfl
          · simp [Expr.eval_select, hvg, ha0, hvb_val, asBool_zero]
          · have h0 := impliedZeroAux_eval p hd himp hvg 8 b himpb hvb_val
            simp [Expr.eval_select, hvg, ha0, hvb_val, h0, asBool_one]
        · simp only [hc1, Bool.false_eq_true, ite_false]
          by_cases hc2 : (isZeroExpr D b && Bounds.totalB f a && impliedZeroNeg D imp g a) = true
          · simp only [hc2, ite_true]
            simp only [Bool.and_eq_true] at hc2
            obtain ⟨⟨hzb, htota⟩, himpa⟩ := hc2
            have hb0 := isZeroExpr_eval p hd hzb
            obtain ⟨va, hva_val⟩ := Bounds.totalB_eval p hf a htota
            rcases hvb with rfl | rfl
            · have h0 := impliedZeroNegAux_eval p hd himp hvg 8 a himpa hva_val
              simp [Expr.eval_select, hvg, hb0, hva_val, h0, asBool_zero]
            · simp [Expr.eval_select, hvg, hb0, hva_val, asBool_one]
          · simp only [hc2, Bool.false_eq_true, ite_false]
      · simp only [hgt, Bool.false_eq_true, ite_false]
  | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _
  | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ => rfl

theorem stepStmt_exec (p : Prims) {D : Defs} {f : Bounds.UB} {imp : Implies} {s : RunState}
    (hd : Defs.Valid p D s.env) (hf : Bounds.Holds s.env f) (himp : Implies.Valid p s.env imp)
    (st : Stmt) :
    execAll p (optStmtList (stepStmt D f imp st).1) s = st.exec p s ∧
      ∀ s', st.exec p s = some s' →
        Defs.Valid p (stepStmt D f imp st).2.1 s'.env ∧
        Bounds.Holds s'.env (stepStmt D f imp st).2.2.1 ∧
        Implies.Valid p s'.env (stepStmt D f imp st).2.2.2 := by
  have himp_post : ∀ {s'}, st.exec p s = some s' →
      Implies.Valid p s'.env (extractFacts D st ++ forgetImplies st.binds imp) := by
    intro s' h x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact extractFacts_exec p hd st h x hx1
    · exact forgetImplies_valid (fun u hu => Stmt.exec_keeps st h u hu) himp x hx2
  have valid_post : ∀ (st' : Stmt) {s'}, st'.exec p s = st.exec p s → st.exec p s = some s' →
      Defs.Valid p (D.after st') s'.env := by
    intro st' s' heq hst
    exact Defs.valid_after (exec_stepOK p) hd (by rwa [heq])
  cases st with
  | bind v hint e =>
      dsimp only [stepStmt, optStmtList, Option.getD_some]
      have heq : (Stmt.bind v hint (rwExpr D f imp e)).exec p s = (Stmt.bind v hint e).exec p s := by
        simp [Stmt.exec, rwExpr_eval p hd hf himp]
      refine ⟨by simp only [execAll, Option.bind_eq_bind, heq]; cases Stmt.exec p s (.bind v hint e) <;> rfl,
        fun s' h => ⟨valid_post _ heq h, (Bounds.stmt_exec p hf _).2 s' h, himp_post h⟩⟩
  | assert cond msg =>
      dsimp only [stepStmt, optStmtList, Option.getD_some]
      have heq : (Stmt.assert (rwExpr D f imp cond) msg).exec p s = (Stmt.assert cond msg).exec p s := by
        simp [Stmt.exec, rwExpr_eval p hd hf himp]
      refine ⟨by simp only [execAll, Option.bind_eq_bind, heq]; cases Stmt.exec p s (.assert cond msg) <;> rfl,
        fun s' h => ⟨valid_post _ heq h, (Bounds.stmt_exec p hf _).2 s' h, himp_post h⟩⟩
  | constrain e r =>
      cases r with
      | zero =>
          let e2 := rwZeroSel D f imp (rwDoubleGuarded D f (rwExpr D f imp e))
          have heq1 : (Stmt.constrain (rwDoubleGuarded D f (rwExpr D f imp e)) .zero).exec p s =
              (Stmt.constrain (rwExpr D f imp e) .zero).exec p s :=
            rwDoubleGuarded_constrain p hd hf (rwExpr D f imp e)
          have heq2 : (Stmt.constrain (rwExpr D f imp e) .zero).exec p s =
              (Stmt.constrain e .zero).exec p s := by
            simp [Stmt.exec, rwExpr_eval p hd hf himp]
          have heq_sel : e2.eval p s.env = (rwDoubleGuarded D f (rwExpr D f imp e)).eval p s.env :=
            rwZeroSel_eval p hd hf himp _
          have heq3 : (Stmt.constrain e2 .zero).exec p s = (Stmt.constrain e .zero).exec p s := by
            rw [← heq2, ← heq1]
            simp [Stmt.exec, heq_sel]
          dsimp only [stepStmt]
          change execAll p (optStmtList (if isTautZero f e2 then none else some (.constrain e2 .zero))) s =
              (Stmt.constrain e .zero).exec p s ∧
            ∀ s', (Stmt.constrain e .zero).exec p s = some s' →
              Defs.Valid p (D.after ((if isTautZero f e2 then none else some (.constrain e2 .zero)).getD (.constrain e .zero))) s'.env ∧
              Bounds.Holds s'.env (Bounds.stmt f (.constrain e .zero)).2 ∧
              Implies.Valid p s'.env (extractFacts D (.constrain e .zero) ++ forgetImplies (Stmt.constrain e .zero).binds imp)
          by_cases ht : isTautZero f e2 = true
          · simp only [ht, ite_true, optStmtList, Option.getD_none, execAll]
            have hz0 : e2.eval p s.env = some 0 := isTautZero_eval p hf ht
            have he2_ok : (Stmt.constrain e2 .zero).exec p s = some s := by
              simp [Stmt.exec, hz0, Range.holds]
            have hst_ok : (Stmt.constrain e .zero).exec p s = some s := heq3.symm.trans he2_ok
            refine ⟨hst_ok.symm, fun s' h => ?_⟩
            rw [hst_ok] at h; cases h
            exact ⟨Defs.valid_after (exec_stepOK p) hd hst_ok, (Bounds.stmt_exec p hf _).2 s hst_ok, himp_post hst_ok⟩
          · simp only [ht, Bool.false_eq_true, ite_false, optStmtList, Option.getD_some, execAll,
              Option.bind_eq_bind]
            have hex1 : (Stmt.constrain e2 .zero).exec p s = (Stmt.constrain e .zero).exec p s := heq3
            refine ⟨?_, fun s' h => ⟨valid_post _ hex1 h, (Bounds.stmt_exec p hf _).2 s' h, himp_post h⟩⟩
            cases h2 : (Stmt.constrain e2 .zero).exec p s <;> rw [h2] at hex1 <;> simpa using hex1
      | bool =>
          dsimp only [stepStmt, optStmtList, Option.getD_some]
          have heq : (Stmt.constrain (rwExpr D f imp e) .bool).exec p s = (Stmt.constrain e .bool).exec p s := by
            simp [Stmt.exec, rwExpr_eval p hd hf himp]
          refine ⟨by simp [execAll, heq], fun s' h =>
            ⟨valid_post _ heq h, (Bounds.stmt_exec p hf _).2 s' h, himp_post h⟩⟩
      | bits w =>
          dsimp only [stepStmt, optStmtList, Option.getD_some]
          have heq : (Stmt.constrain (rwExpr D f imp e) (.bits w)).exec p s =
              (Stmt.constrain e (.bits w)).exec p s := by
            simp [Stmt.exec, rwExpr_eval p hd hf himp]
          refine ⟨by simp [execAll, heq], fun s' h =>
            ⟨valid_post _ heq h, (Bounds.stmt_exec p hf _).2 s' h, himp_post h⟩⟩
      | below k w =>
          dsimp only [stepStmt, optStmtList, Option.getD_some]
          have heq : (Stmt.constrain (rwExpr D f imp e) (.below k w)).exec p s =
              (Stmt.constrain e (.below k w)).exec p s := by
            simp [Stmt.exec, rwExpr_eval p hd hf himp]
          refine ⟨by simp [execAll, heq], fun s' h =>
            ⟨valid_post _ heq h, (Bounds.stmt_exec p hf _).2 s' h, himp_post h⟩⟩
  | witness _ _ _ _ _ | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
      dsimp only [stepStmt, optStmtList, Option.getD_some]
      exact ⟨by simp [execAll], fun s' h =>
        ⟨Defs.valid_after (exec_stepOK p) hd h, (Bounds.stmt_exec p hf _).2 s' h, himp_post h⟩⟩
  | ledger g rs ops =>
      dsimp only [stepStmt, optStmtList, Option.getD_some]
      have hg : (rwExpr D f imp g).eval p s.env = g.eval p s.env := rwExpr_eval p hd hf himp g
      have hgrp : ∀ act env', (∀ u, u ∉ rs → env' u = s.env u) →
          ledgerGroups p env' act (if (IR.ledgerProblem rs (ops.map (rwOp D f imp rs))).isNone then
            ops.map (rwOp D f imp rs) else ops) = ledgerGroups p env' act ops := by
        intro act env' hag
        split
        · exact rwOp_ledgerGroups p hd hf himp hag act ops
        · rfl
      have heq : (Stmt.ledger (rwExpr D f imp g) rs
            (if (IR.ledgerProblem rs (ops.map (rwOp D f imp rs))).isNone then
              ops.map (rwOp D f imp rs) else ops)).exec p s =
          (Stmt.ledger g rs ops).exec p s := by
        simp only [Stmt.exec, Option.bind_eq_bind, hg]
        cases g.eval p s.env with
        | none => rfl
        | some gv =>
            simp only [Option.bind_some]
            have hemp : (ops.map (rwOp D f imp rs)).isEmpty = ops.isEmpty := List.isEmpty_map
            have hemp2 : (if (IR.ledgerProblem rs (ops.map (rwOp D f imp rs))).isNone then
                ops.map (rwOp D f imp rs) else ops).isEmpty = ops.isEmpty := by
              split <;> simp [hemp]
            simp only [hemp2]
            split
            · rfl
            · cases asBool gv with
              | none => rfl
              | some act =>
                  simp only [Option.bind_some]
                  cases hrd : readAll act s.env (rs.map fun v => (v, none)) s.pub with
                  | none => rfl
                  | some rp =>
                      simp only [Option.bind_some]
                      have hag : ∀ u, u ∉ rs → rp.1 u = s.env u := by
                        intro u hu
                        exact readAll_keeps_vars hrd u (by simpa using hu)
                      rw [hgrp act rp.1 hag]
      refine ⟨?_, fun s' h => ⟨valid_post _ heq h, (Bounds.stmt_exec p hf _).2 s' h, himp_post h⟩⟩
      simp only [execAll, Option.bind_eq_bind, heq]
      cases Stmt.exec p s (.ledger g rs ops) <;> rfl

theorem stepStmt_step {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {D : Defs} {f : Bounds.UB} {imp : Implies} {s : Exec.State ω σ}
    (hd : Defs.Valid p D s.env) (hf : Bounds.Holds s.env f) (himp : Implies.Valid p s.env imp)
    (st : Stmt) :
    Exec.steps p O (optStmtList (stepStmt D f imp st).1) s = Exec.step p O s st ∧
      ∀ s', Exec.step p O s st = some s' →
        Defs.Valid p (stepStmt D f imp st).2.1 s'.env ∧
        Bounds.Holds s'.env (stepStmt D f imp st).2.2.1 ∧
        Implies.Valid p s'.env (stepStmt D f imp st).2.2.2 := by
  have himp_post : ∀ {s'}, Exec.step p O s st = some s' →
      Implies.Valid p s'.env (extractFacts D st ++ forgetImplies st.binds imp) := by
    intro s' h x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · cases st with
      | assert cond msg =>
          have hl := Exec.step_local p O (by rfl : Exec.Stmt.isLocal (.assert cond msg) = true) (s := s)
          rw [hl] at h
          cases htx : (Stmt.assert cond msg).exec p s.toRun with
          | none => simp [htx] at h
          | some r =>
              simp only [htx, Option.map_some, Option.some.injEq] at h
              have henv : s'.env = r.env := by rw [← h]
              simpa [henv] using extractFacts_exec p hd (.assert cond msg) htx x hx1
      | constrain e r =>
          have hl := Exec.step_local p O (by rfl : Exec.Stmt.isLocal (.constrain e r) = true) (s := s)
          rw [hl] at h
          cases htx : (Stmt.constrain e r).exec p s.toRun with
          | none => simp [htx] at h
          | some r' =>
              simp only [htx, Option.map_some, Option.some.injEq] at h
              have henv : s'.env = r'.env := by rw [← h]
              simpa [henv] using extractFacts_exec p hd (.constrain e r) htx x hx1
      | bind _ _ _ | witness _ _ _ _ _ | ledger _ _ _ | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _
    | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ => simp [extractFacts] at hx1
    · exact forgetImplies_valid (fun u hu => Stmt.step_keeps st h u hu) himp x hx2
  have valid_post : ∀ (st' : Stmt) {s'}, Exec.step p O s st' = Exec.step p O s st →
      Exec.step p O s st = some s' → Defs.Valid p (D.after st') s'.env := by
    intro st' s' heq hst
    exact Defs.valid_after (step_stepOK p O) hd (by rwa [heq])
  cases st with
  | bind v hint e =>
      dsimp only [stepStmt, optStmtList, Option.getD_some]
      have hl1 : Exec.Stmt.isLocal (.bind v hint (rwExpr D f imp e)) = true := rfl
      have hl2 : Exec.Stmt.isLocal (.bind v hint e) = true := rfl
      have hex : (Stmt.bind v hint (rwExpr D f imp e)).exec p s.toRun =
          (Stmt.bind v hint e).exec p s.toRun := by
        have hx := (stepStmt_exec p (s := s.toRun) hd hf himp (.bind v hint e)).1
        simpa [stepStmt, optStmtList, execAll, Option.bind_eq_bind] using hx
      have heq : Exec.step p O s (.bind v hint (rwExpr D f imp e)) =
          Exec.step p O s (.bind v hint e) := by
        rw [Exec.step_local p O hl1, Exec.step_local p O hl2, hex]
      refine ⟨by simp [Exec.steps, Option.bind_eq_bind, heq], fun s' h =>
        ⟨valid_post _ heq h, (Bounds.stmt_step p O hf _).2 s' h, himp_post h⟩⟩
  | assert cond msg =>
      dsimp only [stepStmt, optStmtList, Option.getD_some]
      have hl1 : Exec.Stmt.isLocal (.assert (rwExpr D f imp cond) msg) = true := rfl
      have hl2 : Exec.Stmt.isLocal (.assert cond msg) = true := rfl
      have hex : (Stmt.assert (rwExpr D f imp cond) msg).exec p s.toRun =
          (Stmt.assert cond msg).exec p s.toRun := by
        have hx := (stepStmt_exec p (s := s.toRun) hd hf himp (.assert cond msg)).1
        simpa [stepStmt, optStmtList, execAll, Option.bind_eq_bind] using hx
      have heq : Exec.step p O s (.assert (rwExpr D f imp cond) msg) =
          Exec.step p O s (.assert cond msg) := by
        rw [Exec.step_local p O hl1, Exec.step_local p O hl2, hex]
      refine ⟨by simp [Exec.steps, Option.bind_eq_bind, heq], fun s' h =>
        ⟨valid_post _ heq h, (Bounds.stmt_step p O hf _).2 s' h, himp_post h⟩⟩
  | constrain e r =>
      have hl2 : Exec.Stmt.isLocal (.constrain e r) = true := rfl
      cases r with
      | zero =>
          let e2 := rwZeroSel D f imp (rwDoubleGuarded D f (rwExpr D f imp e))
          have hex1 : (Stmt.constrain (rwDoubleGuarded D f (rwExpr D f imp e)) .zero).exec p s.toRun =
              (Stmt.constrain (rwExpr D f imp e) .zero).exec p s.toRun :=
            rwDoubleGuarded_constrain p hd hf (rwExpr D f imp e)
          have hex2 : (Stmt.constrain (rwExpr D f imp e) .zero).exec p s.toRun =
              (Stmt.constrain e .zero).exec p s.toRun := by
            simp only [Stmt.exec]
            rw [show s.toRun.env = s.env from rfl, rwExpr_eval p hd hf himp]
          have heq_sel : e2.eval p s.env = (rwDoubleGuarded D f (rwExpr D f imp e)).eval p s.env :=
            rwZeroSel_eval p hd hf himp _
          have hex3 : (Stmt.constrain e2 .zero).exec p s.toRun =
              (Stmt.constrain e .zero).exec p s.toRun := by
            rw [← hex2, ← hex1]
            simp only [Stmt.exec]
            rw [show s.toRun.env = s.env from rfl, heq_sel]
          have heq : Exec.step p O s (.constrain e2 .zero) = Exec.step p O s (.constrain e .zero) := by
            have hl1 : Exec.Stmt.isLocal (.constrain e2 .zero) = true := rfl
            rw [Exec.step_local p O hl1, Exec.step_local p O hl2, hex3]
          dsimp only [stepStmt]
          change Exec.steps p O (optStmtList (if isTautZero f e2 then none else some (.constrain e2 .zero))) s =
              Exec.step p O s (.constrain e .zero) ∧
            ∀ s', Exec.step p O s (.constrain e .zero) = some s' →
              Defs.Valid p (D.after ((if isTautZero f e2 then none else some (.constrain e2 .zero)).getD (.constrain e .zero))) s'.env ∧
              Bounds.Holds s'.env (Bounds.stmt f (.constrain e .zero)).2 ∧
              Implies.Valid p s'.env (extractFacts D (.constrain e .zero) ++ forgetImplies (Stmt.constrain e .zero).binds imp)
          by_cases ht : isTautZero f e2 = true
          · simp only [ht, ite_true, optStmtList, Option.getD_none, Exec.steps]
            have hz0 : e2.eval p s.env = some 0 := isTautZero_eval p hf ht
            have hex_ok : (Stmt.constrain e2 .zero).exec p s.toRun = some s.toRun := by
              simp only [Stmt.exec]; rw [show s.toRun.env = s.env from rfl, hz0]; simp [Range.holds]
            have hst_ok : Exec.step p O s (.constrain e .zero) = some s := by
              rw [← heq, Exec.step_local p O (by rfl : Exec.Stmt.isLocal (.constrain e2 .zero) = true), hex_ok]
              rfl
            refine ⟨hst_ok.symm, fun s' h => ?_⟩
            rw [hst_ok] at h; cases h
            exact ⟨Defs.valid_after (step_stepOK p O) hd hst_ok, (Bounds.stmt_step p O hf _).2 s hst_ok, himp_post hst_ok⟩
          · simp only [ht, Bool.false_eq_true, ite_false, optStmtList, Option.getD_some]
            have hst_eq : Exec.steps p O [Stmt.constrain e2 .zero] s = Exec.step p O s (.constrain e .zero) := by
              simp only [Exec.steps, Option.bind_eq_bind, heq]
              cases Exec.step p O s (.constrain e .zero) <;> rfl
            refine ⟨hst_eq, fun s' h =>
              ⟨valid_post _ heq h, (Bounds.stmt_step p O hf _).2 s' h, himp_post h⟩⟩
      | bool =>
          dsimp only [stepStmt, optStmtList, Option.getD_some]
          have heq : Exec.step p O s (.constrain (rwExpr D f imp e) .bool) =
              Exec.step p O s (.constrain e .bool) := by
            rw [Exec.step_local p O (by rfl : Exec.Stmt.isLocal (.constrain (rwExpr D f imp e) .bool) = true),
                Exec.step_local p O hl2]
            congr 1; simp only [Stmt.exec]
            rw [show s.toRun.env = s.env from rfl, rwExpr_eval p hd hf himp]
          refine ⟨by simp only [Exec.steps, Option.bind_eq_bind, heq]; cases Exec.step p O s (.constrain e .bool) <;> rfl,
            fun s' h => ⟨valid_post _ heq h, (Bounds.stmt_step p O hf _).2 s' h, himp_post h⟩⟩
      | bits w =>
          dsimp only [stepStmt, optStmtList, Option.getD_some]
          have heq : Exec.step p O s (.constrain (rwExpr D f imp e) (.bits w)) =
              Exec.step p O s (.constrain e (.bits w)) := by
            rw [Exec.step_local p O (by rfl : Exec.Stmt.isLocal (.constrain (rwExpr D f imp e) (.bits w)) = true),
                Exec.step_local p O hl2]
            congr 1; simp only [Stmt.exec]
            rw [show s.toRun.env = s.env from rfl, rwExpr_eval p hd hf himp]
          refine ⟨by simp only [Exec.steps, Option.bind_eq_bind, heq]; cases Exec.step p O s (.constrain e (.bits w)) <;> rfl,
            fun s' h => ⟨valid_post _ heq h, (Bounds.stmt_step p O hf _).2 s' h, himp_post h⟩⟩
      | below k w =>
          dsimp only [stepStmt, optStmtList, Option.getD_some]
          have heq : Exec.step p O s (.constrain (rwExpr D f imp e) (.below k w)) =
              Exec.step p O s (.constrain e (.below k w)) := by
            rw [Exec.step_local p O (by rfl : Exec.Stmt.isLocal (.constrain (rwExpr D f imp e) (.below k w)) = true),
                Exec.step_local p O hl2]
            congr 1; simp only [Stmt.exec]
            rw [show s.toRun.env = s.env from rfl, rwExpr_eval p hd hf himp]
          refine ⟨by simp only [Exec.steps, Option.bind_eq_bind, heq]; cases Exec.step p O s (.constrain e (.below k w)) <;> rfl,
            fun s' h => ⟨valid_post _ heq h, (Bounds.stmt_step p O hf _).2 s' h, himp_post h⟩⟩
  | witness _ _ _ _ _ | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
      dsimp only [stepStmt, optStmtList, Option.getD_some]
      exact ⟨by simp [Exec.steps], fun s' h =>
        ⟨Defs.valid_after (step_stepOK p O) hd h, (Bounds.stmt_step p O hf _).2 s' h, himp_post h⟩⟩
  | ledger g rs ops =>
      dsimp only [stepStmt, optStmtList, Option.getD_some]
      have hg : (rwExpr D f imp g).eval p s.env = g.eval p s.env := rwExpr_eval p hd hf himp g
      have hreq : Exec.request p s.env (if (IR.ledgerProblem rs (ops.map (rwOp D f imp rs))).isNone then
          ops.map (rwOp D f imp rs) else ops) = Exec.request p s.env ops := by
        split
        · exact rwOp_request p hd hf himp rs ops
        · rfl
      have hgrp : ∀ act env', (∀ u, u ∉ rs → env' u = s.env u) →
          ledgerGroups p env' act (if (IR.ledgerProblem rs (ops.map (rwOp D f imp rs))).isNone then
            ops.map (rwOp D f imp rs) else ops) = ledgerGroups p env' act ops := by
        intro act env' hag
        split
        · exact rwOp_ledgerGroups p hd hf himp hag act ops
        · rfl
      have heq : Exec.step p O s (Stmt.ledger (rwExpr D f imp g) rs
            (if (IR.ledgerProblem rs (ops.map (rwOp D f imp rs))).isNone then
              ops.map (rwOp D f imp rs) else ops)) =
          Exec.step p O s (.ledger g rs ops) := by
        simp only [Exec.step, Option.bind_eq_bind, hg]
        cases g.eval p s.env with
        | none => rfl
        | some gv =>
            simp only [Option.bind_some]
            have hemp : (ops.map (rwOp D f imp rs)).isEmpty = ops.isEmpty := List.isEmpty_map
            have hemp2 : (if (IR.ledgerProblem rs (ops.map (rwOp D f imp rs))).isNone then
                ops.map (rwOp D f imp rs) else ops).isEmpty = ops.isEmpty := by
              split <;> simp [hemp]
            simp only [hemp2]
            split
            · rfl
            · cases asBool gv with
              | none => rfl
              | some act =>
                  cases act with
                  | false =>
                      simp only [Bool.false_eq_true, ite_false, Option.bind_some]
                      cases hass : Exec.assign s.env (rs.map fun v => (v, none)) (rs.map fun _ => 0) with
                      | none => rfl
                      | some env' =>
                          simp only [Option.bind_some]
                          have hag : ∀ u, u ∉ rs → env' u = s.env u := by
                            intro u hu
                            exact assign_keeps_vars hass u (by simpa using hu)
                          rw [hgrp false env' hag]
                  | true =>
                      simp only [ite_true, Option.bind_some, hreq]
                      cases Exec.request p s.env ops with
                      | none => rfl
                      | some req =>
                          simp only [Option.bind_some]
                          cases O.ledger req s.ledger with
                          | none => rfl
                          | some res =>
                              simp only [Option.bind_some]
                              cases hass : Exec.assign s.env (rs.map fun v => (v, none)) res.1 with
                              | none => rfl
                              | some env' =>
                                  simp only [Option.bind_some]
                                  have hag : ∀ u, u ∉ rs → env' u = s.env u := by
                                    intro u hu
                                    exact assign_keeps_vars hass u (by simpa using hu)
                                  rw [hgrp true env' hag]
      refine ⟨?_, fun s' h => ⟨valid_post _ heq h, (Bounds.stmt_step p O hf _).2 s' h, himp_post h⟩⟩
      simp only [Exec.steps, Option.bind_eq_bind, heq]
      cases Exec.step p O s (.ledger g rs ops) <;> rfl

theorem go_exec (p : Prims) :
    ∀ (D : Defs) (f : Bounds.UB) (imp : Implies) (l : List Stmt) (s : RunState),
      Defs.Valid p D s.env → Bounds.Holds s.env f → Implies.Valid p s.env imp →
      execAll p (go D f imp l).1 s = execAll p l s ∧
      ∀ s', execAll p (go D f imp l).1 s = some s' →
        Defs.Valid p (go D f imp l).2.1 s'.env ∧
        Bounds.Holds s'.env (go D f imp l).2.2.1 ∧
        Implies.Valid p s'.env (go D f imp l).2.2.2
  | D, f, imp, [], s, hd, hf, himp =>
      ⟨rfl, fun s' h => by cases h; exact ⟨hd, hf, himp⟩⟩
  | D, f, imp, st :: rest, s, hd, hf, himp => by
      dsimp only [go]
      obtain ⟨hstep, hpost⟩ := stepStmt_exec p hd hf himp st
      cases hopt : (stepStmt D f imp st).1 with
      | none =>
          rw [hopt] at hstep
          have hst : st.exec p s = some s := by simpa [optStmtList, execAll] using hstep.symm
          simp only [execAll, hst, Option.bind_eq_bind, Option.bind_some]
          obtain ⟨hd1, hf1, himp1⟩ := hpost s hst
          exact go_exec p _ _ _ rest s hd1 hf1 himp1
      | some s1' =>
          rw [hopt] at hstep
          have hst' : s1'.exec p s = st.exec p s := by
            cases h1 : s1'.exec p s <;> simp [optStmtList, execAll, Option.bind_eq_bind, h1] at hstep ⊢ <;> exact hstep
          simp only [execAll, Option.bind_eq_bind, hst']
          cases hst : st.exec p s with
          | none => exact ⟨rfl, fun s' h => by cases h⟩
          | some s1 =>
              simp only [Option.bind_some]
              obtain ⟨hd1, hf1, himp1⟩ := hpost s1 hst
              exact go_exec p _ _ _ rest s1 hd1 hf1 himp1

theorem go_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (D : Defs) (f : Bounds.UB) (imp : Implies) (l : List Stmt) (s : Exec.State ω σ),
      Defs.Valid p D s.env → Bounds.Holds s.env f → Implies.Valid p s.env imp →
      Exec.steps p O (go D f imp l).1 s = Exec.steps p O l s ∧
      ∀ s', Exec.steps p O (go D f imp l).1 s = some s' →
        Defs.Valid p (go D f imp l).2.1 s'.env ∧
        Bounds.Holds s'.env (go D f imp l).2.2.1 ∧
        Implies.Valid p s'.env (go D f imp l).2.2.2
  | D, f, imp, [], s, hd, hf, himp =>
      ⟨rfl, fun s' h => by cases h; exact ⟨hd, hf, himp⟩⟩
  | D, f, imp, st :: rest, s, hd, hf, himp => by
      dsimp only [go]
      obtain ⟨hstep, hpost⟩ := stepStmt_step p O hd hf himp st
      cases hopt : (stepStmt D f imp st).1 with
      | none =>
          rw [hopt] at hstep
          have hst : Exec.step p O s st = some s := by simpa [optStmtList, Exec.steps] using hstep.symm
          simp only [Exec.steps, hst, Option.bind_eq_bind, Option.bind_some]
          obtain ⟨hd1, hf1, himp1⟩ := hpost s hst
          exact go_steps p O _ _ _ rest s hd1 hf1 himp1
      | some s1' =>
          rw [hopt] at hstep
          have hst' : Exec.step p O s s1' = Exec.step p O s st := by
            cases h1 : Exec.step p O s s1' <;> simp [optStmtList, Exec.steps, Option.bind_eq_bind, h1] at hstep ⊢ <;> exact hstep
          simp only [Exec.steps, Option.bind_eq_bind, hst']
          cases hst : Exec.step p O s st with
          | none => exact ⟨rfl, fun s' h => by cases h⟩
          | some s1 =>
              simp only [Option.bind_some]
              obtain ⟨hd1, hf1, himp1⟩ := hpost s1 hst
              exact go_steps p O _ _ _ rest s1 hd1 hf1 himp1

theorem go_ledgerProblem : ∀ (D : Defs) (f : Bounds.UB) (imp : Implies) (l : List Stmt),
    (∀ s ∈ l, s.ledgerProblem = none) → ∀ s ∈ (go D f imp l).1, s.ledgerProblem = none
  | _, _, _, [], _ => by simp [go]
  | D, f, imp, st :: rest, h => by
      have ih := go_ledgerProblem (stepStmt D f imp st).2.1 (stepStmt D f imp st).2.2.1
        (stepStmt D f imp st).2.2.2 rest (fun t ht => h t (List.mem_cons_of_mem _ ht))
      have hst : ∀ s' ∈ optStmtList (stepStmt D f imp st).1, s'.ledgerProblem = none := by
        have hs := h st (List.mem_cons_self ..)
        intro s' hs'
        cases st with
        | bind _ _ _ | assert _ _ | witness _ _ _ _ _
        | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
            simp only [stepStmt, optStmtList, List.mem_singleton] at hs'
            subst hs'; exact hs
        | constrain e r =>
            cases r with
            | zero =>
                dsimp only [stepStmt] at hs'
                split at hs'
                · simp [optStmtList] at hs'
                · simp only [optStmtList, List.mem_singleton] at hs'; subst hs'; rfl
            | bool | bits _ | below _ _ =>
                simp only [stepStmt, optStmtList, List.mem_singleton] at hs'; subst hs'; rfl
        | ledger g rs ops =>
            dsimp only [stepStmt, optStmtList] at hs'
            simp only [List.mem_singleton] at hs'; subst hs'
            split
            · next hnone => exact Option.isNone_iff_eq_none.mp hnone
            · exact hs
      intro t ht
      dsimp only [go] at ht
      have hm : t ∈ optStmtList (stepStmt D f imp st).1 ++
          (go (stepStmt D f imp st).2.1 (stepStmt D f imp st).2.2.1 (stepStmt D f imp st).2.2.2 rest).1 := by
        cases hopt : (stepStmt D f imp st).1 with
        | none => rw [hopt] at ht; simp [optStmtList, ht]
        | some s1 => rw [hopt] at ht; simpa [optStmtList] using ht
      rcases List.mem_append.mp hm with ht1 | ht2
      · exact hst t ht1
      · exact ih t ht2

end GuardImply

/-- `Circuit.guardImply` is sound for all hash implementations. -/
theorem Circuit.guardImply_sound : Pass.Sound Circuit.guardImply := by
  refine ⟨fun p c inputs priv pub => ?_, fun p O c inputs private_ ledger => ?_⟩
  · simp only [Circuit.run, Circuit.guardImply, List.toList_toArray, Option.bind_eq_bind]
    cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
    | none => rfl
    | some env0 =>
        simp only [Option.bind_some]
        obtain ⟨hex, hpost⟩ := GuardImply.go_exec p [] (Bounds.init c.inputs []) [] c.body.toList
          { env := env0, priv := priv, pub := pub }
          (fun _ _ hm => by cases hm) (Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb)
          (fun _ hm => by cases hm)
        rw [hex]
        cases hres : execAll p c.body.toList { env := env0, priv := priv, pub := pub } with
        | none => rfl
        | some s' =>
            simp only [Option.bind_some]
            obtain ⟨hd', hf', himp'⟩ := hpost s' (by rw [← hres]; exact hex)
            rw [Circuit.mapNativeOutputs, evalOutputs_mapNativeOutputs p _ _
              (GuardImply.rwExpr_eval p hd' hf' himp')]
  · simp only [Exec.run, Circuit.guardImply, List.toList_toArray, Option.bind_eq_bind]
    cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
    | none => rfl
    | some env0 =>
        simp only [Option.bind_some]
        obtain ⟨hex, hpost⟩ := GuardImply.go_steps p O [] (Bounds.init c.inputs []) [] c.body.toList
          { env := env0, private_ := private_, ledger := ledger }
          (fun _ _ hm => by cases hm) (Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb)
          (fun _ hm => by cases hm)
        rw [hex]
        cases hres : Exec.steps p O c.body.toList { env := env0, private_ := private_, ledger := ledger } with
        | none => rfl
        | some s' =>
            simp only [Option.bind_some]
            obtain ⟨hd', hf', himp'⟩ := hpost s' (by rw [← hres]; exact hex)
            rw [Circuit.mapNativeOutputs, evalOutputs_mapNativeOutputs p _ _
              (GuardImply.rwExpr_eval p hd' hf' himp')]

/-- `Circuit.guardImply` keeps ledger statements well formed. -/
theorem Circuit.guardImply_checkLedger (c : Circuit) (h : c.checkLedger = .ok ()) :
    c.guardImply.checkLedger = .ok () := by
  simp only [Circuit.checkLedger, Circuit.guardImply, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  exact GuardImply.go_ledgerProblem _ _ _ _ h

end Damp.IR
