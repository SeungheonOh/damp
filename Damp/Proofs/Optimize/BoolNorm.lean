/-
Soundness of `Circuit.boolNorm` (`Damp/Optimize/BoolNorm.lean`).

* `BoolNorm.rw_eval`: normalizing boolean negations preserves `Expr.eval`
  (failures included) for every `Prims` when `Defs.Valid p D env` and `Bounds.Holds env f`.
* `Circuit.boolNorm_sound : Pass.Sound Circuit.boolNorm`.
* `Circuit.boolNorm_checkLedger`: witness, ledger and typed statements are untouched.
-/
import Damp.Optimize.BoolNorm
import Damp.Proofs.Optimize.Bounds
import Damp.Proofs.Optimize.MergeChecks

namespace Damp.IR
namespace BoolNorm
open Damp.Zkir (Prims)

private theorem asBool_zero : asBool 0 = some false := by simp [asBool]
private theorem asBool_one : asBool 1 = some true := by
  have h : (1 : Fr) ≠ 0 := by decide
  simp [asBool, h]

private theorem fr_one_ne_zero : (1 : Fr) ≠ 0 := by decide
private theorem fr_zero_ne_one : (0 : Fr) ≠ 1 := by decide

private theorem select_neg_neg_eval (p : Prims) {env : Env} {f : Bounds.UB} (hf : Bounds.Holds env f)
    {c0 : Expr} (hbit : Bounds.isBit f c0 = true) :
    (Expr.select (.select c0 (.const 0) (.const 1)) (.const 0) (.const 1)).eval p env = c0.eval p env := by
  cases hc : c0.eval p env with
  | none => simp [hc]
  | some xc =>
      rcases Bounds.isBit_spec p hf hbit hc with rfl | rfl <;>
        simp [hc, Fr.ofInt_zero, Fr.ofInt_one, asBool_zero, asBool_one]

private theorem select_neg_eval (p : Prims) {env : Env} {f : Bounds.UB} (hf : Bounds.Holds env f)
    {c0 : Expr} (hbit : Bounds.isBit f c0 = true) (a b : Expr) :
    (Expr.select c0 b a).eval p env = (Expr.select (.select c0 (.const 0) (.const 1)) a b).eval p env := by
  cases hc : c0.eval p env with
  | none => simp [hc]
  | some xc =>
      rcases Bounds.isBit_spec p hf hbit hc with rfl | rfl <;>
        cases ha : a.eval p env <;> cases hb : b.eval p env <;>
        simp [hc, ha, hb, Fr.ofInt_zero, Fr.ofInt_one, asBool_zero, asBool_one]

private theorem eq_neg_neg_eval (p : Prims) {env : Env} {f : Bounds.UB} (hf : Bounds.Holds env f)
    {a0 b0 : Expr} (ha : Bounds.isBit f a0 = true) (hb : Bounds.isBit f b0 = true) :
    (Expr.eq a0 b0).eval p env =
      (Expr.eq (.select a0 (.const 0) (.const 1)) (.select b0 (.const 0) (.const 1))).eval p env := by
  cases hae : a0.eval p env <;> cases hbe : b0.eval p env
  · simp [hae, hbe]
  · simp [hae, hbe]
  · rename_i xa
    rcases Bounds.isBit_spec p hf ha hae with rfl | rfl <;>
      simp [hae, hbe, Fr.ofInt_zero, Fr.ofInt_one, asBool_zero, asBool_one]
  · rename_i xa xb
    rcases Bounds.isBit_spec p hf ha hae with rfl | rfl <;>
      rcases Bounds.isBit_spec p hf hb hbe with rfl | rfl <;>
      simp [hae, hbe, Fr.ofInt_zero, Fr.ofInt_one, asBool_zero, asBool_one,
        fr_one_ne_zero, fr_zero_ne_one]

private theorem eq_neg_const_eval (p : Prims) {env : Env} {f : Bounds.UB} (hf : Bounds.Holds env f)
    {c0 : Expr} (hbit : Bounds.isBit f c0 = true) (k : Int) :
    (if Fr.ofInt k = 1 then Expr.eq c0 (.const 0)
     else if Fr.ofInt k = 0 then Expr.eq c0 (.const 1)
     else Expr.eq (.select c0 (.const 0) (.const 1)) (.const k)).eval p env =
      (Expr.eq (.select c0 (.const 0) (.const 1)) (.const k)).eval p env := by
  by_cases hk1 : Fr.ofInt k = 1
  · simp only [hk1, ite_true]
    cases hc : c0.eval p env with
    | none => simp [hc]
    | some xc =>
        rcases Bounds.isBit_spec p hf hbit hc with rfl | rfl <;>
          simp [hc, hk1, Fr.ofInt_zero, Fr.ofInt_one, asBool_zero, asBool_one,
            fr_one_ne_zero, fr_zero_ne_one]
  · by_cases hk0 : Fr.ofInt k = 0
    · simp only [hk0, ite_true, ite_false, fr_zero_ne_one]
      cases hc : c0.eval p env with
      | none => simp [hc]
      | some xc =>
          rcases Bounds.isBit_spec p hf hbit hc with rfl | rfl <;>
            simp [hc, hk0, Fr.ofInt_zero, Fr.ofInt_one, asBool_zero, asBool_one,
              fr_one_ne_zero, fr_zero_ne_one]
    · simp [hk1, hk0]

private theorem eq_const_neg_eval (p : Prims) {env : Env} {f : Bounds.UB} (hf : Bounds.Holds env f)
    {c0 : Expr} (hbit : Bounds.isBit f c0 = true) (k : Int) :
    (if Fr.ofInt k = 1 then Expr.eq c0 (.const 0)
     else if Fr.ofInt k = 0 then Expr.eq c0 (.const 1)
     else Expr.eq (.const k) (.select c0 (.const 0) (.const 1))).eval p env =
      (Expr.eq (.const k) (.select c0 (.const 0) (.const 1))).eval p env := by
  have hcomm : (Expr.eq (.const k) (.select c0 (.const 0) (.const 1))).eval p env =
      (Expr.eq (.select c0 (.const 0) (.const 1)) (.const k)).eval p env := by
    cases (Expr.select c0 (.const 0) (.const 1)).eval p env <;>
      simp [eq_comm]
  rw [hcomm, ← eq_neg_const_eval p hf hbit k]
  by_cases hk1 : Fr.ofInt k = 1
  · simp [hk1]
  · by_cases hk0 : Fr.ofInt k = 0
    · simp [hk0, fr_zero_ne_one]
    · simp [hk1, hk0, hcomm]

theorem rwSelect_eval (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (c a b : Expr) :
    (rwSelect D f c a b).eval p env = (Expr.select c a b).eval p env := by
  unfold rwSelect
  split
  · rename_i c0 hres
    have hce : (Expr.select (.select c0 (.const 0) (.const 1)) a b).eval p env =
        (Expr.select c a b).eval p env := by
      have hc := Defs.resolve_eval hd c
      rw [hres] at hc
      rw [Expr.eval_select p env (.select c0 (.const 0) (.const 1)), Expr.eval_select p env c, hc]
    split
    · next hbit =>
      rw [← hce]
      split
      · exact (select_neg_neg_eval p hf hbit).symm
      · exact select_neg_eval p hf hbit a b
    · rfl
  · rfl

theorem rwEq_eval (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) (a b : Expr) :
    (rwEq D f a b).eval p env = (Expr.eq a b).eval p env := by
  unfold rwEq
  split
  · rename_i a0 b0 hares hbres
    have heq : (Expr.eq (.select a0 (.const 0) (.const 1)) (.select b0 (.const 0) (.const 1))).eval p env =
        (Expr.eq a b).eval p env := by
      have ha := Defs.resolve_eval hd a; rw [hares] at ha
      have hb := Defs.resolve_eval hd b; rw [hbres] at hb
      rw [Expr.eval_eq, Expr.eval_eq p env a, ha, hb]
    split
    · next hbit =>
      simp only [Bool.and_eq_true] at hbit
      rw [← heq]
      exact eq_neg_neg_eval p hf hbit.1 hbit.2
    · rfl
  · rename_i c0 k hares hbres
    have heq : (Expr.eq (.select c0 (.const 0) (.const 1)) (.const k)).eval p env =
        (Expr.eq a b).eval p env := by
      have ha := Defs.resolve_eval hd a; rw [hares] at ha
      have hb := Defs.resolve_eval hd b; rw [hbres] at hb
      rw [Expr.eval_eq, Expr.eval_eq p env a, ha, hb]
    split
    · next hbit =>
      by_cases hk1 : Fr.ofInt k = 1
      · simp only [hk1, ite_true]
        have h := eq_neg_const_eval p hf hbit k
        simp only [hk1, ite_true] at h
        exact h.trans heq
      · by_cases hk0 : Fr.ofInt k = 0
        · simp only [hk0, ite_true]
          have h := eq_neg_const_eval p hf hbit k
          simp only [hk0, ite_true] at h
          exact h.trans heq
        · simp [hk1, hk0]
    · rfl
  · rename_i k c0 hares hbres
    have heq : (Expr.eq (.const k) (.select c0 (.const 0) (.const 1))).eval p env =
        (Expr.eq a b).eval p env := by
      have ha := Defs.resolve_eval hd a; rw [hares] at ha
      have hb := Defs.resolve_eval hd b; rw [hbres] at hb
      rw [Expr.eval_eq, Expr.eval_eq p env a, ha, hb]
    split
    · next hbit =>
      by_cases hk1 : Fr.ofInt k = 1
      · simp only [hk1, ite_true]
        have h := eq_const_neg_eval p hf hbit k
        simp only [hk1, ite_true] at h
        exact h.trans heq
      · by_cases hk0 : Fr.ofInt k = 0
        · simp only [hk0, ite_true]
          have h := eq_const_neg_eval p hf hbit k
          simp only [hk0, ite_true] at h
          exact h.trans heq
        · simp [hk1, hk0]
    · rfl
  · rfl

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
      rw [rwEq_eval p hd hf]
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
  | x :: xs => by simp only [List.map_cons, Expr.evalList, rw_eval p hd hf x, evalList_rw p hd hf xs]

theorem stmt_exec (p : Prims) {D : Defs} {f : Bounds.UB} {s : RunState}
    (hd : Defs.Valid p D s.env) (hf : Bounds.Holds s.env f) (st : Stmt) :
    (stmt D f st).1.exec p s = st.exec p s ∧
      ∀ s', st.exec p s = some s' →
        Defs.Valid p (stmt D f st).2.1 s'.env ∧ Bounds.Holds s'.env (stmt D f st).2.2 := by
  have hdv : ∀ s', st.exec p s = some s' → Defs.Valid p (D.after st) s'.env := fun s' h =>
    Defs.valid_after (exec_stepOK p) hd h
  have hb := (Bounds.stmt_exec p hf st).2
  cases st with
  | bind v hint e => exact ⟨by simp [stmt, Stmt.exec, rw_eval p hd hf], fun s' h => ⟨hdv s' h, hb s' h⟩⟩
  | assert c msg => exact ⟨by simp [stmt, Stmt.exec, rw_eval p hd hf], fun s' h => ⟨hdv s' h, hb s' h⟩⟩
  | constrain e r => exact ⟨by simp [stmt, Stmt.exec, rw_eval p hd hf], fun s' h => ⟨hdv s' h, hb s' h⟩⟩
  | _ => exact ⟨rfl, fun s' h => ⟨hdv s' h, hb s' h⟩⟩

theorem stmts_exec (p : Prims) : ∀ (D : Defs) (f : Bounds.UB) (l : List Stmt) (s : RunState),
    Defs.Valid p D s.env → Bounds.Holds s.env f → execAll p (stmts D f l).1 s = execAll p l s
  | _, _, [], _, _, _ => rfl
  | D, f, st :: rest, s, hd, hf => by
      obtain ⟨h1, h2⟩ := stmt_exec p hd hf st
      simp only [stmts, execAll, h1, Option.bind_eq_bind]
      cases h : st.exec p s with
      | none => rfl
      | some s' => exact stmts_exec p (stmt D f st).2.1 (stmt D f st).2.2 rest s' (h2 s' h).1 (h2 s' h).2

theorem stmts_final_exec (p : Prims) : ∀ (D : Defs) (f : Bounds.UB) (l : List Stmt) (s s' : RunState),
    Defs.Valid p D s.env → Bounds.Holds s.env f → execAll p l s = some s' →
      Defs.Valid p (stmts D f l).2.1 s'.env ∧ Bounds.Holds s'.env (stmts D f l).2.2
  | _, _, [], s, s', hd, hf, h => by cases h; exact ⟨hd, hf⟩
  | D, f, st :: rest, s, s', hd, hf, h => by
      simp only [execAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, h⟩ := h
      have hs1 := (stmt_exec p hd hf st).2 s1 h1
      exact stmts_final_exec p _ _ rest s1 s' hs1.1 hs1.2 h

theorem stmt_step {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) {D : Defs} {f : Bounds.UB}
    {s : Exec.State ω σ} (hd : Defs.Valid p D s.env) (hf : Bounds.Holds s.env f) (st : Stmt) :
    Exec.step p O s (stmt D f st).1 = Exec.step p O s st ∧
      ∀ s', Exec.step p O s st = some s' →
        Defs.Valid p (stmt D f st).2.1 s'.env ∧ Bounds.Holds s'.env (stmt D f st).2.2 := by
  have hdv : ∀ s', Exec.step p O s st = some s' → Defs.Valid p (D.after st) s'.env := fun s' h =>
    Defs.valid_after (step_stepOK p O) hd h
  have hb := (Bounds.stmt_step p O hf st).2
  cases st with
  | bind v hint e => exact ⟨by simp [stmt, Exec.step, rw_eval p hd hf], fun s' h => ⟨hdv s' h, hb s' h⟩⟩
  | assert c msg => exact ⟨by simp [stmt, Exec.step, rw_eval p hd hf], fun s' h => ⟨hdv s' h, hb s' h⟩⟩
  | constrain e r => exact ⟨by simp [stmt, Exec.step, rw_eval p hd hf], fun s' h => ⟨hdv s' h, hb s' h⟩⟩
  | _ => exact ⟨rfl, fun s' h => ⟨hdv s' h, hb s' h⟩⟩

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
      | some s' => exact stmts_steps p O (stmt D f st).2.1 (stmt D f st).2.2 rest s' (h2 s' h).1 (h2 s' h).2

theorem stmts_final_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (D : Defs) (f : Bounds.UB) (l : List Stmt) (s s' : Exec.State ω σ),
      Defs.Valid p D s.env → Bounds.Holds s.env f → Exec.steps p O l s = some s' →
        Defs.Valid p (stmts D f l).2.1 s'.env ∧ Bounds.Holds s'.env (stmts D f l).2.2
  | _, _, [], s, s', hd, hf, h => by cases h; exact ⟨hd, hf⟩
  | D, f, st :: rest, s, s', hd, hf, h => by
      simp only [Exec.steps, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, h⟩ := h
      have hs1 := (stmt_step p O hd hf st).2 s1 h1
      exact stmts_final_steps p O _ _ rest s1 s' hs1.1 hs1.2 h

theorem stmts_ledgerProblem : ∀ (D : Defs) (f : Bounds.UB) (l : List Stmt),
    (∀ s ∈ l, s.ledgerProblem = none) → ∀ s ∈ (stmts D f l).1, s.ledgerProblem = none
  | _, _, [], _ => by simp [stmts]
  | D, f, st :: rest, h => by
      intro s hs
      simp only [stmts, List.mem_cons] at hs
      rcases hs with rfl | hs
      · have hst := h st (List.mem_cons_self ..)
        cases st <;> simp_all [stmt, Stmt.ledgerProblem]
      · exact stmts_ledgerProblem _ _ rest (fun t ht => h t (List.mem_cons_of_mem _ ht)) s hs

end BoolNorm

open Damp.Zkir (Prims)

theorem Circuit.boolNorm_run (p : Prims) (c : Circuit) (inputs priv pub : List Fr) :
    c.boolNorm.run p inputs priv pub = c.run p inputs priv pub := by
  simp only [Circuit.run, Circuit.boolNorm, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      have h0 := Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb
      simp only [Option.bind_some]
      rw [BoolNorm.stmts_exec p [] _ _ _ (Defs.valid_nil p _) h0]
      cases h : execAll p c.body.toList { env := env0, priv, pub } with
      | none => rfl
      | some s' =>
          simp only [Option.bind_some]
          have hfin := BoolNorm.stmts_final_exec p [] _ _ _ _ (Defs.valid_nil p _) h0 h
          rw [Circuit.mapNativeOutputs,
            evalOutputs_mapNativeOutputs p _ _ (BoolNorm.rw_eval p hfin.1 hfin.2)]

theorem Circuit.boolNorm_exec {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) (c : Circuit)
    (inputs : List Fr) (private_ : ω) (ledger : σ) :
    Exec.run p O c.boolNorm inputs private_ ledger = Exec.run p O c inputs private_ ledger := by
  simp only [Exec.run, Circuit.boolNorm, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      have h0 := Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb
      simp only [Option.bind_some]
      rw [BoolNorm.stmts_steps p O [] _ _ _ (Defs.valid_nil p _) h0]
      cases h : Exec.steps p O c.body.toList { env := env0, private_, ledger } with
      | none => rfl
      | some s' =>
          simp only [Option.bind_some]
          have hfin := BoolNorm.stmts_final_steps p O [] _ _ _ _ (Defs.valid_nil p _) h0 h
          rw [Circuit.mapNativeOutputs,
            evalOutputs_mapNativeOutputs p _ _ (BoolNorm.rw_eval p hfin.1 hfin.2)]

/-- `Circuit.boolNorm` is sound for every choice of hash functions and oracles. -/
theorem Circuit.boolNorm_sound : Pass.Sound Circuit.boolNorm :=
  ⟨fun p c i pr pu => by rw [Circuit.boolNorm_run],
   fun p O c i w l => by rw [Circuit.boolNorm_exec]⟩

theorem Circuit.boolNorm_checkLedger (c : Circuit) (h : c.checkLedger = .ok ()) :
    c.boolNorm.checkLedger = .ok () := by
  simp only [Circuit.checkLedger, Circuit.boolNorm, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  exact BoolNorm.stmts_ledgerProblem [] _ _ h

end Damp.IR
