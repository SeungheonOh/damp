/-
Soundness and ledger well-formedness of `Circuit.shareBranchOp`
(`Damp/Optimize/ShareBranchOp.lean`, `Pass.Sound`, `Pass.KeepsLedger`).
-/
import Damp.Optimize.ShareBranchOp
import Damp.Proofs.Optimize.ShareHashes
import Damp.Proofs.Optimize.Bounds

namespace Damp.IR
open Damp.Zkir (Prims)
open Damp.Exec

namespace ShareBranchOp

/-! ## Generic option, list-slice, and environment helpers -/

private theorem bind_some_elim {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases hx : x with
  | none => simp [hx] at h
  | some a => simp only [hx, Option.bind_some] at h; exact ⟨a, rfl, h⟩

private theorem ite_some_none_eq_some {α : Type} {c : Bool} {a b : α}
    (h : (if c = true then some a else none) = some b) : c = true ∧ a = b := by
  cases c <;> simp_all

private theorem asBool_zero : asBool 0 = some false := by simp [asBool]

private theorem asBool_one : asBool 1 = some true := by
  have h10 : (1 : Fr) ≠ 0 := by decide
  simp [asBool, h10]

private theorem fr_one_ne_zero : (1 : Fr) ≠ 0 := by decide

private theorem eval_select_step (p : Prims) (env : Env) (c a b : Expr) :
    (Expr.select c a b).eval p env =
      (c.eval p env).bind fun cv =>
        (a.eval p env).bind fun av =>
          (b.eval p env).bind fun bv =>
            (asBool cv).bind fun cb => pure (if cb then av else bv) := by
  rw [Expr.eval_select]; rfl

private theorem eval_mul_step (p : Prims) (env : Env) (a b : Expr) :
    (Expr.mul a b).eval p env =
      (a.eval p env).bind fun x => (b.eval p env).bind fun y => pure (x * y) := by
  rw [Expr.eval_mul]; rfl

private theorem split_idx : ∀ (i : Nat) (stmts : List Stmt) (si : Stmt),
    i < stmts.length → stmts[i]? = some si →
    stmts = stmts.take i ++ [si] ++ stmts.drop (i + 1)
  | 0, x :: xs, si, _, hg => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
      subst hg; simp
  | n + 1, x :: xs, si, hlt, hg => by
      simp only [List.getElem?_cons_succ] at hg
      have hlt' : n < xs.length := by simpa using hlt
      have ih := split_idx n xs si hlt' hg
      exact (congrArg (x :: ·) ih).trans (by simp [List.take_succ_cons, List.drop_succ_cons])
  | _, [], _, hlt, _ => by simp at hlt

private theorem list_take_drop_split (i j : Nat) (stmts : List Stmt) (si sj : Stmt)
    (hij : i < j) (hj : j < stmts.length) (hi_eq : stmts[i]? = some si) (hj_eq : stmts[j]? = some sj) :
    stmts = stmts.take i ++ [si] ++ (stmts.drop (i + 1)).take (j - i - 1) ++ [sj] ++ stmts.drop (j + 1) ∧
    stmts.take j = stmts.take i ++ [si] ++ (stmts.drop (i + 1)).take (j - i - 1) := by
  have htake_j := split_idx j stmts sj hj hj_eq
  have hij_le : i ≤ j := Nat.le_of_lt hij
  have hlt' : i < (stmts.take j).length := by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj), hij]
  have hgi' : (stmts.take j)[i]? = some si := by rw [List.getElem?_take_of_lt hij]; exact hi_eq
  have hsplit := split_idx i (stmts.take j) si hlt' hgi'
  rw [List.take_take, Nat.min_eq_left hij_le, List.drop_take] at hsplit
  have hmin : j - (i + 1) = j - i - 1 := by omega
  rw [hmin] at hsplit
  refine ⟨?_, hsplit⟩
  exact htake_j.trans (by rw [hsplit])

private theorem setAt_eq : ∀ (k : Nat) (l : List Stmt) (sk v : Stmt),
    k < l.length → l[k]? = some sk → setAt l k v = l.take k ++ [v] ++ l.drop (k + 1)
  | 0, x :: xs, _, v, _, _ => by simp [setAt]
  | n + 1, x :: xs, sk, v, hk, hg => by
      simp only [setAt, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      congr 1
      exact setAt_eq n xs sk v (by simpa using hk) (by simpa using hg)
  | _, [], _, _, hk, _ => by simp at hk

private theorem setAt_setAt_split (i j : Nat) (stmts : List Stmt) (si si' sj sj' : Stmt)
    (hij : i < j) (hj : j < stmts.length)
    (hi_eq : stmts[i]? = some si) (hj_eq : stmts[j]? = some sj) :
    setAt (setAt stmts i si') j sj' =
      stmts.take i ++ [si'] ++ (stmts.drop (i + 1)).take (j - i - 1) ++ [sj'] ++ stmts.drop (j + 1) := by
  have hi : i < stmts.length := Nat.lt_trans hij hj
  have h1 := setAt_eq i stmts si si' hi hi_eq
  have hti : (stmts.take i).length = i := by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hlen1 : (setAt stmts i si').length = stmts.length := by
    rw [h1, List.length_append, List.length_append, hti, List.length_drop]; simp; omega
  have hj1 : j < (setAt stmts i si').length := by rw [hlen1]; exact hj
  have hle_ij : (stmts.take i).length ≤ j := by rw [hti]; omega
  have hget1 : (setAt stmts i si')[j]? = some sj := by
    rw [h1, List.append_assoc, List.getElem?_append_right hle_ij, hti]
    have hji : j - i = (j - i - 1) + 1 := by omega
    rw [hji, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_drop,
      show i + 1 + (j - i - 1) = j by omega]
    exact hj_eq
  have h2 := setAt_eq j (setAt stmts i si') sj sj' hj1 hget1
  rw [h2]
  have hle_ij1 : (stmts.take i ++ [si']).length ≤ j + 1 := by simp [hti]; omega
  have hle_ij_full : (stmts.take i ++ [si']).length ≤ j := by simp [hti]; omega
  have hdrop : (setAt stmts i si').drop (j + 1) = stmts.drop (j + 1) := by
    rw [h1, List.drop_append, List.drop_of_length_le hle_ij1]
    simp only [List.length_append, hti, List.length_cons, List.length_nil, List.nil_append]
    rw [List.drop_drop, show i + 1 + (j + 1 - (i + 1)) = j + 1 by omega]
  have htake : (setAt stmts i si').take j =
      stmts.take i ++ [si'] ++ (stmts.drop (i + 1)).take (j - i - 1) := by
    rw [h1, List.take_append, List.take_of_length_le hle_ij_full]
    simp only [List.length_append, hti, List.length_cons, List.length_nil]
    rw [show j - (i + 1) = j - i - 1 by omega]
  rw [htake, hdrop]

private theorem noBindsInRange_mem {vs : List Var} {i j : Nat} {stmts : List Stmt} {si sj : Stmt}
    (hij : i < j) (hj : j < stmts.length) (hi_eq : stmts[i]? = some si) (hj_eq : stmts[j]? = some sj)
    (hnb : noBindsInRange vs i j stmts = true) :
    ∀ s ∈ [si] ++ (stmts.drop (i + 1)).take (j - i - 1) ++ [sj], ∀ v ∈ vs, v ∉ s.binds := by
  have hi : i < stmts.length := Nat.lt_trans hij hj
  have hti : (stmts.take i).length = i := by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hsplit_i := split_idx i stmts si hi hi_eq
  have hdrop_i : stmts.drop i = si :: stmts.drop (i + 1) := by
    have h1 := congrArg (List.drop i) hsplit_i
    have hdi : (stmts.take i).drop i = [] := List.drop_eq_nil_of_le (Nat.le_of_eq hti)
    rw [List.append_assoc, List.drop_append, hdi, List.nil_append, hti, Nat.sub_self,
      List.drop_zero] at h1
    simpa using h1
  have hget_sub : (stmts.drop (i + 1))[j - i - 1]? = some sj := by
    rw [List.getElem?_drop, show i + 1 + (j - i - 1) = j by omega]; exact hj_eq
  have htake_sub : (stmts.drop (i + 1)).take (j - i) = (stmts.drop (i + 1)).take (j - i - 1) ++ [sj] := by
    rw [show j - i = (j - i - 1) + 1 by omega, List.take_add_one, hget_sub]; rfl
  have hslice : (stmts.drop i).take (j - i + 1) =
      [si] ++ (stmts.drop (i + 1)).take (j - i - 1) ++ [sj] := by
    rw [hdrop_i, List.take_succ_cons, htake_sub]
    simp only [List.cons_append, List.nil_append]
  unfold noBindsInRange at hnb
  rw [hslice] at hnb
  intro s hs v hv hmem
  have h1 := List.all_eq_true.mp hnb s hs
  have h2 := List.all_eq_true.mp h1 v hv
  simp [hmem] at h2

private theorem execAll_append (p : Prims) (a b : List Stmt) (s : RunState) :
    execAll p (a ++ b) s = (execAll p a s).bind (execAll p b) := by
  induction a generalizing s with
  | nil => simp [execAll]
  | cons x xs ih =>
      simp only [List.cons_append, execAll, Option.bind_eq_bind]
      cases x.exec p s with
      | none => rfl
      | some s' => exact ih s'

private theorem steps_append {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (a b : List Stmt) (s : Exec.State ω σ) :
    Exec.steps p O (a ++ b) s = (Exec.steps p O a s).bind (Exec.steps p O b) := by
  induction a generalizing s with
  | nil => simp [Exec.steps]
  | cons x xs ih =>
      simp only [List.cons_append, Exec.steps, Option.bind_eq_bind]
      cases Exec.step p O s x with
      | none => rfl
      | some s' => exact ih s'

private theorem execAll_agree_notin (p : Prims) {vs : List Var} :
    ∀ (l : List Stmt) (s s' : RunState),
      (∀ st ∈ l, ∀ v ∈ vs, v ∉ st.binds) →
      execAll p l s = some s' →
      ∀ v ∈ vs, s'.env v = s.env v
  | [], s, s', _, h => by cases h; intro _ _; rfl
  | st :: rest, s, s', hnb, h => by
      simp only [execAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s1, hs1, hrest⟩ := h
      intro v hv
      have hk := (exec_stepOK p).keeps s s1 st hs1 v (hnb st (List.mem_cons_self ..) v hv)
      have ih := execAll_agree_notin p rest s1 s'
        (fun u hu => hnb u (List.mem_cons_of_mem _ hu)) hrest v hv
      exact ih.trans hk

private theorem steps_agree_notin {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) {vs : List Var} :
    ∀ (l : List Stmt) (s s' : Exec.State ω σ),
      (∀ st ∈ l, ∀ v ∈ vs, v ∉ st.binds) →
      Exec.steps p O l s = some s' →
      ∀ v ∈ vs, s'.env v = s.env v
  | [], s, s', _, h => by cases h; intro _ _; rfl
  | st :: rest, s, s', hnb, h => by
      simp only [Exec.steps, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s1, hs1, hrest⟩ := h
      intro v hv
      have hk := (step_stepOK p O).keeps s s1 st hs1 v (hnb st (List.mem_cons_self ..) v hv)
      have ih := steps_agree_notin p O rest s1 s'
        (fun u hu => hnb u (List.mem_cons_of_mem _ hu)) hrest v hv
      exact ih.trans hk

private theorem stateAt_split : ∀ (D : Defs) (f : Bounds.UB) (idx : Nat) (stmts : List Stmt)
    {D' : Defs} {f' : Bounds.UB} {s : Stmt},
    stateAt D f idx stmts = some (D', f', s) →
    idx < stmts.length ∧ stmts[idx]? = some s
  | _, _, _, [], _, _, _, h => by simp [stateAt] at h
  | _, _, 0, x :: _, _, _, s, h => by
      simp only [stateAt, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h; simp
  | D, f, n + 1, x :: xs, D', f', s, h => by
      obtain ⟨hl, hg⟩ := stateAt_split (D.after x) (Bounds.stmt f x).2 n xs h
      exact ⟨Nat.succ_lt_succ hl, by simpa using hg⟩

private theorem stateAt_execAll (p : Prims) : ∀ (D : Defs) (f : Bounds.UB) (idx : Nat)
    (stmts : List Stmt) {D' : Defs} {f' : Bounds.UB} {si : Stmt} {s si_st : RunState},
    stateAt D f idx stmts = some (D', f', si) →
    Defs.Valid p D s.env → Bounds.Holds s.env f →
    execAll p (stmts.take idx) s = some si_st →
    Defs.Valid p D' si_st.env ∧ Bounds.Holds si_st.env f'
  | D, f, 0, x :: _, D', f', si, s, si_st, hs, hd, hf, hex => by
      simp only [stateAt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      simp only [List.take_zero, execAll, Option.some.injEq] at hex
      cases hex; exact ⟨hd, hf⟩
  | D, f, n + 1, x :: xs, D', f', si, s, si_st, hs, hd, hf, hex => by
      simp only [List.take_succ_cons, execAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
      obtain ⟨s1, hx1, hrest⟩ := hex
      exact stateAt_execAll p (D.after x) (Bounds.stmt f x).2 n xs hs
        (Defs.valid_after (exec_stepOK p) hd hx1) ((Bounds.stmt_exec p hf x).2 s1 hx1) hrest

private theorem stateAt_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (D : Defs) (f : Bounds.UB) (idx : Nat) (stmts : List Stmt) {D' : Defs} {f' : Bounds.UB}
      {si : Stmt} {s si_st : Exec.State ω σ},
    stateAt D f idx stmts = some (D', f', si) →
    Defs.Valid p D s.env → Bounds.Holds s.env f →
    Exec.steps p O (stmts.take idx) s = some si_st →
    Defs.Valid p D' si_st.env ∧ Bounds.Holds si_st.env f'
  | D, f, 0, x :: _, D', f', si, s, si_st, hs, hd, hf, hex => by
      simp only [stateAt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      simp only [List.take_zero, Exec.steps, Option.some.injEq] at hex
      cases hex; exact ⟨hd, hf⟩
  | D, f, n + 1, x :: xs, D', f', si, s, si_st, hs, hd, hf, hex => by
      simp only [List.take_succ_cons, Exec.steps, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
      obtain ⟨s1, hx1, hrest⟩ := hex
      exact stateAt_steps p O (D.after x) (Bounds.stmt f x).2 n xs hs
        (Defs.valid_after (step_stepOK p O) hd hx1) ((Bounds.stmt_step p O hf x).2 s1 hx1) hrest

/-! ## Sub-pass A: `shareBranchThash` -/

private theorem rwHashesExpr_const (old new : Expr) (k : Int) :
    rwHashesExpr old new (.const k) = .const k := rfl

private theorem rwHashesExpr_eval (p : Prims) (env : Env) {old new : Expr}
    (h : new.eval p env = old.eval p env) :
    ∀ e : Expr, (rwHashesExpr old new e).eval p env = e.eval p env
  | .var _ | .const _ | .invalid _ | .lt .. | .select .. | .phash .. | .divmod .. | .zop .. => rfl
  | .hash xs => by
      unfold rwHashesExpr
      split
      · next heq => rw [eq_of_beq heq]; exact h
      · rfl
  | .add a b => by simp only [rwHashesExpr, Expr.eval_add, rwHashesExpr_eval p env h a, rwHashesExpr_eval p env h b]
  | .mul a b => by simp only [rwHashesExpr, Expr.eval_mul, rwHashesExpr_eval p env h a, rwHashesExpr_eval p env h b]
  | .eq a b => by simp only [rwHashesExpr, Expr.eval_eq, rwHashesExpr_eval p env h a, rwHashesExpr_eval p env h b]
  | .neg a => by simp only [rwHashesExpr, Expr.eval_neg, rwHashesExpr_eval p env h a]
  | .disclose a => by simp only [rwHashesExpr, Expr.eval_disclose, rwHashesExpr_eval p env h a]

private theorem option_bind_isSome_pair {α β γ : Type} (x : Option α) (y : Option β) (k : α → β → γ) :
    (Option.bind x fun a => Option.bind y fun b => pure (k a b)).isSome = (x.isSome && y.isSome) := by
  cases x <;> cases y <;> rfl

private theorem rwHashesExpr_isSome (p : Prims) (env : Env) {old new : Expr}
    (h : (new.eval p env).isSome = (old.eval p env).isSome) :
    ∀ e : Expr, ((rwHashesExpr old new e).eval p env).isSome = (e.eval p env).isSome
  | .var _ | .const _ | .invalid _ | .lt .. | .select .. | .phash .. | .divmod .. | .zop .. => rfl
  | .hash xs => by
      unfold rwHashesExpr
      split
      · next heq => rw [eq_of_beq heq]; exact h
      · rfl
  | .add a b => by
      simp only [rwHashesExpr, Expr.eval_add, Option.bind_eq_bind]
      rw [option_bind_isSome_pair, option_bind_isSome_pair,
        rwHashesExpr_isSome p env h a, rwHashesExpr_isSome p env h b]
  | .mul a b => by
      simp only [rwHashesExpr, Expr.eval_mul, Option.bind_eq_bind]
      rw [option_bind_isSome_pair, option_bind_isSome_pair,
        rwHashesExpr_isSome p env h a, rwHashesExpr_isSome p env h b]
  | .eq a b => by
      simp only [rwHashesExpr, Expr.eval_eq, Option.bind_eq_bind]
      rw [option_bind_isSome_pair, option_bind_isSome_pair,
        rwHashesExpr_isSome p env h a, rwHashesExpr_isSome p env h b]
  | .neg a => by
      simp only [rwHashesExpr, Expr.eval_neg]
      cases h1 : (rwHashesExpr old new a).eval p env <;> cases h2 : a.eval p env <;>
        have ih := rwHashesExpr_isSome p env h a <;> simp_all
  | .disclose a => by
      simp only [rwHashesExpr, Expr.eval_disclose]
      exact rwHashesExpr_isSome p env h a

private theorem select_isSome_arm_true (p : Prims) (env : Env) {g a1 a2 b : Expr}
    (hg : g.eval p env = some 0) (hs : (a1.eval p env).isSome = (a2.eval p env).isSome) :
    (Expr.select g a1 b).eval p env = (Expr.select g a2 b).eval p env := by
  simp only [eval_select_step, hg, asBool_zero, Option.bind_some]
  cases ha1 : a1.eval p env <;> cases ha2 : a2.eval p env <;> simp_all

private theorem select_isSome_arm_false (p : Prims) (env : Env) {g a b1 b2 : Expr}
    (hg : g.eval p env = some 1) (hs : (b1.eval p env).isSome = (b2.eval p env).isSome) :
    (Expr.select g a b1).eval p env = (Expr.select g a b2).eval p env := by
  simp only [eval_select_step, hg, asBool_one, Option.bind_some]
  cases ha : a.eval p env with
  | none => simp
  | some _ =>
      cases hb1 : b1.eval p env <;> cases hb2 : b2.eval p env <;> simp_all

private theorem select_congr_true (p : Prims) (env : Env) {g a1 a2 b : Expr} {gv : Fr}
    (hg : g.eval p env = some gv) (hg1 : gv = 1) (ha : a1.eval p env = a2.eval p env) :
    (Expr.select g a1 b).eval p env = (Expr.select g a2 b).eval p env := by
  subst hg1
  simp only [eval_select_step, hg, asBool_one, Option.bind_some, ha]

private theorem select_congr_false (p : Prims) (env : Env) {g a b1 b2 : Expr} {gv : Fr}
    (hg : g.eval p env = some gv) (hg0 : gv = 0) (hb : b1.eval p env = b2.eval p env) :
    (Expr.select g a b1).eval p env = (Expr.select g a b2).eval p env := by
  subst hg0
  simp only [eval_select_step, hg, asBool_zero, Option.bind_some, hb]

private theorem classifyGuarded_toStmt {s : Stmt} {ki : GuardedKind}
    (h : classifyGuarded s = some ki) : ki.toStmt = s := by
  cases s with
  | ledger g rs ops =>
      cases hcond : !(rs.isEmpty && ops.isEmpty) <;> simp [classifyGuarded, hcond] at h
      subst h; rfl
  | constrain e r =>
      cases e with
      | mul g d =>
          cases r with
          | zero => simp [classifyGuarded] at h; subst h; rfl
          | _ => simp [classifyGuarded] at h
      | select g a b =>
          unfold classifyGuarded at h
          by_cases hkb : (b == .const 0) = true
          · simp only [hkb, ite_true, Option.some.injEq] at h
            have hb0 := eq_of_beq hkb; rw [← h, hb0]; rfl
          · by_cases hka : (a == .const 0) = true
            · simp only [hkb, hka, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq] at h
              have ha0 := eq_of_beq hka; rw [← h, ha0]; rfl
            · simp [hkb, hka] at h
      | _ => simp [classifyGuarded] at h
  | assert c msg =>
      cases c with
      | select g a b =>
          unfold classifyGuarded at h
          by_cases hkb : (b == .const 1) = true
          · simp only [hkb, ite_true, Option.some.injEq] at h
            have hb1 := eq_of_beq hkb; rw [← h, hb1]; rfl
          · by_cases hka : (a == .const 1) = true
            · simp only [hkb, hka, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq] at h
              have ha1 := eq_of_beq hka; rw [← h, ha1]; rfl
            · simp [hkb, hka] at h
      | _ => simp [classifyGuarded] at h
  | bind v hint e =>
      cases e with
      | select g a b => simp [classifyGuarded] at h; subst h; rfl
      | _ => simp [classifyGuarded] at h
  | witness _ _ _ _ _ | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _
  | ledgerTyped _ _ _ =>
      simp [classifyGuarded] at h

private def expectedPos (pos : Bool) : GuardedKind → Bool
  | .bindSel .. => pos
  | k => k.guardPol.2

private theorem classifyGuarded_exec_congr (p : Prims) (s : Stmt) {ki : GuardedKind} {pos : Bool}
    (hki : classifyGuarded s = some ki) (hpos : pos = expectedPos pos ki)
    (st : RunState) {gv : Fr}
    (hg : ki.guardPol.1.eval p st.env = some gv) (hvb : gv = 0 ∨ gv = 1)
    {old new : Expr}
    (hval : ∀ env', (∀ u, u ∉ s.binds → env' u = st.env u) →
      (((pos = true ∧ gv = 1) ∨ (pos = false ∧ gv = 0)) → new.eval p env' = old.eval p env') ∧
      (!((pos = true ∧ gv = 1) ∨ (pos = false ∧ gv = 0)) → (new.eval p env').isSome = (old.eval p env').isSome)) :
    (rwGuardedStmt pos old new s).exec p st = s.exec p st := by
  have hts := classifyGuarded_toStmt hki
  unfold rwGuardedStmt
  rw [hki]
  dsimp only
  rw [← hts] at hki hval ⊢
  have henv0 := hval st.env (fun _ _ => rfl)
  cases ki with
  | ledger g rs ops =>
      simp only [expectedPos, GuardedKind.guardPol] at hpos hg
      subst hpos
      have hne : (rs.isEmpty && ops.isEmpty) = false := by
        cases h0 : (rs.isEmpty && ops.isEmpty)
        · rfl
        · simp only [GuardedKind.toStmt] at hki
          unfold classifyGuarded at hki
          simp [h0] at hki
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Stmt.exec, hg, Option.bind_eq_bind,
        Option.bind_some]
      have hmapEmpty : (ops.map (·.map (rwHashesExpr old new))).isEmpty = ops.isEmpty := by
        cases ops <;> rfl
      rw [hmapEmpty]
      simp only [hne, Bool.false_eq_true, ite_false]
      rcases hvb with rfl | rfl
      · simp only [asBool_zero, Option.bind_some]
        cases hr : readAll false st.env (rs.map fun v => (v, none)) st.pub with
        | none => rfl
        | some ep =>
            obtain ⟨env', pub'⟩ := ep
            have hk : ∀ u, u ∉ Stmt.binds (.ledger g rs ops) → env' u = st.env u := fun u hu =>
              hr_readAll_keeps _ _ _ _ _ hr u (by simpa [Stmt.binds, List.map_map, Function.comp_def] using hu)
            have hs := (hval env' hk).2 (by decide)
            simp only [Option.bind_some]
            rw [ledgerGroups_congr (rwHashesExpr old new) (rwHashesExpr_const old new)
              (fun h => by cases h) (fun _ e => rwHashesExpr_isSome p env' hs e)]
      · simp only [asBool_one, Option.bind_some]
        cases hr : readAll true st.env (rs.map fun v => (v, none)) st.pub with
        | none => rfl
        | some ep =>
            obtain ⟨env', pub'⟩ := ep
            have hk : ∀ u, u ∉ Stmt.binds (.ledger g rs ops) → env' u = st.env u := fun u hu =>
              hr_readAll_keeps _ _ _ _ _ hr u (by simpa [Stmt.binds, List.map_map, Function.comp_def] using hu)
            have hev := (hval env' hk).1 (Or.inl ⟨rfl, rfl⟩)
            simp only [Option.bind_some]
            rw [ledgerGroups_congr (rwHashesExpr old new) (rwHashesExpr_const old new)
              (fun _ e => rwHashesExpr_eval p env' hev e) (fun h => by cases h)]
  | constrainMul g e =>
      simp only [expectedPos, GuardedKind.guardPol] at hpos hg; subst hpos
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Stmt.exec, eval_mul_step, hg,
        Option.bind_eq_bind, Option.bind_some]
      rcases hvb with rfl | rfl
      · have hs := henv0.2 (by decide)
        have his := rwHashesExpr_isSome p st.env hs e
        cases h1 : (rwHashesExpr old new e).eval p st.env <;> cases h2 : e.eval p st.env <;>
          simp_all [Fr.zero_mul]
      · have hev := henv0.1 (Or.inl ⟨rfl, rfl⟩)
        rw [rwHashesExpr_eval p st.env hev e]
  | constrainSel g e r =>
      simp only [expectedPos, GuardedKind.guardPol] at hpos hg; subst hpos
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Stmt.exec]
      rcases hvb with rfl | rfl
      · have hs := henv0.2 (by decide)
        rw [select_isSome_arm_true p st.env hg (rwHashesExpr_isSome p st.env hs e)]
      · have hev := henv0.1 (Or.inl ⟨rfl, rfl⟩)
        rw [select_congr_true p st.env hg rfl (rwHashesExpr_eval p st.env hev e)]
  | constrainSelNeg g e r =>
      simp only [expectedPos, GuardedKind.guardPol] at hpos hg; subst hpos
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Stmt.exec]
      rcases hvb with rfl | rfl
      · have hev := henv0.1 (Or.inr ⟨rfl, rfl⟩)
        rw [select_congr_false p st.env hg rfl (rwHashesExpr_eval p st.env hev e)]
      · have hs := henv0.2 (by decide)
        rw [select_isSome_arm_false p st.env hg (rwHashesExpr_isSome p st.env hs e)]
  | assertSel g e msg =>
      simp only [expectedPos, GuardedKind.guardPol] at hpos hg; subst hpos
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Stmt.exec]
      rcases hvb with rfl | rfl
      · have hs := henv0.2 (by decide)
        rw [select_isSome_arm_true p st.env hg (rwHashesExpr_isSome p st.env hs e)]
      · have hev := henv0.1 (Or.inl ⟨rfl, rfl⟩)
        rw [select_congr_true p st.env hg rfl (rwHashesExpr_eval p st.env hev e)]
  | assertSelNeg g e msg =>
      simp only [expectedPos, GuardedKind.guardPol] at hpos hg; subst hpos
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Stmt.exec]
      rcases hvb with rfl | rfl
      · have hev := henv0.1 (Or.inr ⟨rfl, rfl⟩)
        rw [select_congr_false p st.env hg rfl (rwHashesExpr_eval p st.env hev e)]
      · have hs := henv0.2 (by decide)
        rw [select_isSome_arm_false p st.env hg (rwHashesExpr_isSome p st.env hs e)]
  | bindSel v hint g a b =>
      simp only [GuardedKind.guardPol] at hg
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt]
      cases pos
      · simp only [Bool.false_eq_true, ite_false, Stmt.exec]
        rcases hvb with rfl | rfl
        · have hev := henv0.1 (Or.inr ⟨rfl, rfl⟩)
          rw [select_congr_false p st.env hg rfl (rwHashesExpr_eval p st.env hev b)]
        · have hs := henv0.2 (by decide)
          rw [select_isSome_arm_false p st.env hg (rwHashesExpr_isSome p st.env hs b)]
      · simp only [ite_true, Stmt.exec]
        rcases hvb with rfl | rfl
        · have hs := henv0.2 (by decide)
          rw [select_isSome_arm_true p st.env hg (rwHashesExpr_isSome p st.env hs a)]
        · have hev := henv0.1 (Or.inl ⟨rfl, rfl⟩)
          rw [select_congr_true p st.env hg rfl (rwHashesExpr_eval p st.env hev a)]

private theorem classifyGuarded_step_congr {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (s : Stmt) {ki : GuardedKind} {pos : Bool}
    (hki : classifyGuarded s = some ki) (hpos : pos = expectedPos pos ki)
    (st : Exec.State ω σ) {gv : Fr}
    (hg : ki.guardPol.1.eval p st.env = some gv) (hvb : gv = 0 ∨ gv = 1)
    {old new : Expr}
    (hval : ∀ env', (∀ u, u ∉ s.binds → env' u = st.env u) →
      (((pos = true ∧ gv = 1) ∨ (pos = false ∧ gv = 0)) → new.eval p env' = old.eval p env') ∧
      (!((pos = true ∧ gv = 1) ∨ (pos = false ∧ gv = 0)) → (new.eval p env').isSome = (old.eval p env').isSome)) :
    Exec.step p O st (rwGuardedStmt pos old new s) = Exec.step p O st s := by
  have hr := classifyGuarded_exec_congr p s hki hpos st.toRun hg hvb hval
  have hts := classifyGuarded_toStmt hki
  unfold rwGuardedStmt at hr ⊢
  rw [hki] at hr ⊢
  dsimp only at hr ⊢
  rw [← hts] at hr hki hval ⊢
  cases ki with
  | ledger g rs ops =>
      simp only [expectedPos, GuardedKind.guardPol] at hpos hg; subst hpos
      have hne : (rs.isEmpty && ops.isEmpty) = false := by
        cases h0 : (rs.isEmpty && ops.isEmpty)
        · rfl
        · simp only [GuardedKind.toStmt] at hki
          unfold classifyGuarded at hki
          simp [h0] at hki
      simp only [GuardedKind.rwStmt, GuardedKind.toStmt, Exec.step, hg, Option.bind_eq_bind,
        Option.bind_some]
      have hmapEmpty : (ops.map (·.map (rwHashesExpr old new))).isEmpty = ops.isEmpty := by
        cases ops <;> rfl
      rw [hmapEmpty]
      simp only [hne, Bool.false_eq_true, ite_false]
      rcases hvb with rfl | rfl
      · simp only [asBool_zero, Bool.false_eq_true, ite_false, Option.bind_some]
        cases ha : Exec.assign st.env (rs.map fun v => (v, none)) (rs.map fun _ => 0) with
        | none => rfl
        | some env' =>
            have hk : ∀ u, u ∉ Stmt.binds (.ledger g rs ops) → env' u = st.env u := fun u hu =>
              hr_assign_keeps _ _ _ _ ha u (by simpa [Stmt.binds, List.map_map, Function.comp_def] using hu)
            have hs := (hval env' hk).2 (by decide)
            simp only [Option.bind_some]
            rw [ledgerGroups_congr (rwHashesExpr old new) (rwHashesExpr_const old new)
              (fun h => by cases h) (fun _ e => rwHashesExpr_isSome p env' hs e)]
      · simp only [asBool_one, ite_true, Option.bind_some]
        have hev0 := (hval st.env (fun _ _ => rfl)).1 (Or.inl ⟨rfl, rfl⟩)
        rw [request_congr (rwHashesExpr old new) (rwHashesExpr_eval p st.env hev0)]
        cases hreq : Exec.request p st.env ops with
        | none => rfl
        | some req =>
            simp only [Option.bind_some]
            cases O.ledger req st.ledger with
            | none => rfl
            | some vl =>
                obtain ⟨vals, l'⟩ := vl
                simp only [Option.bind_some]
                cases ha : Exec.assign st.env (rs.map fun v => (v, none)) vals with
                | none => rfl
                | some env' =>
                    have hk : ∀ u, u ∉ Stmt.binds (.ledger g rs ops) → env' u = st.env u := fun u hu =>
                      hr_assign_keeps _ _ _ _ ha u (by simpa [Stmt.binds, List.map_map, Function.comp_def] using hu)
                    have hev := (hval env' hk).1 (Or.inl ⟨rfl, rfl⟩)
                    simp only [Option.bind_some]
                    rw [ledgerGroups_congr (rwHashesExpr old new) (rwHashesExpr_const old new)
                      (fun _ e => rwHashesExpr_eval p env' hev e) (fun h => by cases h)]
  | constrainMul g e =>
      have hloc1 : Exec.Stmt.isLocal (GuardedKind.rwStmt pos old new (.constrainMul g e)) = true := rfl
      have hloc2 : Exec.Stmt.isLocal (GuardedKind.toStmt (.constrainMul g e)) = true := rfl
      rw [Exec.step_local p O hloc1, Exec.step_local p O hloc2, hr]
  | constrainSel g e r =>
      have hloc1 : Exec.Stmt.isLocal (GuardedKind.rwStmt pos old new (.constrainSel g e r)) = true := rfl
      have hloc2 : Exec.Stmt.isLocal (GuardedKind.toStmt (.constrainSel g e r)) = true := rfl
      rw [Exec.step_local p O hloc1, Exec.step_local p O hloc2, hr]
  | constrainSelNeg g e r =>
      have hloc1 : Exec.Stmt.isLocal (GuardedKind.rwStmt pos old new (.constrainSelNeg g e r)) = true := rfl
      have hloc2 : Exec.Stmt.isLocal (GuardedKind.toStmt (.constrainSelNeg g e r)) = true := rfl
      rw [Exec.step_local p O hloc1, Exec.step_local p O hloc2, hr]
  | assertSel g e msg =>
      have hloc1 : Exec.Stmt.isLocal (GuardedKind.rwStmt pos old new (.assertSel g e msg)) = true := rfl
      have hloc2 : Exec.Stmt.isLocal (GuardedKind.toStmt (.assertSel g e msg)) = true := rfl
      rw [Exec.step_local p O hloc1, Exec.step_local p O hloc2, hr]
  | assertSelNeg g e msg =>
      have hloc1 : Exec.Stmt.isLocal (GuardedKind.rwStmt pos old new (.assertSelNeg g e msg)) = true := rfl
      have hloc2 : Exec.Stmt.isLocal (GuardedKind.toStmt (.assertSelNeg g e msg)) = true := rfl
      rw [Exec.step_local p O hloc1, Exec.step_local p O hloc2, hr]
  | bindSel v hint g a b =>
      have hloc1 : Exec.Stmt.isLocal (GuardedKind.rwStmt pos old new (.bindSel v hint g a b)) = true := by
        cases pos <;> rfl
      have hloc2 : Exec.Stmt.isLocal (GuardedKind.toStmt (.bindSel v hint g a b)) = true := rfl
      rw [Exec.step_local p O hloc1, Exec.step_local p O hloc2, hr]

private theorem isNot_eval (p : Prims) {Dj : Defs} {env : Env} (hDj : Defs.Valid p Dj env)
    {a b : Expr} (hn : Dj.isNot a b = true) :
    a.eval p env = (Expr.select b (.const 0) (.const 1)).eval p env := by
  simp only [Defs.isNot, beq_iff_eq] at hn
  rw [← Defs.resolve_eval hDj a, hn]

private theorem compGuards_eval (p : Prims) {Dj : Defs} {env : Env} (hDj : Defs.Valid p Dj env)
    {g1 g2 : Expr} {pos1 pos2 : Bool} (hc : compGuards Dj g1 pos1 g2 pos2 = true)
    {gv : Fr} (hg1 : g1.eval p env = some gv) (hvb : gv = 0 ∨ gv = 1) :
    ∃ gv2, g2.eval p env = some gv2 ∧ (gv2 = 0 ∨ gv2 = 1) ∧
      ((pos2 = true ∧ gv2 = 1) ∨ (pos2 = false ∧ gv2 = 0)) =
        ¬((pos1 = true ∧ gv = 1) ∨ (pos1 = false ∧ gv = 0)) := by
  unfold compGuards at hc
  split at hc
  · next hne =>
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    have h21 : g2.eval p env = g1.eval p env := by
      rcases hc with hc | hc
      · rw [hc]
      · rw [← Defs.resolve_eval hDj g2, hc]
    refine ⟨gv, h21.trans hg1, hvb, ?_⟩
    cases pos1 <;> cases pos2 <;> rcases hvb with rfl | rfl <;>
      simp_all [fr_one_ne_zero, fr_one_ne_zero.symm]
  · next hne =>
    have heq : pos1 = pos2 := by cases pos1 <;> cases pos2 <;> simp_all
    subst heq
    simp only [Bool.or_eq_true] at hc
    rcases hc with h21 | h12
    · have he := isNot_eval p hDj h21
      rcases hvb with rfl | rfl
      · refine ⟨1, ?_, Or.inr rfl, by cases pos1 <;> simp [fr_one_ne_zero, fr_one_ne_zero.symm]⟩
        rw [he]; simp [hg1, asBool_zero, Fr.ofInt_one]
      · refine ⟨0, ?_, Or.inl rfl, by cases pos1 <;> simp [fr_one_ne_zero, fr_one_ne_zero.symm]⟩
        rw [he]; simp [hg1, asBool_one, Fr.ofInt_zero]
    · have he := isNot_eval p hDj h12
      rw [hg1] at he
      cases hg2 : g2.eval p env with
      | none => simp [hg2] at he
      | some gv2 =>
          simp only [Expr.eval_select, Expr.eval_const, hg2, Fr.ofInt_zero, Fr.ofInt_one,
            Option.bind_eq_bind, Option.bind_some] at he
          cases hb2 : asBool gv2 with
          | none => simp [hb2] at he
          | some cb2 =>
              rw [hb2] at he
              cases hvb with
              | inl h0 =>
                  subst h0
                  cases cb2
                  · simp only [Option.pure_def, Option.bind_some, Option.some.injEq] at he
                    exact absurd he fr_one_ne_zero.symm
                  · by_cases h0 : gv2 = 0 <;> by_cases h1 : gv2 = 1 <;> simp [asBool, h0, h1] at hb2
                    subst h1
                    exact ⟨1, rfl, Or.inr rfl, by cases pos1 <;> simp [fr_one_ne_zero, fr_one_ne_zero.symm]⟩
              | inr h1 =>
                  subst h1
                  cases cb2
                  · by_cases h0 : gv2 = 0 <;> simp [asBool, h0] at hb2
                    subst h0
                    exact ⟨0, rfl, Or.inl rfl, by cases pos1 <;> simp [fr_one_ne_zero, fr_one_ne_zero.symm]⟩
                  · simp only [Option.pure_def, Option.bind_some, ite_true, Option.some.injEq] at he
                    exact absurd he fr_one_ne_zero

private theorem totalB_evalList (p : Prims) {env : Env} {f : Bounds.UB} (hf : Bounds.Holds env f) :
    ∀ xs : List Expr, xs.all (Bounds.totalB f) = true → ∃ vs, Expr.evalList p env xs = some vs
  | [], _ => ⟨[], rfl⟩
  | x :: xs, hx => by
      simp only [List.all_cons, Bool.and_eq_true] at hx
      obtain ⟨v, hv⟩ := Bounds.totalB_eval p hf x hx.1
      obtain ⟨vs, hvs⟩ := totalB_evalList p hf xs hx.2
      exact ⟨v :: vs, by simp [Expr.evalList, hv, hvs]⟩

private theorem zipSel_vars_mem (g : Expr) : ∀ (as bs : List Expr) (v : Var),
    v ∈ Expr.varsList (zipSel g as bs) → v ∈ g.vars ∨ v ∈ Expr.varsList as ∨ v ∈ Expr.varsList bs
  | [], [], _, hv => by cases hv
  | [], _ :: _, _, hv => by cases hv
  | _ :: _, [], _, hv => by cases hv
  | a :: as, b :: bs, v, hv => by
      simp only [zipSel] at hv
      split at hv
      · simp only [Expr.varsList, List.mem_append] at hv
        rcases hv with h | h
        · exact Or.inr (Or.inl (by simp [Expr.varsList, h]))
        · rcases zipSel_vars_mem g as bs v h with hg | ha | hb
          · exact Or.inl hg
          · exact Or.inr (Or.inl (by simp [Expr.varsList, ha]))
          · exact Or.inr (Or.inr (by simp [Expr.varsList, hb]))
      · simp only [Expr.varsList, Expr.vars, List.mem_append] at hv
        rcases hv with ((hg | ha) | hb) | hr
        · exact Or.inl hg
        · exact Or.inr (Or.inl (by simp [Expr.varsList, ha]))
        · exact Or.inr (Or.inr (by simp [Expr.varsList, hb]))
        · rcases zipSel_vars_mem g as bs v hr with hg | ha | hb
          · exact Or.inl hg
          · exact Or.inr (Or.inl (by simp [Expr.varsList, ha]))
          · exact Or.inr (Or.inr (by simp [Expr.varsList, hb]))

mutual
private theorem same_refl : ∀ e : Expr, e.same e = true
  | .var _ => by simp [Expr.same]
  | .const _ => by simp [Expr.same]
  | .add a b => by simp [Expr.same, same_refl a, same_refl b]
  | .mul a b => by simp [Expr.same, same_refl a, same_refl b]
  | .neg a => by simp [Expr.same, same_refl a]
  | .lt _ a b => by simp [Expr.same, same_refl a, same_refl b]
  | .eq a b => by simp [Expr.same, same_refl a, same_refl b]
  | .select c a b => by simp [Expr.same, same_refl c, same_refl a, same_refl b]
  | .hash xs => by simp [Expr.same, sameList_refl xs]
  | .phash _ _ xs => by simp [Expr.same, sameList_refl xs]
  | .divmod _ _ a => by simp [Expr.same, same_refl a]
  | .invalid _ => by simp [Expr.same]
  | .disclose a => by simp [Expr.same, same_refl a]
  | .zop _ xs => by simp [Expr.same, sameList_refl xs]
private theorem sameList_refl : ∀ xs : List Expr, Expr.sameList xs xs = true
  | [] => rfl
  | x :: xs => by simp [Expr.sameList, same_refl x, sameList_refl xs]
end

private theorem thashMergeable_eval (p : Prims) {env : Env} {f : Bounds.UB} (hf : Bounds.Holds env f)
    {g : Expr} {gv : Fr} (hg : g.eval p env = some gv) (hvb : gv = 0 ∨ gv = 1)
    {pos1 : Bool} {as bs : List Expr} (hm : thashMergeable f as bs = true) :
    let tArms := if pos1 then as else bs
    let fArms := if pos1 then bs else as
    let newE := Expr.hash (zipSel g tArms fArms)
    (newE.eval p env).isSome = true ∧
    ((Expr.hash as).eval p env).isSome = true ∧
    ((Expr.hash bs).eval p env).isSome = true ∧
    (if (pos1 = true ∧ gv = 1) ∨ (pos1 = false ∧ gv = 0)
     then newE.eval p env = (Expr.hash as).eval p env
     else newE.eval p env = (Expr.hash bs).eval p env) := by
  simp only [thashMergeable, Bool.and_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨⟨⟨hlen, hne⟩, has⟩, hbs⟩ := hm
  obtain ⟨avs, havs⟩ := totalB_evalList p hf as has
  obtain ⟨bvs, hbvs⟩ := totalB_evalList p hf bs hbs
  have hlenEq : as.length = bs.length := eq_of_beq hlen
  have hlen' : (if pos1 then as else bs).length = (if pos1 then bs else as).length := by
    cases pos1 <;> (dsimp; first | exact hlenEq.symm | exact hlenEq)
  have hne' : Expr.sameList (if pos1 then as else bs) (if pos1 then bs else as) = false := by
    cases pos1
    · dsimp
      cases hs : Expr.sameList bs as with
      | false => rfl
      | true =>
          exfalso
          have heq := Expr.sameList_eq bs as hs
          subst heq
          rw [sameList_refl] at hne; cases hne
    · dsimp; exact hne
  have hsh := shareSel_hash_eval p env g (if pos1 then as else bs) (if pos1 then bs else as) hlen' hne'
  dsimp only
  rw [hsh]
  rcases hvb with rfl | rfl <;> cases pos1 <;>
    simp [hg, havs, hbvs, asBool_zero, asBool_one, Option.bind_eq_bind,
      fr_one_ne_zero, fr_one_ne_zero.symm]

private theorem if_neg_none_eq_some {α : Type} {b : Bool} {f : Unit → Option α} {x : α}
    (h : (if !b then none else f ()) = some x) : b = true ∧ f () = some x := by
  by_cases hb : b = true
  · simp only [hb, Bool.not_true, Bool.false_eq_true, ite_false] at h; exact ⟨hb, h⟩
  · simp [hb] at h

private theorem validatePair_spec {f0 : Bounds.UB} {pair : ThashPair} {stmts : List Stmt} {si' sj' : Stmt}
    (hval : validatePair f0 pair stmts = some (si', sj')) :
    ∃ Di fi si Dj fj sj ki kj,
      pair.i < pair.j ∧ pair.j < stmts.length ∧
      stateAt [] f0 pair.i stmts = some (Di, fi, si) ∧
      stateAt [] f0 pair.j stmts = some (Dj, fj, sj) ∧
      classifyGuarded si = some ki ∧
      classifyGuarded sj = some kj ∧
      ki.guardPol.1 = pair.g ∧
      pair.pos1 = expectedPos pair.pos1 ki ∧
      pair.pos2 = expectedPos pair.pos2 kj ∧
      Bounds.isBit fi pair.g = true ∧
      Bounds.totalB fi pair.g = true ∧
      compGuards Dj pair.g pair.pos1 kj.guardPol.1 pair.pos2 = true ∧
      noBindsInRange (pair.g.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs) pair.i pair.j stmts = true ∧
      thashMergeable fi pair.as pair.bs = true ∧
      let newE := Expr.hash (zipSel pair.g (if pair.pos1 then pair.as else pair.bs) (if pair.pos1 then pair.bs else pair.as))
      si' = rwGuardedStmt pair.pos1 (.hash pair.as) newE si ∧
      sj' = rwGuardedStmt pair.pos2 (.hash pair.bs) newE sj ∧
      si'.ledgerProblem = none ∧ sj'.ledgerProblem = none := by
  unfold validatePair at hval
  by_cases hlt : (pair.i < pair.j && pair.j < stmts.length) = true
  · simp only [hlt, Bool.not_true, Bool.false_eq_true, ite_false, Option.bind_eq_bind] at hval
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
    obtain ⟨⟨Di, fi, si⟩, hsi, hval⟩ := bind_some_elim hval
    obtain ⟨⟨Dj, fj, sj⟩, hsj, hval⟩ := bind_some_elim hval
    obtain ⟨ki, hki, hval⟩ := bind_some_elim hval
    obtain ⟨kj, hkj, hval⟩ := bind_some_elim hval
    dsimp at hval hki hkj
    obtain ⟨h1, hval⟩ := if_neg_none_eq_some (f := fun _ => _) hval
    obtain ⟨h2, hval⟩ := if_neg_none_eq_some (f := fun _ => _) hval
    obtain ⟨h3, hval⟩ := if_neg_none_eq_some (f := fun _ => _) hval
    obtain ⟨h4, hval⟩ := if_neg_none_eq_some (f := fun _ => _) hval
    obtain ⟨h5, hval⟩ := if_neg_none_eq_some (f := fun _ => _) hval
    obtain ⟨_, hval⟩ := if_neg_none_eq_some (f := fun _ => _) hval
    obtain ⟨_, hval⟩ := if_neg_none_eq_some (f := fun _ => _) hval
    obtain ⟨hok, hpr⟩ := ite_some_none_eq_some hval
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpr
    simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 hok
    have htsi := classifyGuarded_toStmt hki
    have htsj := classifyGuarded_toStmt hkj
    have hp1 : pair.pos1 = expectedPos pair.pos1 ki := by
      have h := h1.1.2.symm
      rw [← htsi] at h
      cases ki <;> first | exact h | rfl
    have hp2 : pair.pos2 = expectedPos pair.pos2 kj := by
      have h := h1.2.symm
      rw [← htsj] at h
      cases kj <;> first | exact h | rfl
    have ok_prob : ∀ st : Stmt, st.ledgerProblem.isNone = true → st.ledgerProblem = none :=
      fun _ => Option.isNone_iff_eq_none.mp
    exact ⟨Di, fi, si, Dj, fj, sj, ki, kj, hlt.1, hlt.2, hsi, hsj, hki, hkj,
      h1.1.1, hp1, hp2, h2.1, h2.2, h3, h4, h5, rfl, rfl, ok_prob _ hok.1, ok_prob _ hok.2⟩
  · simp [hlt] at hval

private theorem applyPair_exec (p : Prims) (f0 : Bounds.UB) (pair : ThashPair) (stmts : List Stmt)
    (s : RunState) (hf0 : Bounds.Holds s.env f0) :
    execAll p (applyPair f0 pair stmts) s = execAll p stmts s := by
  unfold applyPair
  cases hval : validatePair f0 pair stmts with
  | none => rfl
  | some p' =>
      obtain ⟨si', sj'⟩ := p'
      dsimp only
      obtain ⟨Di, fi, si, Dj, fj, sj, ki, kj, hlt1, hlt2, hsi, hsj, hki, hkj,
        hgi_eq, hpos1_eq, hpos2_eq, hbit, htot, hcomp_cond, hnb_cond, hmerg_cond,
        hsi', hsj', _, _⟩ := validatePair_spec hval
      obtain ⟨_, hi_eq⟩ := stateAt_split [] f0 pair.i stmts hsi
      obtain ⟨_, hj_eq⟩ := stateAt_split [] f0 pair.j stmts hsj
      obtain ⟨hL, htake_j⟩ := list_take_drop_split pair.i pair.j stmts si sj hlt1 hlt2 hi_eq hj_eq
      have hR := setAt_setAt_split pair.i pair.j stmts si si' sj sj' hlt1 hlt2 hi_eq hj_eq
      rw [hR]
      conv => rhs; rw [hL]
      subst hsi' hsj'
      simp only [execAll_append, execAll, Option.bind_eq_bind]
      cases hpre : execAll p (stmts.take pair.i) s with
      | none => rfl
      | some si_st =>
          simp only [Option.bind_some]
          have hpre_i : execAll p (stmts.take pair.i) s = some si_st := hpre
          obtain ⟨_, hfi⟩ := stateAt_execAll p [] f0 pair.i stmts hsi
            (Defs.valid_nil p _) hf0 hpre_i
          obtain ⟨vg, hvg⟩ := Bounds.totalB_eval p hfi pair.g htot
          have hvb := Bounds.isBit_spec p hfi hbit hvg
          have hnb := noBindsInRange_mem hlt1 hlt2 hi_eq hj_eq hnb_cond
          have htm := thashMergeable_eval p hfi hvg hvb (pos1 := pair.pos1) hmerg_cond
          dsimp only at htm
          obtain ⟨hnew_ok, has_ok, hbs_ok, hnew_val⟩ := htm
          have hg_all : ∀ (st : Stmt) (env' : Env),
              st ∈ [si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1) ++ [sj] →
              (∀ v ∈ pair.g.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs, env' v = si_st.env v) →
              (Expr.hash (zipSel pair.g (if pair.pos1 then pair.as else pair.bs)
                  (if pair.pos1 then pair.bs else pair.as))).eval p env' =
                (Expr.hash (zipSel pair.g (if pair.pos1 then pair.as else pair.bs)
                  (if pair.pos1 then pair.bs else pair.as))).eval p si_st.env ∧
              (Expr.hash pair.as).eval p env' = (Expr.hash pair.as).eval p si_st.env ∧
              (Expr.hash pair.bs).eval p env' = (Expr.hash pair.bs).eval p si_st.env := by
            intro st env' _ hag
            refine ⟨?_, ?_, ?_⟩
            · refine Expr.eval_congr_vars p _ fun v hv => ?_
              simp only [Expr.vars] at hv
              rcases zipSel_vars_mem pair.g _ _ v hv with h | h | h
              · exact hag v (by simp [h])
              · by_cases hp : pair.pos1 = true <;> simp [hp] at h <;> exact hag v (by simp [h])
              · by_cases hp : pair.pos1 = true <;> simp [hp] at h <;> exact hag v (by simp [h])
            · exact Expr.eval_congr_vars p _ fun v hv => hag v (by simp [Expr.vars] at hv; simp [hv])
            · exact Expr.eval_congr_vars p _ fun v hv => hag v (by simp [Expr.vars] at hv; simp [hv])
          have hsi_eq : (rwGuardedStmt pair.pos1 (.hash pair.as)
              (.hash (zipSel pair.g (if pair.pos1 then pair.as else pair.bs)
                (if pair.pos1 then pair.bs else pair.as))) si).exec p si_st = si.exec p si_st := by
            refine classifyGuarded_exec_congr p si hki hpos1_eq si_st (hgi_eq ▸ hvg) hvb ?_
            intro env' hk
            have hag : ∀ v ∈ pair.g.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs,
                env' v = si_st.env v := fun v hv => hk v (hnb si (by simp) v hv)
            obtain ⟨hn, ha, _⟩ := hg_all si env' (by simp) hag
            rw [hn, ha]
            constructor
            · intro hact; simpa [hact] using hnew_val
            · intro _; rw [hnew_ok, has_ok]
          rw [hsi_eq]
          cases hsi_r : si.exec p si_st with
          | none => rfl
          | some s1 =>
              simp only [Option.bind_some]
              cases hmid : execAll p ((stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) s1 with
              | none => rfl
              | some sj_st =>
                  simp only [Option.bind_some]
                  have hpre_j : execAll p (stmts.take pair.j) s = some sj_st := by
                    rw [htake_j, execAll_append, execAll_append, hpre]
                    simp [execAll, hsi_r, hmid]
                  obtain ⟨hDj, _⟩ := stateAt_execAll p [] f0 pair.j stmts hsj
                    (Defs.valid_nil p _) hf0 hpre_j
                  have hag_mid : ∀ v ∈ pair.g.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs,
                      sj_st.env v = si_st.env v := by
                    have h12 : execAll p ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) si_st =
                        some sj_st := by
                      simp [execAll, hsi_r, hmid]
                    exact execAll_agree_notin p
                      ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) si_st sj_st
                      (fun u hu v hv => hnb u (List.mem_append_left [sj] hu) v hv) h12
                  have hgj_e : pair.g.eval p sj_st.env = some vg := by
                    rw [Expr.eval_congr_vars p pair.g (fun v hv => hag_mid v (by simp [hv])), hvg]
                  obtain ⟨gv2, hgjv, hvb2, hcomp_pol⟩ := compGuards_eval p hDj hcomp_cond hgj_e hvb
                  have hsj_eq : (rwGuardedStmt pair.pos2 (.hash pair.bs)
                      (.hash (zipSel pair.g (if pair.pos1 then pair.as else pair.bs)
                        (if pair.pos1 then pair.bs else pair.as))) sj).exec p sj_st = sj.exec p sj_st := by
                    refine classifyGuarded_exec_congr p sj hkj hpos2_eq sj_st hgjv hvb2 ?_
                    intro env' hk
                    have hag : ∀ v ∈ pair.g.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs,
                        env' v = si_st.env v := fun v hv =>
                      (hk v (hnb sj (by simp) v hv)).trans (hag_mid v hv)
                    obtain ⟨hn, _, hb⟩ := hg_all sj env' (by simp) hag
                    rw [hn, hb]
                    constructor
                    · intro hact2
                      rw [hcomp_pol] at hact2
                      have hnot : ¬(pair.pos1 = true ∧ vg = 1 ∨ pair.pos1 = false ∧ vg = 0) := hact2
                      simpa [hnot] using hnew_val
                    · intro _
                      rw [hnew_ok, hbs_ok]
                  rw [hsj_eq]

private theorem applyPair_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (f0 : Bounds.UB) (pair : ThashPair) (stmts : List Stmt) (s : Exec.State ω σ)
    (hf0 : Bounds.Holds s.env f0) :
    Exec.steps p O (applyPair f0 pair stmts) s = Exec.steps p O stmts s := by
  unfold applyPair
  cases hval : validatePair f0 pair stmts with
  | none => rfl
  | some p' =>
      obtain ⟨si', sj'⟩ := p'
      dsimp only
      obtain ⟨Di, fi, si, Dj, fj, sj, ki, kj, hlt1, hlt2, hsi, hsj, hki, hkj,
        hgi_eq, hpos1_eq, hpos2_eq, hbit, htot, hcomp_cond, hnb_cond, hmerg_cond,
        hsi', hsj', _, _⟩ := validatePair_spec hval
      obtain ⟨_, hi_eq⟩ := stateAt_split [] f0 pair.i stmts hsi
      obtain ⟨_, hj_eq⟩ := stateAt_split [] f0 pair.j stmts hsj
      obtain ⟨hL, htake_j⟩ := list_take_drop_split pair.i pair.j stmts si sj hlt1 hlt2 hi_eq hj_eq
      have hR := setAt_setAt_split pair.i pair.j stmts si si' sj sj' hlt1 hlt2 hi_eq hj_eq
      rw [hR]
      conv => rhs; rw [hL]
      subst hsi' hsj'
      simp only [steps_append, Exec.steps, Option.bind_eq_bind]
      cases hpre : Exec.steps p O (stmts.take pair.i) s with
      | none => rfl
      | some si_st =>
          simp only [Option.bind_some]
          obtain ⟨_, hfi⟩ := stateAt_steps p O [] f0 pair.i stmts hsi
            (Defs.valid_nil p _) hf0 hpre
          obtain ⟨vg, hvg⟩ := Bounds.totalB_eval p hfi pair.g htot
          have hvb := Bounds.isBit_spec p hfi hbit hvg
          have hnb := noBindsInRange_mem hlt1 hlt2 hi_eq hj_eq hnb_cond
          obtain ⟨hnew_ok, has_ok, hbs_ok, hnew_val⟩ :=
            thashMergeable_eval p hfi hvg hvb (pos1 := pair.pos1) hmerg_cond
          have hg_all : ∀ (st : Stmt) (env' : Env),
              st ∈ [si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1) ++ [sj] →
              (∀ v ∈ pair.g.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs, env' v = si_st.env v) →
              (Expr.hash (zipSel pair.g (if pair.pos1 then pair.as else pair.bs)
                  (if pair.pos1 then pair.bs else pair.as))).eval p env' =
                (Expr.hash (zipSel pair.g (if pair.pos1 then pair.as else pair.bs)
                  (if pair.pos1 then pair.bs else pair.as))).eval p si_st.env ∧
              (Expr.hash pair.as).eval p env' = (Expr.hash pair.as).eval p si_st.env ∧
              (Expr.hash pair.bs).eval p env' = (Expr.hash pair.bs).eval p si_st.env := by
            intro st env' _ hag
            refine ⟨?_, ?_, ?_⟩
            · refine Expr.eval_congr_vars p _ fun v hv => ?_
              simp only [Expr.vars] at hv
              rcases zipSel_vars_mem pair.g _ _ v hv with h | h | h
              · exact hag v (by simp [h])
              · by_cases hp : pair.pos1 = true <;> simp [hp] at h <;> exact hag v (by simp [h])
              · by_cases hp : pair.pos1 = true <;> simp [hp] at h <;> exact hag v (by simp [h])
            · exact Expr.eval_congr_vars p _ fun v hv => hag v (by simp [Expr.vars] at hv; simp [hv])
            · exact Expr.eval_congr_vars p _ fun v hv => hag v (by simp [Expr.vars] at hv; simp [hv])
          have hsi_eq : Exec.step p O si_st (rwGuardedStmt pair.pos1 (.hash pair.as)
              (.hash (zipSel pair.g (if pair.pos1 then pair.as else pair.bs)
                (if pair.pos1 then pair.bs else pair.as))) si) = Exec.step p O si_st si := by
            refine classifyGuarded_step_congr p O si hki hpos1_eq si_st (hgi_eq ▸ hvg) hvb ?_
            intro env' hk
            have hag : ∀ v ∈ pair.g.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs,
                env' v = si_st.env v := fun v hv => hk v (hnb si (by simp) v hv)
            obtain ⟨hn, ha, _⟩ := hg_all si env' (by simp) hag
            rw [hn, ha]
            constructor
            · intro hact; simpa [hact] using hnew_val
            · intro _; rw [hnew_ok, has_ok]
          rw [hsi_eq]
          cases hsi_r : Exec.step p O si_st si with
          | none => rfl
          | some s1 =>
              simp only [Option.bind_some]
              cases hmid : Exec.steps p O ((stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) s1 with
              | none => rfl
              | some sj_st =>
                  simp only [Option.bind_some]
                  have hpre_j : Exec.steps p O (stmts.take pair.j) s = some sj_st := by
                    rw [htake_j, steps_append, steps_append, hpre]
                    simp [Exec.steps, hsi_r, hmid]
                  obtain ⟨hDj, _⟩ := stateAt_steps p O [] f0 pair.j stmts hsj
                    (Defs.valid_nil p _) hf0 hpre_j
                  have hag_mid : ∀ v ∈ pair.g.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs,
                      sj_st.env v = si_st.env v := by
                    have h12 : Exec.steps p O ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) si_st =
                        some sj_st := by
                      simp [Exec.steps, hsi_r, hmid]
                    exact steps_agree_notin p O
                      ([si] ++ (stmts.drop (pair.i + 1)).take (pair.j - pair.i - 1)) si_st sj_st
                      (fun u hu v hv => hnb u (List.mem_append_left [sj] hu) v hv) h12
                  have hgj_e : pair.g.eval p sj_st.env = some vg := by
                    rw [Expr.eval_congr_vars p pair.g (fun v hv => hag_mid v (by simp [hv])), hvg]
                  obtain ⟨gv2, hgjv, hvb2, hcomp_pol⟩ := compGuards_eval p hDj hcomp_cond hgj_e hvb
                  have hsj_eq : Exec.step p O sj_st (rwGuardedStmt pair.pos2 (.hash pair.bs)
                      (.hash (zipSel pair.g (if pair.pos1 then pair.as else pair.bs)
                        (if pair.pos1 then pair.bs else pair.as))) sj) = Exec.step p O sj_st sj := by
                    refine classifyGuarded_step_congr p O sj hkj hpos2_eq sj_st hgjv hvb2 ?_
                    intro env' hk
                    have hag : ∀ v ∈ pair.g.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs,
                        env' v = si_st.env v := fun v hv =>
                      (hk v (hnb sj (by simp) v hv)).trans (hag_mid v hv)
                    obtain ⟨hn, _, hb⟩ := hg_all sj env' (by simp) hag
                    rw [hn, hb]
                    constructor
                    · intro hact2
                      rw [hcomp_pol] at hact2
                      have hnot : ¬(pair.pos1 = true ∧ vg = 1 ∨ pair.pos1 = false ∧ vg = 0) := hact2
                      simpa [hnot] using hnew_val
                    · intro _
                      rw [hnew_ok, hbs_ok]
                  rw [hsj_eq]

private theorem applyPair_ledgerProblem (f0 : Bounds.UB) (pair : ThashPair) (stmts : List Stmt)
    (h : ∀ s ∈ stmts, s.ledgerProblem = none) :
    ∀ s ∈ applyPair f0 pair stmts, s.ledgerProblem = none := by
  unfold applyPair
  cases hval : validatePair f0 pair stmts with
  | none => exact h
  | some p' =>
      obtain ⟨si', sj'⟩ := p'
      dsimp only
      obtain ⟨_, _, si, _, _, sj, _, _, hlt1, hlt2, hsi, hsj, _, _,
        _, _, _, _, _, _, _, _, hsi', hsj', hok1, hok2⟩ := validatePair_spec hval
      obtain ⟨_, hi_eq⟩ := stateAt_split [] f0 pair.i stmts hsi
      obtain ⟨_, hj_eq⟩ := stateAt_split [] f0 pair.j stmts hsj
      obtain ⟨hL, _⟩ := list_take_drop_split pair.i pair.j stmts si sj hlt1 hlt2 hi_eq hj_eq
      have hR := setAt_setAt_split pair.i pair.j stmts si si' sj sj' hlt1 hlt2 hi_eq hj_eq
      rw [hR]
      subst hsi' hsj'
      intro s hs
      simp only [List.mem_append, List.mem_singleton] at hs
      rcases hs with (((hp | rfl) | hm) | rfl) | hq
      · exact h s (by rw [hL]; simp [hp])
      · exact hok1
      · exact h s (by rw [hL]; simp [hm])
      · exact hok2
      · exact h s (by rw [hL]; simp [hq])

private theorem foldl_applyPair_exec (p : Prims) (f0 : Bounds.UB) :
    ∀ (ps : List ThashPair) (stmts : List Stmt) (s : RunState), Bounds.Holds s.env f0 →
    execAll p (ps.foldl (fun acc pr => applyPair f0 pr acc) stmts) s = execAll p stmts s
  | [], _, _, _ => rfl
  | pr :: ps, stmts, s, hf0 => by
      simp only [List.foldl_cons]
      rw [foldl_applyPair_exec p f0 ps _ s hf0, applyPair_exec p f0 pr _ s hf0]

private theorem foldl_applyPair_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) (f0 : Bounds.UB) :
    ∀ (ps : List ThashPair) (stmts : List Stmt) (s : Exec.State ω σ), Bounds.Holds s.env f0 →
      Exec.steps p O (ps.foldl (fun acc pr => applyPair f0 pr acc) stmts) s = Exec.steps p O stmts s
  | [], _, _, _ => rfl
  | pr :: ps, stmts, s, hf0 => by
      simp only [List.foldl_cons]
      rw [foldl_applyPair_steps p O f0 ps _ s hf0, applyPair_steps p O f0 pr _ s hf0]

private theorem foldl_applyPair_ledgerProblem (f0 : Bounds.UB) : ∀ (ps : List ThashPair) (stmts : List Stmt),
    (∀ s ∈ stmts, s.ledgerProblem = none) →
    ∀ s ∈ ps.foldl (fun acc pr => applyPair f0 pr acc) stmts, s.ledgerProblem = none
  | [], _, h => h
  | pr :: ps, stmts, h => by
      simp only [List.foldl_cons]
      exact foldl_applyPair_ledgerProblem f0 ps _ (applyPair_ledgerProblem f0 pr stmts h)

theorem shareBranchThash_sound : Pass.Sound shareBranchThash :=
  ⟨fun p c i pr pu => by
    simp only [Circuit.run, shareBranchThash, List.toList_toArray, Option.bind_eq_bind]
    cases hb : bindInputs p (fun _ => .native 0) c.inputs i with
    | none => rfl
    | some env0 =>
        simp only [Option.bind_some]
        rw [foldl_applyPair_exec p _ _ _ _
          (Bounds.init_holds p c.inputs [] _ i (Bounds.holds_nil _) hb)],
   fun p O c i w l => by
    simp only [Exec.run, shareBranchThash, List.toList_toArray, Option.bind_eq_bind]
    cases hb : bindInputs p (fun _ => .native 0) c.inputs i with
    | none => rfl
    | some env0 =>
        simp only [Option.bind_some]
        rw [foldl_applyPair_steps p O _ _ _ _
          (Bounds.init_holds p c.inputs [] _ i (Bounds.holds_nil _) hb)]⟩

/-! ## Sub-pass B: `shareBranchCheck` -/

private theorem checkOk_constrain (p : Prims) (env : Env) (e : Expr) (r : Range) :
    checkOk p env (.constrain e r) =
      match e.eval p env with | some x => r.holds x | none => false := rfl

private theorem checkOk_assert (p : Prims) (env : Env) (c : Expr) (msg : String) :
    checkOk p env (.assert c msg) = decide (c.eval p env = some 1) := rfl

private theorem fitsBits_zero_of_fitsBits {bits : Nat} {x : Fr} (h : Zkir.fitsBits x bits = true) :
    Zkir.fitsBits 0 bits = true := by
  simp only [Zkir.fitsBits, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, by rw [Fr.val_zero]; exact Nat.two_pow_pos bits⟩

private theorem classifyLtCheck_spec_at (p : Prims) {Dt : Defs} {env_s : Env} {f : Bounds.UB}
    (hf : Bounds.Holds env_s f) {s : Stmt} {g a : Expr} {pos : Bool}
    {bits : Nat} {k : Int} (h : classifyLtCheck Dt f s = some (g, pos, a, bits, k)) :
    s.isCheck = true ∧ Zkir.fitsBits (Fr.ofInt k) bits = true ∧ 0 < (Fr.ofInt k).val ∧
    ∃ vg va, g.eval p env_s = some vg ∧ (vg = 0 ∨ vg = 1) ∧ a.eval p env_s = some va ∧
      ∀ env_t, Defs.Valid p Dt env_t → (∀ v ∈ g.vars ++ a.vars, env_t v = env_s v) →
      checkOk p env_t s = if (pos = true ∧ vg = 1) ∨ (pos = false ∧ vg = 0) then
        Zkir.fitsBits va bits && decide (va.val < (Fr.ofInt k).val) else true := by
  cases s with
  | assert c msg =>
      unfold classifyLtCheck at h
      dsimp only at h
      cases hres : Dt.resolve c with
      | lt bits' lhs kc =>
          rw [hres] at h
          cases kc with
          | const k' =>
              simp only at h
              by_cases hkf : (Zkir.fitsBits (Fr.ofInt k') bits' && decide (0 < (Fr.ofInt k').val)) = true
              · simp only [hkf, Bool.not_true, Bool.false_eq_true, ite_false] at h
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hkf
                cases hlhs : Dt.resolve lhs with
                | select g0 x y =>
                    rw [hlhs] at h
                    dsimp only at h
                    by_cases hy0 : (y == .const 0) = true
                    · simp only [hy0, ite_true] at h
                      by_cases hg : (Bounds.isBit f g0 && Bounds.totalB f g0 && Bounds.totalB f x) = true
                      · simp only [hg, ite_true, Option.some.injEq, Prod.mk.injEq] at h
                        simp only [Bool.and_eq_true] at hg
                        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
                        obtain ⟨vg, hvg⟩ := Bounds.totalB_eval p hf _ hg.1.2
                        have hvb := Bounds.isBit_spec p hf hg.1.1 hvg
                        obtain ⟨va, hva⟩ := Bounds.totalB_eval p hf _ hg.2
                        refine ⟨rfl, hkf.1, hkf.2, vg, va, hvg, hvb, hva, fun env_t hdt hag => ?_⟩
                        have hevc : (Dt.resolve c).eval p env_t = c.eval p env_t := Defs.resolve_eval hdt c
                        have hevl : (Dt.resolve lhs).eval p env_t = lhs.eval p env_t := Defs.resolve_eval hdt lhs
                        rw [hres] at hevc; rw [hlhs] at hevl
                        have hvgt : g0.eval p env_t = some vg :=
                          (Expr.eval_congr_vars p g0 (fun v hv => hag v (by simp [hv]))).trans hvg
                        have hvat : x.eval p env_t = some va :=
                          (Expr.eval_congr_vars p x (fun v hv => hag v (by simp [hv]))).trans hva
                        simp only [checkOk_assert, ← hevc, Expr.eval_lt, Expr.eval_select, Expr.eval_const, ← hevl, eq_of_beq hy0,
                          Option.bind_eq_bind]
                        rcases hvb with rfl | rfl
                        · simp [Fr.ofInt_zero, hvgt, hvat, asBool_zero,
                            fitsBits_zero_of_fitsBits hkf.1, hkf.1, Fr.val_zero, hkf.2,
                            Fr.ofBool, fr_one_ne_zero.symm]
                        · simp only [Fr.ofInt_zero, hvgt, hvat, asBool_one,
                            Option.bind_some, ite_true, hkf.1, Bool.and_true, true_and]
                          by_cases hfb : Zkir.fitsBits va bits' = true
                          · by_cases hlt : va.val < (Fr.ofInt k').val <;>
                              simp [hfb, hlt, Fr.ofBool, fr_one_ne_zero.symm]
                          · simp [hfb]
                      · simp [hg] at h
                    · by_cases hx0 : (x == .const 0) = true
                      · simp only [hy0, hx0, Bool.false_eq_true, ite_false, ite_true] at h
                        by_cases hg : (Bounds.isBit f g0 && Bounds.totalB f g0 && Bounds.totalB f y) = true
                        · simp only [hg, ite_true, Option.some.injEq, Prod.mk.injEq] at h
                          simp only [Bool.and_eq_true] at hg
                          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
                          obtain ⟨vg, hvg⟩ := Bounds.totalB_eval p hf _ hg.1.2
                          have hvb := Bounds.isBit_spec p hf hg.1.1 hvg
                          obtain ⟨va, hva⟩ := Bounds.totalB_eval p hf _ hg.2
                          refine ⟨rfl, hkf.1, hkf.2, vg, va, hvg, hvb, hva, fun env_t hdt hag => ?_⟩
                          have hevc : (Dt.resolve c).eval p env_t = c.eval p env_t := Defs.resolve_eval hdt c
                          have hevl : (Dt.resolve lhs).eval p env_t = lhs.eval p env_t := Defs.resolve_eval hdt lhs
                          rw [hres] at hevc; rw [hlhs] at hevl
                          have hvgt : g0.eval p env_t = some vg :=
                            (Expr.eval_congr_vars p g0 (fun v hv => hag v (by simp [hv]))).trans hvg
                          have hvat : y.eval p env_t = some va :=
                            (Expr.eval_congr_vars p y (fun v hv => hag v (by simp [hv]))).trans hva
                          simp only [checkOk_assert, ← hevc, Expr.eval_lt, Expr.eval_select, Expr.eval_const, ← hevl, eq_of_beq hx0,
                            Option.bind_eq_bind]
                          rcases hvb with rfl | rfl
                          · simp only [Fr.ofInt_zero, hvgt, hvat, asBool_zero,
                              Option.bind_some, hkf.1, Bool.and_true, true_and]
                            by_cases hfb : Zkir.fitsBits va bits' = true
                            · by_cases hlt : va.val < (Fr.ofInt k').val <;>
                                simp [hfb, hlt, Fr.ofBool, fr_one_ne_zero.symm]
                            · simp [hfb]
                          · simp [Fr.ofInt_zero, hvgt, hvat, asBool_one,
                              fitsBits_zero_of_fitsBits hkf.1, hkf.1, Fr.val_zero, hkf.2,
                              Fr.ofBool, fr_one_ne_zero]
                        · simp [hg] at h
                      · simp [hy0, hx0] at h
                | _ => rw [hlhs] at h; simp at h
              · simp [hkf] at h
          | _ => simp at h
      | _ => rw [hres] at h; simp at h
  | _ => simp [classifyLtCheck] at h

private theorem classifyLtCheck_spec (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {s : Stmt} {g a : Expr} {pos : Bool}
    {bits : Nat} {k : Int} (h : classifyLtCheck D f s = some (g, pos, a, bits, k)) :
    s.isCheck = true ∧ Zkir.fitsBits (Fr.ofInt k) bits = true ∧ 0 < (Fr.ofInt k).val ∧
    ∃ vg va, g.eval p env = some vg ∧ (vg = 0 ∨ vg = 1) ∧ a.eval p env = some va ∧
      checkOk p env s = if (pos = true ∧ vg = 1) ∨ (pos = false ∧ vg = 0) then
        Zkir.fitsBits va bits && decide (va.val < (Fr.ofInt k).val) else true := by
  obtain ⟨hc, hf1, hk1, vg, va, hvg, hvb, hva, hall⟩ := classifyLtCheck_spec_at p hf h
  exact ⟨hc, hf1, hk1, vg, va, hvg, hvb, hva, hall env hd (fun _ _ => rfl)⟩

private theorem compChecks_spec (p : Prims) {D : Defs} {env : Env}
    (hd : Defs.Valid p D env) {g1 g2 : Expr} {pos1 pos2 : Bool} {vg1 vg2 : Fr}
    (hg1 : g1.eval p env = some vg1) (hg2 : g2.eval p env = some vg2)
    (hvb1 : vg1 = 0 ∨ vg1 = 1) (hvb2 : vg2 = 0 ∨ vg2 = 1)
    (hcmp : compChecks D g1 pos1 g2 pos2 = true) :
    ¬((pos1 = true ∧ vg1 = 1) ∨ (pos1 = false ∧ vg1 = 0)) ↔
      ((pos2 = true ∧ vg2 = 1) ∨ (pos2 = false ∧ vg2 = 0)) := by
  unfold compChecks at hcmp
  by_cases hpne : (pos1 != pos2) = true
  · simp only [hpne, ite_true, beq_iff_eq] at hcmp
    have hg12 : vg1 = vg2 := by
      have : g1.eval p env = g2.eval p env := by
        rw [← Defs.resolve_eval hd g1, hcmp, Defs.resolve_eval hd g2]
      rw [hg1, hg2] at this; cases this; rfl
    subst hg12
    cases pos1 <;> cases pos2 <;> rcases hvb1 with rfl | rfl <;>
      simp_all [fr_one_ne_zero, fr_one_ne_zero.symm]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hpne), Bool.or_eq_true] at hcmp
    have heq : pos1 = pos2 := by cases pos1 <;> cases pos2 <;> simp_all
    subst heq
    rcases hcmp with h21 | h12
    · have he := isNot_eval p hd h21
      simp only [Expr.eval_select, Expr.eval_const, hg2, hg1, Fr.ofInt_zero, Fr.ofInt_one,
        Option.bind_eq_bind, Option.bind_some] at he
      rcases hvb1 with rfl | rfl <;> cases pos1 <;>
        simp [asBool_zero, asBool_one] at he <;>
        subst he <;> simp [fr_one_ne_zero, fr_one_ne_zero.symm]
    · have he := isNot_eval p hd h12
      simp only [Expr.eval_select, Expr.eval_const, hg1, hg2, Fr.ofInt_zero, Fr.ofInt_one,
        Option.bind_eq_bind, Option.bind_some] at he
      rcases hvb2 with rfl | rfl <;> cases pos1 <;>
        simp [asBool_zero, asBool_one] at he <;>
        subst he <;> simp [fr_one_ne_zero, fr_one_ne_zero.symm]

private theorem eval_condBody_eq (p : Prims) {env : Env} {g tArm fArm : Expr} {vg : Fr}
    (hg : g.eval p env = some vg) (hvb : vg = 0 ∨ vg = 1) :
    (if tArm == fArm then tArm else Expr.select g tArm fArm).eval p env =
      (Expr.select g tArm fArm).eval p env := by
  by_cases hsame : (tArm == fArm) = true
  · simp only [hsame, ite_true]
    have := eq_of_beq hsame; subst this
    rcases hvb with rfl | rfl <;>
      simp only [Expr.eval_select, hg, asBool_zero, asBool_one, Option.bind_eq_bind, Option.bind_some,
        ite_true, Bool.false_eq_true, ite_false]
    · cases tArm.eval p env <;> rfl
    · cases tArm.eval p env <;> rfl
  · simp only [hsame, Bool.false_eq_true, ite_false]

private theorem mergeLtPairAt_spec (p : Prims) {D Dt : Defs} {env_s : Env} {f : Bounds.UB}
    {bound : List Var} (hd : Defs.Valid p D env_s) (hf : Bounds.Holds env_s f) {s t m : Stmt}
    (h : mergeLtPairAt D Dt f bound s t = some m) :
    s.isCheck = true ∧ t.isCheck = true ∧ m.isCheck = true ∧
      ∃ bt : Bool,
        (∀ env_t, Defs.Valid p Dt env_t → (∀ v, v ∉ bound → env_t v = env_s v) → checkOk p env_t t = bt) ∧
        checkOk p env_s m = (checkOk p env_s s && bt) := by
  unfold mergeLtPairAt at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨g1, pos1, a1, bits1, k1⟩, hs1, h⟩ := bind_some_elim h
  obtain ⟨⟨g2, pos2, a2, bits2, k2⟩, ht2, h⟩ := bind_some_elim h
  dsimp only at h
  cases hok : (bits1 == bits2 && k1 == k2 && compChecks D g1 pos1 g2 pos2 &&
      (g2.vars ++ a2.vars).all (fun v => !bound.contains v))
  · simp only [hok, Bool.not_false, ite_true] at h; cases h
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ite_false, Option.pure_def, Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨rfl, rfl⟩, hcmp⟩, hdisj⟩ := hok
    obtain ⟨hsChk, _, _, vg1, va1, hg1, hvb1, ha1, hok1⟩ := classifyLtCheck_spec p hd hf hs1
    obtain ⟨htChk, _, _, vg2, va2, hg2, hvb2, ha2, hok2⟩ := classifyLtCheck_spec_at p hf ht2
    have hdisj_mem : ∀ v ∈ g2.vars ++ a2.vars, v ∉ bound := fun v hv => by
      have := List.all_eq_true.mp hdisj v hv
      simpa using this
    let bt : Bool := if (pos2 = true ∧ vg2 = 1) ∨ (pos2 = false ∧ vg2 = 0) then
      Zkir.fitsBits va2 bits1 && decide (va2.val < (Fr.ofInt k1).val) else true
    refine ⟨hsChk, htChk, rfl, bt, fun env_t hdt hag =>
      hok2 env_t hdt (fun v hv => hag v (hdisj_mem v hv)), ?_⟩
    have hcomp := compChecks_spec p hd hg1 hg2 hvb1 hvb2 hcmp
    dsimp only [bt]
    rw [hok1]
    simp only [checkOk_assert]
    have hbody := eval_condBody_eq p (tArm := if pos1 then a1 else a2)
      (fArm := if pos1 then a2 else a1) hg1 hvb1
    have hlt_eq : (Expr.lt bits1 (if (if pos1 then (a1, a2) else (a2, a1)).1 ==
        (if pos1 then (a1, a2) else (a2, a1)).2 then (if pos1 then (a1, a2) else (a2, a1)).1
        else Expr.select g1 (if pos1 then (a1, a2) else (a2, a1)).1
          (if pos1 then (a1, a2) else (a2, a1)).2) (.const k1)).eval p env_s =
      (Expr.lt bits1 (.select g1 (if pos1 then a1 else a2) (if pos1 then a2 else a1))
        (.const k1)).eval p env_s := by
      cases pos1
      · simp only [Bool.false_eq_true, ite_false] at hbody ⊢; simp only [Expr.eval_lt, hbody]
      · simp only [ite_true] at hbody ⊢; simp only [Expr.eval_lt, hbody]
    rw [hlt_eq]
    cases pos1 <;> rcases hvb1 with rfl | rfl <;>
      cases hvb2 with
      | inl h0 =>
          subst h0
          cases pos2 <;> simp_all [asBool_zero, asBool_one,
            Option.bind_eq_bind, Fr.ofBool, fr_one_ne_zero, fr_one_ne_zero.symm]
      | inr h1 =>
          subst h1
          cases pos2 <;> simp_all [asBool_zero, asBool_one,
            Option.bind_eq_bind, Fr.ofBool, fr_one_ne_zero, fr_one_ne_zero.symm]

private theorem classifyCheck_spec_at (p : Prims) {Dt : Defs} {env_s : Env} {f : Bounds.UB}
    (hf : Bounds.Holds env_s f) {s : Stmt} {g a : Expr} {pos : Bool} {r : Range}
    (h : classifyCheck Dt f s = some (g, pos, a, r)) :
    s.isCheck = true ∧ r.holds 0 = true ∧
    ∃ vg va, g.eval p env_s = some vg ∧ (vg = 0 ∨ vg = 1) ∧ a.eval p env_s = some va ∧
      ∀ env_t, Defs.Valid p Dt env_t → (∀ v ∈ g.vars ++ a.vars, env_t v = env_s v) →
      checkOk p env_t s = if (pos = true ∧ vg = 1) ∨ (pos = false ∧ vg = 0) then r.holds va else true := by
  cases s with
  | constrain e r0 =>
      unfold classifyCheck at h
      by_cases hr0 : r0.holds 0 = true
      · simp only [hr0, Bool.not_true, Bool.false_eq_true, ite_false] at h
        cases hres : Dt.resolve e with
        | select g0 x y =>
            rw [hres] at h
            by_cases hy0 : (y == .const 0) = true
            · simp only [hy0, ite_true] at h
              by_cases hg : (Bounds.isBit f g0 && Bounds.totalB f g0 && Bounds.totalB f x) = true
              · simp only [hg, ite_true, Option.some.injEq, Prod.mk.injEq] at h
                simp only [Bool.and_eq_true] at hg
                obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                obtain ⟨vg, hvg⟩ := Bounds.totalB_eval p hf _ hg.1.2
                have hvb := Bounds.isBit_spec p hf hg.1.1 hvg
                obtain ⟨va, hva⟩ := Bounds.totalB_eval p hf _ hg.2
                refine ⟨rfl, hr0, vg, va, hvg, hvb, hva, fun env_t hdt hag => ?_⟩
                have hev : (Dt.resolve e).eval p env_t = e.eval p env_t := Defs.resolve_eval hdt e
                rw [hres] at hev
                have hvgt : g0.eval p env_t = some vg :=
                  (Expr.eval_congr_vars p g0 (fun v hv => hag v (by simp [hv]))).trans hvg
                have hvat : x.eval p env_t = some va :=
                  (Expr.eval_congr_vars p x (fun v hv => hag v (by simp [hv]))).trans hva
                simp only [checkOk_constrain, ← hev, eq_of_beq hy0]
                rcases hvb with rfl | rfl <;>
                  simp [Fr.ofInt_zero, hvgt, hvat, asBool_zero, asBool_one,
                    Option.bind_eq_bind, hr0, fr_one_ne_zero.symm]
              · simp [hg] at h
            · by_cases hx0 : (x == .const 0) = true
              · simp only [hy0, hx0, Bool.false_eq_true, ite_false, ite_true] at h
                by_cases hg : (Bounds.isBit f g0 && Bounds.totalB f g0 && Bounds.totalB f y) = true
                · simp only [hg, ite_true, Option.some.injEq, Prod.mk.injEq] at h
                  simp only [Bool.and_eq_true] at hg
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                  obtain ⟨vg, hvg⟩ := Bounds.totalB_eval p hf _ hg.1.2
                  have hvb := Bounds.isBit_spec p hf hg.1.1 hvg
                  obtain ⟨va, hva⟩ := Bounds.totalB_eval p hf _ hg.2
                  refine ⟨rfl, hr0, vg, va, hvg, hvb, hva, fun env_t hdt hag => ?_⟩
                  have hev : (Dt.resolve e).eval p env_t = e.eval p env_t := Defs.resolve_eval hdt e
                  rw [hres] at hev
                  have hvgt : g0.eval p env_t = some vg :=
                    (Expr.eval_congr_vars p g0 (fun v hv => hag v (by simp [hv]))).trans hvg
                  have hvat : y.eval p env_t = some va :=
                    (Expr.eval_congr_vars p y (fun v hv => hag v (by simp [hv]))).trans hva
                  simp only [checkOk_constrain, ← hev, eq_of_beq hx0]
                  rcases hvb with rfl | rfl <;>
                    simp [Fr.ofInt_zero, hvgt, hvat, asBool_zero, asBool_one,
                      Option.bind_eq_bind, hr0, fr_one_ne_zero]
                · simp [hg] at h
              · simp [hy0, hx0] at h
        | _ => rw [hres] at h; simp at h
      · simp [hr0] at h
  | _ => simp [classifyCheck] at h

private theorem classifyCheck_spec (p : Prims) {D : Defs} {env : Env} {f : Bounds.UB}
    (hd : Defs.Valid p D env) (hf : Bounds.Holds env f) {s : Stmt} {g a : Expr} {pos : Bool} {r : Range}
    (h : classifyCheck D f s = some (g, pos, a, r)) :
    s.isCheck = true ∧ r.holds 0 = true ∧
    ∃ vg va, g.eval p env = some vg ∧ (vg = 0 ∨ vg = 1) ∧ a.eval p env = some va ∧
      checkOk p env s = if (pos = true ∧ vg = 1) ∨ (pos = false ∧ vg = 0) then r.holds va else true := by
  obtain ⟨hc, hr, vg, va, hvg, hvb, hva, hall⟩ := classifyCheck_spec_at p hf h
  exact ⟨hc, hr, vg, va, hvg, hvb, hva, hall env hd (fun _ _ => rfl)⟩

theorem mergeCheckPairAt_spec (p : Prims) {D Dt : Defs} {env_s : Env} {f : Bounds.UB}
    {bound : List Var} (hd : Defs.Valid p D env_s) (hf : Bounds.Holds env_s f) {s t m : Stmt}
    (h : mergeCheckPairAt D Dt f bound s t = some m) :
    s.isCheck = true ∧ t.isCheck = true ∧ m.isCheck = true ∧
      ∃ bt : Bool,
        (∀ env_t, Defs.Valid p Dt env_t → (∀ v, v ∉ bound → env_t v = env_s v) → checkOk p env_t t = bt) ∧
        checkOk p env_s m = (checkOk p env_s s && bt) := by
  unfold mergeCheckPairAt at h
  cases hs1 : classifyCheck D f s with
  | none =>
      rw [hs1] at h
      exact mergeLtPairAt_spec p hd hf h
  | some p1 =>
      rcases p1 with ⟨g1, pos1, a1, r1⟩
      cases ht2 : classifyCheck Dt f t with
      | none =>
          rw [hs1, ht2] at h
          exact mergeLtPairAt_spec p hd hf h
      | some p2 =>
          rcases p2 with ⟨g2, pos2, a2, r2⟩
          rw [hs1, ht2] at h
          dsimp only at h
          cases hok : (r1.same r2 && compChecks D g1 pos1 g2 pos2 &&
              (g2.vars ++ a2.vars).all (fun v => !bound.contains v))
          · simp only [hok, Bool.not_false, ite_true] at h; cases h
          · simp only [hok, Bool.not_true, Bool.false_eq_true, ite_false, Option.pure_def, Option.some.injEq] at h
            subst h
            simp only [Bool.and_eq_true] at hok
            obtain ⟨⟨hsame, hcmp⟩, hdisj⟩ := hok
            have hr : r1 = r2 := Range.same_eq hsame
            subst hr
            obtain ⟨hsChk, _, vg1, va1, hg1, hvb1, ha1, hok1⟩ := classifyCheck_spec p hd hf hs1
            obtain ⟨htChk, _, vg2, va2, hg2, hvb2, ha2, hok2⟩ := classifyCheck_spec_at p hf ht2
            have hdisj_mem : ∀ v ∈ g2.vars ++ a2.vars, v ∉ bound := fun v hv => by
              have := List.all_eq_true.mp hdisj v hv
              simpa using this
            let bt : Bool := if (pos2 = true ∧ vg2 = 1) ∨ (pos2 = false ∧ vg2 = 0) then r1.holds va2 else true
            refine ⟨hsChk, htChk, rfl, bt, fun env_t hdt hag =>
              hok2 env_t hdt (fun v hv => hag v (hdisj_mem v hv)), ?_⟩
            have hcomp := compChecks_spec p hd hg1 hg2 hvb1 hvb2 hcmp
            dsimp only [bt]
            simp only [checkOk_constrain]
            have hbody := eval_condBody_eq p (tArm := if pos1 then a1 else a2)
              (fArm := if pos1 then a2 else a1) hg1 hvb1
            have hc_eq : (if (if pos1 then (a1, a2) else (a2, a1)).1 ==
                (if pos1 then (a1, a2) else (a2, a1)).2 then (if pos1 then (a1, a2) else (a2, a1)).1
                else Expr.select g1 (if pos1 then (a1, a2) else (a2, a1)).1
                  (if pos1 then (a1, a2) else (a2, a1)).2).eval p env_s =
              (Expr.select g1 (if pos1 then a1 else a2) (if pos1 then a2 else a1)).eval p env_s := by
              cases pos1
              · simp only [Bool.false_eq_true, ite_false] at hbody ⊢; exact hbody
              · simp only [ite_true] at hbody ⊢; exact hbody
            rw [hc_eq, hok1]
            cases pos1 <;> rcases hvb1 with rfl | rfl <;>
              cases hvb2 with
              | inl h0 =>
                  subst h0
                  cases pos2 <;>
                    simp [hg1, ha1, ha2, asBool_zero, asBool_one,
                      Option.bind_eq_bind, fr_one_ne_zero, fr_one_ne_zero.symm] at hcomp ⊢ <;>
                    try simp_all [fr_one_ne_zero, fr_one_ne_zero.symm]
              | inr h1 =>
                  subst h1
                  cases pos2 <;>
                    simp [hg1, ha1, ha2, asBool_zero, asBool_one,
                      Option.bind_eq_bind, fr_one_ne_zero, fr_one_ne_zero.symm] at hcomp ⊢ <;>
                    try simp_all [fr_one_ne_zero, fr_one_ne_zero.symm]

theorem findCheckPartner_spec (D : Defs) (f : Bounds.UB) (s : Stmt) :
    ∀ (Dt : Defs) (bound : List Var) (l : List Stmt) (m : Stmt) (l' : List Stmt),
      findCheckPartner D f s Dt bound l = some (m, l') →
      ∃ pre t post, l = pre ++ t :: post ∧ l' = pre ++ post ∧
        mergeCheckPairAt D (pre.foldl Defs.after Dt) f (bound ++ pre.flatMap Stmt.binds) s t = some m
  | _, _, [], _, _, h => by simp [findCheckPartner] at h
  | Dt, bound, t :: ts, m, l', h => by
      have later : (findCheckPartner D f s (Dt.after t) (bound ++ t.binds) ts).map (fun r => (r.1, t :: r.2)) = some (m, l') →
          ∃ pre t' post, t :: ts = pre ++ t' :: post ∧ l' = pre ++ post ∧
            mergeCheckPairAt D (pre.foldl Defs.after Dt) f (bound ++ pre.flatMap Stmt.binds) s t' = some m := by
        intro h'
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h'
        obtain ⟨⟨m', r⟩, hr, rfl, rfl⟩ := h'
        obtain ⟨pre, t', post, rfl, rfl, hm⟩ :=
          findCheckPartner_spec D f s (Dt.after t) (bound ++ t.binds) ts m' r hr
        refine ⟨t :: pre, t', post, rfl, rfl, ?_⟩
        simpa [List.foldl_cons, List.flatMap_cons, List.append_assoc] using hm
      simp only [findCheckPartner] at h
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
      runL step (mergeCheckGo n D f L) st = runL step L st
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, [], _, _, _ => rfl
  | n + 1, D, f, s :: rest, st, hD, hf => by
      simp only [mergeCheckGo]
      split
      · rename_i hcheck
        split
        · rename_i m rest' hfnd
          obtain ⟨pre, t, post, rfl, rfl, hm⟩ := findCheckPartner_spec D f s D [] rest m rest' hfnd
          simp only [List.nil_append] at hm
          obtain ⟨_, ht, hmc, bt, hbt, hok⟩ := mergeCheckPairAt_spec p hD hf hm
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

theorem shareBranchCheck_run (p : Prims) (c : Circuit) (inputs priv pub : List Fr) :
    (shareBranchCheck c).run p inputs priv pub = c.run p inputs priv pub := by
  simp only [Circuit.run, shareBranchCheck, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      rw [execAll_eq_runL, execAll_eq_runL,
        step_binds_ok (exec_stepOK p) (fun f st s s' hf h => (Bounds.stmt_exec p hf st).2 s' h)
          _ _ _ _ _ (Defs.valid_nil p _) (Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb)]

theorem shareBranchCheck_exec {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) (c : Circuit)
    (inputs : List Fr) (private_ : ω) (ledger : σ) :
    Exec.run p O (shareBranchCheck c) inputs private_ ledger = Exec.run p O c inputs private_ ledger := by
  simp only [Exec.run, shareBranchCheck, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      rw [steps_eq_runL, steps_eq_runL,
        step_binds_ok (step_stepOK p O) (fun f st s s' hf h => (Bounds.stmt_step p O hf st).2 s' h)
          _ _ _ _ _ (Defs.valid_nil p _) (Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb)]

theorem shareBranchCheck_sound : Pass.Sound shareBranchCheck :=
  ⟨fun p c i pr pu => by rw [shareBranchCheck_run],
   fun p O c i w l => by rw [shareBranchCheck_exec]⟩

private theorem mergeLtPairAt_check {D Dt : Defs} {f : Bounds.UB} {bound : List Var} {s t m : Stmt}
    (h : mergeLtPairAt D Dt f bound s t = some m) : m.ledgerProblem = none := by
  unfold mergeLtPairAt at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨_, _, h⟩ := bind_some_elim h
  obtain ⟨_, _, h⟩ := bind_some_elim h
  split at h
  · cases h
  · simp only [Option.pure_def, Option.some.injEq] at h; subst h; rfl

private theorem mergeCheckPairAt_check {D Dt : Defs} {f : Bounds.UB} {bound : List Var} {s t m : Stmt}
    (h : mergeCheckPairAt D Dt f bound s t = some m) : m.ledgerProblem = none := by
  unfold mergeCheckPairAt at h
  cases hs1 : classifyCheck D f s with
  | none => rw [hs1] at h; exact mergeLtPairAt_check h
  | some p1 =>
      cases ht2 : classifyCheck Dt f t with
      | none => rw [hs1, ht2] at h; exact mergeLtPairAt_check h
      | some p2 =>
          rw [hs1, ht2] at h
          dsimp only at h
          split at h
          · cases h
          · simp only [Option.pure_def, Option.some.injEq] at h; subst h; rfl

private theorem mergeCheckGo_ledgerProblem : ∀ (n : Nat) (D : Defs) (f : Bounds.UB) (L : List Stmt),
    (∀ s ∈ L, s.ledgerProblem = none) →
    ∀ s ∈ mergeCheckGo n D f L, s.ledgerProblem = none
  | 0, _, _, _, h => h
  | _ + 1, _, _, [], _ => by simp [mergeCheckGo]
  | n + 1, D, f, s :: rest, h => by
      simp only [mergeCheckGo]
      split
      · split
        · rename_i m rest' hf
          obtain ⟨pre, t, post, rfl, rfl, hm⟩ := findCheckPartner_spec D f s D [] rest m rest' hf
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact mergeCheckPairAt_check hm
          · exact mergeCheckGo_ledgerProblem n D f (pre ++ post)
              (fun y hy => h y (by simp only [List.mem_cons, List.mem_append] at hy ⊢; rcases hy with hy | hy <;> simp [hy])) x hx
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact h _ (by simp)
          · exact mergeCheckGo_ledgerProblem n D _ rest (fun y hy => h y (by simp [hy])) x hx
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact h _ (by simp)
        · exact mergeCheckGo_ledgerProblem n _ _ rest (fun y hy => h y (by simp [hy])) x hx

end ShareBranchOp

/-- `Circuit.shareBranchOp` is sound for all hash implementations (`Pass.Sound`). -/
theorem Circuit.shareBranchOp_sound : Pass.Sound Circuit.shareBranchOp :=
  ⟨fun p c i pr pu => by
      simp only [Circuit.shareBranchOp]
      exact (ShareBranchOp.shareBranchCheck_sound.run p _ i pr pu).trans
        (ShareBranchOp.shareBranchThash_sound.run p c i pr pu),
   fun p O c i pr l => by
      simp only [Circuit.shareBranchOp]
      exact (ShareBranchOp.shareBranchCheck_sound.exec p O _ i pr l).trans
        (ShareBranchOp.shareBranchThash_sound.exec p O c i pr l)⟩

/-- `Circuit.shareBranchOp` keeps every statement free of ledger problems. -/
theorem Circuit.shareBranchOp_ledgerProblem (c : Circuit)
    (h : ∀ s ∈ c.body.toList, s.ledgerProblem = none) :
    ∀ s ∈ c.shareBranchOp.body.toList, s.ledgerProblem = none := by
  simp only [Circuit.shareBranchOp, ShareBranchOp.shareBranchCheck,
    ShareBranchOp.shareBranchThash, List.toList_toArray]
  exact ShareBranchOp.mergeCheckGo_ledgerProblem _ [] _ _
    (ShareBranchOp.foldl_applyPair_ledgerProblem _ _ _ h)

end Damp.IR
