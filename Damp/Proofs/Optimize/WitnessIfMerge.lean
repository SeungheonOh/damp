/-
Soundness and ledger well-formedness of `Circuit.witnessIfMerge`
(`Damp/Optimize/WitnessIfMerge.lean`, `Pass.Sound`, `Pass.KeepsLedger`).
-/
import Damp.Optimize.WitnessIfMerge
import Damp.Proofs.Optimize.ShareHashes
import Damp.Proofs.Optimize.Bounds
import Damp.Proofs.Optimize.MergeChecks
import Damp.Proofs.LedgerAgreement
import Damp.Proofs.Optimize.LedgerSound

namespace Damp.IR
open Damp.Zkir (Prims Group Outcome)
open Damp.Exec

namespace WitnessIfMerge

/-! ## Basic helpers -/

private theorem bind_some_elim {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases hx : x with
  | none => simp [hx] at h
  | some a => simp only [hx, Option.bind_some] at h; exact ⟨a, rfl, h⟩

private theorem ite_some_none_eq_some {α : Type} {c : Prop} [Decidable c] {x y : α}
    (h : (if c then some x else none) = some y) : c ∧ x = y := by
  by_cases hc : c
  · simp only [hc, ite_true, Option.some.injEq] at h; exact ⟨hc, h⟩
  · simp [hc] at h

private theorem fr_one_ne_zero : (1 : Fr) ≠ 0 := by decide
private theorem asBool_zero : asBool (0 : Fr) = some false := rfl
private theorem asBool_one : asBool (1 : Fr) = some true := by decide

private theorem disjointVars_mem {xs ys : List Var} (h : LedgerIfMerge.disjointVars xs ys = true) :
    ∀ v ∈ xs, v ∉ ys := by
  intro v hv hmem
  have h1 := List.all_eq_true.mp h v hv
  simp [hmem] at h1

private theorem mBinds_eq_binds (t : Stmt) : t.mBinds = t.binds := by
  cases t <;> rfl

private theorem stepOK_exec {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    StepOK p Exec.State.env (Exec.step p O) where
  keeps _ _ t h u hu := Stmt.step_keeps t h u hu
  check st t ht := step_check p O st t ht
  bind st st' v _ e h := by
    simp only [Exec.step] at h
    cases he : e.eval p st.env with
    | none => simp [he] at h
    | some x => simp [he] at h; subst h; simp [Env.set]

private theorem defs_valid_forget (p : Prims) {D : Defs} {env : Env} (hD : D.Valid p env)
    (g : Expr) (name : String) (args : List Expr) (outs : List (Var × Option Range)) (sh : Shape) :
    (D.after (.witness g name args outs sh)).Valid p env := by
  intro v e hm
  simp only [Defs.after, List.mem_filter] at hm
  exact hD v e hm.1

private theorem defsAfterList_exec {p : Prims} :
    ∀ (l : List Stmt) (D : Defs) (s₁ s₂ : RunState),
      D.Valid p s₁.env → execAll p l s₁ = some s₂ →
      (LedgerIfMerge.defsAfterList D l).Valid p s₂.env
  | [], D, s₁, s₂, hD, h => by
      simp only [execAll, Option.some.injEq] at h; subst h; exact hD
  | st :: ss, D, s₁, s₂, hD, h => by
      simp only [execAll, Option.bind_eq_bind] at h
      obtain ⟨sm, hm, hrest⟩ := bind_some_elim h
      exact defsAfterList_exec ss (D.after st) sm s₂ (Defs.valid_after (exec_stepOK p) hD hm) hrest

private theorem boundsAfterList_exec {p : Prims} :
    ∀ (l : List Stmt) (f : Bounds.UB) (s₁ s₂ : RunState),
      Bounds.Holds s₁.env f → execAll p l s₁ = some s₂ →
      Bounds.Holds s₂.env (LedgerIfMerge.boundsAfterList f l)
  | [], f, s₁, s₂, hf, h => by
      simp only [execAll, Option.some.injEq] at h; subst h; exact hf
  | st :: ss, f, s₁, s₂, hf, h => by
      simp only [execAll, Option.bind_eq_bind] at h
      obtain ⟨sm, hm, hrest⟩ := bind_some_elim h
      exact boundsAfterList_exec ss (Bounds.stmt f st).2 sm s₂ ((Bounds.stmt_exec p hf st).2 sm hm) hrest

private theorem defsAfterList_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (l : List Stmt) (D : Defs) (s₁ s₂ : Exec.State ω σ),
      D.Valid p s₁.env → Exec.steps p O l s₁ = some s₂ →
      (LedgerIfMerge.defsAfterList D l).Valid p s₂.env
  | [], D, s₁, s₂, hD, h => by
      simp only [Exec.steps, Option.some.injEq] at h; subst h; exact hD
  | st :: ss, D, s₁, s₂, hD, h => by
      simp only [Exec.steps, Option.bind_eq_bind] at h
      obtain ⟨sm, hm, hrest⟩ := bind_some_elim h
      exact defsAfterList_steps p O ss (D.after st) sm s₂
        (Defs.valid_after (stepOK_exec p O) hD hm) hrest

private theorem boundsAfterList_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (l : List Stmt) (f : Bounds.UB) (s₁ s₂ : Exec.State ω σ),
      Bounds.Holds s₁.env f → Exec.steps p O l s₁ = some s₂ →
      Bounds.Holds s₂.env (LedgerIfMerge.boundsAfterList f l)
  | [], f, s₁, s₂, hf, h => by
      simp only [Exec.steps, Option.some.injEq] at h; subst h; exact hf
  | st :: ss, f, s₁, s₂, hf, h => by
      simp only [Exec.steps, Option.bind_eq_bind] at h
      obtain ⟨sm, hm, hrest⟩ := bind_some_elim h
      exact boundsAfterList_steps p O ss (Bounds.stmt f st).2 sm s₂
        ((Bounds.stmt_step p O hf st).2 sm hm) hrest

/-! ## `AgreeBelow`, `MaxVar`, and Congruence -/

/-- Agreement of `RunState` below variable bound `cap`. -/
def RunAgreeBelow (cap : Var) (s₁ s₂ : RunState) : Prop :=
  s₁.priv = s₂.priv ∧ s₁.pub = s₂.pub ∧ s₁.groups = s₂.groups ∧ ∀ v, v < cap → s₁.env v = s₂.env v

/-- Option lift of `RunAgreeBelow`. -/
def RunAgreeBelowOpt (cap : Var) (o₁ o₂ : Option RunState) : Prop :=
  match o₁, o₂ with
  | none, none => True
  | some s₁, some s₂ => RunAgreeBelow cap s₁ s₂
  | _, _ => False

/-- Agreement of `Exec.State` below variable bound `cap` (including `pub` and `groups`). -/
def ExecAgreeBelow {ω σ : Type} (cap : Var) (s₁ s₂ : Exec.State ω σ) : Prop :=
  s₁.priv = s₂.priv ∧ s₁.pub = s₂.pub ∧ s₁.groups = s₂.groups ∧
    s₁.private_ = s₂.private_ ∧ s₁.ledger = s₂.ledger ∧ ∀ v, v < cap → s₁.env v = s₂.env v

/-- Option lift of `ExecAgreeBelow`. -/
def ExecAgreeBelowOpt {ω σ : Type} (cap : Var) (o₁ o₂ : Option (Exec.State ω σ)) : Prop :=
  match o₁, o₂ with
  | none, none => True
  | some s₁, some s₂ => ExecAgreeBelow cap s₁ s₂
  | _, _ => False

private theorem runAgreeBelowOpt_trans {cap : Var} {a b c : Option RunState}
    (h₁ : RunAgreeBelowOpt cap a b) (h₂ : RunAgreeBelowOpt cap b c) : RunAgreeBelowOpt cap a c := by
  cases a <;> cases b <;> cases c <;> simp_all [RunAgreeBelowOpt, RunAgreeBelow]

private theorem runAgreeBelow_mono {c₁ c₂ : Var} {s₁ s₂ : RunState}
    (hc : c₁ ≤ c₂) (h : RunAgreeBelow c₂ s₁ s₂) : RunAgreeBelow c₁ s₁ s₂ :=
  ⟨h.1, h.2.1, h.2.2.1, fun v hv => h.2.2.2 v (Nat.lt_of_lt_of_le hv hc)⟩

private theorem execAgreeBelowOpt_trans {ω σ : Type} {cap : Var} {a b c : Option (Exec.State ω σ)}
    (h₁ : ExecAgreeBelowOpt cap a b) (h₂ : ExecAgreeBelowOpt cap b c) : ExecAgreeBelowOpt cap a c := by
  cases a <;> cases b <;> cases c <;> simp_all [ExecAgreeBelowOpt, ExecAgreeBelow]

private theorem execAgreeBelow_mono {ω σ : Type} {c₁ c₂ : Var} {s₁ s₂ : Exec.State ω σ}
    (hc : c₁ ≤ c₂) (h : ExecAgreeBelow c₂ s₁ s₂) : ExecAgreeBelow c₁ s₁ s₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun v hv => h.2.2.2.2.2 v (Nat.lt_of_lt_of_le hv hc)⟩

private theorem foldl_max_ge {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat),
      init ≤ xs.foldl (fun acc x => max acc (f x)) init ∧
      ∀ x ∈ xs, f x ≤ xs.foldl (fun acc x => max acc (f x)) init
  | [], init => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | x :: xs, init => by
      simp only [List.foldl_cons]
      have ⟨hinit, hmem⟩ := foldl_max_ge f xs (max init (f x))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) hinit, fun y hy => ?_⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact Nat.le_trans (Nat.le_max_right _ _) hinit
      · exact hmem y hy

mutual
private theorem exprMaxVar_mem : ∀ (e : Expr) (v : Var), v ∈ e.vars → v ≤ LedgerIfMerge.exprMaxVar e
  | .var w, v, hv => by simp [Expr.vars] at hv; subst hv; simp [LedgerIfMerge.exprMaxVar]
  | .const _, _, hv => by cases hv
  | .invalid _, _, hv => by cases hv
  | .neg a, v, hv => by simp only [LedgerIfMerge.exprMaxVar]; exact exprMaxVar_mem a v hv
  | .disclose a, v, hv => by simp only [LedgerIfMerge.exprMaxVar]; exact exprMaxVar_mem a v hv
  | .divmod _ _ a, v, hv => by simp only [LedgerIfMerge.exprMaxVar]; exact exprMaxVar_mem a v hv
  | .add a b, v, hv => by
      simp only [LedgerIfMerge.exprMaxVar, Expr.vars, List.mem_append] at hv ⊢
      rcases hv with h | h
      · exact Nat.le_trans (exprMaxVar_mem a v h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (exprMaxVar_mem b v h) (Nat.le_max_right _ _)
  | .mul a b, v, hv => by
      simp only [LedgerIfMerge.exprMaxVar, Expr.vars, List.mem_append] at hv ⊢
      rcases hv with h | h
      · exact Nat.le_trans (exprMaxVar_mem a v h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (exprMaxVar_mem b v h) (Nat.le_max_right _ _)
  | .lt _ a b, v, hv => by
      simp only [LedgerIfMerge.exprMaxVar, Expr.vars, List.mem_append] at hv ⊢
      rcases hv with h | h
      · exact Nat.le_trans (exprMaxVar_mem a v h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (exprMaxVar_mem b v h) (Nat.le_max_right _ _)
  | .eq a b, v, hv => by
      simp only [LedgerIfMerge.exprMaxVar, Expr.vars, List.mem_append] at hv ⊢
      rcases hv with h | h
      · exact Nat.le_trans (exprMaxVar_mem a v h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (exprMaxVar_mem b v h) (Nat.le_max_right _ _)
  | .select c a b, v, hv => by
      simp only [LedgerIfMerge.exprMaxVar, Expr.vars, List.mem_append] at hv ⊢
      rcases hv with (hc | ha) | hb
      · exact Nat.le_trans (exprMaxVar_mem c v hc) (Nat.le_max_left _ _)
      · exact Nat.le_trans (exprMaxVar_mem a v ha) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (exprMaxVar_mem b v hb) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .hash xs, v, hv => by simp only [LedgerIfMerge.exprMaxVar]; exact exprListMaxVar_mem xs v hv 0
  | .phash _ _ xs, v, hv => by simp only [LedgerIfMerge.exprMaxVar]; exact exprListMaxVar_mem xs v hv 0
private theorem exprListMaxVar_mem : ∀ (xs : List Expr) (v : Var), v ∈ Expr.varsList xs → ∀ init,
    v ≤ xs.foldl (fun acc e => max acc (LedgerIfMerge.exprMaxVar e)) init
  | [], _, hv, _ => by cases hv
  | x :: xs, v, hv, init => by
      simp only [Expr.varsList, List.mem_append] at hv
      simp only [List.foldl_cons]
      rcases hv with h | h
      · have h1 := exprMaxVar_mem x v h
        have h2 := (foldl_max_ge LedgerIfMerge.exprMaxVar xs (max init (LedgerIfMerge.exprMaxVar x))).1
        exact Nat.le_trans h1 (Nat.le_trans (Nat.le_max_right _ _) h2)
      · exact exprListMaxVar_mem xs v h (max init (LedgerIfMerge.exprMaxVar x))
end

private theorem exprList_vars_mem {xs : List Expr} {v : Var} (hv : v ∈ Expr.varsList xs) :
    ∃ x ∈ xs, v ∈ x.vars := by
  induction xs with
  | nil => cases hv
  | cons x xs ih =>
      simp only [Expr.varsList, List.mem_append] at hv
      rcases hv with h | h
      · exact ⟨x, by simp, h⟩
      · obtain ⟨y, hy, hvy⟩ := ih h; exact ⟨y, by simp [hy], hvy⟩

private theorem stmtMaxVar_uses : ∀ (s : Stmt) (v : Var), v ∈ s.mUses → v ≤ LedgerIfMerge.stmtMaxVar s
  | .bind _ _ e, v, hv => by
      simp only [Stmt.mUses] at hv
      exact Nat.le_trans (exprMaxVar_mem e v hv) (Nat.le_max_right _ _)
  | .assert c _, v, hv | .constrain c _, v, hv => by
      simp only [Stmt.mUses] at hv
      exact exprMaxVar_mem c v hv
  | .witness g _ args _ _, v, hv => by
      simp only [Stmt.mUses, List.mem_append] at hv
      rcases hv with hg | ha
      · exact Nat.le_trans (exprMaxVar_mem g v hg) (Nat.le_max_left _ _)
      · obtain ⟨x, hx, hvx⟩ := exprList_vars_mem ha
        have hm := (foldl_max_ge LedgerIfMerge.exprMaxVar args 0).2 x hx
        exact Nat.le_trans (exprMaxVar_mem x v hvx) (Nat.le_trans hm (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
  | .ledger g rs ops, v, hv => by
      simp only [Stmt.mUses, List.mem_append] at hv
      rcases hv with hg | ho
      · exact Nat.le_trans (exprMaxVar_mem g v hg) (Nat.le_max_left _ _)
      · simp only [opsVars, List.mem_flatMap] at ho
        obtain ⟨op, hop, e, he, hve⟩ := ho
        have h1 := exprMaxVar_mem e v hve
        have h2 := (foldl_max_ge LedgerIfMerge.exprMaxVar (op.encode Expr.const) 0).2 e he
        have h3 := (foldl_max_ge (fun op : Impact.Op Expr =>
          (op.encode Expr.const).foldl (fun a e => max a (LedgerIfMerge.exprMaxVar e)) 0) ops 0).2 op hop
        exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))

private theorem stmtMaxVar_binds : ∀ (s : Stmt) (v : Var), v ∈ s.mBinds → v ≤ LedgerIfMerge.stmtMaxVar s
  | .bind w _ _, v, hv => by simp [Stmt.mBinds] at hv; subst hv; exact Nat.le_max_left _ _
  | .assert .., _, hv | .constrain .., _, hv => by cases hv
  | .witness _ _ _ outs _, v, hv => by
      simp only [Stmt.mBinds, List.mem_map] at hv
      obtain ⟨p, hp, rfl⟩ := hv
      exact Nat.le_trans ((foldl_max_ge Prod.fst outs 0).2 p hp)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .ledger _ rs _, v, hv => by
      simp only [Stmt.mBinds] at hv
      exact Nat.le_trans ((foldl_max_ge id rs 0).2 v hv)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

/-- Predicate: every variable used or bound in `stmts` is strictly below `cap`. -/
def VarsBelow (cap : Var) (stmts : List Stmt) : Prop :=
  ∀ s ∈ stmts, ∀ v ∈ s.mUses ++ s.mBinds, v < cap

private theorem maxCircuitVar_varsBelow (c : Circuit) :
    VarsBelow (LedgerIfMerge.maxCircuitVar c + 1) c.body.toList := by
  intro s hs v hv
  have h1 : LedgerIfMerge.stmtMaxVar s ≤ LedgerIfMerge.maxCircuitVar c := by
    have hmb := (foldl_max_ge LedgerIfMerge.stmtMaxVar c.body.toList 0).2 s (by simpa using hs)
    exact Nat.le_trans hmb (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have h2 : v ≤ LedgerIfMerge.stmtMaxVar s := by
    rcases List.mem_append.mp hv with hu | hb
    · exact stmtMaxVar_uses s v hu
    · exact stmtMaxVar_binds s v hb
  exact Nat.lt_succ_of_le (Nat.le_trans h2 h1)

private theorem maxCircuitVar_outputs (c : Circuit) :
    ∀ e ∈ c.outputs, ∀ v ∈ e.vars, v < LedgerIfMerge.maxCircuitVar c + 1 := by
  intro e he v hv
  have h1 : LedgerIfMerge.exprMaxVar e ≤ LedgerIfMerge.maxCircuitVar c := by
    have hmo := (foldl_max_ge LedgerIfMerge.exprMaxVar c.outputs 0).2 e he
    exact Nat.le_trans hmo (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  exact Nat.lt_succ_of_le (Nat.le_trans (exprMaxVar_mem e v hv) h1)

private theorem agree_env_set {cap : Var} {e₁ e₂ : Env} (h : ∀ v, v < cap → e₁ v = e₂ v)
    (r : Var) (x : Fr) : ∀ v, v < cap → (e₁.set r x) v = (e₂.set r x) v := by
  intro v hv
  by_cases huv : v = r <;> simp [Env.set, huv]
  exact h v hv

private theorem agree_assign {cap : Var} :
    ∀ (rs : List (Var × Option Range)) (xs : List Fr) (e₁ e₂ : Env),
      (∀ v, v < cap → e₁ v = e₂ v) →
      (match Exec.assign e₁ rs xs, Exec.assign e₂ rs xs with
       | none, none => True
       | some r₁, some r₂ => ∀ v, v < cap → r₁ v = r₂ v
       | _, _ => False)
  | [], [], _, _, h => by simp [Exec.assign]; exact h
  | [], _ :: _, _, _, _ => by simp [Exec.assign]
  | _ :: _, [], _, _, _ => by simp [Exec.assign]
  | (r, rg) :: rs, x :: xs, e₁, e₂, h => by
      simp only [Exec.assign]
      cases rg with
      | none => exact agree_assign rs xs (e₁.set r x) (e₂.set r x) (agree_env_set h r x)
      | some rng =>
          by_cases hr : rng.holds x
          · simp only [hr, ite_true]
            exact agree_assign rs xs (e₁.set r x) (e₂.set r x) (agree_env_set h r x)
          · simp [hr]

private theorem agree_readAll {cap : Var} :
    ∀ (act : Bool) (outs : List (Var × Option Range)) (e₁ e₂ : Env) (priv : List Fr),
      (∀ v, v < cap → e₁ v = e₂ v) →
      (match readAll act e₁ outs priv, readAll act e₂ outs priv with
       | none, none => True
       | some (r₁, p₁), some (r₂, p₂) => p₁ = p₂ ∧ ∀ v, v < cap → r₁ v = r₂ v
       | _, _ => False)
  | _, [], e₁, e₂, priv, h => ⟨rfl, h⟩
  | act, (r, rg) :: outs, e₁, e₂, priv, h => by
      simp only [readAll, Option.bind_eq_bind]
      cases h1 : Zkir.readOne act priv with
      | none => simp
      | some xp =>
          simp only [Option.bind_some]
          cases rg with
          | none => exact agree_readAll act outs (e₁.set r xp.1) (e₂.set r xp.1) xp.2 (agree_env_set h r xp.1)
          | some rng =>
              by_cases hr : rng.holds xp.1
              · simp only [hr, ite_true]
                exact agree_readAll act outs (e₁.set r xp.1) (e₂.set r xp.1) xp.2 (agree_env_set h r xp.1)
              · simp [hr]

private theorem ledgerGroups_congr {p : Prims} {e₁ e₂ : Env} {act : Bool} {ops : List (Impact.Op Expr)}
    (h : ∀ v ∈ opsVars ops, e₁ v = e₂ v) :
    ledgerGroups p e₁ act ops = ledgerGroups p e₂ act ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
      simp only [ledgerGroups, Option.bind_eq_bind]
      have hl : Expr.evalList p e₁ (op.encode Expr.const) = Expr.evalList p e₂ (op.encode Expr.const) :=
        Expr.evalList_congr_vars p _ fun v hv => by
          obtain ⟨e, he, hve⟩ := exprList_vars_mem hv
          exact h v (by simp only [opsVars, List.mem_flatMap]; exact ⟨op, by simp, e, he, hve⟩)
      rw [hl]
      cases Expr.evalList p e₂ (op.encode Expr.const) with
      | none => rfl
      | some vals =>
          have ihr := ih fun v hv => h v (by
            simp only [opsVars, List.mem_flatMap] at hv ⊢
            obtain ⟨op', hop', e, he, hve⟩ := hv
            exact ⟨op', by simp [hop'], e, he, hve⟩)
          simp only [Option.bind_some, ihr]

private theorem request_congr {p : Prims} {e₁ e₂ : Env} {ops : List (Impact.Op Expr)}
    (h : ∀ v ∈ opsVars ops, e₁ v = e₂ v) :
    Exec.request p e₁ ops = Exec.request p e₂ ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
      simp only [Exec.request, Option.bind_eq_bind]
      have hm : op.mapM (Expr.eval p e₁) = op.mapM (Expr.eval p e₂) :=
        Impact.Op.mapM_congr op fun e he => Expr.eval_congr_vars p e fun v hv => by
          exact h v (by simp only [opsVars, List.mem_flatMap]; exact ⟨op, by simp, e, he, hv⟩)
      rw [hm]
      cases op.mapM (Expr.eval p e₂) with
      | none => rfl
      | some _ =>
          have ihr := ih fun v hv => h v (by
            simp only [opsVars, List.mem_flatMap] at hv ⊢
            obtain ⟨op', hop', e, he, hve⟩ := hv
            exact ⟨op', by simp [hop'], e, he, hve⟩)
          simp only [Option.bind_some, ihr]

private theorem stmt_exec_agreeBelow (p : Prims) {cap : Var} {s₁ s₂ : RunState}
    (h : RunAgreeBelow cap s₁ s₂) {st : Stmt} (hu : ∀ v ∈ st.mUses, v < cap) :
    RunAgreeBelowOpt cap (st.exec p s₁) (st.exec p s₂) := by
  obtain ⟨hpr, hpu, hgr, he⟩ := h
  cases st with
  | bind v hint e =>
      have hev : e.eval p s₁.env = e.eval p s₂.env :=
        Expr.eval_congr_vars p e fun w hw => he w (hu w (by simp [Stmt.mUses, hw]))
      simp only [Stmt.exec, hev, Option.bind_eq_bind]
      cases e.eval p s₂.env with
      | none => trivial
      | some x => exact ⟨hpr, hpu, hgr, agree_env_set he v x⟩
  | assert c msg =>
      have hc : c.eval p s₁.env = c.eval p s₂.env :=
        Expr.eval_congr_vars p c fun w hw => he w (hu w (by simp [Stmt.mUses, hw]))
      simp only [Stmt.exec, hc, Option.bind_eq_bind]
      cases c.eval p s₂.env with
      | none => simp [RunAgreeBelowOpt]
      | some cv =>
          simp only [Option.bind_some]
          cases asBool cv with
          | none => simp [RunAgreeBelowOpt]
          | some cb =>
              cases cb
              · simp [RunAgreeBelowOpt]
              · simp [RunAgreeBelowOpt, RunAgreeBelow, hpr, hpu, hgr]; exact he
  | constrain e r =>
      have hev : e.eval p s₁.env = e.eval p s₂.env :=
        Expr.eval_congr_vars p e fun w hw => he w (hu w (by simp [Stmt.mUses, hw]))
      simp only [Stmt.exec, hev, Option.bind_eq_bind]
      cases e.eval p s₂.env with
      | none => simp [RunAgreeBelowOpt]
      | some x =>
          by_cases hx : r.holds x
          · simp [hx, RunAgreeBelowOpt, RunAgreeBelow, hpr, hpu, hgr]; exact he
          · simp [hx, RunAgreeBelowOpt]
  | witness g name args outs sh =>
      have hg : g.eval p s₁.env = g.eval p s₂.env :=
        Expr.eval_congr_vars p g fun w hw => he w (hu w (by simp [Stmt.mUses, hw]))
      simp only [Stmt.exec, hg, hpr, Option.bind_eq_bind]
      cases g.eval p s₂.env with
      | none => simp [RunAgreeBelowOpt]
      | some gv =>
          simp only [Option.bind_some]
          by_cases hoe : outs.isEmpty
          · simp only [hoe, ite_true]; exact ⟨hpr, hpu, hgr, he⟩
          · simp only [hoe, Bool.false_eq_true, ite_false]
            cases asBool gv with
            | none => simp [RunAgreeBelowOpt]
            | some cb =>
                have hra := agree_readAll cb outs s₁.env s₂.env s₂.priv he
                cases h1 : readAll cb s₁.env outs s₂.priv <;>
                  cases h2 : readAll cb s₂.env outs s₂.priv <;>
                  simp_all [RunAgreeBelowOpt, RunAgreeBelow]
  | ledger g rs ops =>
      have hg : g.eval p s₁.env = g.eval p s₂.env :=
        Expr.eval_congr_vars p g fun w hw => he w (hu w (by simp [Stmt.mUses, hw]))
      simp only [Stmt.exec, hg, hpu, Option.bind_eq_bind]
      cases g.eval p s₂.env with
      | none => simp [RunAgreeBelowOpt]
      | some gv =>
          simp only [Option.bind_some]
          by_cases hemp : (rs.isEmpty && ops.isEmpty) = true
          · simp only [hemp, ite_true]; exact ⟨hpr, hpu, hgr, he⟩
          · simp only [hemp, Bool.false_eq_true, ite_false]
            cases asBool gv with
            | none => simp [RunAgreeBelowOpt]
            | some cb =>
                simp only [Option.bind_some]
                have hra := agree_readAll cb (rs.map fun v => (v, none)) s₁.env s₂.env s₂.pub he
                cases h1 : readAll cb s₁.env (rs.map fun v => (v, none)) s₂.pub with
                | none => cases h2 : readAll cb s₂.env (rs.map fun v => (v, none)) s₂.pub <;> simp_all [RunAgreeBelowOpt]
                | some rp1 =>
                    cases h2 : readAll cb s₂.env (rs.map fun v => (v, none)) s₂.pub with
                    | none => simp_all
                    | some rp2 =>
                        rw [h1, h2] at hra
                        obtain ⟨hpu', henv⟩ := hra
                        simp only [Option.bind_some]
                        have hlg : ledgerGroups p rp1.1 cb ops = ledgerGroups p rp2.1 cb ops :=
                          ledgerGroups_congr fun v hv => henv v (hu v (by simp [Stmt.mUses, hv]))
                        rw [hlg]
                        cases ledgerGroups p rp2.1 cb ops with
                        | none => simp [RunAgreeBelowOpt]
                        | some gs =>
                            simp only [Option.bind_some, RunAgreeBelowOpt, RunAgreeBelow]
                            exact ⟨hpr, hpu', by rw [hgr], henv⟩

private theorem execAll_agreeBelow (p : Prims) {cap : Var} :
    ∀ (l : List Stmt) (_hl : VarsBelow cap l) {s₁ s₂ : RunState},
      RunAgreeBelow cap s₁ s₂ → RunAgreeBelowOpt cap (execAll p l s₁) (execAll p l s₂)
  | [], _, _, _, h => h
  | st :: rest, hl, s₁, s₂, h => by
      have hs1 := stmt_exec_agreeBelow p h (fun v hv => hl st (by simp) v (List.mem_append.mpr (Or.inl hv)))
      simp only [execAll, Option.bind_eq_bind]
      cases he1 : st.exec p s₁ with
      | none =>
          cases he2 : st.exec p s₂ with
          | none => trivial
          | some _ => rw [he1, he2] at hs1; exact False.elim hs1
      | some s1' =>
          cases he2 : st.exec p s₂ with
          | none => rw [he1, he2] at hs1; exact False.elim hs1
          | some s2' =>
              rw [he1, he2] at hs1
              exact execAll_agreeBelow p rest (fun x hx => hl x (by simp [hx])) hs1

private theorem stmt_step_agreeBelow {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {cap : Var} {s₁ s₂ : Exec.State ω σ} (h : ExecAgreeBelow cap s₁ s₂) {st : Stmt}
    (hu : ∀ v ∈ st.mUses, v < cap) :
    ExecAgreeBelowOpt cap (Exec.step p O s₁ st) (Exec.step p O s₂ st) := by
  obtain ⟨hpr, hpu, hgr, hps, hl, he⟩ := h
  cases st with
  | bind v hint e =>
      have hev : e.eval p s₁.env = e.eval p s₂.env :=
        Expr.eval_congr_vars p e fun w hw => he w (hu w (by simp [Stmt.mUses, hw]))
      simp only [Exec.step, hev, Option.bind_eq_bind]
      cases e.eval p s₂.env with
      | none => trivial
      | some x => exact ⟨hpr, hpu, hgr, hps, hl, agree_env_set he v x⟩
  | assert c msg =>
      have hc : c.eval p s₁.env = c.eval p s₂.env :=
        Expr.eval_congr_vars p c fun w hw => he w (hu w (by simp [Stmt.mUses, hw]))
      simp only [Exec.step, hc, Option.bind_eq_bind]
      cases c.eval p s₂.env with
      | none => simp [ExecAgreeBelowOpt]
      | some cv =>
          simp only [Option.bind_some]
          cases asBool cv with
          | none => simp [ExecAgreeBelowOpt]
          | some cb =>
              cases cb
              · simp [ExecAgreeBelowOpt]
              · simp [ExecAgreeBelowOpt, ExecAgreeBelow, hpr, hpu, hgr, hps, hl]; exact he
  | constrain e r =>
      have hev : e.eval p s₁.env = e.eval p s₂.env :=
        Expr.eval_congr_vars p e fun w hw => he w (hu w (by simp [Stmt.mUses, hw]))
      simp only [Exec.step, hev, Option.bind_eq_bind]
      cases e.eval p s₂.env with
      | none => simp [ExecAgreeBelowOpt]
      | some x =>
          by_cases hx : r.holds x
          · simp [hx, ExecAgreeBelowOpt, ExecAgreeBelow, hpr, hpu, hgr, hps, hl]; exact he
          · simp [hx, ExecAgreeBelowOpt]
  | witness g name args outs sh =>
      have hg : g.eval p s₁.env = g.eval p s₂.env :=
        Expr.eval_congr_vars p g fun w hw => he w (hu w (by simp [Stmt.mUses, hw]))
      have ha : Expr.evalList p s₁.env args = Expr.evalList p s₂.env args :=
        Expr.evalList_congr_vars p args fun w hw => he w (hu w (by simp [Stmt.mUses, hw]))
      simp only [Exec.step, hg, ha, hps, hl, Option.bind_eq_bind]
      cases g.eval p s₂.env with
      | none => simp [ExecAgreeBelowOpt]
      | some gv =>
          simp only [Option.bind_some]
          by_cases hoe : outs.isEmpty = true
          · simp only [hoe, ite_true]
            by_cases h1 : gv = 1
            · simp only [h1, ite_true]
              cases Expr.evalList p s₂.env args with
              | none => simp [ExecAgreeBelowOpt]
              | some av =>
                  simp only [Option.bind_some]
                  cases O.witness name av s₂.private_ s₂.ledger with
                  | none => simp [ExecAgreeBelowOpt]
                  | some wl =>
                      by_cases hve : wl.1.isEmpty = true
                      · simp only [Option.bind_some, hve, ite_true, ExecAgreeBelowOpt]
                        exact ⟨hpr, hpu, hgr, rfl, rfl, he⟩
                      · simp only [Option.bind_some, ite_eq_right hve, ExecAgreeBelowOpt]
            · simp only [h1, ite_false]; exact ⟨hpr, hpu, hgr, hps, hl, he⟩
          · simp only [hoe, Bool.false_eq_true, ite_false]
            cases asBool gv with
            | none => simp [ExecAgreeBelowOpt]
            | some cb =>
                cases cb
                · simp only [Option.bind_some, Bool.false_eq_true, ite_false]
                  have hag := agree_assign outs (outs.map fun _ => 0) s₁.env s₂.env he
                  cases ha1 : Exec.assign s₁.env outs (outs.map fun _ => 0) <;>
                    cases ha2 : Exec.assign s₂.env outs (outs.map fun _ => 0) <;>
                    simp_all [ExecAgreeBelowOpt, ExecAgreeBelow]
                · simp only [Option.bind_some, ite_true]
                  cases Expr.evalList p s₂.env args with
                  | none => simp [ExecAgreeBelowOpt]
                  | some av =>
                      simp only [Option.bind_some]
                      cases O.witness name av s₂.private_ s₂.ledger with
                      | none => simp [ExecAgreeBelowOpt]
                      | some wl =>
                          have hag := agree_assign outs wl.1 s₁.env s₂.env he
                          cases ha1 : Exec.assign s₁.env outs wl.1 <;>
                            cases ha2 : Exec.assign s₂.env outs wl.1 <;>
                            simp_all [ExecAgreeBelowOpt, ExecAgreeBelow]
  | ledger g rs ops =>
      have hg : g.eval p s₁.env = g.eval p s₂.env :=
        Expr.eval_congr_vars p g fun w hw => he w (hu w (by simp [Stmt.mUses, hw]))
      have hreq : Exec.request p s₁.env ops = Exec.request p s₂.env ops :=
        request_congr fun v hv => he v (hu v (by simp [Stmt.mUses, hv]))
      simp only [Exec.step, hg, hreq, hl, Option.bind_eq_bind]
      cases g.eval p s₂.env with
      | none => simp [ExecAgreeBelowOpt]
      | some gv =>
          simp only [Option.bind_some]
          by_cases hemp : (rs.isEmpty && ops.isEmpty) = true
          · simp only [hemp, ite_true]; exact ⟨hpr, hpu, hgr, hps, hl, he⟩
          · simp only [hemp, Bool.false_eq_true, ite_false]
            cases asBool gv with
            | none => simp [ExecAgreeBelowOpt]
            | some cb =>
                cases cb
                · simp only [Option.bind_some, Bool.false_eq_true, ite_false]
                  have hag := agree_assign (rs.map fun v => (v, none)) (rs.map fun _ => 0) s₁.env s₂.env he
                  cases ha1 : Exec.assign s₁.env (rs.map fun v => (v, none)) (rs.map fun _ => 0) with
                  | none =>
                      cases ha2 : Exec.assign s₂.env (rs.map fun v => (v, none)) (rs.map fun _ => 0) <;>
                        simp_all [ExecAgreeBelowOpt]
                  | some env1 =>
                      cases ha2 : Exec.assign s₂.env (rs.map fun v => (v, none)) (rs.map fun _ => 0) with
                      | none => simp_all
                      | some env2 =>
                          rw [ha1, ha2] at hag
                          simp only [Option.bind_some]
                          have hlg : ledgerGroups p env1 false ops = ledgerGroups p env2 false ops :=
                            ledgerGroups_congr fun v hv => hag v (hu v (by simp [Stmt.mUses, hv]))
                          rw [hlg]
                          cases ledgerGroups p env2 false ops with
                          | none => simp [ExecAgreeBelowOpt]
                          | some gs =>
                              simp only [Option.bind_some, ExecAgreeBelowOpt, ExecAgreeBelow]
                              exact ⟨hpr, by rw [hpu], by rw [hgr], hps, rfl, hag⟩
                · simp only [Option.bind_some, ite_true]
                  cases Exec.request p s₂.env ops with
                  | none => simp [ExecAgreeBelowOpt]
                  | some req =>
                      simp only [Option.bind_some]
                      cases O.ledger req s₂.ledger with
                      | none => simp [ExecAgreeBelowOpt]
                      | some res =>
                          simp only [Option.bind_some]
                          have hag := agree_assign (rs.map fun v => (v, none)) res.1 s₁.env s₂.env he
                          cases ha1 : Exec.assign s₁.env (rs.map fun v => (v, none)) res.1 with
                          | none =>
                              cases ha2 : Exec.assign s₂.env (rs.map fun v => (v, none)) res.1 <;>
                                simp_all [ExecAgreeBelowOpt]
                          | some env1 =>
                              cases ha2 : Exec.assign s₂.env (rs.map fun v => (v, none)) res.1 with
                              | none => simp_all
                              | some env2 =>
                                  rw [ha1, ha2] at hag
                                  simp only [Option.bind_some]
                                  have hlg : ledgerGroups p env1 true ops = ledgerGroups p env2 true ops :=
                                    ledgerGroups_congr fun v hv => hag v (hu v (by simp [Stmt.mUses, hv]))
                                  rw [hlg]
                                  cases ledgerGroups p env2 true ops with
                                  | none => simp [ExecAgreeBelowOpt]
                                  | some gs =>
                                      simp only [Option.bind_some, ExecAgreeBelowOpt, ExecAgreeBelow]
                                      exact ⟨hpr, by rw [hpu], by rw [hgr], hps, rfl, hag⟩

private theorem steps_agreeBelow {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) {cap : Var} :
    ∀ (l : List Stmt) (_hl : VarsBelow cap l) {s₁ s₂ : Exec.State ω σ},
      ExecAgreeBelow cap s₁ s₂ → ExecAgreeBelowOpt cap (Exec.steps p O l s₁) (Exec.steps p O l s₂)
  | [], _, _, _, h => h
  | st :: rest, hl, s₁, s₂, h => by
      have hs1 := stmt_step_agreeBelow p O h (fun v hv => hl st (by simp) v (List.mem_append.mpr (Or.inl hv)))
      simp only [Exec.steps, Option.bind_eq_bind]
      cases he1 : Exec.step p O s₁ st with
      | none =>
          cases he2 : Exec.step p O s₂ st with
          | none => trivial
          | some _ => rw [he1, he2] at hs1; exact False.elim hs1
      | some s1' =>
          cases he2 : Exec.step p O s₂ st with
          | none => rw [he1, he2] at hs1; exact False.elim hs1
          | some s2' =>
              rw [he1, he2] at hs1
              exact steps_agreeBelow p O rest (fun x hx => hl x (by simp [hx])) hs1

/-! ## Guards and `zeroVars` Commutation -/

private theorem isNot_eval {p : Prims} {D : Defs} {env : Env} (hD : D.Valid p env)
    {a b : Expr} (hn : D.isNot a b = true) :
    a.eval p env = (Expr.select b (.const 0) (.const 1)).eval p env := by
  simp only [Defs.isNot, beq_iff_eq] at hn
  rw [← Defs.resolve_eval hD a, hn]

private theorem compGuards_eval {p : Prims} {D : Defs} {f : Bounds.UB} {env : Env}
    (hD : D.Valid p env) (hf : Bounds.Holds env f) {g₁ g₂ : Expr}
    (hbit : Bounds.isBit f g₁ = true) (htot : Bounds.totalB f g₁ = true)
    (hnot : D.isNot g₂ g₁ = true ∨ D.isNot g₁ g₂ = true) :
    (g₁.eval p env = some 1 ∧ g₂.eval p env = some 0) ∨
      (g₁.eval p env = some 0 ∧ g₂.eval p env = some 1) := by
  obtain ⟨x₁, hx₁⟩ := Bounds.totalB_eval p hf g₁ htot
  have h01 := Bounds.isBit_spec p hf hbit hx₁
  rcases hnot with hn | hn
  · have he := isNot_eval hD hn
    rcases h01 with rfl | rfl
    · exact Or.inr ⟨hx₁, by simp [he, Expr.eval, hx₁, asBool_zero, Fr.ofInt_one]⟩
    · exact Or.inl ⟨hx₁, by simp [he, Expr.eval, hx₁, asBool_one, Fr.ofInt_zero]⟩
  · have he := isNot_eval hD hn
    simp only [Expr.eval, Option.bind_eq_bind, Option.pure_def, Fr.ofInt_zero, Fr.ofInt_one] at he
    cases hg2 : g₂.eval p env with
    | none => simp [hg2, hx₁] at he
    | some v₂ =>
        simp only [hg2, Option.bind_some] at he
        cases hb2 : asBool v₂ with
        | none => simp [hb2, hx₁] at he
        | some b2 =>
            simp only [hb2, Option.bind_some] at he
            cases b2
            · have hv0 : v₂ = 0 := by
                unfold asBool at hb2
                split at hb2
                · assumption
                · split at hb2 <;> simp at hb2
              simp only [Bool.false_eq_true, ite_false, hx₁, Option.some.injEq] at he
              exact Or.inl ⟨by rw [hx₁, he], by rw [hv0]⟩
            · have hv1 : v₂ = 1 := by
                unfold asBool at hb2
                split at hb2
                · simp at hb2
                · split at hb2
                  · assumption
                  · simp at hb2
              simp only [ite_true, hx₁, Option.some.injEq] at he
              exact Or.inr ⟨by rw [hx₁, he], by rw [hv1]⟩

private def zeroVars (rs : List Var) (env : Env) : Env :=
  fun w => if rs.contains w then 0 else env w

private theorem zeroVars_eq_of_mem {rs : List Var} {env : Env} {w : Var} (hw : w ∈ rs) :
    zeroVars rs env w = 0 := by simp [zeroVars, hw]

private theorem zeroVars_eq_of_not_mem {rs : List Var} {env : Env} {w : Var} (hw : w ∉ rs) :
    zeroVars rs env w = env w := by simp [zeroVars, hw]

private theorem zeroVars_set_comm {rs : List Var} {v : Var} (hv : v ∉ rs) (x : Fr) (env : Env) :
    zeroVars rs (env.set v x) = (zeroVars rs env).set v x := by
  funext w
  by_cases h1 : w ∈ rs <;> by_cases h2 : w = v <;> simp_all [zeroVars, Env.set]

private theorem zeroVars_comm (rs₁ rs₂ : List Var) (env : Env) :
    zeroVars rs₁ (zeroVars rs₂ env) = zeroVars rs₂ (zeroVars rs₁ env) := by
  funext w
  by_cases h1 : w ∈ rs₁ <;> by_cases h2 : w ∈ rs₂ <;> simp [zeroVars, h1, h2]

private theorem zeroVars_cons (v : Var) (rs : List Var) (env : Env) :
    zeroVars rs (env.set v 0) = zeroVars (v :: rs) env := by
  funext w
  by_cases h1 : w ∈ rs <;> by_cases h2 : w = v <;> simp_all [zeroVars, Env.set]

private theorem readAll_false_eq :
    ∀ (outs : List (Var × Option Range)) (env : Env) (priv : List Fr),
      outs.all (fun (_, r) => r.all (fun rng => rng.holds 0)) = true →
      readAll false env outs priv = some (zeroVars (outs.map Prod.fst) env, priv)
  | [], env, priv, _ => by
      have hnil : zeroVars [] env = env := funext fun _ => rfl
      simp [readAll, hnil]
  | (r, rg) :: rest, env, priv, hall => by
      simp only [List.all_cons, Bool.and_eq_true] at hall
      simp only [readAll, Zkir.readOne, Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.bind_some]
      cases rg with
      | none =>
          rw [readAll_false_eq rest (env.set r 0) priv hall.2, zeroVars_cons]
          rfl
      | some rng =>
          have h0 : rng.holds 0 = true := by simpa using hall.1
          simp only [h0, ite_true]
          rw [readAll_false_eq rest (env.set r 0) priv hall.2, zeroVars_cons]
          rfl

private theorem assign_false_eq :
    ∀ (outs : List (Var × Option Range)) (env : Env),
      outs.all (fun (_, r) => r.all (fun rng => rng.holds 0)) = true →
      Exec.assign env outs (outs.map fun _ => 0) = some (zeroVars (outs.map Prod.fst) env)
  | [], env, _ => by
      have hnil : zeroVars [] env = env := funext fun _ => rfl
      simp [Exec.assign, hnil]
  | (r, rg) :: rest, env, hall => by
      simp only [List.all_cons, Bool.and_eq_true] at hall
      simp only [List.map_cons, Exec.assign]
      cases rg with
      | none => rw [assign_false_eq rest (env.set r 0) hall.2, zeroVars_cons]
      | some rng =>
          have h0 : rng.holds 0 = true := by simpa using hall.1
          simp only [h0, ite_true]
          rw [assign_false_eq rest (env.set r 0) hall.2, zeroVars_cons]

private theorem readAll_zeroVars (rs : List Var) :
    ∀ (act : Bool) (outs : List (Var × Option Range)) (env : Env) (priv : List Fr),
      (∀ v ∈ rs, v ∉ outs.map Prod.fst) →
      readAll act (zeroVars rs env) outs priv =
        (readAll act env outs priv).map fun (e', p') => (zeroVars rs e', p')
  | _, [], _, _, _ => rfl
  | act, (v, rg) :: rest, env, priv, hdisj => by
      have hv : v ∉ rs := fun hm => hdisj v hm (by simp)
      have hdisj' : ∀ w ∈ rs, w ∉ rest.map Prod.fst := fun w hw hm => hdisj w hw (by simp [hm])
      simp only [readAll, Option.bind_eq_bind]
      cases hro : Zkir.readOne act priv with
      | none => simp
      | some xp =>
          simp only [Option.bind_some]
          cases rg with
          | none =>
              dsimp only
              rw [← zeroVars_set_comm hv, readAll_zeroVars rs act rest (env.set v xp.1) xp.2 hdisj']
          | some rng =>
              dsimp only
              by_cases hy : rng.holds xp.1 <;> simp [hy]
              rw [← zeroVars_set_comm hv, readAll_zeroVars rs act rest (env.set v xp.1) xp.2 hdisj']

private theorem assign_zeroVars (rs : List Var) :
    ∀ (outs : List (Var × Option Range)) (xs : List Fr) (env : Env),
      (∀ v ∈ rs, v ∉ outs.map Prod.fst) →
      Exec.assign (zeroVars rs env) outs xs = (Exec.assign env outs xs).map (zeroVars rs)
  | [], xs, _, _ => by cases xs <;> simp [Exec.assign]
  | (v, rg) :: rest, xs, env, hdisj => by
      cases xs with
      | nil => simp [Exec.assign]
      | cons y ys =>
          have hv : v ∉ rs := fun hm => hdisj v hm (by simp)
          have hdisj' : ∀ w ∈ rs, w ∉ rest.map Prod.fst := fun w hw hm => hdisj w hw (by simp [hm])
          cases rg with
          | none =>
              simp only [Exec.assign]
              rw [← zeroVars_set_comm hv, assign_zeroVars rs rest ys (env.set v y) hdisj']
          | some rng =>
              simp only [Exec.assign]
              by_cases hy : rng.holds y <;> simp [hy]
              rw [← zeroVars_set_comm hv, assign_zeroVars rs rest ys (env.set v y) hdisj']

private theorem assign_keeps_vars {env env' : Env} {outs : List (Var × Option Range)} {xs : List Fr}
    (ha : Exec.assign env outs xs = some env') : ∀ u, u ∉ outs.map Prod.fst → env' u = env u := by
  induction outs generalizing env xs with
  | nil => intro u _; cases xs <;> simp [Exec.assign] at ha; subst ha; rfl
  | cons p0 rest ih =>
      obtain ⟨r, rg⟩ := p0
      intro u hu
      cases xs with
      | nil => simp [Exec.assign] at ha
      | cons y ys =>
          simp only [List.map_cons, List.mem_cons, not_or] at hu
          cases rg with
          | none =>
              simp only [Exec.assign] at ha
              rw [ih ha u hu.2]; simp [Env.set, hu.1]
          | some rng =>
              simp only [Exec.assign] at ha
              by_cases hy : rng.holds y
              · simp only [hy, ite_true] at ha
                rw [ih ha u hu.2]; simp [Env.set, hu.1]
              · simp [hy] at ha

private theorem readAll_keeps_vars {act : Bool} {env env' : Env} {outs : List (Var × Option Range)}
    {priv priv' : List Fr} (hr : readAll act env outs priv = some (env', priv')) :
    ∀ u, u ∉ outs.map Prod.fst → env' u = env u := by
  induction outs generalizing env priv with
  | nil => intro u _; simp [readAll] at hr; rw [← hr.1]
  | cons p0 rest ih =>
      obtain ⟨r, rg⟩ := p0
      intro u hu
      simp only [List.map_cons, List.mem_cons, not_or] at hu
      simp only [readAll, Option.bind_eq_bind] at hr
      cases h1 : Zkir.readOne act priv with
      | none => simp [h1] at hr
      | some xp =>
          simp only [h1, Option.bind_some] at hr
          cases rg with
          | none =>
              rw [ih hr u hu.2]; simp [Env.set, hu.1]
          | some rng =>
              by_cases hy : rng.holds xp.1
              · simp only [hy, ite_true] at hr
                rw [ih hr u hu.2]; simp [Env.set, hu.1]
              · simp [hy] at hr

private theorem readAll_set_comm (v : Var) (x : Fr) :
    ∀ (act : Bool) (outs : List (Var × Option Range)) (env : Env) (priv : List Fr),
      v ∉ outs.map Prod.fst →
      readAll act (env.set v x) outs priv =
        (readAll act env outs priv).map fun (e', p') => (e'.set v x, p')
  | _, [], _, _, _ => rfl
  | act, (w, rg) :: rest, env, priv, hv => by
      simp only [List.map_cons, List.mem_cons, not_or] at hv
      simp only [readAll, Option.bind_eq_bind]
      cases Zkir.readOne act priv with
      | none => simp
      | some xp =>
          have hcomm : (env.set v x).set w xp.1 = (env.set w xp.1).set v x := by
            funext u; by_cases huw : u = w <;> by_cases huv : u = v <;>
              simp [Env.set, huw, huv, hv.1, Ne.symm hv.1]
          simp only [Option.bind_some]
          cases rg with
          | none =>
              rw [hcomm, readAll_set_comm v x act rest (env.set w xp.1) xp.2 hv.2]
          | some rng =>
              by_cases hy : rng.holds xp.1 <;> simp [hy]
              rw [hcomm, readAll_set_comm v x act rest (env.set w xp.1) xp.2 hv.2]

private theorem assign_set_comm (v : Var) (x : Fr) :
    ∀ (outs : List (Var × Option Range)) (xs : List Fr) (env : Env),
      v ∉ outs.map Prod.fst →
      Exec.assign (env.set v x) outs xs = (Exec.assign env outs xs).map fun e' => e'.set v x
  | [], xs, _, _ => by cases xs <;> simp [Exec.assign]
  | (w, rg) :: rest, xs, env, hv => by
      cases xs with
      | nil => simp [Exec.assign]
      | cons y ys =>
          simp only [List.map_cons, List.mem_cons, not_or] at hv
          have hcomm : (env.set v x).set w y = (env.set w y).set v x := by
            funext u; by_cases huw : u = w <;> by_cases huv : u = v <;>
              simp [Env.set, huw, huv, hv.1, Ne.symm hv.1]
          cases rg with
          | none =>
              simp only [Exec.assign]
              rw [hcomm, assign_set_comm v x rest ys (env.set w y) hv.2]
          | some rng =>
              simp only [Exec.assign]
              by_cases hy : rng.holds y <;> simp [hy]
              rw [hcomm, assign_set_comm v x rest ys (env.set w y) hv.2]

private theorem assign_disjoint_comm :
    ∀ (l₁ l₂ : List (Var × Option Range)) (xs₁ xs₂ : List Fr) (env : Env),
      (∀ v ∈ l₁.map Prod.fst, v ∉ l₂.map Prod.fst) →
      ((Exec.assign env l₁ xs₁).bind fun e => Exec.assign e l₂ xs₂) =
        ((Exec.assign env l₂ xs₂).bind fun e => Exec.assign e l₁ xs₁)
  | [], _, xs₁, _, _, _ => by cases xs₁ <;> simp [Exec.assign]
  | (w, rg) :: rest, l₂, xs₁, xs₂, env, hdisj => by
      cases xs₁ with
      | nil => simp [Exec.assign]
      | cons y ys =>
          simp only [List.map_cons, List.mem_cons] at hdisj
          have hw : w ∉ l₂.map Prod.fst := hdisj w (Or.inl rfl)
          have hrest : ∀ v ∈ rest.map Prod.fst, v ∉ l₂.map Prod.fst :=
            fun v hv => hdisj v (Or.inr hv)
          cases rg with
          | none =>
              simp only [Exec.assign]
              rw [assign_disjoint_comm rest l₂ ys xs₂ (env.set w y) hrest,
                  assign_set_comm w y l₂ xs₂ env hw]
              cases Exec.assign env l₂ xs₂ <;> rfl
          | some rng =>
              simp only [Exec.assign]
              by_cases hy : rng.holds y <;> simp only [hy, ite_true]
              · rw [assign_disjoint_comm rest l₂ ys xs₂ (env.set w y) hrest,
                    assign_set_comm w y l₂ xs₂ env hw]
                cases Exec.assign env l₂ xs₂ <;> rfl
              · cases Exec.assign env l₂ xs₂ <;> simp

private theorem guardImplies_zero {p : Prims} {D : Defs} {env : Env} {wg g₁ : Expr}
    (hD : D.Valid p env) (himp : guardImplies D wg g₁ = true)
    (hg1 : g₁.eval p env = some 0) {w : Fr} (hwg : wg.eval p env = some w) : w = 0 := by
  unfold guardImplies at himp
  dsimp only at himp
  have hwg' : (D.resolve wg).eval p env = some w := (Defs.resolve_eval hD wg).trans hwg
  have hg1' : (D.resolve g₁).eval p env = some 0 := (Defs.resolve_eval hD g₁).trans hg1
  simp only [Bool.or_eq_true, beq_iff_eq] at himp
  rcases himp with heq | hmat
  · rw [heq, hg1'] at hwg'
    exact (Option.some.inj hwg').symm
  · cases hres : D.resolve wg with
    | select a b c =>
        rw [hres] at hwg' hmat
        dsimp only at hmat
        simp only [Expr.eval, Option.bind_eq_bind] at hwg'
        cases ha : a.eval p env with
        | none => simp [ha] at hwg'
        | some av =>
            cases hb : b.eval p env with
            | none => simp [ha, hb] at hwg'
            | some bv =>
                cases hc : c.eval p env with
                | none => simp [ha, hb, hc] at hwg'
                | some cv =>
                    cases hba : asBool av with
                    | none => simp [ha, hb, hc, hba] at hwg'
                    | some ba =>
                        simp only [ha, hb, hc, hba, Option.bind_some, Option.pure_def,
                          Option.some.injEq] at hwg'
                        split at hmat
                        · next hc0 =>
                            have hcv : cv = 0 := by
                              rw [beq_iff_eq.mp hc0] at hc
                              exact (Option.some.inj hc).symm
                            simp only [Bool.or_eq_true, beq_iff_eq] at hmat
                            rcases hmat with ha1 | hb1
                            · have hav0 : av = 0 :=
                                Option.some.inj (ha.symm.trans ((Defs.resolve_eval hD a).symm.trans (by rw [ha1]; exact hg1')))
                              rw [hav0, asBool_zero] at hba
                              have : ba = false := (Option.some.inj hba).symm
                              subst this; simp [hcv] at hwg'; exact hwg'.symm
                            · have hbv0 : bv = 0 :=
                                Option.some.inj (hb.symm.trans ((Defs.resolve_eval hD b).symm.trans (by rw [hb1]; exact hg1')))
                              subst hbv0; subst hcv; cases ba <;> simp_all
                        · next hc0 =>
                            split at hmat
                            · next hb0 =>
                                have hbv : bv = 0 := by
                                  rw [beq_iff_eq.mp hb0] at hb
                                  exact (Option.some.inj hb).symm
                                have hcv0 : cv = 0 :=
                                  Option.some.inj (hc.symm.trans ((Defs.resolve_eval hD c).symm.trans (by rw [beq_iff_eq.mp hmat]; exact hg1')))
                                subst hbv; subst hcv0; cases ba <;> simp_all
                            · simp at hmat
    | mul a b =>
        rw [hres] at hwg' hmat
        dsimp only at hmat
        simp only [Expr.eval, Option.bind_eq_bind] at hwg'
        cases ha : a.eval p env with
        | none => simp [ha] at hwg'
        | some av =>
            cases hb : b.eval p env with
            | none => simp [ha, hb] at hwg'
            | some bv =>
                simp only [ha, hb, Option.bind_some, Option.pure_def, Option.some.injEq] at hwg'
                simp only [Bool.or_eq_true, beq_iff_eq] at hmat
                rcases hmat with ha1 | hb1
                · have hav0 : av = 0 :=
                    Option.some.inj (ha.symm.trans ((Defs.resolve_eval hD a).symm.trans (by rw [ha1]; exact hg1')))
                  subst hav0; rw [Fr.zero_mul] at hwg'; exact hwg'.symm
                · have hbv0 : bv = 0 :=
                    Option.some.inj (hb.symm.trans ((Defs.resolve_eval hD b).symm.trans (by rw [hb1]; exact hg1')))
                  subst hbv0; rw [Fr.mul_zero] at hwg'; exact hwg'.symm
    | _ => simp [hres] at hmat

private theorem zeroVars_nil (env : Env) : zeroVars [] env = env := by
  funext w; simp [zeroVars]

private theorem witness_exec_zero (p : Prims) (g : Expr) (name : String) (args : List Expr)
    (outs : List (Var × Option Range)) (sh : Shape) (s : RunState)
    (hg : g.eval p s.env = some 0)
    (h0 : outs.all (fun (_, r) => r.all (fun rng => rng.holds 0)) = true) :
    (Stmt.witness g name args outs sh).exec p s =
      some { s with env := zeroVars (outs.map Prod.fst) s.env } := by
  by_cases hoe : outs.isEmpty = true
  · have hnil : outs = [] := List.isEmpty_iff.mp hoe
    subst hnil
    simp [Stmt.exec, hg, zeroVars_nil]
  · simp [Stmt.exec, hg, Bool.eq_false_iff.mpr hoe, asBool_zero, readAll_false_eq outs s.env s.priv h0]

private theorem witness_step_zero {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (g : Expr) (name : String) (args : List Expr)
    (outs : List (Var × Option Range)) (sh : Shape) (s : Exec.State ω σ)
    (hg : g.eval p s.env = some 0)
    (h0 : outs.all (fun (_, r) => r.all (fun rng => rng.holds 0)) = true) :
    Exec.step p O s (.witness g name args outs sh) =
      some { s with env := zeroVars (outs.map Prod.fst) s.env } := by
  by_cases hoe : outs.isEmpty = true
  · have hnil : outs = [] := List.isEmpty_iff.mp hoe
    subst hnil
    simp [Exec.step, hg, fr_one_ne_zero.symm, zeroVars_nil]
  · simp [Exec.step, hg, Bool.eq_false_iff.mpr hoe, asBool_zero, assign_false_eq outs s.env h0]

private theorem stmt_commute_exec (p : Prims) {D : Defs} {g₁ g₂ : Expr}
    {name₂ : String} {args₂ : List Expr} {outs₂ : List (Var × Option Range)} {sh₂ : Shape}
    (h0₂ : outs₂.all (fun (_, r) => r.all (fun rng => rng.holds 0)) = true)
    {u : Stmt} (hcan : canCommutePast D g₁ u (.witness g₂ name₂ args₂ outs₂ sh₂) = true)
    (s : RunState) (hD : D.Valid p s.env)
    (hg : (g₁.eval p s.env = some 1 ∧ g₂.eval p s.env = some 0) ∨
          (g₁.eval p s.env = some 0 ∧ g₂.eval p s.env = some 1)) :
    (u.exec p s).bind (fun r => (Stmt.witness g₂ name₂ args₂ outs₂ sh₂).exec p r) =
      ((Stmt.witness g₂ name₂ args₂ outs₂ sh₂).exec p s).bind (fun r => u.exec p r) := by
  simp only [canCommutePast, canCommutePastWith, Bool.and_eq_true] at hcan
  obtain ⟨⟨hdu, hdb⟩, hmatch⟩ := hcan
  have hu_uses : ∀ v ∈ u.mUses, v ∉ outs₂.map Prod.fst := fun v hv hm =>
    disjointVars_mem hdu v hv (by simpa [Stmt.mBinds] using hm)
  have hu_binds_g2 : ∀ v ∈ u.mBinds, v ∉ g₂.vars := fun v hv hm =>
    disjointVars_mem hdb v hv (by simp [Stmt.mUses, hm])
  have hu_binds_o2 : ∀ v ∈ u.mBinds, v ∉ outs₂.map Prod.fst := fun v hv hm =>
    disjointVars_mem hdb v hv (by simp [Stmt.mBinds, hm])
  rcases hg with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
  · have hs2 : (Stmt.witness g₂ name₂ args₂ outs₂ sh₂).exec p s =
        some { s with env := zeroVars (outs₂.map Prod.fst) s.env } :=
      witness_exec_zero p g₂ name₂ args₂ outs₂ sh₂ s hg2 h0₂
    rw [hs2, Option.bind_some]
    cases u with
    | bind bv bhint be =>
        have hbe : be.eval p (zeroVars (outs₂.map Prod.fst) s.env) = be.eval p s.env :=
          Expr.eval_congr_vars p be fun v hv => zeroVars_eq_of_not_mem (hu_uses v (by simp [Stmt.mUses, hv]))
        simp only [Stmt.exec.eq_1, hbe, Option.bind_eq_bind]
        cases hbe_s : be.eval p s.env with
        | none => rfl
        | some x =>
            simp only [Option.bind_some, Option.pure_def]
            have hg2' : g₂.eval p (s.env.set bv x) = some 0 :=
              (Expr.eval_congr_vars p g₂ fun v hv => by
                have hne : v ≠ bv := fun he => hu_binds_g2 bv (by simp [Stmt.mBinds]) (he ▸ hv)
                simp [Env.set, hne]).trans hg2
            have hs2' : (Stmt.witness g₂ name₂ args₂ outs₂ sh₂).exec p { s with env := s.env.set bv x } =
                some { s with env := zeroVars (outs₂.map Prod.fst) (s.env.set bv x) } :=
              witness_exec_zero p g₂ name₂ args₂ outs₂ sh₂ _ hg2' h0₂
            rw [hs2']
            simp only [zeroVars_set_comm (hu_binds_o2 bv (by simp [Stmt.mBinds]))]
    | assert ac amsg =>
        have hac : ac.eval p (zeroVars (outs₂.map Prod.fst) s.env) = ac.eval p s.env :=
          Expr.eval_congr_vars p ac fun v hv => zeroVars_eq_of_not_mem (hu_uses v (by simp [Stmt.mUses, hv]))
        simp only [Stmt.exec.eq_2, hac, Option.bind_eq_bind]
        cases ac.eval p s.env with
        | none => rfl
        | some x =>
            cases hb : asBool x with
            | none => simp [hb]
            | some b =>
                cases b
                · simp [hb]
                · simp [hb, hs2]
    | constrain e r =>
        have he : e.eval p (zeroVars (outs₂.map Prod.fst) s.env) = e.eval p s.env :=
          Expr.eval_congr_vars p e fun v hv => zeroVars_eq_of_not_mem (hu_uses v (by simp [Stmt.mUses, hv]))
        simp only [Stmt.exec.eq_3, he, Option.bind_eq_bind]
        cases e.eval p s.env with
        | none => rfl
        | some x =>
            by_cases hr : r.holds x
            · simp [hr, hs2]
            · simp [hr]
    | witness wg wname wargs wouts wsh =>
        have hwg : wg.eval p (zeroVars (outs₂.map Prod.fst) s.env) = wg.eval p s.env :=
          Expr.eval_congr_vars p wg fun v hv => zeroVars_eq_of_not_mem (hu_uses v (by simp [Stmt.mUses, hv]))
        have hus : (Stmt.witness wg wname wargs wouts wsh).exec p s =
            (wg.eval p s.env).bind fun g => if wouts.isEmpty = true then pure s else
              (asBool g).bind fun act => (readAll act s.env wouts s.priv).bind fun ep =>
                pure { s with env := ep.1, priv := ep.2 } := rfl
        have huz : (Stmt.witness wg wname wargs wouts wsh).exec p { s with env := zeroVars (outs₂.map Prod.fst) s.env } =
            (wg.eval p s.env).bind fun g => if wouts.isEmpty = true then pure { s with env := zeroVars (outs₂.map Prod.fst) s.env } else
              (asBool g).bind fun act => (readAll act (zeroVars (outs₂.map Prod.fst) s.env) wouts s.priv).bind fun ep =>
                pure { s with env := ep.1, priv := ep.2 } := by
          simp only [Stmt.exec, hwg, Option.bind_eq_bind]
        rw [hus, huz]
        cases hwg_s : wg.eval p s.env with
        | none => rfl
        | some gv =>
            simp only [Option.bind_some]
            by_cases hoe : wouts.isEmpty = true
            · simp [hoe, hs2]
            · simp only [hoe, Bool.false_eq_true, ite_false]
              cases hact : asBool gv with
              | none => rfl
              | some act =>
                  simp only [Option.bind_some]
                  rw [readAll_zeroVars (outs₂.map Prod.fst) act wouts s.env s.priv
                    (fun v hv hm => hu_binds_o2 v (by simpa [Stmt.mBinds] using hm) hv)]
                  cases hw1 : readAll act s.env wouts s.priv with
                  | none => simp
                  | some ep1 =>
                      have hg2' : g₂.eval p ep1.1 = some 0 :=
                        (Expr.eval_congr_vars p g₂ fun v hv =>
                          readAll_keeps_vars hw1 v (fun hm => hu_binds_g2 v (by simp [Stmt.mBinds, hm]) hv)).trans hg2
                      exact witness_exec_zero p g₂ name₂ args₂ outs₂ sh₂ _ hg2' h0₂

    | ledger wg wrs wops =>
        have hwg : wg.eval p (zeroVars (outs₂.map Prod.fst) s.env) = wg.eval p s.env :=
          Expr.eval_congr_vars p wg fun v hv => zeroVars_eq_of_not_mem (hu_uses v (by simp [Stmt.mUses, hv]))
        have hus : (Stmt.ledger wg wrs wops).exec p s =
            (wg.eval p s.env).bind fun g => if (wrs.isEmpty && wops.isEmpty) = true then pure s else
              (asBool g).bind fun act => (readAll act s.env (wrs.map fun v => (v, none)) s.pub).bind fun rp =>
                (ledgerGroups p rp.1 act wops).bind fun gs =>
                  pure { s with env := rp.1, pub := rp.2, groups := s.groups ++ gs } := rfl
        have huz : (Stmt.ledger wg wrs wops).exec p { s with env := zeroVars (outs₂.map Prod.fst) s.env } =
            (wg.eval p s.env).bind fun g => if (wrs.isEmpty && wops.isEmpty) = true then pure { s with env := zeroVars (outs₂.map Prod.fst) s.env } else
              (asBool g).bind fun act => (readAll act (zeroVars (outs₂.map Prod.fst) s.env) (wrs.map fun v => (v, none)) s.pub).bind fun rp =>
                (ledgerGroups p rp.1 act wops).bind fun gs =>
                  pure { s with env := rp.1, pub := rp.2, groups := s.groups ++ gs } := by
          simp only [Stmt.exec, hwg, Option.bind_eq_bind]
        rw [hus, huz]
        cases hwg_s : wg.eval p s.env with
        | none => rfl
        | some gv =>
            simp only [Option.bind_some]
            by_cases hemp : (wrs.isEmpty && wops.isEmpty) = true
            · simp [hemp, hs2]
            · simp only [hemp, Bool.false_eq_true, ite_false]
              cases hact : asBool gv with
              | none => rfl
              | some act =>
                  simp only [Option.bind_some]
                  have hr_zero : readAll act (zeroVars (outs₂.map Prod.fst) s.env) (wrs.map fun v => (v, none)) s.pub =
                      (readAll act s.env (wrs.map fun v => (v, none)) s.pub).map fun (e', p') =>
                        (zeroVars (outs₂.map Prod.fst) e', p') :=
                    readAll_zeroVars (outs₂.map Prod.fst) act (wrs.map fun v => (v, none)) s.env s.pub
                      (fun v hv hm => by
                        simp only [List.map_map, Function.comp_def, List.map_id'] at hm
                        exact hu_binds_o2 v (by simp [Stmt.mBinds, hm]) hv)
                  rw [hr_zero]
                  cases hw1 : readAll act s.env (wrs.map fun v => (v, none)) s.pub with
                  | none => simp
                  | some rp1 =>
                      have hlg : ledgerGroups p (zeroVars (outs₂.map Prod.fst) rp1.1) act wops =
                          ledgerGroups p rp1.1 act wops :=
                        ledgerGroups_congr fun v hv =>
                          zeroVars_eq_of_not_mem (hu_uses v (by simp [Stmt.mUses, hv]))
                      simp only [Option.map_some, Option.bind_some, hlg]
                      cases ledgerGroups p rp1.1 act wops with
                      | none => simp
                      | some gs =>
                          have hg2' : g₂.eval p rp1.1 = some 0 :=
                            (Expr.eval_congr_vars p g₂ fun v hv =>
                              readAll_keeps_vars hw1 v (fun hm => by
                                simp only [List.map_map, Function.comp_def, List.map_id'] at hm
                                exact hu_binds_g2 v (by simp [Stmt.mBinds, hm]) hv)).trans hg2
                          exact witness_exec_zero p g₂ name₂ args₂ outs₂ sh₂ _ hg2' h0₂
  · by_cases hoe₂ : outs₂.isEmpty = true
    · have hs2_nil : ∀ (t : RunState), g₂.eval p t.env = some 1 →
          (Stmt.witness g₂ name₂ args₂ outs₂ sh₂).exec p t = some t := by
        intro t hgt; simp [Stmt.exec, hgt, hoe₂]
      rw [hs2_nil s hg2, Option.bind_some]
      cases hu : u.exec p s with
      | none => rfl
      | some sm =>
          have hgv : g₂.eval p sm.env = some 1 :=
            (Expr.eval_congr_vars p g₂ fun v hv =>
              (exec_stepOK p).keeps s sm u hu v (by
                simpa [mBinds_eq_binds] using fun hm => hu_binds_g2 v hm hv)).trans hg2
          simp [hs2_nil sm hgv]
    have hne₂ : outs₂.isEmpty = false := Bool.eq_false_iff.mpr hoe₂
    have hs2_eq : ∀ (t : RunState), (∀ v ∈ g₂.vars, t.env v = s.env v) →
        (Stmt.witness g₂ name₂ args₂ outs₂ sh₂).exec p t =
          (readAll true t.env outs₂ t.priv).bind fun ep =>
            some { t with env := ep.1, priv := ep.2 } := by
      intro t hge
      have hgv : g₂.eval p t.env = some 1 := (Expr.eval_congr_vars p g₂ hge).trans hg2
      simp [Stmt.exec, hgv, hne₂, asBool_one, Option.bind_eq_bind]
    have hs2_s := hs2_eq s (fun _ _ => rfl)
    cases u with
    | bind bv bhint be =>
        simp only [Stmt.exec.eq_1, Option.bind_eq_bind]
        cases hbe : be.eval p s.env with
        | none =>
            rw [hs2_s]
            cases hr2 : readAll true s.env outs₂ s.priv with
            | none => rfl
            | some ep2 =>
                have hbe2 : be.eval p ep2.1 = none := by
                  rw [Expr.eval_congr_vars p be fun v hv =>
                    readAll_keeps_vars hr2 v (hu_uses v (by simp [Stmt.mUses, hv])), hbe]
                simp [hbe2]
        | some x =>
            simp only [Option.bind_some, Option.pure_def, hs2_s, hs2_eq { s with env := s.env.set bv x } (fun v hv => by
              have hne : v ≠ bv := fun he => hu_binds_g2 bv (by simp [Stmt.mBinds]) (he ▸ hv)
              simp [Env.set, hne])]
            rw [readAll_set_comm bv x true outs₂ s.env s.priv (hu_binds_o2 bv (by simp [Stmt.mBinds]))]
            cases hr2 : readAll true s.env outs₂ s.priv with
            | none => rfl
            | some ep2 =>
                have hbe2 : be.eval p ep2.1 = some x := by
                  rw [Expr.eval_congr_vars p be fun v hv =>
                    readAll_keeps_vars hr2 v (hu_uses v (by simp [Stmt.mUses, hv])), hbe]
                simp [hbe2]
    | assert ac amsg =>
        simp only [Stmt.exec.eq_2, Option.bind_eq_bind]
        cases hac : ac.eval p s.env with
        | none =>
            rw [hs2_s]
            cases hr2 : readAll true s.env outs₂ s.priv with
            | none => rfl
            | some ep2 =>
                have hac2 : ac.eval p ep2.1 = none := by
                  rw [Expr.eval_congr_vars p ac fun v hv =>
                    readAll_keeps_vars hr2 v (hu_uses v (by simp [Stmt.mUses, hv])), hac]
                simp [hac2]
        | some cv =>
            simp only [Option.bind_some]
            cases hcb : asBool cv with
            | none =>
                rw [hs2_s]
                cases hr2 : readAll true s.env outs₂ s.priv with
                | none => rfl
                | some ep2 =>
                    have hac2 : ac.eval p ep2.1 = some cv := by
                      rw [Expr.eval_congr_vars p ac fun v hv =>
                        readAll_keeps_vars hr2 v (hu_uses v (by simp [Stmt.mUses, hv])), hac]
                    simp [hac2, hcb]
            | some b =>
                rw [hs2_s]
                cases b
                · cases hr2 : readAll true s.env outs₂ s.priv with
                  | none => simp
                  | some ep2 =>
                      have hac2 : ac.eval p ep2.1 = some cv := by
                        rw [Expr.eval_congr_vars p ac fun v hv =>
                          readAll_keeps_vars hr2 v (hu_uses v (by simp [Stmt.mUses, hv])), hac]
                      simp [hac2, hcb]
                · simp only [ite_true, Option.pure_def, Option.bind_some]
                  cases hr2 : readAll true s.env outs₂ s.priv with
                  | none => simp [hs2_s, hr2]
                  | some ep2 =>
                      rw [hs2_s] at *
                      simp only [hr2, Option.bind_some]
                      have hac2 : ac.eval p ep2.1 = some cv := by
                        rw [Expr.eval_congr_vars p ac fun v hv =>
                          readAll_keeps_vars hr2 v (hu_uses v (by simp [Stmt.mUses, hv])), hac]
                      simp [hac2, hcb]
    | constrain e r =>
        simp only [Stmt.exec.eq_3, Option.bind_eq_bind]
        cases he : e.eval p s.env with
        | none =>
            rw [hs2_s]
            cases hr2 : readAll true s.env outs₂ s.priv with
            | none => rfl
            | some ep2 =>
                have he2 : e.eval p ep2.1 = none := by
                  rw [Expr.eval_congr_vars p e fun v hv =>
                    readAll_keeps_vars hr2 v (hu_uses v (by simp [Stmt.mUses, hv])), he]
                simp [he2]
        | some x =>
            simp only [Option.bind_some, hs2_s]
            by_cases hrx : r.holds x
            · simp only [hrx, ite_true, Option.pure_def, Option.bind_some]
              cases hr2 : readAll true s.env outs₂ s.priv with
              | none => simp [hs2_s, hr2]
              | some ep2 =>
                  have he2 : e.eval p ep2.1 = some x := by
                    rw [Expr.eval_congr_vars p e fun v hv =>
                      readAll_keeps_vars hr2 v (hu_uses v (by simp [Stmt.mUses, hv])), he]
                  simp [hs2_s, hr2, he2, hrx]
            · simp only [hrx, Bool.false_eq_true, ite_false, Option.bind_none]
              cases hr2 : readAll true s.env outs₂ s.priv with
              | none => rfl
              | some ep2 =>
                  have he2 : e.eval p ep2.1 = some x := by
                    rw [Expr.eval_congr_vars p e fun v hv =>
                      readAll_keeps_vars hr2 v (hu_uses v (by simp [Stmt.mUses, hv])), he]
                  simp [he2, hrx]
    | witness wg wname wargs wouts wsh =>
        by_cases hwg_none : wg.eval p s.env = none
        · have hu_n : (Stmt.witness wg wname wargs wouts wsh).exec p s = none := by
            simp [Stmt.exec, hwg_none]
          rw [hu_n, hs2_s]
          dsimp
          cases hr2 : readAll true s.env outs₂ s.priv with
          | none => rfl
          | some ep2 =>
              have hwg2 : wg.eval p ep2.1 = none := by
                rw [Expr.eval_congr_vars p wg fun v hv =>
                  readAll_keeps_vars hr2 v (hu_uses v (by simp [Stmt.mUses, hv])), hwg_none]
              simp [Stmt.exec, hwg2]
        have hwg : wg.eval p s.env = some 0 := by
          cases hopt : wg.eval p s.env with
          | none => exact absurd hopt hwg_none
          | some w =>
              have hguard : guardImplies D wg g₁ = true := by simpa using hmatch
              rw [guardImplies_zero hD hguard hg1 hopt]
        have hu_s : (Stmt.witness wg wname wargs wouts wsh).exec p s =
            if wouts.isEmpty = true then pure s else
              (readAll false s.env wouts s.priv).bind fun ep => pure { s with env := ep.1, priv := ep.2 } := by
          simp [Stmt.exec, hwg, asBool_zero, Option.bind_eq_bind]
        rw [hu_s]
        by_cases hoe : wouts.isEmpty = true
        · simp only [hoe, ite_true, Option.pure_def, Option.bind_some, hs2_s]
          cases hr2 : readAll true s.env outs₂ s.priv with
          | none => rfl
          | some ep2 =>
              have hwg2 : wg.eval p ep2.1 = some 0 := by
                rw [Expr.eval_congr_vars p wg fun v hv =>
                  readAll_keeps_vars hr2 v (hu_uses v (by simp [Stmt.mUses, hv])), hwg]
              simp [Stmt.exec, hwg2, hoe]
        · simp only [hoe, Bool.false_eq_true, ite_false]
          have hcom : ∀ (wo : List (Var × Option Range)) (e : Env) (pr : List Fr),
              (∀ v ∈ wo.map Prod.fst, v ∉ outs₂.map Prod.fst) →
              (readAll false e wo pr).bind (fun ep => readAll true ep.1 outs₂ ep.2) =
              (readAll true e outs₂ pr).bind (fun ep => readAll false ep.1 wo ep.2) := by
            clear hwg hoe hs2_s hs2_eq
            intro wo
            induction wo with
            | nil =>
                intro e pr _
                simp only [readAll, Option.bind_some]
                cases readAll true e outs₂ pr <;> rfl
            | cons q qs ihq =>
                intro e pr hqdisj
                simp only [readAll, Zkir.readOne, Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.bind_some]
                have hq_o2 : q.1 ∉ outs₂.map Prod.fst := hqdisj q.1 (by simp)
                have hqs_o2 : ∀ v ∈ qs.map Prod.fst, v ∉ outs₂.map Prod.fst := fun v hv => hqdisj v (by simp [hv])
                cases q.2 with
                | none =>
                    dsimp only
                    rw [ihq (e.set q.1 0) pr hqs_o2, readAll_set_comm q.1 0 true outs₂ e pr hq_o2]
                    cases readAll true e outs₂ pr <;> rfl
                | some rng =>
                    dsimp only
                    by_cases hy : rng.holds 0
                    · simp only [hy, ite_true]
                      rw [ihq (e.set q.1 0) pr hqs_o2, readAll_set_comm q.1 0 true outs₂ e pr hq_o2]
                      cases readAll true e outs₂ pr <;> rfl
                    · simp [hy]
          cases hw : readAll false s.env wouts s.priv with
          | none =>
              rw [hs2_s]
              cases hr2 : readAll true s.env outs₂ s.priv with
              | none => rfl
              | some ep2 =>
                  have hc := hcom wouts s.env s.priv (fun v hv => hu_binds_o2 v (by simpa [Stmt.mBinds] using hv))
                  rw [hw, hr2, Option.bind_none, Option.bind_some] at hc
                  have hwg2 : wg.eval p ep2.1 = some 0 := by
                    rw [Expr.eval_congr_vars p wg fun v hv =>
                      readAll_keeps_vars hr2 v (hu_uses v (by simp [Stmt.mUses, hv])), hwg]
                  simp [Stmt.exec, hwg2, hoe, asBool_zero, ← hc]
          | some ep1 =>
              simp only [Option.bind_some, Option.pure_def]
              rw [hs2_s, hs2_eq { s with env := ep1.1, priv := ep1.2 } (fun v hv =>
                readAll_keeps_vars hw v (fun hm => hu_binds_g2 v (by simp [Stmt.mBinds, hm]) hv))]
              have hc := hcom wouts s.env s.priv (fun v hv => hu_binds_o2 v (by simpa [Stmt.mBinds] using hv))
              rw [hw, Option.bind_some] at hc
              rw [hc]
              cases hr2 : readAll true s.env outs₂ s.priv with
              | none => rfl
              | some ep2 =>
                  have hwg2 : wg.eval p ep2.1 = some 0 := by
                    rw [Expr.eval_congr_vars p wg fun v hv =>
                      readAll_keeps_vars hr2 v (hu_uses v (by simp [Stmt.mUses, hv])), hwg]
                  simp [Stmt.exec, hwg2, hoe, asBool_zero]
    | ledger wg wrs wops =>
        by_cases hwg_none : wg.eval p s.env = none
        · have hu_n : (Stmt.ledger wg wrs wops).exec p s = none := by
            simp [Stmt.exec, hwg_none]
          rw [hu_n, hs2_s]
          dsimp
          cases hr2 : readAll true s.env outs₂ s.priv with
          | none => rfl
          | some ep2 =>
              have hwg2 : wg.eval p ep2.1 = none := by
                rw [Expr.eval_congr_vars p wg fun v hv =>
                  readAll_keeps_vars hr2 v (hu_uses v (by simp [Stmt.mUses, hv])), hwg_none]
              simp [Stmt.exec, hwg2]
        have hwg : wg.eval p s.env = some 0 := by
          cases hopt : wg.eval p s.env with
          | none => exact absurd hopt hwg_none
          | some w =>
              have hguard : guardImplies D wg g₁ = true := by simpa using hmatch
              rw [guardImplies_zero hD hguard hg1 hopt]
        have hu_s : (Stmt.ledger wg wrs wops).exec p s =
            if (wrs.isEmpty && wops.isEmpty) = true then pure s else
              (readAll false s.env (wrs.map fun v => (v, none)) s.pub).bind fun rp =>
                (ledgerGroups p rp.1 false wops).bind fun gs =>
                  pure { s with env := rp.1, pub := rp.2, groups := s.groups ++ gs } := by
          simp [Stmt.exec, hwg, asBool_zero, Option.bind_eq_bind]
        rw [hu_s]
        by_cases hemp : (wrs.isEmpty && wops.isEmpty) = true
        · simp only [hemp, ite_true, Option.pure_def, Option.bind_some, hs2_s]
          cases hr2 : readAll true s.env outs₂ s.priv with
          | none => rfl
          | some ep2 =>
              have hwg2 : wg.eval p ep2.1 = some 0 := by
                rw [Expr.eval_congr_vars p wg fun v hv =>
                  readAll_keeps_vars hr2 v (hu_uses v (by simp [Stmt.mUses, hv])), hwg]
              simp [Stmt.exec, hwg2, hemp]
        · simp only [hemp, Bool.false_eq_true, ite_false]
          have hrw : readAll false s.env (wrs.map fun v => (v, none)) s.pub =
              some (zeroVars wrs s.env, s.pub) := by
            have := readAll_false_eq (wrs.map fun v => (v, none)) s.env s.pub (by simp)
            simpa [List.map_map, Function.comp_def] using this
          rw [hrw, Option.bind_some, hs2_s]
          cases hlg1 : ledgerGroups p (zeroVars wrs s.env) false wops with
          | none =>
              simp only [Option.bind_none]
              cases hr2 : readAll true s.env outs₂ s.priv with
              | none => rfl
              | some ep2 =>
                  have hwg2 : wg.eval p ep2.1 = some 0 := by
                    rw [Expr.eval_congr_vars p wg fun v hv =>
                      readAll_keeps_vars hr2 v (hu_uses v (by simp [Stmt.mUses, hv])), hwg]
                  have hrw2 : readAll false ep2.1 (wrs.map fun v => (v, none)) s.pub =
                      some (zeroVars wrs ep2.1, s.pub) := by
                    have := readAll_false_eq (wrs.map fun v => (v, none)) ep2.1 s.pub (by simp)
                    simpa [List.map_map, Function.comp_def] using this
                  have hlg2 : ledgerGroups p (zeroVars wrs ep2.1) false wops = none :=
                    (ledgerGroups_congr fun v hv => by
                      by_cases hm : v ∈ wrs
                      · simp [zeroVars_eq_of_mem hm]
                      · simp only [zeroVars_eq_of_not_mem hm]
                        exact readAll_keeps_vars hr2 v (hu_uses v (by simp [Stmt.mUses, hv]))).trans hlg1
                  simp [Stmt.exec, hwg2, hemp, asBool_zero, hrw2, hlg2]
          | some gs =>
              simp only [Option.bind_some, Option.pure_def]
              rw [hs2_eq { s with env := zeroVars wrs s.env, groups := s.groups ++ gs } (fun v hv =>
                zeroVars_eq_of_not_mem (fun hm => hu_binds_g2 v (by simp [Stmt.mBinds, hm]) hv))]
              rw [readAll_zeroVars wrs true outs₂ s.env s.priv (fun v hv hm =>
                hu_binds_o2 v (by simp [Stmt.mBinds, hv]) hm)]
              cases hr2 : readAll true s.env outs₂ s.priv with
              | none => rfl
              | some ep2 =>
                  have hwg2 : wg.eval p ep2.1 = some 0 := by
                    rw [Expr.eval_congr_vars p wg fun v hv =>
                      readAll_keeps_vars hr2 v (hu_uses v (by simp [Stmt.mUses, hv])), hwg]
                  have hrw2 : readAll false ep2.1 (wrs.map fun v => (v, none)) s.pub =
                      some (zeroVars wrs ep2.1, s.pub) := by
                    have := readAll_false_eq (wrs.map fun v => (v, none)) ep2.1 s.pub (by simp)
                    simpa [List.map_map, Function.comp_def] using this
                  have hlg2 : ledgerGroups p (zeroVars wrs ep2.1) false wops = some gs :=
                    (ledgerGroups_congr fun v hv => by
                      by_cases hm : v ∈ wrs
                      · simp [zeroVars_eq_of_mem hm]
                      · simp only [zeroVars_eq_of_not_mem hm]
                        exact readAll_keeps_vars hr2 v (hu_uses v (by simp [Stmt.mUses, hv]))).trans hlg1
                  simp [Stmt.exec, hwg2, hemp, asBool_zero, hrw2, hlg2]

private theorem ledger_isolated_nil_commute {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {g₂ : Expr} {name₂ : String} {args₂ : List Expr} {outs₂ : List (Var × Option Range)} {sh₂ : Shape}
    (hIso : Exec.Isolated O.witness name₂) (hoe₂ : outs₂.isEmpty = true)
    {wg : Expr} {wrs : List Var} {wops : List (Impact.Op Expr)} (s : Exec.State ω σ)
    (hg2 : g₂.eval p s.env = some 1)
    (hu_binds_s2u : ∀ v ∈ wrs, v ∉ g₂.vars ++ Expr.varsList args₂) :
    (Exec.step p O s (.ledger wg wrs wops)).bind (fun r => Exec.step p O r (.witness g₂ name₂ args₂ outs₂ sh₂)) =
      (Exec.step p O s (.witness g₂ name₂ args₂ outs₂ sh₂)).bind (fun r => Exec.step p O r (.ledger wg wrs wops)) := by
  obtain ⟨gf, hgf⟩ := hIso
  have hs2_nil : ∀ (t : Exec.State ω σ), (∀ v ∈ g₂.vars ++ Expr.varsList args₂, t.env v = s.env v) →
      Exec.step p O t (.witness g₂ name₂ args₂ outs₂ sh₂) =
        (Expr.evalList p s.env args₂).bind fun av =>
          (gf av t.private_).bind fun rx =>
            if rx.1.isEmpty = true then
              some { env := t.env, priv := t.priv, pub := t.pub, groups := t.groups,
                     private_ := rx.2, ledger := t.ledger }
            else none := by
    intro t htv
    have hgv : g₂.eval p t.env = some 1 :=
      (Expr.eval_congr_vars p g₂ (fun v hv => htv v (by simp [hv]))).trans hg2
    have hav : Expr.evalList p t.env args₂ = Expr.evalList p s.env args₂ :=
      Expr.evalList_congr_vars p args₂ fun v hv => htv v (by simp [hv])
    simp only [Exec.step, hgv, hav, hoe₂, ite_true, hgf, Option.bind_eq_bind]
    cases Expr.evalList p s.env args₂ with
    | none => rfl
    | some av =>
        simp only [Option.bind_some]
        cases gf av t.private_ <;> rfl
  have hs2_s := hs2_nil s (fun _ _ => rfl)
  simp only [Exec.step.eq_5, Option.bind_eq_bind]
  cases hwg : wg.eval p s.env with
  | none =>
      rw [hs2_s]
      cases Expr.evalList p s.env args₂ with
      | none => rfl
      | some av =>
          simp only [Option.bind_some]
          cases gf av s.private_ with
          | none => rfl
          | some rx => by_cases hrx : rx.1 = [] <;> simp [hrx, hwg]
  | some gv =>
      simp only [Option.bind_some]
      by_cases hemp : (wrs.isEmpty && wops.isEmpty) = true
      · simp only [hemp, ite_true, Option.pure_def, Option.bind_some]
        rw [hs2_s]
        cases Expr.evalList p s.env args₂ with
        | none => rfl
        | some av =>
            simp only [Option.bind_some]
            cases gf av s.private_ with
            | none => rfl
            | some rx => by_cases hrx : rx.1 = [] <;> simp [hrx, hwg]
      · simp only [hemp, Bool.false_eq_true, ite_false]
        cases has : asBool gv with
        | none =>
            rw [hs2_s]
            cases Expr.evalList p s.env args₂ with
            | none => rfl
            | some av =>
                simp only [Option.bind_some]
                cases gf av s.private_ with
                | none => rfl
                | some rx => by_cases hrx : rx.1 = [] <;> simp [hrx, hwg, has]
        | some act =>
            simp only [Option.bind_some]
            cases act with
            | false =>
                simp only [Bool.false_eq_true, ite_false]
                cases hw1 : Exec.assign s.env (wrs.map fun v => (v, none)) (wrs.map fun _ => 0) with
                | none =>
                    rw [hs2_s]
                    cases Expr.evalList p s.env args₂ with
                    | none => rfl
                    | some av =>
                        simp only [Option.bind_some]
                        cases gf av s.private_ with
                        | none => rfl
                        | some rx => by_cases hrx : rx.1 = [] <;> simp [hrx, hwg, has, hw1]
                | some ew =>
                    simp only [Option.bind_some]
                    cases hlg : ledgerGroups p ew false wops with
                    | none =>
                        rw [hs2_s]
                        cases Expr.evalList p s.env args₂ with
                        | none => rfl
                        | some av =>
                            simp only [Option.bind_some]
                            cases gf av s.private_ with
                            | none => rfl
                            | some rx => by_cases hrx : rx.1 = [] <;> simp [hrx, hwg, has, hw1, hlg]
                    | some gs =>
                        simp only [Option.bind_some, Option.pure_def, hs2_s]
                        rw [hs2_nil { s with env := ew, groups := s.groups ++ gs }
                          (fun v hv => assign_keeps_vars hw1 v (fun hm => by
                            simp only [List.map_map, Function.comp_def, List.map_id'] at hm
                            exact hu_binds_s2u v hm hv))]
                        cases Expr.evalList p s.env args₂ with
                        | none => rfl
                        | some av =>
                            simp only [Option.bind_some]
                            cases gf av s.private_ with
                            | none => rfl
                            | some rx => by_cases hrx : rx.1 = [] <;> simp [hrx, hwg, has, hw1, hlg]
            | true =>
                simp only [ite_true]
                cases hreq : Exec.request p s.env wops with
                | none =>
                    rw [hs2_s]
                    cases Expr.evalList p s.env args₂ with
                    | none => rfl
                    | some av =>
                        simp only [Option.bind_some]
                        cases gf av s.private_ with
                        | none => rfl
                        | some rx => by_cases hrx : rx.1 = [] <;> simp [hrx, hwg, has, hreq]
                | some req =>
                    simp only [Option.bind_some]
                    cases hol : O.ledger req s.ledger with
                    | none =>
                        rw [hs2_s]
                        cases Expr.evalList p s.env args₂ with
                        | none => rfl
                        | some av =>
                            simp only [Option.bind_some]
                            cases gf av s.private_ with
                            | none => rfl
                            | some rx => by_cases hrx : rx.1 = [] <;> simp [hrx, hwg, has, hreq, hol]
                    | some res =>
                        simp only [Option.bind_some]
                        cases hw1 : Exec.assign s.env (wrs.map fun v => (v, none)) res.1 with
                        | none =>
                            rw [hs2_s]
                            cases Expr.evalList p s.env args₂ with
                            | none => rfl
                            | some av =>
                                simp only [Option.bind_some]
                                cases gf av s.private_ with
                                | none => rfl
                                | some rx => by_cases hrx : rx.1 = [] <;> simp [hrx, hwg, has, hreq, hol, hw1]
                        | some ew =>
                            simp only [Option.bind_some]
                            cases hlg : ledgerGroups p ew true wops with
                            | none =>
                                rw [hs2_s]
                                cases Expr.evalList p s.env args₂ with
                                | none => rfl
                                | some av =>
                                    simp only [Option.bind_some]
                                    cases gf av s.private_ with
                                    | none => rfl
                                    | some rx => by_cases hrx : rx.1 = [] <;> simp [hrx, hwg, has, hreq, hol, hw1, hlg]
                            | some gs =>
                                simp only [Option.bind_some, Option.pure_def, hs2_s]
                                rw [hs2_nil { env := ew, priv := s.priv, pub := s.pub ++ res.1, groups := s.groups ++ gs, private_ := s.private_, ledger := res.2 }
                                  (fun v hv => assign_keeps_vars hw1 v (fun hm => by
                                    simp only [List.map_map, Function.comp_def, List.map_id'] at hm
                                    exact hu_binds_s2u v hm hv))]
                                cases Expr.evalList p s.env args₂ with
                                | none => rfl
                                | some av =>
                                    simp only [Option.bind_some]
                                    cases gf av s.private_ with
                                    | none => rfl
                                    | some rx => by_cases hrx : rx.1 = [] <;> simp [hrx, hwg, has, hreq, hol, hw1, hlg]

private theorem ledger_isolated_branch_commute {ω σ : Type} (p : Prims)
    {args₂ : List Expr} {outs₂ : List (Var × Option Range)}
    (s : Exec.State ω σ) (gf : List Fr → ω → Option (List Fr × ω))
    {wg : Expr} {wrs : List Var} {wops : List (Impact.Op Expr)}
    (hu_uses : ∀ v ∈ (Stmt.ledger wg wrs wops).mUses, v ∉ outs₂.map Prod.fst)
    (hu_binds_o2 : ∀ v ∈ wrs, v ∉ outs₂.map Prod.fst)
    (act : Bool) (ys newPub : List Fr) (newLedger : σ) :
    ((Exec.assign s.env (wrs.map fun v => (v, none)) ys).bind fun ew1 =>
      (ledgerGroups p ew1 act wops).bind fun gs =>
        (Expr.evalList p s.env args₂).bind fun av =>
          (gf av s.private_).bind fun rx =>
            (Exec.assign ew1 outs₂ rx.1).bind fun eb =>
              some ({ env := eb, priv := s.priv ++ rx.1, pub := s.pub ++ newPub,
                      groups := s.groups ++ gs, private_ := rx.2, ledger := newLedger } : Exec.State ω σ)) =
    ((Expr.evalList p s.env args₂).bind fun av =>
      (gf av s.private_).bind fun rx =>
        (Exec.assign s.env outs₂ rx.1).bind fun ew =>
          (Exec.assign ew (wrs.map fun v => (v, none)) ys).bind fun eb =>
            (ledgerGroups p eb act wops).bind fun gs =>
              some ({ env := eb, priv := s.priv ++ rx.1, pub := s.pub ++ newPub,
                      groups := s.groups ++ gs, private_ := rx.2, ledger := newLedger } : Exec.State ω σ)) := by
  cases hw1 : Exec.assign s.env (wrs.map fun v => (v, none)) ys with
  | none =>
      cases Expr.evalList p s.env args₂ with
      | none => rfl
      | some av =>
          simp only [Option.bind_some]
          cases gf av s.private_ with
          | none => rfl
          | some rx =>
              simp only [Option.bind_some]
              cases ha2 : Exec.assign s.env outs₂ rx.1 with
              | none => rfl
              | some ew =>
                  have hcomm := assign_disjoint_comm (wrs.map fun v => (v, none)) outs₂ ys rx.1 s.env
                    (fun v hv => by
                      simp only [List.map_map, Function.comp_def, List.map_id'] at hv
                      exact hu_binds_o2 v hv)
                  rw [hw1, Option.bind_none, ha2, Option.bind_some] at hcomm
                  simp [← hcomm]
  | some ew1 =>
      simp only [Option.bind_some]
      cases hlg : ledgerGroups p ew1 act wops with
      | none =>
          cases Expr.evalList p s.env args₂ with
          | none => rfl
          | some av =>
              simp only [Option.bind_some]
              cases gf av s.private_ with
              | none => rfl
              | some rx =>
                  simp only [Option.bind_some]
                  cases ha2 : Exec.assign s.env outs₂ rx.1 with
                  | none => rfl
                  | some ew =>
                      have hcomm := assign_disjoint_comm (wrs.map fun v => (v, none)) outs₂ ys rx.1 s.env
                        (fun v hv => by
                          simp only [List.map_map, Function.comp_def, List.map_id'] at hv
                          exact hu_binds_o2 v hv)
                      rw [hw1, Option.bind_some, ha2, Option.bind_some] at hcomm
                      cases hw2 : Exec.assign ew (wrs.map fun v => (v, none)) ys with
                      | none => simp [hw2]
                      | some eb =>
                          rw [hw2] at hcomm
                          have hlg2 : ledgerGroups p eb act wops = none :=
                            (ledgerGroups_congr fun v hv =>
                              assign_keeps_vars hcomm v (hu_uses v (by simp [Stmt.mUses, hv]))).trans hlg
                          simp [hw2, hlg2]
      | some gs =>
          simp only [Option.bind_some]
          cases Expr.evalList p s.env args₂ with
          | none => rfl
          | some av =>
              simp only [Option.bind_some]
              cases gf av s.private_ with
              | none => rfl
              | some rx =>
                  simp only [Option.bind_some]
                  have hcomm := assign_disjoint_comm (wrs.map fun v => (v, none)) outs₂ ys rx.1 s.env
                    (fun v hv => by
                      simp only [List.map_map, Function.comp_def, List.map_id'] at hv
                      exact hu_binds_o2 v hv)
                  rw [hw1, Option.bind_some] at hcomm
                  cases ha2 : Exec.assign s.env outs₂ rx.1 with
                  | none =>
                      rw [ha2, Option.bind_none] at hcomm
                      simp [hcomm]
                  | some ew =>
                      rw [ha2, Option.bind_some] at hcomm
                      cases hw2 : Exec.assign ew (wrs.map fun v => (v, none)) ys with
                      | none =>
                          rw [hw2] at hcomm
                          simp [hcomm, hw2]
                      | some eb =>
                          rw [hw2] at hcomm
                          have hlg2 : ledgerGroups p eb act wops = some gs :=
                            (ledgerGroups_congr fun v hv =>
                              assign_keeps_vars hcomm v (hu_uses v (by simp [Stmt.mUses, hv]))).trans hlg
                          simp [hcomm, hw2, hlg2]

private theorem ledger_isolated_nonnil_commute {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {g₂ : Expr} {name₂ : String} {args₂ : List Expr} {outs₂ : List (Var × Option Range)} {sh₂ : Shape}
    (hIso : Exec.Isolated O.witness name₂) (hne₂ : outs₂.isEmpty = false)
    {wg : Expr} {wrs : List Var} {wops : List (Impact.Op Expr)} (s : Exec.State ω σ)
    (hg2 : g₂.eval p s.env = some 1)
    (hu_uses : ∀ v ∈ (Stmt.ledger wg wrs wops).mUses, v ∉ outs₂.map Prod.fst)
    (hu_binds_s2u : ∀ v ∈ wrs, v ∉ g₂.vars ++ Expr.varsList args₂)
    (hu_binds_o2 : ∀ v ∈ wrs, v ∉ outs₂.map Prod.fst) :
    (Exec.step p O s (.ledger wg wrs wops)).bind (fun r => Exec.step p O r (.witness g₂ name₂ args₂ outs₂ sh₂)) =
      (Exec.step p O s (.witness g₂ name₂ args₂ outs₂ sh₂)).bind (fun r => Exec.step p O r (.ledger wg wrs wops)) := by
  obtain ⟨gf, hgf⟩ := hIso
  have hs2_eq : ∀ (t : Exec.State ω σ), (∀ v ∈ g₂.vars ++ Expr.varsList args₂, t.env v = s.env v) →
      Exec.step p O t (.witness g₂ name₂ args₂ outs₂ sh₂) =
        (Expr.evalList p s.env args₂).bind fun av =>
          (gf av t.private_).bind fun rx =>
            (Exec.assign t.env outs₂ rx.1).bind fun ew =>
              some { env := ew, priv := t.priv ++ rx.1, pub := t.pub, groups := t.groups,
                     private_ := rx.2, ledger := t.ledger } := by
    intro t htv
    have hgv : g₂.eval p t.env = some 1 :=
      (Expr.eval_congr_vars p g₂ (fun v hv => htv v (by simp [hv]))).trans hg2
    have hav : Expr.evalList p t.env args₂ = Expr.evalList p s.env args₂ :=
      Expr.evalList_congr_vars p args₂ fun v hv => htv v (by simp [hv])
    simp only [Exec.step, hgv, hav, hne₂, Bool.false_eq_true, ite_false, hgf, Option.bind_eq_bind]
    cases Expr.evalList p s.env args₂ with
    | none => rfl
    | some av =>
        simp only [Option.bind_some]
        cases gf av t.private_ <;> rfl
  have hs2_s := hs2_eq s (fun _ _ => rfl)
  simp only [Exec.step.eq_5, Option.bind_eq_bind]
  cases hwg : wg.eval p s.env with
  | none =>
      rw [hs2_s]
      cases Expr.evalList p s.env args₂ with
      | none => rfl
      | some av =>
          simp only [Option.bind_some]
          cases gf av s.private_ with
          | none => rfl
          | some rx =>
              simp only [Option.bind_some]
              cases ha2 : Exec.assign s.env outs₂ rx.1 with
              | none => rfl
              | some ew =>
                  have hwg2 : wg.eval p ew = none :=
                    (Expr.eval_congr_vars p wg fun v hv =>
                      assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv]))).trans hwg
                  simp [hwg2]
  | some gv =>
      simp only [Option.bind_some]
      by_cases hemp : (wrs.isEmpty && wops.isEmpty) = true
      · simp only [hemp, ite_true, Option.pure_def, Option.bind_some]
        rw [hs2_s]
        cases Expr.evalList p s.env args₂ with
        | none => rfl
        | some av =>
            simp only [Option.bind_some]
            cases gf av s.private_ with
            | none => rfl
            | some rx =>
                simp only [Option.bind_some]
                cases ha2 : Exec.assign s.env outs₂ rx.1 with
                | none => rfl
                | some ew =>
                    have hwg2 : wg.eval p ew = some gv :=
                      (Expr.eval_congr_vars p wg fun v hv =>
                        assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv]))).trans hwg
                    simp [hwg2]
      · simp only [hemp, Bool.false_eq_true, ite_false]
        cases has : asBool gv with
        | none =>
            rw [hs2_s]
            cases Expr.evalList p s.env args₂ with
            | none => rfl
            | some av =>
                simp only [Option.bind_some]
                cases gf av s.private_ with
                | none => rfl
                | some rx =>
                    simp only [Option.bind_some]
                    cases ha2 : Exec.assign s.env outs₂ rx.1 with
                    | none => rfl
                    | some ew =>
                        have hwg2 : wg.eval p ew = some gv :=
                          (Expr.eval_congr_vars p wg fun v hv =>
                            assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv]))).trans hwg
                        simp [hwg2, has]
        | some act =>
            simp only [Option.bind_some]
            cases act with
            | false =>
                have hbr := ledger_isolated_branch_commute (args₂ := args₂) p s gf hu_uses hu_binds_o2
                  false (wrs.map fun _ => 0) [] s.ledger
                simp only [Bool.false_eq_true, ite_false]
                have hL : (Exec.assign s.env (wrs.map fun v => (v, none)) (wrs.map fun _ => 0)).bind (fun ew1 =>
                    (ledgerGroups p ew1 false wops).bind fun gs =>
                      Exec.step p O { s with env := ew1, groups := s.groups ++ gs } (.witness g₂ name₂ args₂ outs₂ sh₂)) =
                    (Exec.assign s.env (wrs.map fun v => (v, none)) (wrs.map fun _ => 0)).bind (fun ew1 =>
                      (ledgerGroups p ew1 false wops).bind fun gs =>
                        (Expr.evalList p s.env args₂).bind fun av =>
                          (gf av s.private_).bind fun rx =>
                            (Exec.assign ew1 outs₂ rx.1).bind fun eb =>
                              some { env := eb, priv := s.priv ++ rx.1, pub := s.pub ++ [],
                                     groups := s.groups ++ gs, private_ := rx.2, ledger := s.ledger }) := by
                  cases hw1 : Exec.assign s.env (wrs.map fun v => (v, none)) (wrs.map fun _ => 0) with
                  | none => rfl
                  | some ew1 =>
                      simp only [Option.bind_some]
                      cases ledgerGroups p ew1 false wops with
                      | none => rfl
                      | some gs =>
                          simp only [Option.bind_some]
                          rw [hs2_eq _ (fun v hv => assign_keeps_vars hw1 v (fun hm => by
                            simp only [List.map_map, Function.comp_def, List.map_id'] at hm
                            exact hu_binds_s2u v hm hv))]
                          simp
                have hR : ((Exec.step p O s (.witness g₂ name₂ args₂ outs₂ sh₂)).bind fun r =>
                    Exec.step p O r (.ledger wg wrs wops)) =
                    (Expr.evalList p s.env args₂).bind (fun av =>
                      (gf av s.private_).bind fun rx =>
                        (Exec.assign s.env outs₂ rx.1).bind fun ew =>
                          (Exec.assign ew (wrs.map fun v => (v, none)) (wrs.map fun _ => 0)).bind fun eb =>
                            (ledgerGroups p eb false wops).bind fun gs =>
                              some { env := eb, priv := s.priv ++ rx.1, pub := s.pub ++ [],
                                     groups := s.groups ++ gs, private_ := rx.2, ledger := s.ledger }) := by
                  rw [hs2_s]
                  cases Expr.evalList p s.env args₂ with
                  | none => rfl
                  | some av =>
                      simp only [Option.bind_some]
                      cases gf av s.private_ with
                      | none => rfl
                      | some rx =>
                          simp only [Option.bind_some]
                          cases ha2 : Exec.assign s.env outs₂ rx.1 with
                          | none => rfl
                          | some ew =>
                              have hwg2 : wg.eval p ew = some gv :=
                                (Expr.eval_congr_vars p wg fun v hv =>
                                  assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv]))).trans hwg
                              simp [Exec.step, hwg2, hemp, has, Option.bind_eq_bind]
                simp only [Option.bind_assoc, Option.pure_def, Option.bind_some]
                simp only [List.append_nil] at hL hbr
                simp only [Exec.step.eq_5, hemp, Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.pure_def, List.append_nil] at hR
                rw [hL, hbr]
                exact hR.symm
            | true =>
                simp only [ite_true]
                cases hreq : Exec.request p s.env wops with
                | none =>
                    rw [hs2_s]
                    cases Expr.evalList p s.env args₂ with
                    | none => rfl
                    | some av =>
                        simp only [Option.bind_some]
                        cases gf av s.private_ with
                        | none => rfl
                        | some rx =>
                            simp only [Option.bind_some]
                            cases ha2 : Exec.assign s.env outs₂ rx.1 with
                            | none => rfl
                            | some ew =>
                                have hwg2 : wg.eval p ew = some gv :=
                                  (Expr.eval_congr_vars p wg fun v hv =>
                                    assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv]))).trans hwg
                                have hreq2 : Exec.request p ew wops = none :=
                                  (request_congr fun v hv =>
                                    assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv]))).trans hreq
                                simp [hwg2, has, hreq2]
                | some req =>
                    simp only [Option.bind_some]
                    cases hol : O.ledger req s.ledger with
                    | none =>
                        rw [hs2_s]
                        cases Expr.evalList p s.env args₂ with
                        | none => rfl
                        | some av =>
                            simp only [Option.bind_some]
                            cases gf av s.private_ with
                            | none => rfl
                            | some rx =>
                                simp only [Option.bind_some]
                                cases ha2 : Exec.assign s.env outs₂ rx.1 with
                                | none => rfl
                                | some ew =>
                                    have hwg2 : wg.eval p ew = some gv :=
                                      (Expr.eval_congr_vars p wg fun v hv =>
                                        assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv]))).trans hwg
                                    have hreq2 : Exec.request p ew wops = some req :=
                                      (request_congr fun v hv =>
                                        assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv]))).trans hreq
                                    simp [hwg2, has, hreq2, hol]
                    | some res =>
                        have hbr := ledger_isolated_branch_commute (args₂ := args₂) p s gf hu_uses hu_binds_o2
                          true res.1 res.1 res.2
                        simp only [Option.bind_some]
                        have hL : (Exec.assign s.env (wrs.map fun v => (v, none)) res.1).bind (fun ew1 =>
                            (ledgerGroups p ew1 true wops).bind fun gs =>
                              Exec.step p O { env := ew1, priv := s.priv, pub := s.pub ++ res.1,
                                              groups := s.groups ++ gs, private_ := s.private_, ledger := res.2 }
                                (.witness g₂ name₂ args₂ outs₂ sh₂)) =
                            (Exec.assign s.env (wrs.map fun v => (v, none)) res.1).bind (fun ew1 =>
                              (ledgerGroups p ew1 true wops).bind fun gs =>
                                (Expr.evalList p s.env args₂).bind fun av =>
                                  (gf av s.private_).bind fun rx =>
                                    (Exec.assign ew1 outs₂ rx.1).bind fun eb =>
                                      some { env := eb, priv := s.priv ++ rx.1, pub := s.pub ++ res.1,
                                             groups := s.groups ++ gs, private_ := rx.2, ledger := res.2 }) := by
                          cases hw1 : Exec.assign s.env (wrs.map fun v => (v, none)) res.1 with
                          | none => rfl
                          | some ew1 =>
                              simp only [Option.bind_some]
                              cases ledgerGroups p ew1 true wops with
                              | none => rfl
                              | some gs =>
                                  simp only [Option.bind_some]
                                  rw [hs2_eq _ (fun v hv => assign_keeps_vars hw1 v (fun hm => by
                                    simp only [List.map_map, Function.comp_def, List.map_id'] at hm
                                    exact hu_binds_s2u v hm hv))]
                        have hR : ((Exec.step p O s (.witness g₂ name₂ args₂ outs₂ sh₂)).bind fun r =>
                            Exec.step p O r (.ledger wg wrs wops)) =
                            (Expr.evalList p s.env args₂).bind (fun av =>
                              (gf av s.private_).bind fun rx =>
                                (Exec.assign s.env outs₂ rx.1).bind fun ew =>
                                  (Exec.assign ew (wrs.map fun v => (v, none)) res.1).bind fun eb =>
                                    (ledgerGroups p eb true wops).bind fun gs =>
                                      some { env := eb, priv := s.priv ++ rx.1, pub := s.pub ++ res.1,
                                             groups := s.groups ++ gs, private_ := rx.2, ledger := res.2 }) := by
                          rw [hs2_s]
                          cases Expr.evalList p s.env args₂ with
                          | none => rfl
                          | some av =>
                              simp only [Option.bind_some]
                              cases gf av s.private_ with
                              | none => rfl
                              | some rx =>
                                  simp only [Option.bind_some]
                                  cases ha2 : Exec.assign s.env outs₂ rx.1 with
                                  | none => rfl
                                  | some ew =>
                                      have hwg2 : wg.eval p ew = some gv :=
                                        (Expr.eval_congr_vars p wg fun v hv =>
                                          assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv]))).trans hwg
                                      have hreq2 : Exec.request p ew wops = some req :=
                                        (request_congr fun v hv =>
                                          assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv]))).trans hreq
                                      simp [Exec.step, hwg2, hemp, has, hreq2, hol, Option.bind_eq_bind]
                        simp only [Option.bind_assoc, Option.pure_def, Option.bind_some]
                        simp only [Exec.step.eq_5, hemp, Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.pure_def] at hR
                        rw [hL, hbr]
                        exact hR.symm

private theorem stmt_commute_step {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (ledgerMode : Bool) {D : Defs} {g₁ g₂ : Expr} {name₂ : String} {args₂ : List Expr}
    {outs₂ : List (Var × Option Range)} {sh₂ : Shape}
    (hIso : ledgerMode = true → Exec.witnessClass name₂ = .isolated → Exec.Isolated O.witness name₂)
    (h0₂ : outs₂.all (fun (_, r) => r.all (fun rng => rng.holds 0)) = true)
    {u : Stmt} (hcan : canCommutePastWith ledgerMode D g₁ u (.witness g₂ name₂ args₂ outs₂ sh₂) = true)
    (s : Exec.State ω σ) (hD : D.Valid p s.env)
    (hg : (g₁.eval p s.env = some 1 ∧ g₂.eval p s.env = some 0) ∨
          (g₁.eval p s.env = some 0 ∧ g₂.eval p s.env = some 1)) :
    (Exec.step p O s u).bind (fun r => Exec.step p O r (.witness g₂ name₂ args₂ outs₂ sh₂)) =
      (Exec.step p O s (.witness g₂ name₂ args₂ outs₂ sh₂)).bind (fun r => Exec.step p O r u) := by
  simp only [canCommutePastWith, Bool.and_eq_true] at hcan
  obtain ⟨⟨hdu, hdb⟩, hmatch⟩ := hcan
  have hu_uses : ∀ v ∈ u.mUses, v ∉ outs₂.map Prod.fst := fun v hv hm =>
    disjointVars_mem hdu v hv (by simpa [Stmt.mBinds] using hm)
  have hu_binds_s2u : ∀ v ∈ u.mBinds, v ∉ g₂.vars ++ Expr.varsList args₂ := fun v hv hm =>
    disjointVars_mem hdb v hv (by
      simp only [List.mem_append, Stmt.mUses] at hm ⊢
      exact Or.inl (Or.inr hm))
  have hu_binds_g2 : ∀ v ∈ u.mBinds, v ∉ g₂.vars := fun v hv hm =>
    hu_binds_s2u v hv (by simp [hm])
  have hu_binds_a2 : ∀ v ∈ u.mBinds, v ∉ Expr.varsList args₂ := fun v hv hm =>
    hu_binds_s2u v hv (by simp [hm])
  have hu_binds_o2 : ∀ v ∈ u.mBinds, v ∉ outs₂.map Prod.fst := fun v hv hm =>
    disjointVars_mem hdb v hv (by simp [Stmt.mBinds, hm])
  rcases hg with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
  · -- g₁ = 1, g₂ = 0: s₂ only sets outs₂ to 0 via zeroVars
    have hs2 : Exec.step p O s (Stmt.witness g₂ name₂ args₂ outs₂ sh₂) =
        some { s with env := zeroVars (outs₂.map Prod.fst) s.env } :=
      witness_step_zero p O g₂ name₂ args₂ outs₂ sh₂ s hg2 h0₂
    rw [hs2, Option.bind_some]
    cases u with
    | bind bv bhint be =>
        have hbe : be.eval p (zeroVars (outs₂.map Prod.fst) s.env) = be.eval p s.env :=
          Expr.eval_congr_vars p be fun v hv => zeroVars_eq_of_not_mem (hu_uses v (by simp [Stmt.mUses, hv]))
        have hus : Exec.step p O s (Stmt.bind bv bhint be) =
            (be.eval p s.env).bind fun x => pure { s with env := s.env.set bv x } := rfl
        have huz : Exec.step p O { s with env := zeroVars (outs₂.map Prod.fst) s.env } (Stmt.bind bv bhint be) =
            (be.eval p s.env).bind fun x =>
              pure { s with env := (zeroVars (outs₂.map Prod.fst) s.env).set bv x } := by
          simp [Exec.step, hbe, Option.bind_eq_bind]
        rw [hus, huz]
        cases hbe_s : be.eval p s.env with
        | none => rfl
        | some x =>
            simp only [Option.bind_some, Option.pure_def]
            have hg2' : g₂.eval p (s.env.set bv x) = some 0 :=
              (Expr.eval_congr_vars p g₂ fun v hv => by
                have hne : v ≠ bv := fun he => hu_binds_g2 bv (by simp [Stmt.mBinds]) (he ▸ hv)
                simp [Env.set, hne]).trans hg2
            have hs2' : Exec.step p O { s with env := s.env.set bv x } (Stmt.witness g₂ name₂ args₂ outs₂ sh₂) =
                some { s with env := zeroVars (outs₂.map Prod.fst) (s.env.set bv x) } :=
              witness_step_zero p O g₂ name₂ args₂ outs₂ sh₂ _ hg2' h0₂
            rw [hs2']
            simp only [zeroVars_set_comm (hu_binds_o2 bv (by simp [Stmt.mBinds]))]
    | assert ac amsg =>
        have hac : ac.eval p (zeroVars (outs₂.map Prod.fst) s.env) = ac.eval p s.env :=
          Expr.eval_congr_vars p ac fun v hv => zeroVars_eq_of_not_mem (hu_uses v (by simp [Stmt.mUses, hv]))
        simp only [Exec.step.eq_2, hac, Option.bind_eq_bind]
        cases ac.eval p s.env with
        | none => rfl
        | some x =>
            cases hb : asBool x with
            | none => simp [hb]
            | some b =>
                cases b
                · simp [hb]
                · simp [hb, hs2]
    | constrain e r =>
        have he : e.eval p (zeroVars (outs₂.map Prod.fst) s.env) = e.eval p s.env :=
          Expr.eval_congr_vars p e fun v hv => zeroVars_eq_of_not_mem (hu_uses v (by simp [Stmt.mUses, hv]))
        simp only [Exec.step.eq_3, he, Option.bind_eq_bind]
        cases e.eval p s.env with
        | none => rfl
        | some x => by_cases hr : r.holds x <;> simp [hr, hs2]
    | witness wg wname wargs wouts wsh =>
        have hwg : wg.eval p (zeroVars (outs₂.map Prod.fst) s.env) = wg.eval p s.env :=
          Expr.eval_congr_vars p wg fun v hv => zeroVars_eq_of_not_mem (hu_uses v (by simp [Stmt.mUses, hv]))
        have hwa : Expr.evalList p (zeroVars (outs₂.map Prod.fst) s.env) wargs = Expr.evalList p s.env wargs :=
          Expr.evalList_congr_vars p wargs fun v hv => zeroVars_eq_of_not_mem (hu_uses v (by simp [Stmt.mUses, hv]))
        have hus : Exec.step p O s (Stmt.witness wg wname wargs wouts wsh) =
            (wg.eval p s.env).bind fun g => if wouts.isEmpty = true then
              if g = 1 then (Expr.evalList p s.env wargs).bind fun av =>
                (O.witness wname av s.private_ s.ledger).bind fun wl =>
                  if wl.1.isEmpty = true then pure { s with private_ := wl.2.1, ledger := wl.2.2 } else none
              else pure s
            else (asBool g).bind fun act =>
              if act = true then (Expr.evalList p s.env wargs).bind fun av =>
                (O.witness wname av s.private_ s.ledger).bind fun wl =>
                  (Exec.assign s.env wouts wl.1).bind fun env =>
                    pure { env := env, priv := s.priv ++ wl.1, pub := s.pub, groups := s.groups,
                           private_ := wl.2.1, ledger := wl.2.2 }
              else (Exec.assign s.env wouts (wouts.map fun _ => 0)).bind fun env => pure { s with env := env } := rfl
        have huz : Exec.step p O { s with env := zeroVars (outs₂.map Prod.fst) s.env } (Stmt.witness wg wname wargs wouts wsh) =
            (wg.eval p s.env).bind fun g => if wouts.isEmpty = true then
              if g = 1 then (Expr.evalList p s.env wargs).bind fun av =>
                (O.witness wname av s.private_ s.ledger).bind fun wl =>
                  if wl.1.isEmpty = true then pure { s with env := zeroVars (outs₂.map Prod.fst) s.env, private_ := wl.2.1, ledger := wl.2.2 } else none
              else pure { s with env := zeroVars (outs₂.map Prod.fst) s.env }
            else (asBool g).bind fun act =>
              if act = true then (Expr.evalList p s.env wargs).bind fun av =>
                (O.witness wname av s.private_ s.ledger).bind fun wl =>
                  (Exec.assign (zeroVars (outs₂.map Prod.fst) s.env) wouts wl.1).bind fun env =>
                    pure { env := env, priv := s.priv ++ wl.1, pub := s.pub, groups := s.groups,
                           private_ := wl.2.1, ledger := wl.2.2 }
              else (Exec.assign (zeroVars (outs₂.map Prod.fst) s.env) wouts (wouts.map fun _ => 0)).bind fun env =>
                pure { s with env := env } := by
          simp [Exec.step, hwg, hwa, Option.bind_eq_bind]
        rw [hus, huz]
        cases hwg_s : wg.eval p s.env with
        | none => rfl
        | some gv =>
            simp only [Option.bind_some]
            by_cases hoe : wouts.isEmpty = true
            · simp only [hoe, ite_true]
              by_cases hv1 : gv = 1
              · simp only [hv1, ite_true]
                cases hwa_s : Expr.evalList p s.env wargs with
                | none => rfl
                | some av =>
                    simp only [Option.bind_some]
                    cases ho_w : O.witness wname av s.private_ s.ledger with
                    | none => rfl
                    | some wl =>
                        by_cases hwe : wl.1.isEmpty = true
                        · simp only [Option.pure_def, Option.bind_some, hwe, ite_true]
                          exact witness_step_zero p O g₂ name₂ args₂ outs₂ sh₂ _ hg2 h0₂
                        · have hwne : wl.1 ≠ [] := by simpa [List.isEmpty_iff] using hwe
                          simp [hwne]
              · simp only [hv1, ite_false, Option.pure_def, Option.bind_some]
                exact hs2
            · simp only [hoe, Bool.false_eq_true, ite_false]
              cases hact : asBool gv with
              | none => rfl
              | some act =>
                  cases act with
                  | false =>
                      simp only [Option.bind_some, Bool.false_eq_true, ite_false]
                      rw [assign_zeroVars (outs₂.map Prod.fst) wouts (wouts.map fun _ => 0) s.env
                        (fun v hv hm => hu_binds_o2 v (by simpa [Stmt.mBinds] using hm) hv)]
                      cases hw1 : Exec.assign s.env wouts (wouts.map fun _ => 0) with
                      | none => simp
                      | some ew1 =>
                          have hg2' : g₂.eval p ew1 = some 0 :=
                            (Expr.eval_congr_vars p g₂ fun v hv =>
                              assign_keeps_vars hw1 v (fun hm => hu_binds_g2 v (by simp [Stmt.mBinds, hm]) hv)).trans hg2
                          exact witness_step_zero p O g₂ name₂ args₂ outs₂ sh₂ _ hg2' h0₂
                  | true =>
                      simp only [Option.bind_some, ite_true]
                      cases hwa_s : Expr.evalList p s.env wargs with
                      | none => rfl
                      | some av =>
                          simp only [Option.bind_some]
                          cases ho_w : O.witness wname av s.private_ s.ledger with
                          | none => rfl
                          | some wl =>
                              simp only [Option.bind_some]
                              rw [assign_zeroVars (outs₂.map Prod.fst) wouts wl.1 s.env
                                (fun v hv hm => hu_binds_o2 v (by simpa [Stmt.mBinds] using hm) hv)]
                              cases hw1 : Exec.assign s.env wouts wl.1 with
                              | none => simp
                              | some ew1 =>
                                  have hg2' : g₂.eval p ew1 = some 0 :=
                                    (Expr.eval_congr_vars p g₂ fun v hv =>
                                      assign_keeps_vars hw1 v (fun hm => hu_binds_g2 v (by simp [Stmt.mBinds, hm]) hv)).trans hg2
                                  exact witness_step_zero p O g₂ name₂ args₂ outs₂ sh₂ _ hg2' h0₂
    | ledger wg wrs wops =>
        have hwg : wg.eval p (zeroVars (outs₂.map Prod.fst) s.env) = wg.eval p s.env :=
          Expr.eval_congr_vars p wg fun v hv => zeroVars_eq_of_not_mem (hu_uses v (by simp [Stmt.mUses, hv]))
        have hreq : Exec.request p (zeroVars (outs₂.map Prod.fst) s.env) wops = Exec.request p s.env wops :=
          request_congr fun v hv => zeroVars_eq_of_not_mem (hu_uses v (by simp [Stmt.mUses, hv]))
        have hus : Exec.step p O s (Stmt.ledger wg wrs wops) =
            (wg.eval p s.env).bind fun g => if (wrs.isEmpty && wops.isEmpty) = true then pure s else
              (asBool g).bind fun act =>
                if act = true then
                  (Exec.request p s.env wops).bind fun req =>
                    (O.ledger req s.ledger).bind fun res =>
                      (Exec.assign s.env (wrs.map fun v => (v, none)) res.1).bind fun env =>
                        (ledgerGroups p env true wops).bind fun gs =>
                          pure { env := env, priv := s.priv, pub := s.pub ++ res.1, groups := s.groups ++ gs,
                                 private_ := s.private_, ledger := res.2 }
                else
                  (Exec.assign s.env (wrs.map fun v => (v, none)) (wrs.map fun _ => 0)).bind fun env =>
                    (ledgerGroups p env false wops).bind fun gs =>
                      pure { s with env := env, groups := s.groups ++ gs } := rfl
        have huz : Exec.step p O { s with env := zeroVars (outs₂.map Prod.fst) s.env } (Stmt.ledger wg wrs wops) =
            (wg.eval p s.env).bind fun g => if (wrs.isEmpty && wops.isEmpty) = true then
              pure { s with env := zeroVars (outs₂.map Prod.fst) s.env }
            else
              (asBool g).bind fun act =>
                if act = true then
                  (Exec.request p s.env wops).bind fun req =>
                    (O.ledger req s.ledger).bind fun res =>
                      (Exec.assign (zeroVars (outs₂.map Prod.fst) s.env) (wrs.map fun v => (v, none)) res.1).bind fun env =>
                        (ledgerGroups p env true wops).bind fun gs =>
                          pure { env := env, priv := s.priv, pub := s.pub ++ res.1, groups := s.groups ++ gs,
                                 private_ := s.private_, ledger := res.2 }
                else
                  (Exec.assign (zeroVars (outs₂.map Prod.fst) s.env) (wrs.map fun v => (v, none)) (wrs.map fun _ => 0)).bind fun env =>
                    (ledgerGroups p env false wops).bind fun gs =>
                      pure { s with env := env, groups := s.groups ++ gs } := by
          simp [Exec.step, hwg, hreq, Option.bind_eq_bind]
        rw [hus, huz]
        cases hwg_s : wg.eval p s.env with
        | none => rfl
        | some gv =>
            simp only [Option.bind_some]
            by_cases hemp : (wrs.isEmpty && wops.isEmpty) = true
            · simp [hemp, hs2]
            · simp only [hemp, Bool.false_eq_true, ite_false]
              cases hact : asBool gv with
              | none => rfl
              | some act =>
                  cases act with
                  | false =>
                      simp only [Option.bind_some, Bool.false_eq_true, ite_false]
                      rw [assign_zeroVars (outs₂.map Prod.fst) (wrs.map fun v => (v, none)) (wrs.map fun _ => 0) s.env
                        (fun v hv hm => by
                          simp only [List.map_map, Function.comp_def, List.map_id'] at hm
                          exact hu_binds_o2 v (by simp [Stmt.mBinds, hm]) hv)]
                      cases hw1 : Exec.assign s.env (wrs.map fun v => (v, none)) (wrs.map fun _ => 0) with
                      | none => simp
                      | some ew1 =>
                          have hlg : ledgerGroups p (zeroVars (outs₂.map Prod.fst) ew1) false wops =
                              ledgerGroups p ew1 false wops :=
                            ledgerGroups_congr fun v hv => zeroVars_eq_of_not_mem (hu_uses v (by simp [Stmt.mUses, hv]))
                          simp only [Option.map_some, Option.bind_some, hlg]
                          cases hlg_s : ledgerGroups p ew1 false wops with
                          | none => simp
                          | some gs =>
                              have hg2' : g₂.eval p ew1 = some 0 :=
                                (Expr.eval_congr_vars p g₂ fun v hv =>
                                  assign_keeps_vars hw1 v (fun hm => by
                                    simp only [List.map_map, Function.comp_def, List.map_id'] at hm
                                    exact hu_binds_g2 v (by simp [Stmt.mBinds, hm]) hv)).trans hg2
                              exact witness_step_zero p O g₂ name₂ args₂ outs₂ sh₂ _ hg2' h0₂
                  | true =>
                      simp only [Option.bind_some, ite_true]
                      cases hreq_s : Exec.request p s.env wops with
                      | none => rfl
                      | some req =>
                          simp only [Option.bind_some]
                          cases ho_l : O.ledger req s.ledger with
                          | none => rfl
                          | some res =>
                              simp only [Option.bind_some]
                              rw [assign_zeroVars (outs₂.map Prod.fst) (wrs.map fun v => (v, none)) res.1 s.env
                                (fun v hv hm => by
                                  simp only [List.map_map, Function.comp_def, List.map_id'] at hm
                                  exact hu_binds_o2 v (by simp [Stmt.mBinds, hm]) hv)]
                              cases hw1 : Exec.assign s.env (wrs.map fun v => (v, none)) res.1 with
                              | none => simp
                              | some ew1 =>
                                  have hlg : ledgerGroups p (zeroVars (outs₂.map Prod.fst) ew1) true wops =
                                      ledgerGroups p ew1 true wops :=
                                    ledgerGroups_congr fun v hv => zeroVars_eq_of_not_mem (hu_uses v (by simp [Stmt.mUses, hv]))
                                  simp only [Option.map_some, Option.bind_some, hlg]
                                  cases hlg_s : ledgerGroups p ew1 true wops with
                                  | none => simp
                                  | some gs =>
                                      have hg2' : g₂.eval p ew1 = some 0 :=
                                        (Expr.eval_congr_vars p g₂ fun v hv =>
                                          assign_keeps_vars hw1 v (fun hm => by
                                            simp only [List.map_map, Function.comp_def, List.map_id'] at hm
                                            exact hu_binds_g2 v (by simp [Stmt.mBinds, hm]) hv)).trans hg2
                                      exact witness_step_zero p O g₂ name₂ args₂ outs₂ sh₂ _ hg2' h0₂
  · -- g₁ = 0, g₂ = 1: u is local or inactive (g₁ = 0), so u doesn't read/write priv, private_, ledger
    by_cases hoe₂ : outs₂.isEmpty = true
    · have hs2_nil : ∀ (t : Exec.State ω σ), (∀ v ∈ g₂.vars ++ Expr.varsList args₂, t.env v = s.env v) →
          Exec.step p O t (.witness g₂ name₂ args₂ outs₂ sh₂) =
            (Expr.evalList p s.env args₂).bind fun av =>
              (O.witness name₂ av t.private_ t.ledger).bind fun wl =>
                if wl.1.isEmpty = true then
                  some { env := t.env, priv := t.priv, pub := t.pub, groups := t.groups,
                         private_ := wl.2.1, ledger := wl.2.2 }
                else none := by
        intro t htv
        have hgv : g₂.eval p t.env = some 1 :=
          (Expr.eval_congr_vars p g₂ (fun v hv => htv v (by simp [hv]))).trans hg2
        have hav : Expr.evalList p t.env args₂ = Expr.evalList p s.env args₂ :=
          Expr.evalList_congr_vars p args₂ fun v hv => htv v (by simp [hv])
        simp [Exec.step, hgv, hav, hoe₂, Option.bind_eq_bind]
      have hs2_s := hs2_nil s (fun _ _ => rfl)
      cases u with
      | bind bv bhint be =>
          simp only [Exec.step.eq_1, Option.bind_eq_bind]
          cases hbe : be.eval p s.env with
          | none =>
              rw [hs2_s]
              cases Expr.evalList p s.env args₂ with
              | none => rfl
              | some av =>
                  simp only [Option.bind_some]
                  cases O.witness name₂ av s.private_ s.ledger with
                  | none => rfl
                  | some wl => by_cases hwe : wl.1 = [] <;> simp [hwe, hbe]
          | some x =>
              simp only [Option.bind_some, Option.pure_def, hs2_s,
                hs2_nil { s with env := s.env.set bv x } (fun v hv => by
                  have hne : v ≠ bv := fun he => hu_binds_s2u bv (by simp [Stmt.mBinds]) (he ▸ hv)
                  simp [Env.set, hne])]
              cases Expr.evalList p s.env args₂ with
              | none => rfl
              | some av =>
                  simp only [Option.bind_some]
                  cases O.witness name₂ av s.private_ s.ledger with
                  | none => rfl
                  | some wl => by_cases hwe : wl.1 = [] <;> simp [hwe, hbe]
      | assert ac amsg =>
          simp only [Exec.step.eq_2, Option.bind_eq_bind]
          cases hac : ac.eval p s.env with
          | none =>
              rw [hs2_s]
              cases Expr.evalList p s.env args₂ with
              | none => rfl
              | some av =>
                  simp only [Option.bind_some]
                  cases O.witness name₂ av s.private_ s.ledger with
                  | none => rfl
                  | some wl => by_cases hwe : wl.1 = [] <;> simp [hwe, hac]
          | some cv =>
              simp only [Option.bind_some]
              cases hcb : asBool cv with
              | none =>
                  rw [hs2_s]
                  cases Expr.evalList p s.env args₂ with
                  | none => rfl
                  | some av =>
                      simp only [Option.bind_some]
                      cases O.witness name₂ av s.private_ s.ledger with
                      | none => rfl
                      | some wl => by_cases hwe : wl.1 = [] <;> simp [hwe, hac, hcb]
              | some b =>
                  rw [hs2_s]
                  cases b
                  · cases Expr.evalList p s.env args₂ with
                    | none => simp
                    | some av =>
                        simp only [Option.bind_some]
                        cases O.witness name₂ av s.private_ s.ledger with
                        | none => simp
                        | some wl => by_cases hwe : wl.1 = [] <;> simp [hwe, hac, hcb]
                  · simp only [ite_true, Option.pure_def, Option.bind_some]
                    cases hav : Expr.evalList p s.env args₂ with
                    | none => simp [hs2_s, hav]
                    | some av =>
                        rw [hs2_s] at *; simp only [hav, Option.bind_some]
                        cases how : O.witness name₂ av s.private_ s.ledger with
                        | none => simp
                        | some wl => by_cases hwe : wl.1 = [] <;> simp [hwe, hac, hcb]
      | constrain e r =>
          simp only [Exec.step.eq_3, Option.bind_eq_bind]
          cases he : e.eval p s.env with
          | none =>
              rw [hs2_s]
              cases Expr.evalList p s.env args₂ with
              | none => rfl
              | some av =>
                  simp only [Option.bind_some]
                  cases O.witness name₂ av s.private_ s.ledger with
                  | none => rfl
                  | some wl => by_cases hwe : wl.1 = [] <;> simp [hwe, he]
          | some x =>
              simp only [Option.bind_some, hs2_s]
              by_cases hrx : r.holds x
              · simp only [hrx, ite_true, Option.pure_def, Option.bind_some]
                cases hav : Expr.evalList p s.env args₂ with
                | none => simp [hs2_s, hav]
                | some av =>
                    rw [hs2_s] at *; simp only [hav, Option.bind_some]
                    cases how : O.witness name₂ av s.private_ s.ledger with
                    | none => simp
                    | some wl => by_cases hwe : wl.1 = [] <;> simp [hwe, he, hrx]
              · simp only [hrx, Bool.false_eq_true, ite_false, Option.bind_none]
                cases Expr.evalList p s.env args₂ with
                | none => rfl
                | some av =>
                    simp only [Option.bind_some]
                    cases O.witness name₂ av s.private_ s.ledger with
                    | none => rfl
                    | some wl => by_cases hwe : wl.1 = [] <;> simp [hwe, he, hrx]
      | witness wg wname wargs wouts wsh =>
          by_cases hwg_none : wg.eval p s.env = none
          · have hu_n : Exec.step p O s (.witness wg wname wargs wouts wsh) = none := by
              simp [Exec.step, hwg_none]
            rw [hu_n, hs2_s]
            dsimp
            cases Expr.evalList p s.env args₂ with
            | none => rfl
            | some av =>
                simp only [Option.bind_some]
                cases O.witness name₂ av s.private_ s.ledger with
                | none => rfl
                | some wl => by_cases hwe : wl.1 = [] <;> simp [hwe, Exec.step, hwg_none]
          have hwg : wg.eval p s.env = some 0 := by
            cases hopt : wg.eval p s.env with
            | none => exact absurd hopt hwg_none
            | some w => rw [guardImplies_zero hD hmatch hg1 hopt]
          have hu_s : Exec.step p O s (Stmt.witness wg wname wargs wouts wsh) =
              if wouts.isEmpty = true then
                if (0 : Fr) = 1 then
                  (Expr.evalList p s.env wargs).bind fun av =>
                    (O.witness wname av s.private_ s.ledger).bind fun wl =>
                      if wl.1.isEmpty = true then pure { s with private_ := wl.2.1, ledger := wl.2.2 } else none
                else pure s
              else (Exec.assign s.env wouts (wouts.map fun _ => 0)).bind fun env => pure { s with env := env } := by
            simp [Exec.step, hwg, asBool_zero, Option.bind_eq_bind]
          rw [hu_s]
          by_cases hoe : wouts.isEmpty = true
          · simp only [hoe, ite_true, fr_one_ne_zero.symm, ite_false, Option.pure_def, Option.bind_some, hs2_s]
            cases Expr.evalList p s.env args₂ with
            | none => rfl
            | some av =>
                simp only [Option.bind_some]
                cases O.witness name₂ av s.private_ s.ledger with
                | none => rfl
                | some wl => by_cases hwe : wl.1 = [] <;> simp [hwe, Exec.step, hwg, hoe, fr_one_ne_zero.symm]
          · simp only [hoe, Bool.false_eq_true, ite_false]
            cases hw1 : Exec.assign s.env wouts (wouts.map fun _ => 0) with
            | none =>
                rw [hs2_s]
                cases Expr.evalList p s.env args₂ with
                | none => rfl
                | some av =>
                    simp only [Option.bind_some]
                    cases O.witness name₂ av s.private_ s.ledger with
                    | none => rfl
                    | some wl => by_cases hwe : wl.1 = [] <;>
                        simp [hwe, Exec.step, hwg, hoe, asBool_zero, hw1]
            | some ew1 =>
                simp only [Option.pure_def, Option.bind_some]
                rw [hs2_s, hs2_nil { s with env := ew1 } (fun v hv =>
                  assign_keeps_vars hw1 v (fun hm => hu_binds_s2u v (by simp [Stmt.mBinds, hm]) hv))]
                cases Expr.evalList p s.env args₂ with
                | none => rfl
                | some av =>
                    simp only [Option.bind_some]
                    cases O.witness name₂ av s.private_ s.ledger with
                    | none => rfl
                    | some wl => by_cases hwe : wl.1 = [] <;>
                        simp [hwe, Exec.step, hwg, hoe, asBool_zero, hw1]
      | ledger wg wrs wops =>
          by_cases hguard : guardImplies D wg g₁ = true
          · by_cases hwg_none : wg.eval p s.env = none
            · have hu_n : Exec.step p O s (.ledger wg wrs wops) = none := by
                simp [Exec.step, hwg_none]
              rw [hu_n, hs2_s]
              dsimp
              cases Expr.evalList p s.env args₂ with
              | none => rfl
              | some av =>
                  simp only [Option.bind_some]
                  cases O.witness name₂ av s.private_ s.ledger with
                  | none => rfl
                  | some wl => by_cases hwe : wl.1 = [] <;> simp [hwe, Exec.step, hwg_none]
            have hwg : wg.eval p s.env = some 0 := by
              cases hopt : wg.eval p s.env with
              | none => exact absurd hopt hwg_none
              | some w => rw [guardImplies_zero hD hguard hg1 hopt]
            have hu_s : Exec.step p O s (Stmt.ledger wg wrs wops) =
                if (wrs.isEmpty && wops.isEmpty) = true then pure s else
                  (asBool 0).bind fun act =>
                    if act = true then
                      (Exec.request p s.env wops).bind fun req =>
                        (O.ledger req s.ledger).bind fun res =>
                          (Exec.assign s.env (wrs.map fun v => (v, none)) res.1).bind fun env =>
                            (ledgerGroups p env true wops).bind fun gs =>
                              pure { env := env, priv := s.priv, pub := s.pub ++ res.1, groups := s.groups ++ gs,
                                     private_ := s.private_, ledger := res.2 }
                    else
                      (Exec.assign s.env (wrs.map fun v => (v, none)) (wrs.map fun _ => 0)).bind fun env =>
                        (ledgerGroups p env false wops).bind fun gs =>
                          pure { s with env := env, groups := s.groups ++ gs } := by
              simp [Exec.step, hwg, Option.bind_eq_bind]
            rw [hu_s]
            by_cases hemp : (wrs.isEmpty && wops.isEmpty) = true
            · simp only [hemp, ite_true, Option.pure_def, Option.bind_some, hs2_s]
              cases Expr.evalList p s.env args₂ with
              | none => rfl
              | some av =>
                  simp only [Option.bind_some]
                  cases O.witness name₂ av s.private_ s.ledger with
                  | none => rfl
                  | some wl => by_cases hwe : wl.1 = [] <;> simp [hwe, Exec.step, hwg, hemp]
            · have haw1 : ∀ e, Exec.assign e (wrs.map fun v => (v, none)) (wrs.map fun _ => 0) =
                  some (zeroVars wrs e) := by
                intro e
                simpa [List.map_map, Function.comp_def, List.map_id'] using
                  assign_false_eq (wrs.map fun v => (v, none)) e (by simp)
              simp only [hemp, Bool.false_eq_true, ite_false, asBool_zero, Option.bind_some, haw1]
              cases hlg : ledgerGroups p (zeroVars wrs s.env) false wops with
              | none =>
                  rw [hs2_s]
                  cases Expr.evalList p s.env args₂ with
                  | none => rfl
                  | some av =>
                      simp only [Option.bind_some]
                      cases O.witness name₂ av s.private_ s.ledger with
                      | none => rfl
                      | some wl => by_cases hwe : wl.1 = [] <;>
                          simp [hwe, Exec.step, hwg, hemp, asBool_zero, haw1, hlg]
              | some gs =>
                  simp only [Option.bind_some, Option.pure_def, hs2_s]
                  rw [hs2_nil { s with env := zeroVars wrs s.env, groups := s.groups ++ gs }
                    (fun v hv => zeroVars_eq_of_not_mem (fun hm => hu_binds_s2u v (by simp [Stmt.mBinds, hm]) hv))]
                  cases Expr.evalList p s.env args₂ with
                  | none => rfl
                  | some av =>
                      simp only [Option.bind_some]
                      cases O.witness name₂ av s.private_ s.ledger with
                      | none => rfl
                      | some wl => by_cases hwe : wl.1 = [] <;>
                          simp [hwe, Exec.step, hwg, hemp, asBool_zero, haw1, hlg]
          · simp only [hguard, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hmatch
            exact ledger_isolated_nil_commute p O (hIso hmatch.1 hmatch.2) hoe₂ s hg2 fun v hv =>
              hu_binds_s2u v (by simp [Stmt.mBinds, hv])
    have hne₂ : outs₂.isEmpty = false := Bool.eq_false_iff.mpr hoe₂
    have hs2_eq : ∀ (t : Exec.State ω σ), (∀ v ∈ g₂.vars ++ Expr.varsList args₂, t.env v = s.env v) →
        Exec.step p O t (Stmt.witness g₂ name₂ args₂ outs₂ sh₂) =
          (Expr.evalList p s.env args₂).bind fun av =>
            (O.witness name₂ av t.private_ t.ledger).bind fun wl =>
              (Exec.assign t.env outs₂ wl.1).bind fun ew =>
                some { env := ew, priv := t.priv ++ wl.1, pub := t.pub, groups := t.groups,
                       private_ := wl.2.1, ledger := wl.2.2 } := by
      intro t htv
      have hgv : g₂.eval p t.env = some 1 := (Expr.eval_congr_vars p g₂ (fun v hv => htv v (by simp [hv]))).trans hg2
      have hav : Expr.evalList p t.env args₂ = Expr.evalList p s.env args₂ :=
        Expr.evalList_congr_vars p args₂ fun v hv => htv v (by simp [hv])
      simp [Exec.step, hgv, hav, hne₂, asBool_one, Option.bind_eq_bind]
    have hs2_s := hs2_eq s (fun _ _ => rfl)
    cases u with
    | bind bv bhint be =>
        simp only [Exec.step.eq_1, Option.bind_eq_bind]
        cases hbe : be.eval p s.env with
        | none =>
            rw [hs2_s]
            cases Expr.evalList p s.env args₂ with
            | none => rfl
            | some av =>
                simp only [Option.bind_some]
                cases O.witness name₂ av s.private_ s.ledger with
                | none => rfl
                | some wl =>
                    simp only [Option.bind_some]
                    cases ha2 : Exec.assign s.env outs₂ wl.1 with
                    | none => rfl
                    | some ew =>
                        have hbe2 : be.eval p ew = none := by
                          rw [Expr.eval_congr_vars p be fun v hv =>
                            assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv])), hbe]
                        simp [hbe2]
        | some x =>
            simp only [Option.bind_some, Option.pure_def, hs2_s, hs2_eq { s with env := s.env.set bv x } (fun v hv => by
              have hne : v ≠ bv := fun he => hu_binds_s2u bv (by simp [Stmt.mBinds]) (he ▸ hv)
              simp [Env.set, hne])]
            cases Expr.evalList p s.env args₂ with
            | none => rfl
            | some av =>
                simp only [Option.bind_some]
                cases O.witness name₂ av s.private_ s.ledger with
                | none => rfl
                | some wl =>
                    simp only [Option.bind_some]
                    rw [assign_set_comm bv x outs₂ wl.1 s.env (hu_binds_o2 bv (by simp [Stmt.mBinds]))]
                    cases ha2 : Exec.assign s.env outs₂ wl.1 with
                    | none => simp
                    | some ew =>
                        have hbe2 : be.eval p ew = some x := by
                          rw [Expr.eval_congr_vars p be fun v hv =>
                            assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv])), hbe]
                        simp [hbe2]
    | assert ac amsg =>
        simp only [Exec.step.eq_2, Option.bind_eq_bind]
        cases hac : ac.eval p s.env with
        | none =>
            rw [hs2_s]
            cases Expr.evalList p s.env args₂ with
            | none => rfl
            | some av =>
                simp only [Option.bind_some]
                cases O.witness name₂ av s.private_ s.ledger with
                | none => rfl
                | some wl =>
                    simp only [Option.bind_some]
                    cases ha2 : Exec.assign s.env outs₂ wl.1 with
                    | none => rfl
                    | some ew =>
                        have hac2 : ac.eval p ew = none := by
                          rw [Expr.eval_congr_vars p ac fun v hv =>
                            assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv])), hac]
                        simp [hac2]
        | some cv =>
            simp only [Option.bind_some]
            cases hcb : asBool cv with
            | none =>
                rw [hs2_s]
                cases Expr.evalList p s.env args₂ with
                | none => rfl
                | some av =>
                    simp only [Option.bind_some]
                    cases O.witness name₂ av s.private_ s.ledger with
                    | none => rfl
                    | some wl =>
                        simp only [Option.bind_some]
                        cases ha2 : Exec.assign s.env outs₂ wl.1 with
                        | none => rfl
                        | some ew =>
                            have hac2 : ac.eval p ew = some cv := by
                              rw [Expr.eval_congr_vars p ac fun v hv =>
                                assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv])), hac]
                            simp [hac2, hcb]
            | some b =>
                rw [hs2_s]
                cases b
                · cases Expr.evalList p s.env args₂ with
                  | none => simp
                  | some av =>
                      simp only [Option.bind_some]
                      cases O.witness name₂ av s.private_ s.ledger with
                      | none => simp
                      | some wl =>
                          simp only [Option.bind_some]
                          cases ha2 : Exec.assign s.env outs₂ wl.1 with
                          | none => simp
                          | some ew =>
                              have hac2 : ac.eval p ew = some cv := by
                                rw [Expr.eval_congr_vars p ac fun v hv =>
                                  assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv])), hac]
                              simp [hac2, hcb]
                · simp only [ite_true, Option.pure_def, Option.bind_some]
                  cases hav : Expr.evalList p s.env args₂ with
                  | none => simp [hs2_s, hav]
                  | some av =>
                      rw [hs2_s] at *
                      simp only [hav, Option.bind_some]
                      cases how : O.witness name₂ av s.private_ s.ledger with
                      | none => simp
                      | some wl =>
                          simp only [Option.bind_some]
                          cases ha2 : Exec.assign s.env outs₂ wl.1 with
                          | none => simp
                          | some ew =>
                              have hac2 : ac.eval p ew = some cv := by
                                rw [Expr.eval_congr_vars p ac fun v hv =>
                                  assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv])), hac]
                              simp [hac2, hcb]
    | constrain e r =>
        simp only [Exec.step.eq_3, Option.bind_eq_bind]
        cases he : e.eval p s.env with
        | none =>
            rw [hs2_s]
            cases Expr.evalList p s.env args₂ with
            | none => rfl
            | some av =>
                simp only [Option.bind_some]
                cases O.witness name₂ av s.private_ s.ledger with
                | none => rfl
                | some wl =>
                    simp only [Option.bind_some]
                    cases ha2 : Exec.assign s.env outs₂ wl.1 with
                    | none => rfl
                    | some ew =>
                        have he2 : e.eval p ew = none := by
                          rw [Expr.eval_congr_vars p e fun v hv =>
                            assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv])), he]
                        simp [he2]
        | some x =>
            simp only [Option.bind_some, hs2_s]
            by_cases hrx : r.holds x
            · simp only [hrx, ite_true, Option.pure_def, Option.bind_some]
              cases hav : Expr.evalList p s.env args₂ with
              | none => simp [hs2_s, hav]
              | some av =>
                  rw [hs2_s] at *
                  simp only [hav, Option.bind_some]
                  cases how : O.witness name₂ av s.private_ s.ledger with
                  | none => simp
                  | some wl =>
                      simp only [Option.bind_some]
                      cases ha2 : Exec.assign s.env outs₂ wl.1 with
                      | none => simp
                      | some ew =>
                          have he2 : e.eval p ew = some x := by
                            rw [Expr.eval_congr_vars p e fun v hv =>
                              assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv])), he]
                          simp [he2, hrx]
            · simp only [hrx, Bool.false_eq_true, ite_false, Option.bind_none]
              cases Expr.evalList p s.env args₂ with
              | none => rfl
              | some av =>
                  simp only [Option.bind_some]
                  cases O.witness name₂ av s.private_ s.ledger with
                  | none => rfl
                  | some wl =>
                      simp only [Option.bind_some]
                      cases ha2 : Exec.assign s.env outs₂ wl.1 with
                      | none => rfl
                      | some ew =>
                          have he2 : e.eval p ew = some x := by
                            rw [Expr.eval_congr_vars p e fun v hv =>
                              assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv])), he]
                          simp [he2, hrx]
    | witness wg wname wargs wouts wsh =>
        by_cases hwg_none : wg.eval p s.env = none
        · have hu_n : Exec.step p O s (.witness wg wname wargs wouts wsh) = none := by
            simp [Exec.step, hwg_none]
          rw [hu_n, hs2_s]
          dsimp
          cases Expr.evalList p s.env args₂ with
          | none => rfl
          | some av =>
              simp only [Option.bind_some]
              cases O.witness name₂ av s.private_ s.ledger with
              | none => rfl
              | some wl =>
                  simp only [Option.bind_some]
                  cases ha2 : Exec.assign s.env outs₂ wl.1 with
                  | none => rfl
                  | some ew =>
                      have hwg2 : wg.eval p ew = none := by
                        rw [Expr.eval_congr_vars p wg fun v hv =>
                          assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv])), hwg_none]
                      simp [Exec.step, hwg2]
        have hwg : wg.eval p s.env = some 0 := by
          cases hopt : wg.eval p s.env with
          | none => exact absurd hopt hwg_none
          | some w =>
              have hguard : guardImplies D wg g₁ = true := by simpa using hmatch
              rw [guardImplies_zero hD hguard hg1 hopt]
        have hu_s : Exec.step p O s (Stmt.witness wg wname wargs wouts wsh) =
            if wouts.isEmpty = true then
              if (0 : Fr) = 1 then
                (Expr.evalList p s.env wargs).bind fun av =>
                  (O.witness wname av s.private_ s.ledger).bind fun wl =>
                    if wl.1.isEmpty = true then pure { s with private_ := wl.2.1, ledger := wl.2.2 } else none
              else pure s
            else (Exec.assign s.env wouts (wouts.map fun _ => 0)).bind fun env => pure { s with env := env } := by
          simp [Exec.step, hwg, asBool_zero, Option.bind_eq_bind]
        rw [hu_s]
        by_cases hoe : wouts.isEmpty = true
        · simp only [hoe, ite_true, fr_one_ne_zero.symm, ite_false, Option.pure_def, Option.bind_some, hs2_s]
          cases Expr.evalList p s.env args₂ with
          | none => rfl
          | some av =>
              simp only [Option.bind_some]
              cases O.witness name₂ av s.private_ s.ledger with
              | none => rfl
              | some wl =>
                  simp only [Option.bind_some]
                  cases ha2 : Exec.assign s.env outs₂ wl.1 with
                  | none => rfl
                  | some ew =>
                      have hwg2 : wg.eval p ew = some 0 := by
                        rw [Expr.eval_congr_vars p wg fun v hv =>
                          assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv])), hwg]
                      simp [Exec.step, hwg2, hoe, fr_one_ne_zero.symm]
        · simp only [hoe, Bool.false_eq_true, ite_false]
          have assign_zeros_holds : ∀ {l : List (Var × Option Range)} {e e' : Env},
              Exec.assign e l (l.map fun _ => 0) = some e' →
              l.all (fun (_, r) => r.all (fun rng => rng.holds 0)) = true := by
            intro l
            induction l with
            | nil => intro _ _ _; rfl
            | cons p0 rest ih =>
                intro e e' h
                obtain ⟨r, rg⟩ := p0
                simp only [List.map_cons, Exec.assign] at h
                cases rg with
                | none => simpa using ih h
                | some rng =>
                    by_cases hr : rng.holds 0
                    · simp only [hr, ite_true] at h
                      simp [hr, ih h]
                    · simp [hr] at h
          cases hw1 : Exec.assign s.env wouts (wouts.map fun _ => 0) with
          | none =>
              rw [hs2_s]
              cases Expr.evalList p s.env args₂ with
              | none => rfl
              | some av =>
                  simp only [Option.bind_some]
                  cases O.witness name₂ av s.private_ s.ledger with
                  | none => rfl
                  | some wl =>
                      simp only [Option.bind_some]
                      cases ha2 : Exec.assign s.env outs₂ wl.1 with
                      | none => rfl
                      | some ew =>
                          have hwg2 : wg.eval p ew = some 0 := by
                            rw [Expr.eval_congr_vars p wg fun v hv =>
                              assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv])), hwg]
                          simp only [Exec.step, hwg2, hoe, Bool.false_eq_true, ite_false, asBool_zero,
                            Option.bind_eq_bind, Option.bind_some]
                          cases hw2 : Exec.assign ew wouts (wouts.map fun _ => 0) with
                          | none => simp
                          | some _ =>
                              have hall := assign_zeros_holds hw2
                              have hsome := assign_false_eq wouts s.env hall
                              rw [hw1] at hsome; cases hsome
          | some ew1 =>
              have hall := assign_zeros_holds hw1
              have hew1_eq : ew1 = zeroVars (wouts.map Prod.fst) s.env := by
                have hsome := assign_false_eq wouts s.env hall
                rw [hw1] at hsome
                exact Option.some.inj hsome
              simp only [Option.pure_def, Option.bind_some]
              rw [hs2_s, hs2_eq { s with env := ew1 } (fun v hv =>
                assign_keeps_vars hw1 v (fun hm => hu_binds_s2u v (by simp [Stmt.mBinds, hm]) hv))]
              simp only [hew1_eq]
              cases Expr.evalList p s.env args₂ with
              | none => rfl
              | some av =>
                  simp only [Option.bind_some]
                  cases O.witness name₂ av s.private_ s.ledger with
                  | none => rfl
                  | some wl =>
                      simp only [Option.bind_some,
                        assign_zeroVars (wouts.map Prod.fst) outs₂ wl.1 s.env
                          (fun v hv hm => hu_binds_o2 v (by simpa [Stmt.mBinds] using hv) hm)]
                      cases ha2 : Exec.assign s.env outs₂ wl.1 with
                      | none => rfl
                      | some ew =>
                          have hwg2 : wg.eval p ew = some 0 := by
                            rw [Expr.eval_congr_vars p wg fun v hv =>
                              assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv])), hwg]
                          simp [Exec.step, hwg2, hoe, asBool_zero, assign_false_eq wouts ew hall,
                            Option.bind_eq_bind]
    | ledger wg wrs wops =>
        by_cases hguard : guardImplies D wg g₁ = true
        · by_cases hwg_none : wg.eval p s.env = none
          · have hu_n : Exec.step p O s (.ledger wg wrs wops) = none := by
              simp [Exec.step, hwg_none]
            rw [hu_n, hs2_s]
            dsimp
            cases Expr.evalList p s.env args₂ with
            | none => rfl
            | some av =>
                simp only [Option.bind_some]
                cases O.witness name₂ av s.private_ s.ledger with
                | none => rfl
                | some wl =>
                    simp only [Option.bind_some]
                    cases ha2 : Exec.assign s.env outs₂ wl.1 with
                    | none => rfl
                    | some ew =>
                        have hwg2 : wg.eval p ew = none := by
                          rw [Expr.eval_congr_vars p wg fun v hv =>
                            assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv])), hwg_none]
                        simp [Exec.step, hwg2]
          have hwg : wg.eval p s.env = some 0 := by
            cases hopt : wg.eval p s.env with
            | none => exact absurd hopt hwg_none
            | some w => rw [guardImplies_zero hD hguard hg1 hopt]
          have hu_s : Exec.step p O s (Stmt.ledger wg wrs wops) =
              if (wrs.isEmpty && wops.isEmpty) = true then pure s else
                (asBool 0).bind fun act =>
                  if act = true then
                    (Exec.request p s.env wops).bind fun req =>
                      (O.ledger req s.ledger).bind fun res =>
                        (Exec.assign s.env (wrs.map fun v => (v, none)) res.1).bind fun env =>
                          (ledgerGroups p env true wops).bind fun gs =>
                            pure { env := env, priv := s.priv, pub := s.pub ++ res.1, groups := s.groups ++ gs,
                                   private_ := s.private_, ledger := res.2 }
                  else
                    (Exec.assign s.env (wrs.map fun v => (v, none)) (wrs.map fun _ => 0)).bind fun env =>
                      (ledgerGroups p env false wops).bind fun gs =>
                        pure { s with env := env, groups := s.groups ++ gs } := by
            simp [Exec.step, hwg, Option.bind_eq_bind]
          rw [hu_s]
          by_cases hemp : (wrs.isEmpty && wops.isEmpty) = true
          · simp only [hemp, ite_true, Option.pure_def, Option.bind_some, hs2_s]
            cases Expr.evalList p s.env args₂ with
            | none => rfl
            | some av =>
                simp only [Option.bind_some]
                cases O.witness name₂ av s.private_ s.ledger with
                | none => rfl
                | some wl =>
                    simp only [Option.bind_some]
                    cases ha2 : Exec.assign s.env outs₂ wl.1 with
                    | none => rfl
                    | some ew =>
                        have hwg2 : wg.eval p ew = some 0 := by
                          rw [Expr.eval_congr_vars p wg fun v hv =>
                            assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv])), hwg]
                        simp [Exec.step, hwg2, hemp]
          · have haw1 : ∀ e, Exec.assign e (wrs.map fun v => (v, none)) (wrs.map fun _ => 0) =
                some (zeroVars wrs e) := by
              intro e
              simpa [List.map_map, Function.comp_def, List.map_id'] using
                assign_false_eq (wrs.map fun v => (v, none)) e (by simp)
            simp only [hemp, Bool.false_eq_true, ite_false, asBool_zero, Option.bind_some, haw1]
            cases hlg : ledgerGroups p (zeroVars wrs s.env) false wops with
            | none =>
                rw [hs2_s]
                cases Expr.evalList p s.env args₂ with
                | none => rfl
                | some av =>
                    simp only [Option.bind_some]
                    cases O.witness name₂ av s.private_ s.ledger with
                    | none => rfl
                    | some wl =>
                        simp only [Option.bind_some]
                        cases ha2 : Exec.assign s.env outs₂ wl.1 with
                        | none => rfl
                        | some ew =>
                            have hwg2 : wg.eval p ew = some 0 := by
                              rw [Expr.eval_congr_vars p wg fun v hv =>
                                assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv])), hwg]
                            have hlg2 : ledgerGroups p (zeroVars wrs ew) false wops = none :=
                              (ledgerGroups_congr fun v hv => by
                                by_cases hm : v ∈ wrs
                                · simp [zeroVars_eq_of_mem hm]
                                · simp only [zeroVars_eq_of_not_mem hm]
                                  exact assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv]))).trans hlg
                            simp [Exec.step, hwg2, hemp, asBool_zero, haw1, hlg2]
            | some gs =>
                simp only [Option.bind_some, Option.pure_def, hs2_s]
                rw [hs2_eq { s with env := zeroVars wrs s.env, groups := s.groups ++ gs }
                  (fun v hv => zeroVars_eq_of_not_mem (fun hm => hu_binds_s2u v (by simp [Stmt.mBinds, hm]) hv))]
                cases Expr.evalList p s.env args₂ with
                | none => rfl
                | some av =>
                    simp only [Option.bind_some]
                    cases O.witness name₂ av s.private_ s.ledger with
                    | none => rfl
                    | some wl =>
                        simp only [Option.bind_some,
                          assign_zeroVars wrs outs₂ wl.1 s.env
                            (fun v hv hm => hu_binds_o2 v (by simp [Stmt.mBinds, hv]) hm)]
                        cases ha2 : Exec.assign s.env outs₂ wl.1 with
                        | none => simp
                        | some ew =>
                            have hwg2 : wg.eval p ew = some 0 := by
                              rw [Expr.eval_congr_vars p wg fun v hv =>
                                assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv])), hwg]
                            have hlg2 : ledgerGroups p (zeroVars wrs ew) false wops = some gs :=
                              (ledgerGroups_congr fun v hv => by
                                by_cases hm : v ∈ wrs
                                · simp [zeroVars_eq_of_mem hm]
                                · simp only [zeroVars_eq_of_not_mem hm]
                                  exact assign_keeps_vars ha2 v (hu_uses v (by simp [Stmt.mUses, hv]))).trans hlg
                            simp [Exec.step, hwg2, hemp, asBool_zero, haw1, hlg2]
        · simp only [hguard, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hmatch
          exact ledger_isolated_nonnil_commute p O (hIso hmatch.1 hmatch.2) hne₂ s hg2 hu_uses
            (fun v hv => hu_binds_s2u v (by simp [Stmt.mBinds, hv]))
            (fun v hv => hu_binds_o2 v (by simp [Stmt.mBinds, hv]))

/-! ## Mid-Block Commutation and Multiplexing -/

private theorem canCommutePast_guards {p : Prims} {ledgerMode : Bool} {D : Defs} {g₁ g₂ : Expr}
    {name₂ : String} {args₂ : List Expr} {outs₂ : List (Var × Option Range)} {sh₂ : Shape}
    {u : Stmt} (hcan : canCommutePastWith ledgerMode D g₁ u (.witness g₂ name₂ args₂ outs₂ sh₂) = true)
    {e₁ e₂ : Env} (hkeep : ∀ v, v ∉ u.mBinds → e₂ v = e₁ v) :
    g₁.eval p e₂ = g₁.eval p e₁ ∧ g₂.eval p e₂ = g₂.eval p e₁ := by
  simp only [canCommutePastWith, Bool.and_eq_true] at hcan
  have hdb := hcan.1.2
  have hd : ∀ x ∈ g₁.vars ++ g₂.vars, e₂ x = e₁ x := by
    intro x hx
    exact hkeep x (fun hm => disjointVars_mem hdb x hm (by
      simp only [List.mem_append, Stmt.mUses] at hx ⊢
      rcases hx with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (Or.inl h2))))
  exact ⟨Expr.eval_congr_vars p g₁ fun x hx => hd x (by simp [hx]),
         Expr.eval_congr_vars p g₂ fun x hx => hd x (by simp [hx])⟩

private theorem execAll_append (p : Prims) :
    ∀ (l₁ l₂ : List Stmt) (s : RunState),
      execAll p (l₁ ++ l₂) s = (execAll p l₁ s).bind (execAll p l₂)
  | [], l₂, s => by simp [execAll]
  | st :: ss, l₂, s => by
      simp only [List.cons_append, execAll, Option.bind_eq_bind]
      cases st.exec p s with
      | none => simp
      | some sm => exact execAll_append p ss l₂ sm

private theorem steps_append {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (l₁ l₂ : List Stmt) (s : Exec.State ω σ),
      Exec.steps p O (l₁ ++ l₂) s = (Exec.steps p O l₁ s).bind (Exec.steps p O l₂)
  | [], l₂, s => by simp [Exec.steps]
  | st :: ss, l₂, s => by
      simp only [List.cons_append, Exec.steps, Option.bind_eq_bind]
      cases Exec.step p O s st with
      | none => simp
      | some sm => exact steps_append p O ss l₂ sm

private theorem mid_commute_exec (p : Prims) {g₁ g₂ : Expr} {name₂ : String} {args₂ : List Expr}
    {outs₂ : List (Var × Option Range)} {sh₂ : Shape}
    (h0₂ : outs₂.all (fun (_, r) => r.all (fun rng => rng.holds 0)) = true) :
    ∀ (mid : List Stmt) (D : Defs) (s : RunState),
      midCommutable D g₁ (.witness g₂ name₂ args₂ outs₂ sh₂) mid = true →
      D.Valid p s.env →
      ((g₁.eval p s.env = some 1 ∧ g₂.eval p s.env = some 0) ∨
       (g₁.eval p s.env = some 0 ∧ g₂.eval p s.env = some 1)) →
      execAll p (mid ++ [.witness g₂ name₂ args₂ outs₂ sh₂]) s =
        ((Stmt.witness g₂ name₂ args₂ outs₂ sh₂).exec p s).bind (execAll p mid)
  | [], _, s, _, _, _ => by simp [execAll]
  | u :: rest, D, s, hm, hD, hg => by
      simp only [midCommutable, midCommutableWith, Bool.and_eq_true] at hm
      obtain ⟨hcan, hrest⟩ := hm
      simp only [List.cons_append, execAll, Option.bind_eq_bind]
      cases hu : u.exec p s with
      | none =>
          have hcomm := stmt_commute_exec p h0₂ hcan s hD hg
          rw [hu, Option.bind_none] at hcomm
          cases hs2 : (Stmt.witness g₂ name₂ args₂ outs₂ sh₂).exec p s with
          | none => simp
          | some sr =>
              rw [hs2, Option.bind_some] at hcomm
              simp [← hcomm]
      | some sm =>
          have hkeeps : ∀ v, v ∉ u.mBinds → sm.env v = s.env v :=
            fun v hv => (exec_stepOK p).keeps s sm u hu v (by simpa [mBinds_eq_binds] using hv)
          obtain ⟨hg1, hg2⟩ := canCommutePast_guards hcan hkeeps
          have hg' : (g₁.eval p sm.env = some 1 ∧ g₂.eval p sm.env = some 0) ∨
              (g₁.eval p sm.env = some 0 ∧ g₂.eval p sm.env = some 1) := by
            rcases hg with ⟨a, b⟩ | ⟨a, b⟩
            · exact Or.inl ⟨hg1.trans a, hg2.trans b⟩
            · exact Or.inr ⟨hg1.trans a, hg2.trans b⟩
          have hD' := Defs.valid_after (exec_stepOK p) hD hu
          simp only [Option.bind_some]
          rw [mid_commute_exec p h0₂ rest (D.after u) sm hrest hD' hg']
          have hcomm := stmt_commute_exec p h0₂ hcan s hD hg
          rw [hu, Option.bind_some] at hcomm
          rw [hcomm]
          cases (Stmt.witness g₂ name₂ args₂ outs₂ sh₂).exec p s with
          | none => simp
          | some sr => rfl

private theorem mid_commute_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (ledgerMode : Bool) {g₁ g₂ : Expr} {name₂ : String} {args₂ : List Expr}
    {outs₂ : List (Var × Option Range)} {sh₂ : Shape}
    (hIso : ledgerMode = true → Exec.witnessClass name₂ = .isolated → Exec.Isolated O.witness name₂)
    (h0₂ : outs₂.all (fun (_, r) => r.all (fun rng => rng.holds 0)) = true) :
    ∀ (mid : List Stmt) (D : Defs) (s : Exec.State ω σ),
      midCommutableWith ledgerMode D g₁ (.witness g₂ name₂ args₂ outs₂ sh₂) mid = true →
      D.Valid p s.env →
      ((g₁.eval p s.env = some 1 ∧ g₂.eval p s.env = some 0) ∨
       (g₁.eval p s.env = some 0 ∧ g₂.eval p s.env = some 1)) →
      Exec.steps p O (mid ++ [.witness g₂ name₂ args₂ outs₂ sh₂]) s =
        (Exec.step p O s (.witness g₂ name₂ args₂ outs₂ sh₂)).bind (Exec.steps p O mid)
  | [], _, s, _, _, _ => by simp [Exec.steps]
  | u :: rest, D, s, hm, hD, hg => by
      simp only [midCommutableWith, Bool.and_eq_true] at hm
      obtain ⟨hcan, hrest⟩ := hm
      simp only [List.cons_append, Exec.steps, Option.bind_eq_bind]
      cases hu : Exec.step p O s u with
      | none =>
          have hcomm := stmt_commute_step p O ledgerMode hIso h0₂ hcan s hD hg
          rw [hu, Option.bind_none] at hcomm
          cases hs2 : Exec.step p O s (.witness g₂ name₂ args₂ outs₂ sh₂) with
          | none => simp
          | some sr =>
              rw [hs2, Option.bind_some] at hcomm
              simp [← hcomm]
      | some sm =>
          have hkeeps : ∀ v, v ∉ u.mBinds → sm.env v = s.env v :=
            fun v hv => (stepOK_exec p O).keeps s sm u hu v (by simpa [mBinds_eq_binds] using hv)
          obtain ⟨hg1, hg2⟩ := canCommutePast_guards hcan hkeeps
          have hg' : (g₁.eval p sm.env = some 1 ∧ g₂.eval p sm.env = some 0) ∨
              (g₁.eval p sm.env = some 0 ∧ g₂.eval p sm.env = some 1) := by
            rcases hg with ⟨a, b⟩ | ⟨a, b⟩
            · exact Or.inl ⟨hg1.trans a, hg2.trans b⟩
            · exact Or.inr ⟨hg1.trans a, hg2.trans b⟩
          have hD' := Defs.valid_after (stepOK_exec p O) hD hu
          simp only [Option.bind_some]
          rw [mid_commute_steps p O ledgerMode hIso h0₂ rest (D.after u) sm hrest hD' hg']
          have hcomm := stmt_commute_step p O ledgerMode hIso h0₂ hcan s hD hg
          rw [hu, Option.bind_some] at hcomm
          rw [hcomm]
          cases Exec.step p O s (.witness g₂ name₂ args₂ outs₂ sh₂) with
          | none => simp
          | some sr => rfl

private theorem muxExpr_eval (p : Prims) (env : Env) {g e₁ e₂ : Expr} {gv : Fr}
    (hg : g.eval p env = some gv) (hbit : gv = 0 ∨ gv = 1)
    (h₁ : ∃ x₁, e₁.eval p env = some x₁) (h₂ : ∃ x₂, e₂.eval p env = some x₂) :
    (LedgerIfMerge.muxExpr g e₁ e₂).eval p env =
      if gv = 1 then e₁.eval p env else e₂.eval p env := by
  obtain ⟨x₁, hx₁⟩ := h₁
  obtain ⟨x₂, hx₂⟩ := h₂
  unfold LedgerIfMerge.muxExpr
  by_cases he : (e₁ == e₂) = true
  · simp only [he, ite_true]
    have heq : e₁ = e₂ := beq_iff_eq.mp he
    subst heq; split <;> rfl
  · simp only [he, Bool.false_eq_true, ite_false, Expr.eval, hg, hx₁, hx₂]
    rcases hbit with rfl | rfl
    · simp [asBool_zero, fr_one_ne_zero.symm]
    · simp [asBool_one]

private theorem muxExprs_eval (p : Prims) {f : Bounds.UB} {env : Env} (hf : Bounds.Holds env f)
    {g : Expr} {gv : Fr} (hg : g.eval p env = some gv) (hbit : gv = 0 ∨ gv = 1) :
    ∀ {xs ys zs : List Expr},
      xs.all (Bounds.totalB f) = true →
      ys.all (Bounds.totalB f) = true →
      LedgerIfMerge.muxExprs g xs ys = some zs →
      Expr.evalList p env zs = if gv = 1 then Expr.evalList p env xs else Expr.evalList p env ys
  | [], [], zs, _, _, h => by
      simp only [LedgerIfMerge.muxExprs, Option.some.injEq] at h
      subst h; split <;> rfl
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => by
      simp [LedgerIfMerge.muxExprs] at h
  | x :: xs, y :: ys, zs, hxs, hys, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hxs hys
      simp only [LedgerIfMerge.muxExprs] at h
      cases hm : LedgerIfMerge.muxExprs g xs ys with
      | none => simp [hm] at h
      | some zs' =>
          simp only [hm, Option.map_some, Option.some.injEq] at h
          subst h
          have hxy := muxExpr_eval p env hg hbit
            (Bounds.totalB_eval p hf x hxs.1) (Bounds.totalB_eval p hf y hys.1)
          have hrest := muxExprs_eval p hf hg hbit hxs.2 hys.2 hm
          simp only [Expr.evalList, Option.bind_eq_bind, Option.pure_def, hxy]
          split
          · next hv1 =>
            simp only [hv1, ite_true] at hrest
            rw [hrest]
          · next hv0 =>
            simp only [hv0, ite_false] at hrest
            rw [hrest]

/-! ## Copy/Zero Bind Blocks & Witness Output Matching -/

private def copyVars (env : Env) : List Var → List Var → Env
  | v :: vs, fv :: fvs => copyVars (env.set v (env fv)) vs fvs
  | _, _ => env

private theorem copyVars_set_comm (v : Var) (x : Fr) :
    ∀ (vs fvs : List Var) (e : Env), v ∉ vs → v ∉ fvs →
      copyVars (e.set v x) vs fvs = (copyVars e vs fvs).set v x
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | w :: ws, fv :: fvs, e, hw, hfv => by
      have hvw : v ≠ w := fun h => hw (h ▸ List.mem_cons_self ..)
      have hvf : v ≠ fv := fun h => hfv (h ▸ List.mem_cons_self ..)
      have heq : (e.set v x).set w ((e.set v x) fv) = (e.set w (e fv)).set v x := by
        funext u
        by_cases huw : u = w <;> by_cases huv : u = v <;>
          simp [Env.set, huw, huv, hvw, hvw.symm, hvf.symm]
      simp only [copyVars, heq]
      exact copyVars_set_comm v x ws fvs (e.set w (e fv))
        (fun h => hw (List.mem_cons_of_mem _ h)) (fun h => hfv (List.mem_cons_of_mem _ h))

private theorem readAll_copy_match :
    ∀ (outs : List (Var × Option Range)) (fvs : List Var) (envA envB : Env) (priv : List Fr),
      outs.length = fvs.length →
      (outs.map Prod.fst).Nodup →
      fvs.Nodup →
      (∀ v ∈ outs.map Prod.fst, v ∉ fvs) →
      (∀ u, u ∉ fvs → envA u = envB u) →
      match readAll true envA (fvs.zip (outs.map Prod.snd)) priv,
            readAll true envB outs priv with
      | none, none => True
      | some (eA', pA'), some (eB', pB') =>
          pA' = pB' ∧ ∀ u, u ∉ fvs → copyVars eA' (outs.map Prod.fst) fvs u = eB' u
      | _, _ => False
  | [], [], envA, envB, priv, _, _, _, _, he =>
      ⟨rfl, fun u _ => he u (by simp)⟩
  | [], _ :: _, _, _, _, hlen, _, _, _, _ | _ :: _, [], _, _, _, hlen, _, _, _, _ => by
      simp at hlen
  | (v, rg) :: outs', fv :: fvs', envA, envB, priv, hlen, hno, hnf, hdisj, he => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.map_cons, List.nodup_cons] at hno hnf
      cases hro : Zkir.readOne true priv with
      | none =>
          simp [List.map_cons, List.zip_cons_cons, readAll, Option.bind_eq_bind, hro]
      | some xp =>
          have hdisj' : ∀ w ∈ outs'.map Prod.fst, w ∉ fvs' := fun w hw hm =>
            hdisj w (by simp [hw]) (by simp [hm])
          have hv_nf' : v ∉ fvs' := fun hm => hdisj v (by simp) (by simp [hm])
          have hfv_no' : fv ∉ outs'.map Prod.fst := fun hm => hdisj fv (by simp [hm]) (by simp)
          have he' : ∀ u, u ∉ fvs' → (envA.set fv xp.1) u = (envB.set fv xp.1) u := by
            intro u hu
            by_cases huf : u = fv
            · simp [Env.set, huf]
            · simp [Env.set, huf]; exact he u (by simp [huf, hu])
          have stepBody :
              match readAll true (envA.set fv xp.1) (fvs'.zip (outs'.map Prod.snd)) xp.2,
                    readAll true (envB.set v xp.1) outs' xp.2 with
              | none, none => True
              | some (eA', pA'), some (eB', pB') =>
                  pA' = pB' ∧ ∀ u, u ∉ fv :: fvs' →
                    copyVars eA' (v :: outs'.map Prod.fst) (fv :: fvs') u = eB' u
              | _, _ => False := by
            have ih := readAll_copy_match outs' fvs' (envA.set fv xp.1) (envB.set fv xp.1) xp.2
              hlen hno.2 hnf.2 hdisj' he'
            rw [readAll_set_comm v xp.1 true outs' envB xp.2 hno.1]
            rw [readAll_set_comm fv xp.1 true outs' envB xp.2 hfv_no'] at ih
            cases hA : readAll true (envA.set fv xp.1) (fvs'.zip (outs'.map Prod.snd)) xp.2 with
            | none =>
                rw [hA] at ih
                cases hB : readAll true envB outs' xp.2 with
                | none => simp
                | some epB => rw [hB] at ih; simp at ih
            | some epA =>
                rw [hA] at ih
                cases hB : readAll true envB outs' xp.2 with
                | none => rw [hB] at ih; simp at ih
                | some epB =>
                    rw [hB, Option.map_some] at ih
                    simp only [Option.map_some]
                    obtain ⟨hp, heq⟩ := ih
                    refine ⟨hp, fun u hu => ?_⟩
                    have hufv : u ≠ fv := fun h => hu (h ▸ List.mem_cons_self ..)
                    have hunf' : u ∉ fvs' := fun h => hu (List.mem_cons_of_mem _ h)
                    have heAfv : epA.1 fv = xp.1 := by
                      rw [readAll_keeps_vars hA fv (by rw [List.map_fst_zip (by simp [hlen])]; exact hnf.1)]
                      simp [Env.set]
                    simp only [copyVars, heAfv]
                    rw [copyVars_set_comm v xp.1 (outs'.map Prod.fst) fvs' epA.1 hno.1 hv_nf']
                    by_cases huv : u = v
                    · simp [Env.set, huv]
                    · simp only [Env.set, huv, ite_false]
                      rw [heq u hunf']
                      simp [Env.set, hufv]
          cases rg with
          | none =>
              simp only [List.map_cons, List.zip_cons_cons, readAll, Option.bind_eq_bind, hro,
                Option.bind_some]
              exact stepBody
          | some rng =>
              by_cases hr : rng.holds xp.1
              · simp only [List.map_cons, List.zip_cons_cons, readAll, Option.bind_eq_bind, hro,
                  Option.bind_some, hr, ite_true]
                exact stepBody
              · simp [List.map_cons, List.zip_cons_cons, readAll, Option.bind_eq_bind, hro,
                  Option.bind_some, hr]

private theorem readAll_copy_match_rgs :
    ∀ (outs₁ outs₂ : List (Var × Option Range)) (fvs : List Var) (envA envB : Env) (priv : List Fr),
      outs₁.length = fvs.length →
      outs₁.map Prod.snd = outs₂.map Prod.snd →
      (outs₂.map Prod.fst).Nodup →
      fvs.Nodup →
      (∀ v ∈ outs₂.map Prod.fst, v ∉ fvs) →
      (∀ u, u ∉ fvs → envA u = envB u) →
      match readAll true envA (fvs.zip (outs₁.map Prod.snd)) priv,
            readAll true envB outs₂ priv with
      | none, none => True
      | some (eA', pA'), some (eB', pB') =>
          pA' = pB' ∧ ∀ u, u ∉ fvs → copyVars eA' (outs₂.map Prod.fst) fvs u = eB' u
      | _, _ => False := by
  intro outs₁ outs₂ fvs envA envB priv hlen hrgs hno hnf hdisj he
  rw [hrgs]
  have hlen2 : outs₂.length = fvs.length := by
    have := congrArg List.length hrgs
    simp only [List.length_map] at this
    omega
  exact readAll_copy_match outs₂ fvs envA envB priv hlen2 hno hnf hdisj he

private theorem assign_copy_match :
    ∀ (outs : List (Var × Option Range)) (fvs : List Var) (envA envB : Env) (xs : List Fr),
      outs.length = fvs.length →
      (outs.map Prod.fst).Nodup →
      fvs.Nodup →
      (∀ v ∈ outs.map Prod.fst, v ∉ fvs) →
      (∀ u, u ∉ fvs → envA u = envB u) →
      match Exec.assign envA (fvs.zip (outs.map Prod.snd)) xs,
            Exec.assign envB outs xs with
      | none, none => True
      | some eA', some eB' => ∀ u, u ∉ fvs → copyVars eA' (outs.map Prod.fst) fvs u = eB' u
      | _, _ => False
  | [], [], envA, _, xs, _, _, _, _, he => by
      cases xs with
      | nil => exact fun u _ => he u (by simp)
      | cons _ _ => trivial
  | [], _ :: _, _, _, _, hlen, _, _, _, _ | _ :: _, [], _, _, _, hlen, _, _, _, _ => by
      simp at hlen
  | (v, rg) :: outs', fv :: fvs', envA, envB, xs, hlen, hno, hnf, hdisj, he => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.map_cons, List.nodup_cons] at hno hnf
      cases xs with
      | nil => simp [Exec.assign]
      | cons y ys =>
          simp only [Exec.assign]
          have hdisj' : ∀ w ∈ outs'.map Prod.fst, w ∉ fvs' := fun w hw hm =>
            hdisj w (by simp [hw]) (by simp [hm])
          have hv_nf' : v ∉ fvs' := fun hm => hdisj v (by simp) (by simp [hm])
          have hfv_no' : fv ∉ outs'.map Prod.fst := fun hm => hdisj fv (by simp [hm]) (by simp)
          have he' : ∀ u, u ∉ fvs' → (envA.set fv y) u = (envB.set fv y) u := by
            intro u hu
            by_cases huf : u = fv
            · simp [Env.set, huf]
            · simp [Env.set, huf]; exact he u (by simp [huf, hu])
          have stepBody :
              match Exec.assign (envA.set fv y) (fvs'.zip (outs'.map Prod.snd)) ys,
                    Exec.assign (envB.set v y) outs' ys with
              | none, none => True
              | some eA', some eB' => ∀ u, u ∉ fv :: fvs' →
                  copyVars eA' (v :: outs'.map Prod.fst) (fv :: fvs') u = eB' u
              | _, _ => False := by
            have ih := assign_copy_match outs' fvs' (envA.set fv y) (envB.set fv y) ys
              hlen hno.2 hnf.2 hdisj' he'
            rw [assign_set_comm v y outs' ys envB hno.1]
            rw [assign_set_comm fv y outs' ys envB hfv_no'] at ih
            cases hA : Exec.assign (envA.set fv y) (fvs'.zip (outs'.map Prod.snd)) ys with
            | none =>
                rw [hA] at ih
                cases hB : Exec.assign envB outs' ys with
                | none => simp
                | some eB => rw [hB] at ih; simp at ih
            | some eA =>
                rw [hA] at ih
                cases hB : Exec.assign envB outs' ys with
                | none => rw [hB] at ih; simp at ih
                | some eB =>
                    rw [hB, Option.map_some] at ih
                    simp only [Option.map_some]
                    intro u hu
                    have hufv : u ≠ fv := fun h => hu (h ▸ List.mem_cons_self ..)
                    have hunf' : u ∉ fvs' := fun h => hu (List.mem_cons_of_mem _ h)
                    have heAfv : eA fv = y := by
                      rw [assign_keeps_vars hA fv (by rw [List.map_fst_zip (by simp [hlen])]; exact hnf.1)]
                      simp [Env.set]
                    simp only [copyVars, heAfv]
                    rw [copyVars_set_comm v y (outs'.map Prod.fst) fvs' eA hno.1 hv_nf']
                    by_cases huv : u = v
                    · simp [Env.set, huv]
                    · simp only [Env.set, huv, ite_false]
                      rw [ih u hunf']
                      simp [Env.set, hufv]
          cases rg with
          | none =>
              simp only [List.map_cons, List.zip_cons_cons, Exec.assign]
              exact stepBody
          | some rng =>
              by_cases hr : rng.holds y
              · simp only [List.map_cons, List.zip_cons_cons, Exec.assign, hr, ite_true]
                exact stepBody
              · simp [List.map_cons, List.zip_cons_cons, Exec.assign, hr]

private theorem assign_copy_match_rgs :
    ∀ (outs₁ outs₂ : List (Var × Option Range)) (fvs : List Var) (envA envB : Env) (xs : List Fr),
      outs₁.length = fvs.length →
      outs₁.map Prod.snd = outs₂.map Prod.snd →
      (outs₂.map Prod.fst).Nodup →
      fvs.Nodup →
      (∀ v ∈ outs₂.map Prod.fst, v ∉ fvs) →
      (∀ u, u ∉ fvs → envA u = envB u) →
      match Exec.assign envA (fvs.zip (outs₁.map Prod.snd)) xs,
            Exec.assign envB outs₂ xs with
      | none, none => True
      | some eA', some eB' => ∀ u, u ∉ fvs → copyVars eA' (outs₂.map Prod.fst) fvs u = eB' u
      | _, _ => False := by
  intro outs₁ outs₂ fvs envA envB xs hlen hrgs hno hnf hdisj he
  rw [hrgs]
  have hlen2 : outs₂.length = fvs.length := by
    have := congrArg List.length hrgs
    simp only [List.length_map] at this
    omega
  exact assign_copy_match outs₂ fvs envA envB xs hlen2 hno hnf hdisj he

private theorem bindsT_exec (p : Prims) (g : Expr) {gv : Fr} :
    ∀ (outs : List (Var × Option Range)) (fvs : List Var) (s : RunState),
      outs.length = fvs.length →
      g.eval p s.env = some gv →
      (gv = 0 ∨ gv = 1) →
      (∀ v ∈ outs.map Prod.fst, v ∉ g.vars) →
      (∀ v ∈ outs.map Prod.fst, v ∉ fvs) →
      execAll p ((outs.zip fvs).map fun ((v, _), fv) =>
        Stmt.bind v "" (.select g (.var fv) (.const 0))) s =
        some { s with env := if gv = 1 then copyVars s.env (outs.map Prod.fst) fvs
                             else zeroVars (outs.map Prod.fst) s.env }
  | [], [], s, _, _, _, _, _ => by
      simp [execAll, copyVars]; split <;> rfl
  | [], _ :: _, _, hlen, _, _, _, _ | _ :: _, [], _, hlen, _, _, _, _ => by
      simp at hlen
  | (v, _) :: outs', fv :: fvs', s, hlen, hg, hbit, hgdisj, hfdisj => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hv_g : v ∉ g.vars := hgdisj v (by simp)
      have hv_f : v ∉ fvs' := fun hm => hfdisj v (by simp) (by simp [hm])
      have hv_ne_fv : v ≠ fv := fun heq => hfdisj v (by simp) (by simp [heq])
      have hsel : (Expr.select g (.var fv) (.const 0)).eval p s.env =
          some (if gv = 1 then s.env fv else 0) := by
        simp only [Expr.eval, hg, Option.pure_def, Fr.ofInt_zero]
        rcases hbit with rfl | rfl <;> simp [asBool_zero, asBool_one, fr_one_ne_zero.symm]
      simp only [List.zip_cons_cons, List.map_cons, execAll, Stmt.exec, hsel, Option.bind_eq_bind,
        Option.pure_def, Option.bind_some]
      have hg' : g.eval p (s.env.set v (if gv = 1 then s.env fv else 0)) = some gv :=
        (Expr.eval_congr_vars p g fun w hw => by
          have hnw : w ≠ v := fun he => hv_g (he ▸ hw)
          simp [Env.set, hnw]).trans hg
      have ih := bindsT_exec p g outs' fvs'
        { s with env := s.env.set v (if gv = 1 then s.env fv else 0) }
        hlen hg' hbit
        (fun w hw => hgdisj w (by simp [hw]))
        (fun w hw hm => hfdisj w (by simp [hw]) (by simp [hm]))
      rw [ih]
      rcases hbit with rfl | rfl
      · simp [fr_one_ne_zero.symm, zeroVars_cons]
      · simp only [ite_true, copyVars]

private theorem bindsF_exec (p : Prims) (g : Expr) {gv : Fr} :
    ∀ (outs : List (Var × Option Range)) (fvs : List Var) (s : RunState),
      outs.length = fvs.length →
      g.eval p s.env = some gv →
      (gv = 0 ∨ gv = 1) →
      (∀ v ∈ outs.map Prod.fst, v ∉ g.vars) →
      (∀ v ∈ outs.map Prod.fst, v ∉ fvs) →
      execAll p ((outs.zip fvs).map fun ((v, _), fv) =>
        Stmt.bind v "" (.select g (.const 0) (.var fv))) s =
        some { s with env := if gv = 1 then zeroVars (outs.map Prod.fst) s.env
                             else copyVars s.env (outs.map Prod.fst) fvs }
  | [], [], s, _, _, _, _, _ => by
      simp [execAll, copyVars]; split <;> rfl
  | [], _ :: _, _, hlen, _, _, _, _ | _ :: _, [], _, hlen, _, _, _, _ => by
      simp at hlen
  | (v, _) :: outs', fv :: fvs', s, hlen, hg, hbit, hgdisj, hfdisj => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hv_g : v ∉ g.vars := hgdisj v (by simp)
      have hv_ne_fv : v ≠ fv := fun heq => hfdisj v (by simp) (by simp [heq])
      have hsel : (Expr.select g (.const 0) (.var fv)).eval p s.env =
          some (if gv = 1 then 0 else s.env fv) := by
        simp only [Expr.eval, hg, Option.pure_def, Fr.ofInt_zero]
        rcases hbit with rfl | rfl <;> simp [asBool_zero, asBool_one, fr_one_ne_zero.symm]
      simp only [List.zip_cons_cons, List.map_cons, execAll, Stmt.exec, hsel, Option.bind_eq_bind,
        Option.pure_def, Option.bind_some]
      have hg' : g.eval p (s.env.set v (if gv = 1 then 0 else s.env fv)) = some gv :=
        (Expr.eval_congr_vars p g fun w hw => by
          have hnw : w ≠ v := fun he => hv_g (he ▸ hw)
          simp [Env.set, hnw]).trans hg
      have ih := bindsF_exec p g outs' fvs'
        { s with env := s.env.set v (if gv = 1 then 0 else s.env fv) }
        hlen hg' hbit
        (fun w hw => hgdisj w (by simp [hw]))
        (fun w hw hm => hfdisj w (by simp [hw]) (by simp [hm]))
      rw [ih]
      rcases hbit with rfl | rfl
      · simp only [fr_one_ne_zero.symm, ite_false, copyVars]
      · simp [zeroVars_cons]

private theorem bindsT_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) (g : Expr) {gv : Fr} :
    ∀ (outs : List (Var × Option Range)) (fvs : List Var) (s : Exec.State ω σ),
      outs.length = fvs.length →
      g.eval p s.env = some gv →
      (gv = 0 ∨ gv = 1) →
      (∀ v ∈ outs.map Prod.fst, v ∉ g.vars) →
      (∀ v ∈ outs.map Prod.fst, v ∉ fvs) →
      Exec.steps p O ((outs.zip fvs).map fun ((v, _), fv) =>
        Stmt.bind v "" (.select g (.var fv) (.const 0))) s =
        some { s with env := if gv = 1 then copyVars s.env (outs.map Prod.fst) fvs
                             else zeroVars (outs.map Prod.fst) s.env }
  | [], [], s, _, _, _, _, _ => by
      simp [Exec.steps, copyVars]; split <;> rfl
  | [], _ :: _, _, hlen, _, _, _, _ | _ :: _, [], _, hlen, _, _, _, _ => by
      simp at hlen
  | (v, _) :: outs', fv :: fvs', s, hlen, hg, hbit, hgdisj, hfdisj => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hv_g : v ∉ g.vars := hgdisj v (by simp)
      have hv_ne_fv : v ≠ fv := fun heq => hfdisj v (by simp) (by simp [heq])
      have hsel : (Expr.select g (.var fv) (.const 0)).eval p s.env =
          some (if gv = 1 then s.env fv else 0) := by
        simp only [Expr.eval, hg, Option.pure_def, Fr.ofInt_zero]
        rcases hbit with rfl | rfl <;> simp [asBool_zero, asBool_one, fr_one_ne_zero.symm]
      simp only [List.zip_cons_cons, List.map_cons, Exec.steps, Exec.step, hsel, Option.bind_eq_bind,
        Option.pure_def, Option.bind_some]
      have hg' : g.eval p (s.env.set v (if gv = 1 then s.env fv else 0)) = some gv :=
        (Expr.eval_congr_vars p g fun w hw => by
          have hnw : w ≠ v := fun he => hv_g (he ▸ hw)
          simp [Env.set, hnw]).trans hg
      have ih := bindsT_steps p O g outs' fvs'
        { s with env := s.env.set v (if gv = 1 then s.env fv else 0) }
        hlen hg' hbit
        (fun w hw => hgdisj w (by simp [hw]))
        (fun w hw hm => hfdisj w (by simp [hw]) (by simp [hm]))
      rw [ih]
      rcases hbit with rfl | rfl
      · simp [fr_one_ne_zero.symm, zeroVars_cons]
      · simp only [ite_true, copyVars]

private theorem bindsF_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) (g : Expr) {gv : Fr} :
    ∀ (outs : List (Var × Option Range)) (fvs : List Var) (s : Exec.State ω σ),
      outs.length = fvs.length →
      g.eval p s.env = some gv →
      (gv = 0 ∨ gv = 1) →
      (∀ v ∈ outs.map Prod.fst, v ∉ g.vars) →
      (∀ v ∈ outs.map Prod.fst, v ∉ fvs) →
      Exec.steps p O ((outs.zip fvs).map fun ((v, _), fv) =>
        Stmt.bind v "" (.select g (.const 0) (.var fv))) s =
        some { s with env := if gv = 1 then zeroVars (outs.map Prod.fst) s.env
                             else copyVars s.env (outs.map Prod.fst) fvs }
  | [], [], s, _, _, _, _, _ => by
      simp [Exec.steps, copyVars]; split <;> rfl
  | [], _ :: _, _, hlen, _, _, _, _ | _ :: _, [], _, hlen, _, _, _, _ => by
      simp at hlen
  | (v, _) :: outs', fv :: fvs', s, hlen, hg, hbit, hgdisj, hfdisj => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hv_g : v ∉ g.vars := hgdisj v (by simp)
      have hv_ne_fv : v ≠ fv := fun heq => hfdisj v (by simp) (by simp [heq])
      have hsel : (Expr.select g (.const 0) (.var fv)).eval p s.env =
          some (if gv = 1 then 0 else s.env fv) := by
        simp only [Expr.eval, hg, Option.pure_def, Fr.ofInt_zero]
        rcases hbit with rfl | rfl <;> simp [asBool_zero, asBool_one, fr_one_ne_zero.symm]
      simp only [List.zip_cons_cons, List.map_cons, Exec.steps, Exec.step, hsel, Option.bind_eq_bind,
        Option.pure_def, Option.bind_some]
      have hg' : g.eval p (s.env.set v (if gv = 1 then 0 else s.env fv)) = some gv :=
        (Expr.eval_congr_vars p g fun w hw => by
          have hnw : w ≠ v := fun he => hv_g (he ▸ hw)
          simp [Env.set, hnw]).trans hg
      have ih := bindsF_steps p O g outs' fvs'
        { s with env := s.env.set v (if gv = 1 then 0 else s.env fv) }
        hlen hg' hbit
        (fun w hw => hgdisj w (by simp [hw]))
        (fun w hw hm => hfdisj w (by simp [hw]) (by simp [hm]))
      rw [ih]
      rcases hbit with rfl | rfl
      · simp only [fr_one_ne_zero.symm, ite_false, copyVars]
      · simp [zeroVars_cons]

/-! ## Merging Pair Specification & Soundness -/

private structure MergeProps (D₁ : Defs) (f : Bounds.UB) (nextVar : Var)
    (g₁ : Expr) (name₁ : String) (args₁ : List Expr) (outs₁ : List (Var × Option Range)) (sh₁ : Shape)
    (g₂ : Expr) (name₂ : String) (args₂ : List Expr) (outs₂ : List (Var × Option Range)) (sh₂ : Shape)
    (block : List Stmt) (k : Nat) : Type where
  hname : name₁ = name₂
  hlen : outs₁.length = outs₂.length
  hrgs : outs₁.map Prod.snd = outs₂.map Prod.snd
  hbit : Bounds.isBit f g₁ = true
  htot_g1 : Bounds.totalB f g₁ = true
  hnot : D₁.isNot g₂ g₁ = true ∨ D₁.isNot g₁ g₂ = true
  hnodup₁ : (outs₁.map Prod.fst).Nodup
  hnodup₂ : (outs₂.map Prod.fst).Nodup
  h0₁ : outs₁.all (fun (_, r) => r.all (fun rng => rng.holds 0)) = true
  h0₂ : outs₂.all (fun (_, r) => r.all (fun rng => rng.holds 0)) = true
  htot₁ : args₁.all (Bounds.totalB f) = true
  htot₂ : args₂.all (Bounds.totalB f) = true
  hdisj_12 : ∀ v ∈ outs₁.map Prod.fst, v ∉ outs₂.map Prod.fst
  hdisj_1g1 : ∀ v ∈ outs₁.map Prod.fst, v ∉ g₁.vars
  hdisj_1g2 : ∀ v ∈ outs₁.map Prod.fst, v ∉ g₂.vars
  hdisj_1a2 : ∀ v ∈ outs₁.map Prod.fst, v ∉ Expr.varsList args₂
  hdisj_2g1 : ∀ v ∈ outs₂.map Prod.fst, v ∉ g₁.vars
  hk : k = outs₁.length
  argsMerged : List Expr
  hmux : LedgerIfMerge.muxExprs g₁ args₁ args₂ = some argsMerged
  hblock : block =
    Stmt.witness (.const 1) name₁ argsMerged (((List.range k).map (nextVar + ·)).zip (outs₁.map Prod.snd)) sh₁ ::
      ((outs₁.zip ((List.range k).map (nextVar + ·))).map fun ((v, _), fv) =>
        Stmt.bind v "" (.select g₁ (.var fv) (.const 0))) ++
      ((outs₂.zip ((List.range k).map (nextVar + ·))).map fun ((v, _), fv) =>
        Stmt.bind v "" (.select g₁ (.const 0) (.var fv)))

private theorem range_beq_eq {a b : Range} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> simp_all [BEq.beq, instBEqRange.beq]

private theorem optRange_beq_eq {a b : Option Range} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> simp_all [BEq.beq, instBEqOption.beq]
  exact range_beq_eq h

private theorem optRangeList_beq_eq :
    ∀ {xs ys : List (Option Range)}, (xs == ys) = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [BEq.beq, List.beq, Bool.and_eq_true] at h
      rw [optRange_beq_eq h.1, optRangeList_beq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [BEq.beq, List.beq] at h

private def tryMergeWitnesses_props {D₁ : Defs} {f : Bounds.UB} {nextVar : Var}
    {g₁ : Expr} {name₁ : String} {args₁ : List Expr} {outs₁ : List (Var × Option Range)} {sh₁ : Shape}
    {g₂ : Expr} {name₂ : String} {args₂ : List Expr} {outs₂ : List (Var × Option Range)} {sh₂ : Shape}
    {block : List Stmt} {k : Nat}
    (hm : tryMergeWitnesses D₁ f nextVar g₁ name₁ args₁ outs₁ sh₁ g₂ name₂ args₂ outs₂ sh₂ = some (block, k)) :
    MergeProps D₁ f nextVar g₁ name₁ args₁ outs₁ sh₁ g₂ name₂ args₂ outs₂ sh₂ block k := by
  unfold tryMergeWitnesses at hm
  split at hm
  · next hcond =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hname, _⟩, hlen⟩, hrgs⟩, _⟩, hbit⟩, htot1⟩, hnot⟩, hno1⟩, hno2⟩,
      h01⟩, hta1⟩, hta2⟩, hd12⟩, hd1u⟩, hd2u⟩, _⟩ := hcond
    cases hmux : LedgerIfMerge.muxExprs g₁ args₁ args₂ with
    | none => simp [hmux] at hm
    | some am =>
        simp only [hmux, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        have hrgs_eq : outs₁.map Prod.snd = outs₂.map Prod.snd := optRangeList_beq_eq hrgs
        have hnot_or : D₁.isNot g₂ g₁ = true ∨ D₁.isNot g₁ g₂ = true := by simpa using hnot
        have h02 : outs₂.all (fun (_, r) => r.all (fun rng => rng.holds 0)) = true := by
          refine List.all_eq_true.mpr fun ⟨a, b⟩ hab => ?_
          have hmem : b ∈ outs₁.map Prod.snd := by
            rw [hrgs_eq]; exact List.mem_map.mpr ⟨(a, b), hab, rfl⟩
          obtain ⟨⟨a₁, b₁⟩, ha₁, hb₁⟩ := List.mem_map.mp hmem
          have h1 := List.all_eq_true.mp h01 (a₁, b₁) ha₁
          simpa [← hb₁] using h1
        exact {
          hname := hname
          hlen := hlen
          hrgs := hrgs_eq
          hbit := hbit
          htot_g1 := htot1
          hnot := hnot_or
          hnodup₁ := hno1
          hnodup₂ := hno2
          h0₁ := h01
          h0₂ := h02
          htot₁ := hta1
          htot₂ := hta2
          hdisj_12 := disjointVars_mem hd12
          hdisj_1g1 := fun v hv hm => disjointVars_mem hd1u v hv (by simp [hm])
          hdisj_1g2 := fun v hv hm => disjointVars_mem hd1u v hv (by simp [hm])
          hdisj_1a2 := fun v hv hm => disjointVars_mem hd1u v hv (by simp [hm])
          hdisj_2g1 := fun v hv hm => disjointVars_mem hd2u v hv (by simp [hm])
          hk := rfl
          argsMerged := am
          hmux := hmux
          hblock := rfl
        }
  · simp at hm

private theorem freshVars_nodup (nextVar k : Nat) :
    ((List.range k).map (nextVar + ·)).Nodup := by
  have h : ∀ (xs : List Nat), xs.Nodup → (xs.map (nextVar + ·)).Nodup := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons a as ih =>
        simp only [List.nodup_cons, List.map_cons, List.mem_map] at hxs ⊢
        exact ⟨fun ⟨b, hb, hab⟩ => hxs.1 ((Nat.add_left_cancel hab) ▸ hb), ih hxs.2⟩
  exact h (List.range k) List.nodup_range

private theorem freshVars_ge (nextVar k : Nat) :
    ∀ fv ∈ (List.range k).map (nextVar + ·), nextVar ≤ fv := by
  intro fv hfv
  simp only [List.mem_map, List.mem_range] at hfv
  obtain ⟨i, _, rfl⟩ := hfv
  omega

private theorem zeroVars_copyVars_comm (rs : List Var) :
    ∀ (vs fvs : List Var) (e : Env),
      (∀ v ∈ rs, v ∉ vs) → (∀ v ∈ rs, v ∉ fvs) →
      copyVars (zeroVars rs e) vs fvs = zeroVars rs (copyVars e vs fvs)
  | [], _, e, _, _ => rfl
  | _ :: _, [], e, _, _ => rfl
  | w :: ws, fv :: fvs, e, hw, hfv => by
      have hwr : w ∉ rs := fun hm => hw w hm (List.mem_cons_self ..)
      have hfvr : fv ∉ rs := fun hm => hfv fv hm (List.mem_cons_self ..)
      have hset : (zeroVars rs e).set w ((zeroVars rs e) fv) = zeroVars rs (e.set w (e fv)) := by
        rw [zeroVars_eq_of_not_mem hfvr, zeroVars_set_comm hwr]
      simp only [copyVars, hset]
      exact zeroVars_copyVars_comm rs ws fvs (e.set w (e fv))
        (fun v hv hm => hw v hv (List.mem_cons_of_mem _ hm))
        (fun v hv hm => hfv v hv (List.mem_cons_of_mem _ hm))

private theorem zeroVars_agreeBelow (cap : Var) (rs : List Var) {e₁ e₂ : Env}
    (h : ∀ v, v < cap → e₁ v = e₂ v) :
    ∀ v, v < cap → zeroVars rs e₁ v = zeroVars rs e₂ v := by
  intro v hv
  simp only [zeroVars]
  split
  · rfl
  · exact h v hv

private theorem mergeBlock_exec (p : Prims) {D : Defs} {f : Bounds.UB} {nextVar cap : Var}
    {g₁ : Expr} {name₁ : String} {args₁ : List Expr} {outs₁ : List (Var × Option Range)} {sh₁ : Shape}
    {g₂ : Expr} {name₂ : String} {args₂ : List Expr} {outs₂ : List (Var × Option Range)} {sh₂ : Shape}
    {block : List Stmt} {k : Nat}
    (hvars : VarsBelow cap [Stmt.witness g₁ name₁ args₁ outs₁ sh₁, Stmt.witness g₂ name₂ args₂ outs₂ sh₂])
    (hcap_le : cap ≤ nextVar)
    (s : RunState) (hD : D.Valid p s.env) (hf : Bounds.Holds s.env f)
    (hm : tryMergeWitnesses (D.after (.witness g₁ name₁ args₁ outs₁ sh₁)) f nextVar
      g₁ name₁ args₁ outs₁ sh₁ g₂ name₂ args₂ outs₂ sh₂ = some (block, k)) :
    RunAgreeBelowOpt cap
      (execAll p [Stmt.witness g₁ name₁ args₁ outs₁ sh₁, Stmt.witness g₂ name₂ args₂ outs₂ sh₂] s)
      (execAll p block s) := by
  have mp := tryMergeWitnesses_props hm
  let fvs := (List.range k).map (nextVar + ·)
  have hfvs_len₁ : outs₁.length = fvs.length := by simp [fvs, mp.hk]
  have hfvs_len₂ : outs₂.length = fvs.length := by rw [← mp.hlen]; exact hfvs_len₁
  have hfvs_nodup : fvs.Nodup := freshVars_nodup nextVar k
  have hfvs_ge : ∀ fv ∈ fvs, cap ≤ fv := fun fv hfv => Nat.le_trans hcap_le (freshVars_ge nextVar k fv hfv)
  have hs1_below : ∀ v ∈ g₁.vars ++ outs₁.map Prod.fst, v < cap := by
    intro v hv
    rcases List.mem_append.mp hv with hg | ho
    · exact hvars (Stmt.witness g₁ name₁ args₁ outs₁ sh₁) (by simp) v (by simp [Stmt.mUses, hg])
    · exact hvars (Stmt.witness g₁ name₁ args₁ outs₁ sh₁) (by simp) v (by simp [Stmt.mBinds, ho])
  have hs2_below : ∀ v ∈ outs₂.map Prod.fst, v < cap := fun v ho =>
    hvars (Stmt.witness g₂ name₂ args₂ outs₂ sh₂) (by simp) v (by simp [Stmt.mBinds, ho])
  have hfvs_disj_g1 : ∀ fv ∈ fvs, fv ∉ g₁.vars := fun fv hfv hm =>
    Nat.not_lt.mpr (hfvs_ge fv hfv) (hs1_below fv (by simp [hm]))
  have hfvs_disj_o1 : ∀ v ∈ outs₁.map Prod.fst, v ∉ fvs := fun v hv hm =>
    Nat.not_lt.mpr (hfvs_ge v hm) (hs1_below v (by simp [hv]))
  have hfvs_disj_o2 : ∀ v ∈ outs₂.map Prod.fst, v ∉ fvs := fun v hv hm =>
    Nat.not_lt.mpr (hfvs_ge v hm) (hs2_below v hv)
  have hD₁ : (D.after (.witness g₁ name₁ args₁ outs₁ sh₁)).Valid p s.env :=
    defs_valid_forget p hD g₁ name₁ args₁ outs₁ sh₁
  have hguards := compGuards_eval hD₁ hf mp.hbit mp.htot_g1 mp.hnot
  by_cases hoe₁ : outs₁.isEmpty = true
  · have h1nil : outs₁ = [] := List.isEmpty_iff.mp hoe₁
    have hk0 : k = 0 := by rw [mp.hk, h1nil]; rfl
    have h2nil : outs₂ = [] := List.length_eq_zero_iff.mp (by rw [← mp.hlen, h1nil]; rfl)
    have hb_eq : block = [Stmt.witness (.const 1) name₁ mp.argsMerged [] sh₁] := by
      simpa [hk0, h1nil, h2nil] using mp.hblock
    rcases hguards with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
    · simp only [hb_eq, execAll, Stmt.exec, h1nil, h2nil, hg1, hg2, Expr.eval, Fr.ofInt_one,
        List.isEmpty_nil, ite_true, Option.bind_eq_bind, Option.pure_def, Option.bind_some,
        RunAgreeBelowOpt]
      exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    · simp only [hb_eq, execAll, Stmt.exec, h1nil, h2nil, hg1, hg2, Expr.eval, Fr.ofInt_one,
        List.isEmpty_nil, ite_true, Option.bind_eq_bind, Option.pure_def, Option.bind_some,
        RunAgreeBelowOpt]
      exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  have hne₁ : outs₁.isEmpty = false := Bool.eq_false_iff.mpr hoe₁
  have hne₂ : outs₂.isEmpty = false := by
    cases outs₁ with
    | nil => exact absurd hoe₁ (by simp)
    | cons _ _ =>
        cases outs₂ with
        | nil => exact absurd mp.hlen (by simp)
        | cons _ _ => rfl
  have hfo_ne : (fvs.zip (outs₁.map Prod.snd)).isEmpty = false := by
    cases outs₁ with
    | nil => simp at hne₁
    | cons _ _ => simp [fvs, mp.hk, List.range_succ_eq_map]
  have hfo_ne' : (((List.range k).map (nextVar + ·)).zip (outs₁.map Prod.snd)).isEmpty = false := hfo_ne
  rcases hguards with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
  · -- Case g₁ = 1, g₂ = 0
    have hmatch := readAll_copy_match_rgs outs₁ outs₁ fvs s.env s.env s.priv
      hfvs_len₁ rfl mp.hnodup₁ hfvs_nodup hfvs_disj_o1 (fun _ _ => rfl)
    have hlead : execAll p block s =
        (readAll true s.env (fvs.zip (outs₁.map Prod.snd)) s.priv).bind fun epA =>
          execAll p
            (((outs₁.zip fvs).map fun ((v, _), fv) => Stmt.bind v "" (.select g₁ (.var fv) (.const 0))) ++
             ((outs₂.zip fvs).map fun ((v, _), fv) => Stmt.bind v "" (.select g₁ (.const 0) (.var fv))))
            { env := epA.1, priv := epA.2, pub := s.pub, groups := s.groups } := by
      rw [mp.hblock, List.cons_append, execAll]
      simp only [Stmt.exec, Expr.eval, Fr.ofInt_one, asBool_one, hfo_ne', Bool.false_eq_true, ite_false,
        Option.bind_eq_bind, Option.pure_def, Option.bind_assoc, Option.bind_some]
      rfl
    have hs1_res : (Stmt.witness g₁ name₁ args₁ outs₁ sh₁).exec p s =
        (readAll true s.env outs₁ s.priv).bind fun epB =>
          some { env := epB.1, priv := epB.2, pub := s.pub, groups := s.groups } := by
      simp [Stmt.exec, hg1, hne₁, asBool_one, Option.bind_eq_bind]
    rw [hlead, execAll, hs1_res]
    simp only [Option.bind_eq_bind]
    cases hA : readAll true s.env (fvs.zip (outs₁.map Prod.snd)) s.priv with
    | none =>
        rw [hA] at hmatch
        cases hB : readAll true s.env outs₁ s.priv with
        | none => simp [RunAgreeBelowOpt]
        | some _ => rw [hB] at hmatch; exact False.elim hmatch
    | some epA =>
        rw [hA] at hmatch
        cases hB : readAll true s.env outs₁ s.priv with
        | none => rw [hB] at hmatch; exact False.elim hmatch
        | some epB =>
            rw [hB] at hmatch
            obtain ⟨hp_eq, henv_eq⟩ := hmatch
            simp only [Option.bind_some]
            have hg2'' : g₂.eval p epB.1 = some 0 :=
              (Expr.eval_congr_vars p g₂ fun v hv =>
                readAll_keeps_vars hB v (fun hm => mp.hdisj_1g2 v hm hv)).trans hg2
            have hs2_res : execAll p [Stmt.witness g₂ name₂ args₂ outs₂ sh₂]
                { env := epB.1, priv := epB.2, pub := s.pub, groups := s.groups } =
                some { env := zeroVars (outs₂.map Prod.fst) epB.1, priv := epB.2,
                       pub := s.pub, groups := s.groups } := by
              simp [execAll, Stmt.exec, hg2'', hne₂, asBool_zero, readAll_false_eq outs₂ epB.1 epB.2 mp.h0₂]
            rw [hs2_res]
            have hg1A : g₁.eval p epA.1 = some 1 :=
              (Expr.eval_congr_vars p g₁ fun v hv =>
                readAll_keeps_vars hA v (by
                  rw [List.map_fst_zip (by simp [fvs, mp.hk])]
                  exact fun hm => hfvs_disj_g1 v hm hv)).trans hg1
            rw [execAll_append, bindsT_exec p g₁ outs₁ fvs _ hfvs_len₁ hg1A (Or.inr rfl)
              mp.hdisj_1g1 hfvs_disj_o1, Option.bind_some]
            have hg1A2 : g₁.eval p (copyVars epA.1 (outs₁.map Prod.fst) fvs) = some 1 :=
              (Expr.eval_congr_vars p g₁ fun v hv => by
                have hv_nf : v ∉ fvs := fun hm => hfvs_disj_g1 v hm hv
                rw [henv_eq v hv_nf]
                exact readAll_keeps_vars hB v (fun hm => mp.hdisj_1g1 v hm hv)).trans hg1
            rw [bindsF_exec p g₁ outs₂ fvs _ hfvs_len₂ hg1A2 (Or.inr rfl)
              mp.hdisj_2g1 hfvs_disj_o2]
            simp only [ite_true]
            exact ⟨hp_eq.symm, rfl, rfl, zeroVars_agreeBelow cap _ fun u hu =>
              (henv_eq u (fun hm => Nat.not_lt.mpr (hfvs_ge u hm) hu)).symm⟩
  · -- Case g₁ = 0, g₂ = 1
    have hmatch := readAll_copy_match_rgs outs₁ outs₂ fvs s.env s.env s.priv
      hfvs_len₁ mp.hrgs mp.hnodup₂ hfvs_nodup hfvs_disj_o2 (fun _ _ => rfl)
    have hlead : execAll p block s =
        (readAll true s.env (fvs.zip (outs₁.map Prod.snd)) s.priv).bind fun epA =>
          execAll p
            (((outs₁.zip fvs).map fun ((v, _), fv) => Stmt.bind v "" (.select g₁ (.var fv) (.const 0))) ++
             ((outs₂.zip fvs).map fun ((v, _), fv) => Stmt.bind v "" (.select g₁ (.const 0) (.var fv))))
            { env := epA.1, priv := epA.2, pub := s.pub, groups := s.groups } := by
      rw [mp.hblock, List.cons_append, execAll]
      simp only [Stmt.exec, Expr.eval, Fr.ofInt_one, asBool_one, hfo_ne', Bool.false_eq_true, ite_false,
        Option.bind_eq_bind, Option.pure_def, Option.bind_assoc, Option.bind_some]
      rfl
    have hs1_res : (Stmt.witness g₁ name₁ args₁ outs₁ sh₁).exec p s =
        some { s with env := zeroVars (outs₁.map Prod.fst) s.env } := by
      simp [Stmt.exec, hg1, hne₁, asBool_zero, readAll_false_eq outs₁ s.env s.priv mp.h0₁]
    have hg2' : g₂.eval p (zeroVars (outs₁.map Prod.fst) s.env) = some 1 :=
      (Expr.eval_congr_vars p g₂ fun v hv => zeroVars_eq_of_not_mem (fun hm => mp.hdisj_1g2 v hm hv)).trans hg2
    have hs2_res : execAll p [Stmt.witness g₂ name₂ args₂ outs₂ sh₂]
        { s with env := zeroVars (outs₁.map Prod.fst) s.env } =
        (readAll true s.env outs₂ s.priv).bind fun epB =>
          some { env := zeroVars (outs₁.map Prod.fst) epB.1, priv := epB.2, pub := s.pub, groups := s.groups } := by
      simp only [execAll, Stmt.exec, hg2', hne₂, Bool.false_eq_true, ite_false, asBool_one,
        Option.bind_eq_bind, Option.pure_def, Option.bind_some,
        readAll_zeroVars (outs₁.map Prod.fst) true outs₂ s.env s.priv mp.hdisj_12]
      cases readAll true s.env outs₂ s.priv <;> rfl
    rw [hlead, execAll, hs1_res]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hs2_res]
    cases hA : readAll true s.env (fvs.zip (outs₁.map Prod.snd)) s.priv with
    | none =>
        rw [hA] at hmatch
        cases hB : readAll true s.env outs₂ s.priv with
        | none => simp [RunAgreeBelowOpt]
        | some _ => rw [hB] at hmatch; exact False.elim hmatch
    | some epA =>
        rw [hA] at hmatch
        cases hB : readAll true s.env outs₂ s.priv with
        | none => rw [hB] at hmatch; exact False.elim hmatch
        | some epB =>
            rw [hB] at hmatch
            obtain ⟨hp_eq, henv_eq⟩ := hmatch
            simp only [Option.bind_some]
            have hg1A : g₁.eval p epA.1 = some 0 :=
              (Expr.eval_congr_vars p g₁ fun v hv =>
                readAll_keeps_vars hA v (by
                  rw [List.map_fst_zip (by simp [fvs, mp.hk])]
                  exact fun hm => hfvs_disj_g1 v hm hv)).trans hg1
            rw [execAll_append, bindsT_exec p g₁ outs₁ fvs _ hfvs_len₁ hg1A (Or.inl rfl)
              mp.hdisj_1g1 hfvs_disj_o1, Option.bind_some]
            simp only [fr_one_ne_zero.symm, ite_false]
            have hg1A2 : g₁.eval p (zeroVars (outs₁.map Prod.fst) epA.1) = some 0 :=
              (Expr.eval_congr_vars p g₁ fun v hv => by
                rw [zeroVars_eq_of_not_mem (fun hm => mp.hdisj_1g1 v hm hv)]
                exact readAll_keeps_vars hA v (by
                  rw [List.map_fst_zip (by simp [fvs, mp.hk])]
                  exact fun hm => hfvs_disj_g1 v hm hv)).trans hg1
            rw [bindsF_exec p g₁ outs₂ fvs _ hfvs_len₂ hg1A2 (Or.inl rfl)
              mp.hdisj_2g1 hfvs_disj_o2]
            simp only [fr_one_ne_zero.symm, ite_false,
              zeroVars_copyVars_comm (outs₁.map Prod.fst) (outs₂.map Prod.fst) fvs epA.1
                mp.hdisj_12 hfvs_disj_o1]
            exact ⟨hp_eq.symm, rfl, rfl, zeroVars_agreeBelow cap _ fun u hu =>
              (henv_eq u (fun hm => Nat.not_lt.mpr (hfvs_ge u hm) hu)).symm⟩

private theorem mergeBlock_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {D : Defs} {f : Bounds.UB} {nextVar cap : Var}
    {g₁ : Expr} {name₁ : String} {args₁ : List Expr} {outs₁ : List (Var × Option Range)} {sh₁ : Shape}
    {g₂ : Expr} {name₂ : String} {args₂ : List Expr} {outs₂ : List (Var × Option Range)} {sh₂ : Shape}
    {block : List Stmt} {k : Nat}
    (hvars : VarsBelow cap [Stmt.witness g₁ name₁ args₁ outs₁ sh₁, Stmt.witness g₂ name₂ args₂ outs₂ sh₂])
    (hcap_le : cap ≤ nextVar)
    (s : Exec.State ω σ) (hD : D.Valid p s.env) (hf : Bounds.Holds s.env f)
    (hm : tryMergeWitnesses (D.after (.witness g₁ name₁ args₁ outs₁ sh₁)) f nextVar
      g₁ name₁ args₁ outs₁ sh₁ g₂ name₂ args₂ outs₂ sh₂ = some (block, k)) :
    ExecAgreeBelowOpt cap
      (Exec.steps p O [Stmt.witness g₁ name₁ args₁ outs₁ sh₁, Stmt.witness g₂ name₂ args₂ outs₂ sh₂] s)
      (Exec.steps p O block s) := by
  have mp := tryMergeWitnesses_props hm
  let fvs := (List.range k).map (nextVar + ·)
  have hfvs_len₁ : outs₁.length = fvs.length := by simp [fvs, mp.hk]
  have hfvs_len₂ : outs₂.length = fvs.length := by rw [← mp.hlen]; exact hfvs_len₁
  have hfvs_nodup : fvs.Nodup := freshVars_nodup nextVar k
  have hfvs_ge : ∀ fv ∈ fvs, cap ≤ fv := fun fv hfv => Nat.le_trans hcap_le (freshVars_ge nextVar k fv hfv)
  have hs1_below : ∀ v ∈ g₁.vars ++ outs₁.map Prod.fst, v < cap := by
    intro v hv
    rcases List.mem_append.mp hv with hg | ho
    · exact hvars (Stmt.witness g₁ name₁ args₁ outs₁ sh₁) (by simp) v (by simp [Stmt.mUses, hg])
    · exact hvars (Stmt.witness g₁ name₁ args₁ outs₁ sh₁) (by simp) v (by simp [Stmt.mBinds, ho])
  have hs2_below : ∀ v ∈ outs₂.map Prod.fst, v < cap := fun v ho =>
    hvars (Stmt.witness g₂ name₂ args₂ outs₂ sh₂) (by simp) v (by simp [Stmt.mBinds, ho])
  have hfvs_disj_g1 : ∀ fv ∈ fvs, fv ∉ g₁.vars := fun fv hfv hm =>
    Nat.not_lt.mpr (hfvs_ge fv hfv) (hs1_below fv (by simp [hm]))
  have hfvs_disj_o1 : ∀ v ∈ outs₁.map Prod.fst, v ∉ fvs := fun v hv hm =>
    Nat.not_lt.mpr (hfvs_ge v hm) (hs1_below v (by simp [hv]))
  have hfvs_disj_o2 : ∀ v ∈ outs₂.map Prod.fst, v ∉ fvs := fun v hv hm =>
    Nat.not_lt.mpr (hfvs_ge v hm) (hs2_below v hv)
  have hD₁ : (D.after (.witness g₁ name₁ args₁ outs₁ sh₁)).Valid p s.env :=
    defs_valid_forget p hD g₁ name₁ args₁ outs₁ sh₁
  have hguards := compGuards_eval hD₁ hf mp.hbit mp.htot_g1 mp.hnot
  by_cases hoe₁ : outs₁.isEmpty = true
  · have h1nil : outs₁ = [] := List.isEmpty_iff.mp hoe₁
    have hk0 : k = 0 := by rw [mp.hk, h1nil]; rfl
    have h2nil : outs₂ = [] := List.length_eq_zero_iff.mp (by rw [← mp.hlen, h1nil]; rfl)
    have hb_eq : block = [Stmt.witness (.const 1) name₁ mp.argsMerged [] sh₁] := by
      simpa [hk0, h1nil, h2nil] using mp.hblock
    rcases hguards with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
    · have hmux_ev := muxExprs_eval p hf hg1 (Or.inr rfl) mp.htot₁ mp.htot₂ mp.hmux
      simp only [ite_true] at hmux_ev
      simp only [hb_eq, Exec.steps, Exec.step, h1nil, h2nil, hg1, hmux_ev, Expr.eval,
        Fr.ofInt_one, List.isEmpty_nil, ite_true, Option.bind_eq_bind, Option.pure_def,
        Option.bind_some, Option.bind_assoc]
      cases Expr.evalList p s.env args₁ with
      | none => simp [ExecAgreeBelowOpt]
      | some av =>
          simp only [Option.bind_some]
          cases O.witness name₁ av s.private_ s.ledger with
          | none => simp [ExecAgreeBelowOpt]
          | some wl =>
              by_cases hwe : wl.1 = [] <;>
                simp [hwe, hg2, fr_one_ne_zero.symm, ExecAgreeBelowOpt] <;>
                exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    · have hmux_ev := muxExprs_eval p hf hg1 (Or.inl rfl) mp.htot₁ mp.htot₂ mp.hmux
      simp only [fr_one_ne_zero.symm, ite_false] at hmux_ev
      simp only [hb_eq, Exec.steps, Exec.step, h1nil, h2nil, hg1, hg2, hmux_ev, ← mp.hname,
        Expr.eval, Fr.ofInt_one, List.isEmpty_nil, ite_true, ite_false,
        fr_one_ne_zero.symm, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
      cases Expr.evalList p s.env args₂ with
      | none => simp [ExecAgreeBelowOpt]
      | some av =>
          simp only [Option.bind_some]
          cases O.witness name₁ av s.private_ s.ledger with
          | none => simp [ExecAgreeBelowOpt]
          | some wl =>
              by_cases hwe : wl.1 = [] <;>
                simp [hwe, ExecAgreeBelowOpt] <;>
                exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have hne₁ : outs₁.isEmpty = false := Bool.eq_false_iff.mpr hoe₁
  have hne₂ : outs₂.isEmpty = false := by
    cases outs₁ with
    | nil => exact absurd hoe₁ (by simp)
    | cons _ _ =>
        cases outs₂ with
        | nil => exact absurd mp.hlen (by simp)
        | cons _ _ => rfl
  have hfo_ne : (fvs.zip (outs₁.map Prod.snd)).isEmpty = false := by
    cases outs₁ with
    | nil => simp at hne₁
    | cons _ _ => simp [fvs, mp.hk, List.range_succ_eq_map]
  have hfo_ne' : (((List.range k).map (nextVar + ·)).zip (outs₁.map Prod.snd)).isEmpty = false := hfo_ne
  rcases hguards with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
  · -- g₁ = 1, g₂ = 0
    have hmux_ev := muxExprs_eval p hf hg1 (Or.inr rfl) mp.htot₁ mp.htot₂ mp.hmux
    simp only [ite_true] at hmux_ev
    have hlead : Exec.steps p O block s =
        (Expr.evalList p s.env args₁).bind fun av =>
          (O.witness name₁ av s.private_ s.ledger).bind fun wl =>
            (Exec.assign s.env (fvs.zip (outs₁.map Prod.snd)) wl.1).bind fun eA =>
              Exec.steps p O
                (((outs₁.zip fvs).map fun ((v, _), fv) => Stmt.bind v "" (.select g₁ (.var fv) (.const 0))) ++
                 ((outs₂.zip fvs).map fun ((v, _), fv) => Stmt.bind v "" (.select g₁ (.const 0) (.var fv))))
                { env := eA, priv := s.priv ++ wl.1, pub := s.pub, groups := s.groups,
                  private_ := wl.2.1, ledger := wl.2.2 } := by
      rw [mp.hblock, List.cons_append, Exec.steps]
      simp only [Exec.step, Expr.eval, Fr.ofInt_one, asBool_one, hfo_ne', Bool.false_eq_true, ite_false,
        hmux_ev, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
      simp only [ite_true, Option.bind_assoc, Option.bind_some]
      rfl
    have hs1_res : Exec.step p O s (Stmt.witness g₁ name₁ args₁ outs₁ sh₁) =
        (Expr.evalList p s.env args₁).bind fun av =>
          (O.witness name₁ av s.private_ s.ledger).bind fun wl =>
            (Exec.assign s.env outs₁ wl.1).bind fun eB =>
              some { env := eB, priv := s.priv ++ wl.1, pub := s.pub, groups := s.groups,
                     private_ := wl.2.1, ledger := wl.2.2 } := by
      simp [Exec.step, hg1, hne₁, asBool_one, Option.bind_eq_bind]
    rw [hlead, Exec.steps, hs1_res]
    simp only [Option.bind_eq_bind]
    cases Expr.evalList p s.env args₁ with
    | none => simp [ExecAgreeBelowOpt]
    | some av =>
        simp only [Option.bind_some]
        cases O.witness name₁ av s.private_ s.ledger with
        | none => simp [ExecAgreeBelowOpt]
        | some wl =>
            simp only [Option.bind_some]
            have hmatch := assign_copy_match_rgs outs₁ outs₁ fvs s.env s.env wl.1
              hfvs_len₁ rfl mp.hnodup₁ hfvs_nodup hfvs_disj_o1 (fun _ _ => rfl)
            cases hA : Exec.assign s.env (fvs.zip (outs₁.map Prod.snd)) wl.1 with
            | none =>
                rw [hA] at hmatch
                cases hB : Exec.assign s.env outs₁ wl.1 with
                | none => simp [ExecAgreeBelowOpt]
                | some _ => rw [hB] at hmatch; exact False.elim hmatch
            | some eA =>
                rw [hA] at hmatch
                cases hB : Exec.assign s.env outs₁ wl.1 with
                | none => rw [hB] at hmatch; exact False.elim hmatch
                | some eB =>
                    rw [hB] at hmatch
                    simp only [Option.bind_some]
                    have hg2' : g₂.eval p eB = some 0 :=
                      (Expr.eval_congr_vars p g₂ fun v hv =>
                        assign_keeps_vars hB v (fun hm => mp.hdisj_1g2 v hm hv)).trans hg2
                    have hs2_res : Exec.steps p O [Stmt.witness g₂ name₂ args₂ outs₂ sh₂]
                        { env := eB, priv := s.priv ++ wl.1, pub := s.pub, groups := s.groups,
                          private_ := wl.2.1, ledger := wl.2.2 } =
                        some { env := zeroVars (outs₂.map Prod.fst) eB,
                               priv := s.priv ++ wl.1, pub := s.pub, groups := s.groups,
                               private_ := wl.2.1, ledger := wl.2.2 } := by
                      simp [Exec.steps, Exec.step, hg2', hne₂, asBool_zero, assign_false_eq outs₂ eB mp.h0₂]
                    rw [hs2_res]
                    have hg1A : g₁.eval p eA = some 1 :=
                      (Expr.eval_congr_vars p g₁ fun v hv =>
                        assign_keeps_vars hA v (by
                          rw [List.map_fst_zip (by simp [fvs, mp.hk])]
                          exact fun hm => hfvs_disj_g1 v hm hv)).trans hg1
                    rw [steps_append, bindsT_steps p O g₁ outs₁ fvs _ hfvs_len₁ hg1A (Or.inr rfl)
                      mp.hdisj_1g1 hfvs_disj_o1, Option.bind_some]
                    have hg1A2 : g₁.eval p (copyVars eA (outs₁.map Prod.fst) fvs) = some 1 :=
                      (Expr.eval_congr_vars p g₁ fun v hv => by
                        have hv_nf : v ∉ fvs := fun hm => hfvs_disj_g1 v hm hv
                        rw [hmatch v hv_nf]
                        exact assign_keeps_vars hB v (fun hm => mp.hdisj_1g1 v hm hv)).trans hg1
                    rw [bindsF_steps p O g₁ outs₂ fvs _ hfvs_len₂ hg1A2 (Or.inr rfl)
                      mp.hdisj_2g1 hfvs_disj_o2]
                    simp only [ite_true]
                    exact ⟨rfl, rfl, rfl, rfl, rfl, zeroVars_agreeBelow cap _ fun u hu =>
                      (hmatch u (fun hm => Nat.not_lt.mpr (hfvs_ge u hm) hu)).symm⟩
  · -- g₁ = 0, g₂ = 1
    have hmux_ev := muxExprs_eval p hf hg1 (Or.inl rfl) mp.htot₁ mp.htot₂ mp.hmux
    simp only [fr_one_ne_zero.symm, ite_false] at hmux_ev
    have hargs2_zero : Expr.evalList p (zeroVars (outs₁.map Prod.fst) s.env) args₂ =
        Expr.evalList p s.env args₂ :=
      Expr.evalList_congr_vars p args₂ fun v hv =>
        zeroVars_eq_of_not_mem (fun hm => mp.hdisj_1a2 v hm hv)
    have hg2_zero : g₂.eval p (zeroVars (outs₁.map Prod.fst) s.env) = some 1 :=
      (Expr.eval_congr_vars p g₂ fun v hv => zeroVars_eq_of_not_mem (fun hm => mp.hdisj_1g2 v hm hv)).trans hg2
    have hlead : Exec.steps p O block s =
        (Expr.evalList p s.env args₂).bind fun av =>
          (O.witness name₁ av s.private_ s.ledger).bind fun wl =>
            (Exec.assign s.env (fvs.zip (outs₁.map Prod.snd)) wl.1).bind fun eA =>
              Exec.steps p O
                (((outs₁.zip fvs).map fun ((v, _), fv) => Stmt.bind v "" (.select g₁ (.var fv) (.const 0))) ++
                 ((outs₂.zip fvs).map fun ((v, _), fv) => Stmt.bind v "" (.select g₁ (.const 0) (.var fv))))
                { env := eA, priv := s.priv ++ wl.1, pub := s.pub, groups := s.groups,
                  private_ := wl.2.1, ledger := wl.2.2 } := by
      rw [mp.hblock, List.cons_append, Exec.steps]
      simp only [Exec.step, Expr.eval, Fr.ofInt_one, asBool_one, hfo_ne', Bool.false_eq_true, ite_false,
        hmux_ev, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
      simp only [ite_true, Option.bind_assoc, Option.bind_some]
      rfl
    have hs1_res : Exec.step p O s (Stmt.witness g₁ name₁ args₁ outs₁ sh₁) =
        some { s with env := zeroVars (outs₁.map Prod.fst) s.env } := by
      simp [Exec.step, hg1, hne₁, asBool_zero, assign_false_eq outs₁ s.env mp.h0₁]
    have hs2_res : Exec.steps p O [Stmt.witness g₂ name₂ args₂ outs₂ sh₂]
        { s with env := zeroVars (outs₁.map Prod.fst) s.env } =
        (Expr.evalList p s.env args₂).bind fun av =>
          (O.witness name₁ av s.private_ s.ledger).bind fun wl =>
            (Exec.assign s.env outs₂ wl.1).bind fun eB =>
              some { env := zeroVars (outs₁.map Prod.fst) eB,
                     priv := s.priv ++ wl.1, pub := s.pub, groups := s.groups,
                     private_ := wl.2.1, ledger := wl.2.2 } := by
      simp only [Exec.steps, Exec.step, hg2_zero, hne₂, Bool.false_eq_true, ite_false, asBool_one,
        hargs2_zero, ← mp.hname,
        assign_zeroVars (outs₁.map Prod.fst) outs₂ _ s.env mp.hdisj_12,
        Option.bind_eq_bind, Option.pure_def, Option.bind_some]
      simp only [ite_true]
      cases Expr.evalList p s.env args₂ with
      | none => rfl
      | some av =>
          simp only [Option.bind_some]
          cases O.witness name₁ av s.private_ s.ledger with
          | none => rfl
          | some wl =>
              simp only [Option.bind_some]
              cases Exec.assign s.env outs₂ wl.1 <;> rfl
    rw [hlead, Exec.steps, hs1_res]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hs2_res]
    cases Expr.evalList p s.env args₂ with
    | none => simp [ExecAgreeBelowOpt]
    | some av =>
        simp only [Option.bind_some]
        cases O.witness name₁ av s.private_ s.ledger with
        | none => simp [ExecAgreeBelowOpt]
        | some wl =>
            simp only [Option.bind_some]
            have hmatch := assign_copy_match_rgs outs₁ outs₂ fvs s.env s.env wl.1
              hfvs_len₁ mp.hrgs mp.hnodup₂ hfvs_nodup hfvs_disj_o2 (fun _ _ => rfl)
            cases hA : Exec.assign s.env (fvs.zip (outs₁.map Prod.snd)) wl.1 with
            | none =>
                rw [hA] at hmatch
                cases hB : Exec.assign s.env outs₂ wl.1 with
                | none => simp [ExecAgreeBelowOpt]
                | some _ => rw [hB] at hmatch; exact False.elim hmatch
            | some eA =>
                rw [hA] at hmatch
                cases hB : Exec.assign s.env outs₂ wl.1 with
                | none => rw [hB] at hmatch; exact False.elim hmatch
                | some eB =>
                    rw [hB] at hmatch
                    simp only [Option.bind_some]
                    have hg1A : g₁.eval p eA = some 0 :=
                      (Expr.eval_congr_vars p g₁ fun v hv =>
                        assign_keeps_vars hA v (by
                          rw [List.map_fst_zip (by simp [fvs, mp.hk])]
                          exact fun hm => hfvs_disj_g1 v hm hv)).trans hg1
                    rw [steps_append, bindsT_steps p O g₁ outs₁ fvs _ hfvs_len₁ hg1A (Or.inl rfl)
                      mp.hdisj_1g1 hfvs_disj_o1, Option.bind_some]
                    simp only [fr_one_ne_zero.symm, ite_false]
                    have hg1A2 : g₁.eval p (zeroVars (outs₁.map Prod.fst) eA) = some 0 :=
                      (Expr.eval_congr_vars p g₁ fun v hv => by
                        rw [zeroVars_eq_of_not_mem (fun hm => mp.hdisj_1g1 v hm hv)]
                        exact assign_keeps_vars hA v (by
                          rw [List.map_fst_zip (by simp [fvs, mp.hk])]
                          exact fun hm => hfvs_disj_g1 v hm hv)).trans hg1
                    rw [bindsF_steps p O g₁ outs₂ fvs _ hfvs_len₂ hg1A2 (Or.inl rfl)
                      mp.hdisj_2g1 hfvs_disj_o2]
                    simp only [fr_one_ne_zero.symm, ite_false,
                      zeroVars_copyVars_comm (outs₁.map Prod.fst) (outs₂.map Prod.fst) fvs eA
                        mp.hdisj_12 hfvs_disj_o1]
                    exact ⟨rfl, rfl, rfl, rfl, rfl, zeroVars_agreeBelow cap _ fun u hu =>
                      (hmatch u (fun hm => Nat.not_lt.mpr (hfvs_ge u hm) hu)).symm⟩

private theorem mid_commute_right_exec (p : Prims) {g₁ g₂ : Expr} {name₁ : String} {args₁ : List Expr}
    {outs₁ : List (Var × Option Range)} {sh₁ : Shape}
    (h0₁ : outs₁.all (fun (_, r) => r.all (fun rng => rng.holds 0)) = true)
    (mid : List Stmt) (D : Defs) (s : RunState)
    (hmid : midCommutable D g₂ (.witness g₁ name₁ args₁ outs₁ sh₁) mid = true)
    (hD : D.Valid p s.env)
    (hg : (g₁.eval p s.env = some 1 ∧ g₂.eval p s.env = some 0) ∨
          (g₁.eval p s.env = some 0 ∧ g₂.eval p s.env = some 1)) :
    execAll p (.witness g₁ name₁ args₁ outs₁ sh₁ :: mid) s =
      execAll p (mid ++ [.witness g₁ name₁ args₁ outs₁ sh₁]) s := by
  have h1 : execAll p (.witness g₁ name₁ args₁ outs₁ sh₁ :: mid) s =
      ((Stmt.witness g₁ name₁ args₁ outs₁ sh₁).exec p s).bind (execAll p mid) := by
    simp [execAll, Option.bind_eq_bind]
  exact h1.trans (mid_commute_exec p h0₁ mid D s hmid hD
    (hg.elim (fun x => Or.inr ⟨x.2, x.1⟩) (fun x => Or.inl ⟨x.2, x.1⟩))).symm

private theorem mid_commute_right_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (ledgerMode : Bool) {g₁ g₂ : Expr} {name₁ : String} {args₁ : List Expr}
    {outs₁ : List (Var × Option Range)} {sh₁ : Shape}
    (hIso : ledgerMode = true → Exec.witnessClass name₁ = .isolated → Exec.Isolated O.witness name₁)
    (h0₁ : outs₁.all (fun (_, r) => r.all (fun rng => rng.holds 0)) = true)
    (mid : List Stmt) (D : Defs) (s : Exec.State ω σ)
    (hmid : midCommutableWith ledgerMode D g₂ (.witness g₁ name₁ args₁ outs₁ sh₁) mid = true)
    (hD : D.Valid p s.env)
    (hg : (g₁.eval p s.env = some 1 ∧ g₂.eval p s.env = some 0) ∨
          (g₁.eval p s.env = some 0 ∧ g₂.eval p s.env = some 1)) :
    Exec.steps p O (.witness g₁ name₁ args₁ outs₁ sh₁ :: mid) s =
      Exec.steps p O (mid ++ [.witness g₁ name₁ args₁ outs₁ sh₁]) s := by
  have h1 : Exec.steps p O (.witness g₁ name₁ args₁ outs₁ sh₁ :: mid) s =
      (Exec.step p O s (.witness g₁ name₁ args₁ outs₁ sh₁)).bind (Exec.steps p O mid) := by
    simp [Exec.steps, Option.bind_eq_bind]
  exact h1.trans (mid_commute_steps p O ledgerMode hIso h0₁ mid D s hmid hD
    (hg.elim (fun x => Or.inr ⟨x.2, x.1⟩) (fun x => Or.inl ⟨x.2, x.1⟩))).symm

private theorem findPartnerWith_spec (ledgerMode : Bool) :
    ∀ (D₀ D₁ : Defs) (f : Bounds.UB) (nextVar : Var) (g₁ : Expr) (name₁ : String)
      (args₁ : List Expr) (outs₁ : List (Var × Option Range)) (sh₁ : Shape)
      (w : Nat) (ts revMid : List Stmt) (placeAfter : Bool) (block : List Stmt) (k : Nat)
      (mid tail : List Stmt),
      findPartnerWith ledgerMode D₀ D₁ f nextVar g₁ name₁ args₁ outs₁ sh₁ w ts revMid =
        some (placeAfter, block, k, mid, tail) →
      ∃ g₂ name₂ args₂ outs₂ sh₂,
        revMid.reverse ++ ts = mid ++ Stmt.witness g₂ name₂ args₂ outs₂ sh₂ :: tail ∧
        (if placeAfter then
          outs₁ = [] ∧ outs₂ = [] ∧
          Bounds.isBit f g₁ = true ∧ Bounds.totalB f g₁ = true ∧ (D₀.isNot g₂ g₁ || D₀.isNot g₁ g₂) = true ∧
          midCommutableWith ledgerMode D₀ g₂ (.witness g₁ name₁ args₁ outs₁ sh₁) mid = true ∧
          tryMergeWitnesses (LedgerIfMerge.defsAfterList D₀ mid) (LedgerIfMerge.boundsAfterList f mid)
            nextVar g₁ name₁ args₁ outs₁ sh₁ g₂ name₂ args₂ outs₂ sh₂ = some (block, k)
         else
          midCommutableWith ledgerMode D₁ g₁ (.witness g₂ name₂ args₂ outs₂ sh₂) mid = true ∧
          tryMergeWitnesses D₁ f nextVar g₁ name₁ args₁ outs₁ sh₁ g₂ name₂ args₂ outs₂ sh₂ = some (block, k))
  | _, _, _, _, _, _, _, _, _, _, [], _, _, _, _, _, _, h => by simp [findPartnerWith] at h
  | _, _, _, _, _, _, _, _, _, 0, _ :: _, _, _, _, _, _, _, h => by simp [findPartnerWith] at h
  | D₀, D₁, f, nextVar, g₁, name₁, args₁, outs₁, sh₁, w + 1, t :: ts, revMid,
      placeAfter, block, k, mid, tail, h => by
      simp only [findPartnerWith] at h
      have ih_case (hc : findPartnerWith ledgerMode D₀ D₁ f nextVar g₁ name₁ args₁ outs₁ sh₁ w ts (t :: revMid) =
          some (placeAfter, block, k, mid, tail)) :
          ∃ g₂ name₂ args₂ outs₂ sh₂,
            revMid.reverse ++ t :: ts = mid ++ Stmt.witness g₂ name₂ args₂ outs₂ sh₂ :: tail ∧
            (if placeAfter then
              outs₁ = [] ∧ outs₂ = [] ∧
              Bounds.isBit f g₁ = true ∧ Bounds.totalB f g₁ = true ∧ (D₀.isNot g₂ g₁ || D₀.isNot g₁ g₂) = true ∧
              midCommutableWith ledgerMode D₀ g₂ (.witness g₁ name₁ args₁ outs₁ sh₁) mid = true ∧
              tryMergeWitnesses (LedgerIfMerge.defsAfterList D₀ mid) (LedgerIfMerge.boundsAfterList f mid)
                nextVar g₁ name₁ args₁ outs₁ sh₁ g₂ name₂ args₂ outs₂ sh₂ = some (block, k)
             else
              midCommutableWith ledgerMode D₁ g₁ (.witness g₂ name₂ args₂ outs₂ sh₂) mid = true ∧
              tryMergeWitnesses D₁ f nextVar g₁ name₁ args₁ outs₁ sh₁ g₂ name₂ args₂ outs₂ sh₂ = some (block, k)) := by
        obtain ⟨g₂, n₂, a₂, o₂, s₂, hsplit, hpair⟩ :=
          findPartnerWith_spec ledgerMode D₀ D₁ f nextVar g₁ name₁ args₁ outs₁ sh₁
            w ts (t :: revMid) placeAfter block k mid tail hc
        refine ⟨g₂, n₂, a₂, o₂, s₂, ?_, hpair⟩
        simpa [List.reverse_cons, List.append_assoc] using hsplit
      cases t with
      | bind _ _ _ | assert _ _ | constrain _ _ | ledger _ _ _ =>
          exact ih_case h
      | witness g₂ name₂ args₂ outs₂ sh₂ =>
          simp only at h
          split at h
          · cases hleft : (if midCommutableWith ledgerMode D₁ g₁ (.witness g₂ name₂ args₂ outs₂ sh₂) revMid.reverse then
                (tryMergeWitnesses D₁ f nextVar g₁ name₁ args₁ outs₁ sh₁ g₂ name₂ args₂ outs₂ sh₂).map
                  fun (block, k) => (false, block, k, revMid.reverse, ts)
              else none) with
            | some lres =>
                rw [hleft] at h
                simp only [Option.some.injEq] at h
                subst h
                split at hleft
                · next hmc =>
                  cases htm : tryMergeWitnesses D₁ f nextVar g₁ name₁ args₁ outs₁ sh₁ g₂ name₂ args₂ outs₂ sh₂ with
                  | none => simp [htm] at hleft
                  | some bk =>
                      simp only [htm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hleft
                      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hleft
                      exact ⟨g₂, name₂, args₂, outs₂, sh₂, rfl, hmc, htm⟩
                · simp at hleft
            | none =>
                rw [hleft] at h
                simp only at h
                by_cases hcond : (outs₁.isEmpty && outs₂.isEmpty && Bounds.isBit f g₁ && Bounds.totalB f g₁ &&
                    (D₀.isNot g₂ g₁ || D₀.isNot g₁ g₂) &&
                    midCommutableWith ledgerMode D₀ g₂ (.witness g₁ name₁ args₁ outs₁ sh₁) revMid.reverse) = true
                · simp only [hcond, ite_true] at h
                  simp only [Bool.and_eq_true, List.isEmpty_iff] at hcond
                  obtain ⟨⟨⟨⟨⟨ho1, ho2⟩, hbit⟩, htot⟩, hnot⟩, hmr⟩ := hcond
                  cases htm : tryMergeWitnesses (LedgerIfMerge.defsAfterList D₀ revMid.reverse)
                      (LedgerIfMerge.boundsAfterList f revMid.reverse) nextVar
                      g₁ name₁ args₁ outs₁ sh₁ g₂ name₂ args₂ outs₂ sh₂ with
                  | none => simp [htm] at h; exact ih_case h
                  | some bk =>
                      simp only [htm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
                      exact ⟨g₂, name₂, args₂, outs₂, sh₂, rfl, ho1, ho2, hbit, htot, hnot, hmr, htm⟩
                · simp only [hcond, ite_false, Bool.false_eq_true] at h
                  exact ih_case h
          · exact ih_case h

private abbrev findPartner_spec := findPartnerWith_spec false

private theorem defsAfter_witness_nil (D : Defs) (g : Expr) (nm : String)
    (args : List Expr) (sh : Shape) :
    D.after (.witness g nm args [] sh) = D := by
  simp [Defs.after, Stmt.binds]

private theorem varsBelow_subset {cap : Var} {xs ys : List Stmt}
    (h : VarsBelow cap ys) (hsub : ∀ s ∈ xs, s ∈ ys) : VarsBelow cap xs :=
  fun s hs => h s (hsub s hs)

private theorem mergeGo_exec (p : Prims) :
    ∀ (fuel : Nat) (D : Defs) (f : Bounds.UB) (nextVar cap : Var) (l : List Stmt)
      (_hcap : VarsBelow cap l) (_hcap_le : cap ≤ nextVar)
      (s₁ s₂ : RunState) (_hD : D.Valid p s₂.env) (_hf : Bounds.Holds s₂.env f)
      (_hagree : RunAgreeBelow cap s₁ s₂),
      RunAgreeBelowOpt cap (execAll p l s₁) (execAll p (mergeGo fuel D f nextVar l) s₂)
  | 0, _, _, _, cap, l, hcap, _, s₁, s₂, _, _, hagree =>
      execAll_agreeBelow p l hcap hagree
  | _ + 1, _, _, _, _, [], _, _, s₁, s₂, _, _, hagree => hagree
  | fuel + 1, D, f, nextVar, cap, s :: rest, hcap, hcap_le, s₁, s₂, hD, hf, hagree => by
      have hcap_s : ∀ v ∈ s.mUses, v < cap := fun v hv =>
        hcap s (List.mem_cons_self ..) v (by simp [hv])
      have hcap_rest : VarsBelow cap rest :=
        varsBelow_subset hcap (fun x hx => List.mem_cons_of_mem _ hx)
      have skipCase (s₀ : Stmt) (hcs : ∀ v ∈ s₀.mUses, v < cap)
          (hcr : VarsBelow cap rest) (hcle : cap ≤ nextVar)
          (hDa : D.Valid p s₂.env) (hfa : Bounds.Holds s₂.env f)
          (hag : RunAgreeBelow cap s₁ s₂) :
          RunAgreeBelowOpt cap (execAll p (s₀ :: rest) s₁)
            (execAll p (s₀ :: mergeGo fuel (D.after s₀) (Bounds.stmt f s₀).2 nextVar rest) s₂) := by
        have hstep := stmt_exec_agreeBelow p hag hcs
        simp only [execAll, Option.bind_eq_bind]
        cases h1 : s₀.exec p s₁ with
        | none =>
            cases h2 : s₀.exec p s₂ with
            | none => simp [RunAgreeBelowOpt]
            | some _ => rw [h1, h2] at hstep; exact False.elim hstep
        | some sm₁ =>
            cases h2 : s₀.exec p s₂ with
            | none => rw [h1, h2] at hstep; exact False.elim hstep
            | some sm₂ =>
                rw [h1, h2] at hstep
                exact mergeGo_exec p fuel (D.after s₀) (Bounds.stmt f s₀).2 nextVar cap rest hcr hcle
                  sm₁ sm₂ (Defs.valid_after (exec_stepOK p) hDa h2)
                  ((Bounds.stmt_exec p hfa s₀).2 sm₂ h2) hstep
      cases s with
      | bind bv bh be =>
          simp only [mergeGo, mergeGoWith]
          exact skipCase (.bind bv bh be) hcap_s hcap_rest hcap_le hD hf hagree
      | assert ac am =>
          simp only [mergeGo, mergeGoWith]
          exact skipCase (.assert ac am) hcap_s hcap_rest hcap_le hD hf hagree
      | constrain ce cr =>
          simp only [mergeGo, mergeGoWith]
          exact skipCase (.constrain ce cr) hcap_s hcap_rest hcap_le hD hf hagree
      | ledger lg lrs lops =>
          simp only [mergeGo, mergeGoWith]
          exact skipCase (.ledger lg lrs lops) hcap_s hcap_rest hcap_le hD hf hagree
      | witness g₁ name₁ args₁ outs₁ sh₁ =>
          simp only [mergeGo, mergeGoWith]
          cases hfp : findPartnerWith false D (D.after (.witness g₁ name₁ args₁ outs₁ sh₁)) f nextVar
              g₁ name₁ args₁ outs₁ sh₁ (mergeWindow + 1) rest [] with
          | none =>
              simp only
              exact skipCase (.witness g₁ name₁ args₁ outs₁ sh₁) hcap_s hcap_rest hcap_le hD hf hagree
          | some res =>
              rcases res with ⟨placeAfter, block, k, mid, tail⟩
              simp only
              obtain ⟨g₂, name₂, args₂, outs₂, sh₂, hsplit, hpair⟩ :=
                findPartnerWith_spec false D _ f nextVar g₁ name₁ args₁ outs₁ sh₁
                  (mergeWindow + 1) rest [] placeAfter block k mid tail hfp
              simp only [List.reverse_nil, List.nil_append] at hsplit
              have hvars12 : VarsBelow cap [Stmt.witness g₁ name₁ args₁ outs₁ sh₁,
                  Stmt.witness g₂ name₂ args₂ outs₂ sh₂] := by
                intro x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact hcap _ (List.mem_cons_self ..)
                · refine hcap _ (List.mem_cons_of_mem _ ?_)
                  rw [hsplit]; simp
              have hmid_mem : ∀ x ∈ mid, x ∈ rest := fun x hx => by rw [hsplit]; simp [hx]
              have htail_mem : ∀ x ∈ tail, x ∈ rest := fun x hx => by rw [hsplit]; simp [hx]
              have hstepA : RunAgreeBelowOpt cap
                  (execAll p (Stmt.witness g₁ name₁ args₁ outs₁ sh₁ :: rest) s₁)
                  (execAll p (Stmt.witness g₁ name₁ args₁ outs₁ sh₁ :: rest) s₂) :=
                execAll_agreeBelow p _ hcap hagree
              cases placeAfter with
              | false =>
                  simp only [ite_false, Bool.false_eq_true] at hpair ⊢
                  obtain ⟨hmid, htm⟩ := hpair
                  have mp := tryMergeWitnesses_props htm
                  have hvars_mt : VarsBelow cap (mid ++ tail) :=
                    varsBelow_subset hcap_rest fun x hx => by
                      rcases List.mem_append.mp hx with xm | xt
                      · exact hmid_mem x xm
                      · exact htail_mem x xt
                  have hD₁ : (D.after (.witness g₁ name₁ args₁ outs₁ sh₁)).Valid p s₂.env :=
                    defs_valid_forget p hD g₁ name₁ args₁ outs₁ sh₁
                  have hguards := compGuards_eval hD₁ hf mp.hbit mp.htot_g1 mp.hnot
                  have hmid_comm : execAll p (Stmt.witness g₁ name₁ args₁ outs₁ sh₁ :: rest) s₂ =
                      (execAll p [Stmt.witness g₁ name₁ args₁ outs₁ sh₁,
                        Stmt.witness g₂ name₂ args₂ outs₂ sh₂] s₂).bind
                        (fun sa => execAll p (mid ++ tail) sa) := by
                    have happ : mid ++ Stmt.witness g₂ name₂ args₂ outs₂ sh₂ :: tail =
                        (mid ++ [Stmt.witness g₂ name₂ args₂ outs₂ sh₂]) ++ tail := by simp [List.append_assoc]
                    rw [execAll]
                    simp only [Option.bind_eq_bind]
                    cases hw1 : (Stmt.witness g₁ name₁ args₁ outs₁ sh₁).exec p s₂ with
                    | none => simp [execAll, hw1, Option.bind_eq_bind]
                    | some sm₁ =>
                        rw [hsplit, happ]
                        simp only [Option.bind_some]
                        have hg_sm1 : (g₁.eval p sm₁.env = some 1 ∧ g₂.eval p sm₁.env = some 0) ∨
                            (g₁.eval p sm₁.env = some 0 ∧ g₂.eval p sm₁.env = some 1) := by
                          have hk1 : ∀ v, v ∉ outs₁.map Prod.fst → sm₁.env v = s₂.env v :=
                            fun v hv => (exec_stepOK p).keeps s₂ sm₁ _ hw1 v (by simpa [Stmt.binds] using hv)
                          have he1 : g₁.eval p sm₁.env = g₁.eval p s₂.env :=
                            Expr.eval_congr_vars p g₁ fun v hv => hk1 v (fun hm => mp.hdisj_1g1 v hm hv)
                          have he2 : g₂.eval p sm₁.env = g₂.eval p s₂.env :=
                            Expr.eval_congr_vars p g₂ fun v hv => hk1 v (fun hm => mp.hdisj_1g2 v hm hv)
                          rcases hguards with ⟨a, b⟩ | ⟨a, b⟩
                          · exact Or.inl ⟨he1.trans a, he2.trans b⟩
                          · exact Or.inr ⟨he1.trans a, he2.trans b⟩
                        have hD_sm1 : (D.after (.witness g₁ name₁ args₁ outs₁ sh₁)).Valid p sm₁.env :=
                          Defs.valid_after (exec_stepOK p) hD hw1
                        rw [execAll_append, mid_commute_exec p mp.h0₂ mid
                          (D.after (.witness g₁ name₁ args₁ outs₁ sh₁)) sm₁ hmid hD_sm1 hg_sm1]
                        simp only [execAll, hw1, Option.bind_eq_bind, Option.bind_some,
                          Option.bind_assoc, execAll_append]
                  have hmblk := mergeBlock_exec p hvars12 hcap_le s₂ hD hf htm
                  have hstepB : RunAgreeBelowOpt cap
                      (execAll p (Stmt.witness g₁ name₁ args₁ outs₁ sh₁ :: rest) s₂)
                      (execAll p (block ++ mergeGo fuel (LedgerIfMerge.defsAfterList D block)
                        (LedgerIfMerge.boundsAfterList f block) (nextVar + k) (mid ++ tail)) s₂) := by
                    rw [hmid_comm, execAll_append]
                    cases ha : execAll p [Stmt.witness g₁ name₁ args₁ outs₁ sh₁,
                        Stmt.witness g₂ name₂ args₂ outs₂ sh₂] s₂ with
                    | none =>
                        rw [ha] at hmblk
                        cases hb : execAll p block s₂ with
                        | none => simp [RunAgreeBelowOpt]
                        | some _ => rw [hb] at hmblk; exact False.elim hmblk
                    | some sa =>
                        rw [ha] at hmblk
                        cases hb : execAll p block s₂ with
                        | none => rw [hb] at hmblk; exact False.elim hmblk
                        | some sb =>
                            rw [hb] at hmblk
                            simp only [Option.bind_some]
                            exact mergeGo_exec p fuel (LedgerIfMerge.defsAfterList D block)
                              (LedgerIfMerge.boundsAfterList f block) (nextVar + k) cap (mid ++ tail)
                              hvars_mt (Nat.le_trans hcap_le (Nat.le_add_right _ _)) sa sb
                              (defsAfterList_exec block D s₂ sb hD hb)
                              (boundsAfterList_exec block f s₂ sb hf hb) hmblk
                  exact runAgreeBelowOpt_trans hstepA hstepB
              | true =>
                  simp only [ite_true] at hpair ⊢
                  obtain ⟨ho1, _, hbit, htot, hnot, hmid, htm⟩ := hpair
                  have hvars_tail : VarsBelow cap tail := varsBelow_subset hcap_rest htail_mem
                  have h0₁ : outs₁.all (fun (_, r) => r.all (fun rng => rng.holds 0)) = true := by
                    simp [ho1]
                  have hguards := compGuards_eval hD hf hbit htot ((Bool.or_eq_true _ _).mp hnot)
                  have hmid_comm : execAll p (Stmt.witness g₁ name₁ args₁ outs₁ sh₁ :: rest) s₂ =
                      (execAll p mid s₂).bind fun sm =>
                        (execAll p [Stmt.witness g₁ name₁ args₁ outs₁ sh₁,
                          Stmt.witness g₂ name₂ args₂ outs₂ sh₂] sm).bind fun sa =>
                          execAll p tail sa := by
                    have happ1 : Stmt.witness g₁ name₁ args₁ outs₁ sh₁ :: (mid ++ Stmt.witness g₂ name₂ args₂ outs₂ sh₂ :: tail) =
                        (Stmt.witness g₁ name₁ args₁ outs₁ sh₁ :: mid) ++ (Stmt.witness g₂ name₂ args₂ outs₂ sh₂ :: tail) := by
                      simp [List.cons_append]
                    have happ2 : (mid ++ [Stmt.witness g₁ name₁ args₁ outs₁ sh₁]) ++ (Stmt.witness g₂ name₂ args₂ outs₂ sh₂ :: tail) =
                        mid ++ ([Stmt.witness g₁ name₁ args₁ outs₁ sh₁, Stmt.witness g₂ name₂ args₂ outs₂ sh₂] ++ tail) := by
                      simp [List.append_assoc]
                    rw [hsplit, happ1, execAll_append, mid_commute_right_exec p h0₁ mid D s₂ hmid hD hguards,
                        ← execAll_append, happ2, execAll_append]
                    cases execAll p mid s₂ with
                    | none => simp
                    | some sm => simp [execAll, Option.bind_assoc]
                  have hstepB : RunAgreeBelowOpt cap
                      (execAll p (Stmt.witness g₁ name₁ args₁ outs₁ sh₁ :: rest) s₂)
                      (execAll p (mid ++ block ++ mergeGo fuel
                        (LedgerIfMerge.defsAfterList (LedgerIfMerge.defsAfterList D mid) block)
                        (LedgerIfMerge.boundsAfterList (LedgerIfMerge.boundsAfterList f mid) block)
                        (nextVar + k) tail) s₂) := by
                    rw [hmid_comm]
                    simp only [List.append_assoc, execAll_append]
                    cases hm : execAll p mid s₂ with
                    | none => simp [RunAgreeBelowOpt]
                    | some sm =>
                        simp only [Option.bind_some]
                        rw [execAll_append]
                        have hDmid := defsAfterList_exec mid D s₂ sm hD hm
                        have hfmid := boundsAfterList_exec mid f s₂ sm hf hm
                        have htm' : tryMergeWitnesses ((LedgerIfMerge.defsAfterList D mid).after (.witness g₁ name₁ args₁ outs₁ sh₁))
                            (LedgerIfMerge.boundsAfterList f mid) nextVar g₁ name₁ args₁ outs₁ sh₁ g₂ name₂ args₂ outs₂ sh₂ = some (block, k) := by
                          simpa [ho1, defsAfter_witness_nil] using htm
                        have hmblk := mergeBlock_exec p hvars12 hcap_le sm hDmid hfmid htm'
                        cases ha : execAll p [Stmt.witness g₁ name₁ args₁ outs₁ sh₁,
                            Stmt.witness g₂ name₂ args₂ outs₂ sh₂] sm with
                        | none =>
                            rw [ha] at hmblk
                            cases hb : execAll p block sm with
                            | none => simp [RunAgreeBelowOpt]
                            | some _ => rw [hb] at hmblk; exact False.elim hmblk
                        | some sa =>
                            rw [ha] at hmblk
                            cases hb : execAll p block sm with
                            | none => rw [hb] at hmblk; exact False.elim hmblk
                            | some sb =>
                                rw [hb] at hmblk
                                simp only [Option.bind_some]
                                exact mergeGo_exec p fuel
                                  (LedgerIfMerge.defsAfterList (LedgerIfMerge.defsAfterList D mid) block)
                                  (LedgerIfMerge.boundsAfterList (LedgerIfMerge.boundsAfterList f mid) block)
                                  (nextVar + k) cap tail hvars_tail (Nat.le_trans hcap_le (Nat.le_add_right _ _))
                                  sa sb (defsAfterList_exec block _ sm sb hDmid hb)
                                  (boundsAfterList_exec block _ sm sb hfmid hb) hmblk
                  exact runAgreeBelowOpt_trans hstepA hstepB

private theorem mergeGoWith_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (ledgerMode : Bool)
    (hIso : ledgerMode = true → ∀ nm, Exec.witnessClass nm = .isolated → Exec.Isolated O.witness nm) :
    ∀ (fuel : Nat) (D : Defs) (f : Bounds.UB) (nextVar cap : Var) (l : List Stmt)
      (_hcap : VarsBelow cap l) (_hcap_le : cap ≤ nextVar)
      (s₁ s₂ : Exec.State ω σ) (_hD : D.Valid p s₂.env) (_hf : Bounds.Holds s₂.env f)
      (_hagree : ExecAgreeBelow cap s₁ s₂),
      ExecAgreeBelowOpt cap (Exec.steps p O l s₁)
        (Exec.steps p O (mergeGoWith ledgerMode fuel D f nextVar l) s₂)
  | 0, _, _, _, cap, l, hcap, _, s₁, s₂, _, _, hagree =>
      steps_agreeBelow p O l hcap hagree
  | _ + 1, _, _, _, _, [], _, _, s₁, s₂, _, _, hagree => hagree
  | fuel + 1, D, f, nextVar, cap, s :: rest, hcap, hcap_le, s₁, s₂, hD, hf, hagree => by
      have hcap_s : ∀ v ∈ s.mUses, v < cap := fun v hv =>
        hcap s (List.mem_cons_self ..) v (by simp [hv])
      have hcap_rest : VarsBelow cap rest :=
        varsBelow_subset hcap (fun x hx => List.mem_cons_of_mem _ hx)
      have skipCase (s₀ : Stmt) (hcs : ∀ v ∈ s₀.mUses, v < cap)
          (hcr : VarsBelow cap rest) (hcle : cap ≤ nextVar)
          (hDa : D.Valid p s₂.env) (hfa : Bounds.Holds s₂.env f)
          (hag : ExecAgreeBelow cap s₁ s₂) :
          ExecAgreeBelowOpt cap (Exec.steps p O (s₀ :: rest) s₁)
            (Exec.steps p O (s₀ :: mergeGoWith ledgerMode fuel (D.after s₀) (Bounds.stmt f s₀).2 nextVar rest) s₂) := by
        have hstep := stmt_step_agreeBelow p O hag hcs
        simp only [Exec.steps, Option.bind_eq_bind]
        cases h1 : Exec.step p O s₁ s₀ with
        | none =>
            cases h2 : Exec.step p O s₂ s₀ with
            | none => simp [ExecAgreeBelowOpt]
            | some _ => rw [h1, h2] at hstep; exact False.elim hstep
        | some sm₁ =>
            cases h2 : Exec.step p O s₂ s₀ with
            | none => rw [h1, h2] at hstep; exact False.elim hstep
            | some sm₂ =>
                rw [h1, h2] at hstep
                exact mergeGoWith_steps p O ledgerMode hIso fuel (D.after s₀) (Bounds.stmt f s₀).2 nextVar cap rest hcr hcle
                  sm₁ sm₂ (Defs.valid_after (stepOK_exec p O) hDa h2)
                  ((Bounds.stmt_step p O hf s₀).2 sm₂ h2) hstep
      cases s with
      | bind bv bh be =>
          simp only [mergeGoWith]
          exact skipCase (.bind bv bh be) hcap_s hcap_rest hcap_le hD hf hagree
      | assert ac am =>
          simp only [mergeGoWith]
          exact skipCase (.assert ac am) hcap_s hcap_rest hcap_le hD hf hagree
      | constrain ce cr =>
          simp only [mergeGoWith]
          exact skipCase (.constrain ce cr) hcap_s hcap_rest hcap_le hD hf hagree
      | ledger lg lrs lops =>
          simp only [mergeGoWith]
          exact skipCase (.ledger lg lrs lops) hcap_s hcap_rest hcap_le hD hf hagree
      | witness g₁ name₁ args₁ outs₁ sh₁ =>
          simp only [mergeGoWith]
          cases hfp : findPartnerWith ledgerMode D (D.after (.witness g₁ name₁ args₁ outs₁ sh₁)) f nextVar
              g₁ name₁ args₁ outs₁ sh₁ (mergeWindow + 1) rest [] with
          | none =>
              simp only
              exact skipCase (.witness g₁ name₁ args₁ outs₁ sh₁) hcap_s hcap_rest hcap_le hD hf hagree
          | some res =>
              rcases res with ⟨placeAfter, block, k, mid, tail⟩
              simp only
              obtain ⟨g₂, name₂, args₂, outs₂, sh₂, hsplit, hpair⟩ :=
                findPartnerWith_spec ledgerMode D _ f nextVar g₁ name₁ args₁ outs₁ sh₁
                  (mergeWindow + 1) rest [] placeAfter block k mid tail hfp
              simp only [List.reverse_nil, List.nil_append] at hsplit
              have hvars12 : VarsBelow cap [Stmt.witness g₁ name₁ args₁ outs₁ sh₁,
                  Stmt.witness g₂ name₂ args₂ outs₂ sh₂] := by
                intro x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact hcap _ (List.mem_cons_self ..)
                · refine hcap _ (List.mem_cons_of_mem _ ?_)
                  rw [hsplit]; simp
              have hmid_mem : ∀ x ∈ mid, x ∈ rest := fun x hx => by rw [hsplit]; simp [hx]
              have htail_mem : ∀ x ∈ tail, x ∈ rest := fun x hx => by rw [hsplit]; simp [hx]
              have hstepA : ExecAgreeBelowOpt cap
                  (Exec.steps p O (Stmt.witness g₁ name₁ args₁ outs₁ sh₁ :: rest) s₁)
                  (Exec.steps p O (Stmt.witness g₁ name₁ args₁ outs₁ sh₁ :: rest) s₂) :=
                steps_agreeBelow p O _ hcap hagree
              cases placeAfter with
              | false =>
                  simp only [ite_false, Bool.false_eq_true] at hpair ⊢
                  obtain ⟨hmid, htm⟩ := hpair
                  have mp := tryMergeWitnesses_props htm
                  have hvars_mt : VarsBelow cap (mid ++ tail) :=
                    varsBelow_subset hcap_rest fun x hx => by
                      rcases List.mem_append.mp hx with xm | xt
                      · exact hmid_mem x xm
                      · exact htail_mem x xt
                  have hD₁ : (D.after (.witness g₁ name₁ args₁ outs₁ sh₁)).Valid p s₂.env :=
                    defs_valid_forget p hD g₁ name₁ args₁ outs₁ sh₁
                  have hguards := compGuards_eval hD₁ hf mp.hbit mp.htot_g1 mp.hnot
                  have hmid_comm : Exec.steps p O (Stmt.witness g₁ name₁ args₁ outs₁ sh₁ :: rest) s₂ =
                      (Exec.steps p O [Stmt.witness g₁ name₁ args₁ outs₁ sh₁,
                        Stmt.witness g₂ name₂ args₂ outs₂ sh₂] s₂).bind
                        (fun sa => Exec.steps p O (mid ++ tail) sa) := by
                    have happ : mid ++ Stmt.witness g₂ name₂ args₂ outs₂ sh₂ :: tail =
                        (mid ++ [Stmt.witness g₂ name₂ args₂ outs₂ sh₂]) ++ tail := by simp [List.append_assoc]
                    rw [Exec.steps]
                    simp only [Option.bind_eq_bind]
                    cases hw1 : Exec.step p O s₂ (.witness g₁ name₁ args₁ outs₁ sh₁) with
                    | none => simp [Exec.steps, hw1, Option.bind_eq_bind]
                    | some sm₁ =>
                        rw [hsplit, happ]
                        simp only [Option.bind_some]
                        have hg_sm1 : (g₁.eval p sm₁.env = some 1 ∧ g₂.eval p sm₁.env = some 0) ∨
                            (g₁.eval p sm₁.env = some 0 ∧ g₂.eval p sm₁.env = some 1) := by
                          have hk1 : ∀ v, v ∉ outs₁.map Prod.fst → sm₁.env v = s₂.env v :=
                            fun v hv => (stepOK_exec p O).keeps s₂ sm₁ _ hw1 v (by simpa [Stmt.binds] using hv)
                          have he1 : g₁.eval p sm₁.env = g₁.eval p s₂.env :=
                            Expr.eval_congr_vars p g₁ fun v hv => hk1 v (fun hm => mp.hdisj_1g1 v hm hv)
                          have he2 : g₂.eval p sm₁.env = g₂.eval p s₂.env :=
                            Expr.eval_congr_vars p g₂ fun v hv => hk1 v (fun hm => mp.hdisj_1g2 v hm hv)
                          rcases hguards with ⟨a, b⟩ | ⟨a, b⟩
                          · exact Or.inl ⟨he1.trans a, he2.trans b⟩
                          · exact Or.inr ⟨he1.trans a, he2.trans b⟩
                        have hD_sm1 : (D.after (.witness g₁ name₁ args₁ outs₁ sh₁)).Valid p sm₁.env :=
                          Defs.valid_after (stepOK_exec p O) hD hw1
                        rw [steps_append, mid_commute_steps p O ledgerMode (fun h hl => hIso h name₂ hl) mp.h0₂ mid
                          (D.after (.witness g₁ name₁ args₁ outs₁ sh₁)) sm₁ hmid hD_sm1 hg_sm1]
                        simp only [Exec.steps, hw1, Option.bind_eq_bind, Option.bind_some,
                          Option.bind_assoc, steps_append]
                  have hmblk := mergeBlock_steps p O hvars12 hcap_le s₂ hD hf htm
                  have hstepB : ExecAgreeBelowOpt cap
                      (Exec.steps p O (Stmt.witness g₁ name₁ args₁ outs₁ sh₁ :: rest) s₂)
                      (Exec.steps p O (block ++ mergeGoWith ledgerMode fuel (LedgerIfMerge.defsAfterList D block)
                        (LedgerIfMerge.boundsAfterList f block) (nextVar + k) (mid ++ tail)) s₂) := by
                    rw [hmid_comm, steps_append]
                    cases ha : Exec.steps p O [Stmt.witness g₁ name₁ args₁ outs₁ sh₁,
                        Stmt.witness g₂ name₂ args₂ outs₂ sh₂] s₂ with
                    | none =>
                        rw [ha] at hmblk
                        cases hb : Exec.steps p O block s₂ with
                        | none => simp [ExecAgreeBelowOpt]
                        | some _ => rw [hb] at hmblk; exact False.elim hmblk
                    | some sa =>
                        rw [ha] at hmblk
                        cases hb : Exec.steps p O block s₂ with
                        | none => rw [hb] at hmblk; exact False.elim hmblk
                        | some sb =>
                            rw [hb] at hmblk
                            simp only [Option.bind_some]
                            exact mergeGoWith_steps p O ledgerMode hIso fuel (LedgerIfMerge.defsAfterList D block)
                              (LedgerIfMerge.boundsAfterList f block) (nextVar + k) cap (mid ++ tail)
                              hvars_mt (Nat.le_trans hcap_le (Nat.le_add_right _ _)) sa sb
                              (defsAfterList_steps p O block D s₂ sb hD hb)
                              (boundsAfterList_steps p O block f s₂ sb hf hb) hmblk
                  exact execAgreeBelowOpt_trans hstepA hstepB
              | true =>
                  simp only [ite_true] at hpair ⊢
                  obtain ⟨ho1, _, hbit, htot, hnot, hmid, htm⟩ := hpair
                  have hvars_tail : VarsBelow cap tail := varsBelow_subset hcap_rest htail_mem
                  have h0₁ : outs₁.all (fun (_, r) => r.all (fun rng => rng.holds 0)) = true := by
                    simp [ho1]
                  have hguards := compGuards_eval hD hf hbit htot ((Bool.or_eq_true _ _).mp hnot)
                  have hmid_comm : Exec.steps p O (Stmt.witness g₁ name₁ args₁ outs₁ sh₁ :: rest) s₂ =
                      (Exec.steps p O mid s₂).bind fun sm =>
                        (Exec.steps p O [Stmt.witness g₁ name₁ args₁ outs₁ sh₁,
                          Stmt.witness g₂ name₂ args₂ outs₂ sh₂] sm).bind fun sa =>
                          Exec.steps p O tail sa := by
                    have happ1 : Stmt.witness g₁ name₁ args₁ outs₁ sh₁ :: (mid ++ Stmt.witness g₂ name₂ args₂ outs₂ sh₂ :: tail) =
                        (Stmt.witness g₁ name₁ args₁ outs₁ sh₁ :: mid) ++ (Stmt.witness g₂ name₂ args₂ outs₂ sh₂ :: tail) := by
                      simp [List.cons_append]
                    have happ2 : (mid ++ [Stmt.witness g₁ name₁ args₁ outs₁ sh₁]) ++ (Stmt.witness g₂ name₂ args₂ outs₂ sh₂ :: tail) =
                        mid ++ ([Stmt.witness g₁ name₁ args₁ outs₁ sh₁, Stmt.witness g₂ name₂ args₂ outs₂ sh₂] ++ tail) := by
                      simp [List.append_assoc]
                    rw [hsplit, happ1, steps_append,
                        mid_commute_right_steps p O ledgerMode (fun h hl => hIso h name₁ hl) h0₁ mid D s₂ hmid hD hguards,
                        ← steps_append, happ2, steps_append]
                    cases Exec.steps p O mid s₂ with
                    | none => simp
                    | some sm => simp [Exec.steps, Option.bind_assoc]
                  have hstepB : ExecAgreeBelowOpt cap
                      (Exec.steps p O (Stmt.witness g₁ name₁ args₁ outs₁ sh₁ :: rest) s₂)
                      (Exec.steps p O (mid ++ block ++ mergeGoWith ledgerMode fuel
                        (LedgerIfMerge.defsAfterList (LedgerIfMerge.defsAfterList D mid) block)
                        (LedgerIfMerge.boundsAfterList (LedgerIfMerge.boundsAfterList f mid) block)
                        (nextVar + k) tail) s₂) := by
                    rw [hmid_comm]
                    simp only [List.append_assoc, steps_append]
                    cases hm : Exec.steps p O mid s₂ with
                    | none => simp [ExecAgreeBelowOpt]
                    | some sm =>
                        simp only [Option.bind_some]
                        rw [steps_append]
                        have hDmid := defsAfterList_steps p O mid D s₂ sm hD hm
                        have hfmid := boundsAfterList_steps p O mid f s₂ sm hf hm
                        have htm' : tryMergeWitnesses ((LedgerIfMerge.defsAfterList D mid).after (.witness g₁ name₁ args₁ outs₁ sh₁))
                            (LedgerIfMerge.boundsAfterList f mid) nextVar g₁ name₁ args₁ outs₁ sh₁ g₂ name₂ args₂ outs₂ sh₂ = some (block, k) := by
                          simpa [ho1, defsAfter_witness_nil] using htm
                        have hmblk := mergeBlock_steps p O hvars12 hcap_le sm hDmid hfmid htm'
                        cases ha : Exec.steps p O [Stmt.witness g₁ name₁ args₁ outs₁ sh₁,
                            Stmt.witness g₂ name₂ args₂ outs₂ sh₂] sm with
                        | none =>
                            rw [ha] at hmblk
                            cases hb : Exec.steps p O block sm with
                            | none => simp [ExecAgreeBelowOpt]
                            | some _ => rw [hb] at hmblk; exact False.elim hmblk
                        | some sa =>
                            rw [ha] at hmblk
                            cases hb : Exec.steps p O block sm with
                            | none => rw [hb] at hmblk; exact False.elim hmblk
                            | some sb =>
                                rw [hb] at hmblk
                                simp only [Option.bind_some]
                                exact mergeGoWith_steps p O ledgerMode hIso fuel
                                  (LedgerIfMerge.defsAfterList (LedgerIfMerge.defsAfterList D mid) block)
                                  (LedgerIfMerge.boundsAfterList (LedgerIfMerge.boundsAfterList f mid) block)
                                  (nextVar + k) cap tail hvars_tail (Nat.le_trans hcap_le (Nat.le_add_right _ _))
                                  sa sb (defsAfterList_steps p O block _ sm sb hDmid hb)
                                  (boundsAfterList_steps p O block _ sm sb hfmid hb) hmblk
                  exact execAgreeBelowOpt_trans hstepA hstepB

private theorem mergeGoWith_ledgerProblem (ledgerMode : Bool) :
    ∀ (fuel : Nat) (D : Defs) (f : Bounds.UB) (nextVar : Var) (l : List Stmt),
      (∀ s ∈ l, s.ledgerProblem = none) →
      ∀ s ∈ mergeGoWith ledgerMode fuel D f nextVar l, s.ledgerProblem = none
  | 0, _, _, _, _, h => h
  | _ + 1, _, _, _, [], _ => fun _ hs => by simp [mergeGoWith] at hs
  | fuel + 1, D, f, nextVar, s :: rest, h => by
      have hrest : ∀ x ∈ rest, x.ledgerProblem = none := fun x hx => h x (by simp [hx])
      have hs0 := h s (by simp)
      cases s with
      | bind bv bh be =>
          intro x hx
          simp only [mergeGoWith, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hs0
          · exact mergeGoWith_ledgerProblem ledgerMode fuel (D.after _) (Bounds.stmt f _).2 nextVar rest hrest x hx
      | assert ac am =>
          intro x hx
          simp only [mergeGoWith, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hs0
          · exact mergeGoWith_ledgerProblem ledgerMode fuel (D.after _) (Bounds.stmt f _).2 nextVar rest hrest x hx
      | constrain ce cr =>
          intro x hx
          simp only [mergeGoWith, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hs0
          · exact mergeGoWith_ledgerProblem ledgerMode fuel (D.after _) (Bounds.stmt f _).2 nextVar rest hrest x hx
      | ledger lg lrs lops =>
          intro x hx
          simp only [mergeGoWith, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hs0
          · exact mergeGoWith_ledgerProblem ledgerMode fuel (D.after _) (Bounds.stmt f _).2 nextVar rest hrest x hx
      | witness g₁ name₁ args₁ outs₁ sh₁ =>
          intro x hx
          simp only [mergeGoWith] at hx
          cases hfp : findPartnerWith ledgerMode D (D.after (.witness g₁ name₁ args₁ outs₁ sh₁)) f nextVar
              g₁ name₁ args₁ outs₁ sh₁ (mergeWindow + 1) rest [] with
          | none =>
              simp only [hfp, List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact hs0
              · exact mergeGoWith_ledgerProblem ledgerMode fuel (D.after _) (Bounds.stmt f _).2 nextVar rest hrest x hx
          | some res =>
              rcases res with ⟨placeAfter, block, k, mid, tail⟩
              simp only [hfp] at hx
              obtain ⟨g₂, name₂, args₂, outs₂, sh₂, hsplit, hpair⟩ :=
                findPartnerWith_spec ledgerMode D _ f nextVar g₁ name₁ args₁ outs₁ sh₁
                  (mergeWindow + 1) rest [] placeAfter block k mid tail hfp
              simp only [List.reverse_nil, List.nil_append] at hsplit
              have checkBlock : ∀ {Dm : Defs} {fm : Bounds.UB},
                  tryMergeWitnesses Dm fm nextVar g₁ name₁ args₁ outs₁ sh₁ g₂ name₂ args₂ outs₂ sh₂ = some (block, k) →
                  ∀ y ∈ block, y.ledgerProblem = none := by
                intro Dm fm htm y hy
                have mp := tryMergeWitnesses_props htm
                rw [mp.hblock] at hy
                simp only [List.mem_cons, List.mem_append, List.mem_map] at hy
                rcases hy with (hxw | ⟨_, _, hxe⟩) | ⟨_, _, hxe⟩
                · rw [hxw]; rfl
                · rw [← hxe]; rfl
                · rw [← hxe]; rfl
              cases placeAfter with
              | false =>
                  simp only [Bool.false_eq_true, ite_false] at hpair hx
                  simp only [List.mem_append] at hx
                  rcases hx with hxb | hxt
                  · exact checkBlock hpair.2 x hxb
                  · apply mergeGoWith_ledgerProblem ledgerMode fuel
                      (LedgerIfMerge.defsAfterList D block)
                      (LedgerIfMerge.boundsAfterList f block)
                      (nextVar + k) (mid ++ tail)
                    · intro y hy
                      have hy_in : y ∈ mid ++ Stmt.witness g₂ name₂ args₂ outs₂ sh₂ :: tail := by
                        simp only [List.mem_append, List.mem_cons] at hy ⊢
                        rcases hy with ym | yt
                        · exact Or.inl ym
                        · exact Or.inr (Or.inr yt)
                      rw [← hsplit] at hy_in
                      exact h y (List.mem_cons_of_mem _ hy_in)
                    · exact hxt
              | true =>
                  simp only [ite_true] at hpair hx
                  simp only [List.mem_append] at hx
                  rcases hx with (hxm | hxb) | hxt
                  · have hx_in : x ∈ mid ++ Stmt.witness g₂ name₂ args₂ outs₂ sh₂ :: tail := by simp [hxm]
                    rw [← hsplit] at hx_in
                    exact h x (List.mem_cons_of_mem _ hx_in)
                  · exact checkBlock hpair.2.2.2.2.2.2 x hxb
                  · apply mergeGoWith_ledgerProblem ledgerMode fuel
                      (LedgerIfMerge.defsAfterList (LedgerIfMerge.defsAfterList D mid) block)
                      (LedgerIfMerge.boundsAfterList (LedgerIfMerge.boundsAfterList f mid) block)
                      (nextVar + k) tail
                    · intro y hy
                      have hy_in : y ∈ mid ++ Stmt.witness g₂ name₂ args₂ outs₂ sh₂ :: tail := by simp [hy]
                      rw [← hsplit] at hy_in
                      exact h y (List.mem_cons_of_mem _ hy_in)
                    · exact hxt

end WitnessIfMerge

open Damp.Zkir (Prims)

theorem Circuit.witnessIfMerge_run (p : Prims) (c : Circuit) (inputs priv pub : List Fr) :
    c.witnessIfMerge.run p inputs priv pub = c.run p inputs priv pub := by
  simp only [Circuit.run, Circuit.witnessIfMerge, List.toList_toArray, Option.bind_eq_bind]
  cases bindInputs (fun _ => 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      let cap := LedgerIfMerge.maxCircuitVar c + 1
      let s0 : RunState := { env := env0, priv, pub }
      have hmg := WitnessIfMerge.mergeGo_exec p c.body.size [] [] cap cap c.body.toList
        (WitnessIfMerge.maxCircuitVar_varsBelow c) (Nat.le_refl _) s0 s0
        (Defs.valid_nil p _) (Bounds.holds_nil _)
        ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
      cases h1 : execAll p c.body.toList s0 with
      | none =>
          rw [h1] at hmg
          cases h2 : execAll p (WitnessIfMerge.mergeGoWith false c.body.size [] [] cap c.body.toList) s0 with
          | none => rfl
          | some _ => rw [h2] at hmg; exact False.elim hmg
      | some sa =>
          rw [h1] at hmg
          cases h2 : execAll p (WitnessIfMerge.mergeGoWith false c.body.size [] [] cap c.body.toList) s0 with
          | none => rw [h2] at hmg; exact False.elim hmg
          | some sb =>
              rw [h2] at hmg
              obtain ⟨hpr, hpu, hgr, henv⟩ := hmg
              have hout : Expr.evalList p sb.env c.outputs = Expr.evalList p sa.env c.outputs :=
                Expr.evalList_congr_vars p c.outputs fun v hv =>
                  let ⟨e, he, hve⟩ := WitnessIfMerge.exprList_vars_mem hv
                  (henv v (WitnessIfMerge.maxCircuitVar_outputs c e he v hve)).symm
              simp only [Option.bind_some, hout, hpr, hpu, hgr]

theorem Circuit.witnessIfMerge_exec {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) (c : Circuit)
    (inputs : List Fr) (private_ : ω) (ledger : σ) :
    Exec.run p O c.witnessIfMerge inputs private_ ledger = Exec.run p O c inputs private_ ledger := by
  simp only [Exec.run, Circuit.witnessIfMerge, List.toList_toArray, Option.bind_eq_bind]
  cases bindInputs (fun _ => 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      let cap := LedgerIfMerge.maxCircuitVar c + 1
      let s0 : Exec.State ω σ := { env := env0, private_, ledger }
      have hmg := WitnessIfMerge.mergeGoWith_steps p O false (fun h => by cases h)
        c.body.size [] [] cap cap c.body.toList
        (WitnessIfMerge.maxCircuitVar_varsBelow c) (Nat.le_refl _) s0 s0
        (Defs.valid_nil p _) (Bounds.holds_nil _)
        ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
      cases h1 : Exec.steps p O c.body.toList s0 with
      | none =>
          rw [h1] at hmg
          cases h2 : Exec.steps p O (WitnessIfMerge.mergeGoWith false c.body.size [] [] cap c.body.toList) s0 with
          | none => rfl
          | some _ => rw [h2] at hmg; exact False.elim hmg
      | some sa =>
          rw [h1] at hmg
          cases h2 : Exec.steps p O (WitnessIfMerge.mergeGoWith false c.body.size [] [] cap c.body.toList) s0 with
          | none => rw [h2] at hmg; exact False.elim hmg
          | some sb =>
              rw [h2] at hmg
              obtain ⟨hpr, hpu, hgr, hps, hl, henv⟩ := hmg
              have hout : Expr.evalList p sb.env c.outputs = Expr.evalList p sa.env c.outputs :=
                Expr.evalList_congr_vars p c.outputs fun v hv =>
                  let ⟨e, he, hve⟩ := WitnessIfMerge.exprList_vars_mem hv
                  (henv v (WitnessIfMerge.maxCircuitVar_outputs c e he v hve)).symm
              simp only [Option.bind_some, hout, hpr, hpu, hgr, hps, hl]

/-- `Circuit.witnessIfMerge` is sound for all hash implementations and oracles. -/
theorem Circuit.witnessIfMerge_sound : Pass.Sound Circuit.witnessIfMerge :=
  ⟨fun p c i pr pu => congrArg (Option.map Outcome.observable) (Circuit.witnessIfMerge_run p c i pr pu),
   fun p O c i w l => congrArg (Option.map Exec.Result.observable) (Circuit.witnessIfMerge_exec p O c i w l)⟩

/-- `Circuit.witnessIfMerge` preserves ledger well-formedness. -/
theorem Circuit.witnessIfMerge_checkLedger (c : Circuit) (h : c.checkLedger = .ok ()) :
    c.witnessIfMerge.checkLedger = .ok () := by
  simp only [Circuit.checkLedger, Circuit.witnessIfMerge, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  exact WitnessIfMerge.mergeGoWith_ledgerProblem false c.body.size [] [] (LedgerIfMerge.maxCircuitVar c + 1) _ h

theorem Circuit.witnessIfMergeLedger_exec {ω : Type} (p : Prims) (H : Ledger.Hooks)
    (w : Exec.WitnessOracle ω Ledger.LedgerState) (hW : Ledger.WitnessesOK w)
    (c : Circuit) (inputs : List Fr) (private_ : ω) (σ : Ledger.LedgerState) :
    Exec.run p (Ledger.oracles H w) c.witnessIfMergeLedger inputs private_ σ =
      Exec.run p (Ledger.oracles H w) c inputs private_ σ := by
  simp only [Exec.run, Circuit.witnessIfMergeLedger, List.toList_toArray, Option.bind_eq_bind]
  cases bindInputs (fun _ => 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      let cap := LedgerIfMerge.maxCircuitVar c + 1
      let O := Ledger.oracles H w
      let s0 : Exec.State ω Ledger.LedgerState := { env := env0, private_, ledger := σ }
      have hmg := WitnessIfMerge.mergeGoWith_steps p O true
        (fun _ nm hcls => hW.isolated hcls)
        c.body.size [] [] cap cap c.body.toList
        (WitnessIfMerge.maxCircuitVar_varsBelow c) (Nat.le_refl _) s0 s0
        (Defs.valid_nil p _) (Bounds.holds_nil _)
        ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
      cases h1 : Exec.steps p O c.body.toList s0 with
      | none =>
          rw [h1] at hmg
          cases h2 : Exec.steps p O (WitnessIfMerge.mergeGoWith true c.body.size [] [] cap c.body.toList) s0 with
          | none => rfl
          | some _ => rw [h2] at hmg; exact False.elim hmg
      | some sa =>
          rw [h1] at hmg
          cases h2 : Exec.steps p O (WitnessIfMerge.mergeGoWith true c.body.size [] [] cap c.body.toList) s0 with
          | none => rw [h2] at hmg; exact False.elim hmg
          | some sb =>
              rw [h2] at hmg
              obtain ⟨hpr, hpu, hgr, hps, hl, henv⟩ := hmg
              have hout : Expr.evalList p sb.env c.outputs = Expr.evalList p sa.env c.outputs :=
                Expr.evalList_congr_vars p c.outputs fun v hv =>
                  let ⟨e, he, hve⟩ := WitnessIfMerge.exprList_vars_mem hv
                  (henv v (WitnessIfMerge.maxCircuitVar_outputs c e he v hve)).symm
              simp only [Option.bind_some, hout, hpr, hpu, hgr, hps, hl]

/-- `Circuit.witnessIfMergeLedger` is sound against the modelled ledger (`Pass.SoundLedger`). -/
theorem Circuit.witnessIfMergeLedger_soundLedger : Pass.SoundLedger Circuit.witnessIfMergeLedger :=
  ⟨fun H p w hw c i pr σ _ =>
    congrArg (Option.map Exec.Result.ledgerObservable)
      (Circuit.witnessIfMergeLedger_exec p H w hw c i pr σ)⟩

/-- `Circuit.witnessIfMergeLedger` preserves ledger well-formedness (`Pass.KeepsLedger`). -/
theorem Circuit.witnessIfMergeLedger_checkLedger (c : Circuit) (h : c.checkLedger = .ok ()) :
    c.witnessIfMergeLedger.checkLedger = .ok () := by
  simp only [Circuit.checkLedger, Circuit.witnessIfMergeLedger, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  exact WitnessIfMerge.mergeGoWith_ledgerProblem true c.body.size [] [] (LedgerIfMerge.maxCircuitVar c + 1) _ h

end Damp.IR

