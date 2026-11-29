/-
Soundness and ledger well-formedness of `Circuit.ledgerIfMerge`
(`Damp/Optimize/LedgerIfMerge.lean`, `Pass.SoundLedger`).
-/
import Damp.Optimize.LedgerIfMerge
import Damp.Proofs.Optimize.LedgerMerge
import Damp.Proofs.Optimize.LedgerCompMerge
import Damp.Proofs.Optimize.ShareHashes
import Damp.Proofs.Optimize.Algebra

namespace Damp.IR
open Damp.Zkir (Prims Group)
open Damp.Impact Damp.Exec Damp.Ledger

namespace LedgerIfMerge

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

private theorem disjointVars_mem {xs ys : List Var} (h : disjointVars xs ys = true) :
    ∀ v ∈ xs, v ∉ ys := by
  intro v hv hmem
  have h1 := List.all_eq_true.mp h v hv
  simp [hmem] at h1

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
    (g : Expr) (rs : List Var) (ops : List (Op Expr)) :
    (D.after (.ledger g rs ops)).Valid p env := by
  intro v e hm
  simp only [Defs.after, List.mem_filter] at hm
  exact hD v e hm.1

private theorem defsAfterList_valid {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (l : List Stmt) (D : Defs) (s₁ s₂ : Exec.State ω σ),
      D.Valid p s₁.env → Exec.steps p O l s₁ = some s₂ →
      (defsAfterList D l).Valid p s₂.env
  | [], D, s₁, s₂, hD, h => by
      simp only [Exec.steps, Option.some.injEq] at h; subst h; exact hD
  | st :: ss, D, s₁, s₂, hD, h => by
      simp only [Exec.steps, Option.bind_eq_bind] at h
      obtain ⟨sm, hm, hrest⟩ := bind_some_elim h
      exact defsAfterList_valid p O ss (D.after st) sm s₂
        (Defs.valid_after (stepOK_exec p O) hD hm) hrest

private theorem boundsAfterList_holds {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (l : List Stmt) (f : Bounds.UB) (s₁ s₂ : Exec.State ω σ),
      Bounds.Holds s₁.env f → Exec.steps p O l s₁ = some s₂ →
      Bounds.Holds s₂.env (boundsAfterList f l)
  | [], f, s₁, s₂, hf, h => by
      simp only [Exec.steps, Option.some.injEq] at h; subst h; exact hf
  | st :: ss, f, s₁, s₂, hf, h => by
      simp only [Exec.steps, Option.bind_eq_bind] at h
      obtain ⟨sm, hm, hrest⟩ := bind_some_elim h
      exact boundsAfterList_holds p O ss (Bounds.stmt f st).2 sm s₂
        ((Bounds.stmt_step p O hf st).2 sm hm) hrest

/-! ## AgreeBelow, MaxVar, and Environment Congruence -/

/-- Two states agree on `priv`, `private_`, `ledger`, and variables `< cap`. -/
def AgreeBelow {ω σ : Type} (cap : Var) (s₁ s₂ : Exec.State ω σ) : Prop :=
  s₁.priv = s₂.priv ∧ s₁.private_ = s₂.private_ ∧ s₁.ledger = s₂.ledger ∧
    ∀ v, v < cap → s₁.env v = s₂.env v

/-- Option lift of `AgreeBelow`. -/
def AgreeBelowOpt {ω σ : Type} (cap : Var) (o₁ o₂ : Option (Exec.State ω σ)) : Prop :=
  match o₁, o₂ with
  | none, none => True
  | some s₁, some s₂ => AgreeBelow cap s₁ s₂
  | _, _ => False

private theorem agreeBelowOpt_refl {ω σ : Type} (cap : Var) :
    ∀ o : Option (Exec.State ω σ), AgreeBelowOpt cap o o
  | none => trivial
  | some _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem agreeBelowOpt_symm {ω σ : Type} {cap : Var} {o₁ o₂ : Option (Exec.State ω σ)}
    (h : AgreeBelowOpt cap o₁ o₂) : AgreeBelowOpt cap o₂ o₁ := by
  cases o₁ <;> cases o₂ <;> simp_all [AgreeBelowOpt, AgreeBelow]

private theorem agreeBelowOpt_trans {ω σ : Type} {cap : Var} {a b c : Option (Exec.State ω σ)}
    (h₁ : AgreeBelowOpt cap a b) (h₂ : AgreeBelowOpt cap b c) : AgreeBelowOpt cap a c := by
  cases a <;> cases b <;> cases c <;> simp_all [AgreeBelowOpt, AgreeBelow]

private theorem agreeBelow_mono {ω σ : Type} {c₁ c₂ : Var} {s₁ s₂ : Exec.State ω σ}
    (hc : c₁ ≤ c₂) (h : AgreeBelow c₂ s₁ s₂) : AgreeBelow c₁ s₁ s₂ :=
  ⟨h.1, h.2.1, h.2.2.1, fun v hv => h.2.2.2 v (Nat.lt_of_lt_of_le hv hc)⟩

private theorem agreeBelowOpt_mono {ω σ : Type} {c₁ c₂ : Var} {o₁ o₂ : Option (Exec.State ω σ)}
    (hc : c₁ ≤ c₂) (h : AgreeBelowOpt c₂ o₁ o₂) : AgreeBelowOpt c₁ o₁ o₂ := by
  cases o₁ <;> cases o₂ <;> simp_all [AgreeBelowOpt]
  exact agreeBelow_mono hc h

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
private theorem exprMaxVar_mem : ∀ (e : Expr) (v : Var), v ∈ e.vars → v ≤ exprMaxVar e
  | .var w, v, hv => by simp [Expr.vars] at hv; subst hv; simp [exprMaxVar]
  | .const _, _, hv => by cases hv
  | .invalid _, _, hv => by cases hv
  | .neg a, v, hv => by simp only [exprMaxVar]; exact exprMaxVar_mem a v hv
  | .disclose a, v, hv => by simp only [exprMaxVar]; exact exprMaxVar_mem a v hv
  | .divmod _ _ a, v, hv => by simp only [exprMaxVar]; exact exprMaxVar_mem a v hv
  | .add a b, v, hv => by
      simp only [exprMaxVar]
      simp only [Expr.vars, List.mem_append] at hv
      rcases hv with h | h
      · exact Nat.le_trans (exprMaxVar_mem a v h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (exprMaxVar_mem b v h) (Nat.le_max_right _ _)
  | .mul a b, v, hv => by
      simp only [exprMaxVar]
      simp only [Expr.vars, List.mem_append] at hv
      rcases hv with h | h
      · exact Nat.le_trans (exprMaxVar_mem a v h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (exprMaxVar_mem b v h) (Nat.le_max_right _ _)
  | .lt _ a b, v, hv => by
      simp only [exprMaxVar]
      simp only [Expr.vars, List.mem_append] at hv
      rcases hv with h | h
      · exact Nat.le_trans (exprMaxVar_mem a v h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (exprMaxVar_mem b v h) (Nat.le_max_right _ _)
  | .eq a b, v, hv => by
      simp only [exprMaxVar]
      simp only [Expr.vars, List.mem_append] at hv
      rcases hv with h | h
      · exact Nat.le_trans (exprMaxVar_mem a v h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (exprMaxVar_mem b v h) (Nat.le_max_right _ _)
  | .select c a b, v, hv => by
      simp only [exprMaxVar]
      simp only [Expr.vars, List.mem_append] at hv
      rcases hv with (hc | ha) | hb
      · exact Nat.le_trans (exprMaxVar_mem c v hc) (Nat.le_max_left _ _)
      · exact Nat.le_trans (exprMaxVar_mem a v ha) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (exprMaxVar_mem b v hb) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .hash xs, v, hv => by simp only [exprMaxVar]; exact exprListMaxVar_mem xs v hv 0
  | .phash _ _ xs, v, hv => by simp only [exprMaxVar]; exact exprListMaxVar_mem xs v hv 0
  | .zop _ xs, v, hv => by simp only [exprMaxVar]; exact exprListMaxVar_mem xs v hv 0
private theorem exprListMaxVar_mem : ∀ (xs : List Expr) (v : Var), v ∈ Expr.varsList xs → ∀ init,
    v ≤ xs.foldl (fun acc e => max acc (exprMaxVar e)) init
  | [], _, hv, _ => by cases hv
  | x :: xs, v, hv, init => by
      simp only [Expr.varsList, List.mem_append] at hv
      simp only [List.foldl_cons]
      rcases hv with h | h
      · have h1 := exprMaxVar_mem x v h
        have h2 := (foldl_max_ge exprMaxVar xs (max init (exprMaxVar x))).1
        exact Nat.le_trans h1 (Nat.le_trans (Nat.le_max_right _ _) h2)
      · exact exprListMaxVar_mem xs v h (max init (exprMaxVar x))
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

private theorem stmtMaxVar_uses : ∀ (s : Stmt) (v : Var), v ∈ s.mUses → v ≤ stmtMaxVar s
  | .bind _ _ e, v, hv | .bindVal _ _ e, v, hv => by
      simp only [Stmt.mUses] at hv
      exact Nat.le_trans (exprMaxVar_mem e v hv) (Nat.le_max_right _ _)
  | .unpack _ e _, v, hv => by
      simp only [Stmt.mUses] at hv
      exact Nat.le_trans (exprMaxVar_mem e v hv) (Nat.le_max_left _ _)
  | .constrainEq a b, v, hv => by
      simp only [Stmt.mUses, List.mem_append] at hv
      rcases hv with h | h
      · exact Nat.le_trans (exprMaxVar_mem a v h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (exprMaxVar_mem b v h) (Nat.le_max_right _ _)
  | .assert c _, v, hv | .constrain c _, v, hv => by
      simp only [Stmt.mUses] at hv
      exact exprMaxVar_mem c v hv
  | .witness g _ args _ _, v, hv | .witnessTyped g _ args _ _, v, hv => by
      simp only [Stmt.mUses, List.mem_append] at hv
      rcases hv with hg | ha
      · exact Nat.le_trans (exprMaxVar_mem g v hg) (Nat.le_max_left _ _)
      · obtain ⟨x, hx, hvx⟩ := exprList_vars_mem ha
        have hm := (foldl_max_ge exprMaxVar args 0).2 x hx
        exact Nat.le_trans (exprMaxVar_mem x v hvx) (Nat.le_trans hm (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
  | .ledger g _ ops, v, hv | .ledgerTyped g _ ops, v, hv => by
      simp only [Stmt.mUses, List.mem_append] at hv
      rcases hv with hg | ho
      · exact Nat.le_trans (exprMaxVar_mem g v hg) (Nat.le_max_left _ _)
      · simp only [opsVars, List.mem_flatMap] at ho
        obtain ⟨op, hop, e, he, hve⟩ := ho
        have h1 := exprMaxVar_mem e v hve
        have h2 := (foldl_max_ge exprMaxVar (op.encode Expr.const) 0).2 e he
        have h3 := (foldl_max_ge (fun op => (op.encode Expr.const).foldl (fun a e => max a (exprMaxVar e)) 0) ops 0).2 op hop
        exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))

private theorem stmtMaxVar_binds : ∀ (s : Stmt) (v : Var), v ∈ s.mBinds → v ≤ stmtMaxVar s
  | .bind w _ _, v, hv | .bindVal w _ _, v, hv => by
      simp [Stmt.mBinds] at hv; subst hv; exact Nat.le_max_left _ _
  | .assert .., _, hv | .constrain .., _, hv | .constrainEq .., _, hv => by cases hv
  | .unpack _ _ outs, v, hv => by
      simp only [Stmt.mBinds] at hv
      exact Nat.le_trans ((foldl_max_ge id outs 0).2 v hv) (Nat.le_max_right _ _)
  | .witnessTyped _ _ _ outs _, v, hv => by
      simp only [Stmt.mBinds, List.mem_map] at hv
      obtain ⟨p, hp, rfl⟩ := hv
      exact Nat.le_trans ((foldl_max_ge (fun p : Var × _ × _ => p.1) outs 0).2 p hp)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .ledgerTyped _ reads _, v, hv => by
      simp only [Stmt.mBinds] at hv
      exact Nat.le_trans ((foldl_max_ge id (ledgerTypedBoundVars reads) 0).2 v hv)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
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
    VarsBelow (maxCircuitVar c + 1) c.body.toList := by
  intro s hs v hv
  have h1 : stmtMaxVar s ≤ maxCircuitVar c := by
    have hmb := (foldl_max_ge stmtMaxVar c.body.toList 0).2 s (by simpa using hs)
    exact Nat.le_trans hmb (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have h2 : v ≤ stmtMaxVar s := by
    rcases List.mem_append.mp hv with hu | hb
    · exact stmtMaxVar_uses s v hu
    · exact stmtMaxVar_binds s v hb
  exact Nat.lt_succ_of_le (Nat.le_trans h2 h1)

private theorem maxCircuitVar_outputs (c : Circuit) :
    ∀ e ∈ c.outputs, ∀ v ∈ e.1.vars, v < maxCircuitVar c + 1 := by
  intro e he v hv
  have h1 : exprMaxVar e.1 ≤ maxCircuitVar c := by
    have hmo := (foldl_max_ge (fun e : Expr × Zkir.IrType => exprMaxVar e.1) c.outputs 0).2 e he
    exact Nat.le_trans hmo (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have h2 := exprMaxVar_mem e.1 v hv
  exact Nat.lt_succ_of_le (Nat.le_trans h2 h1)

private theorem typedDefs_sub_mBinds (st : Stmt) : ∀ v ∈ st.typedDefs, v ∈ st.mBinds := by
  intro v hv
  cases st with
  | bindVal => simpa [Stmt.typedDefs, Stmt.mBinds] using hv
  | unpack op _ _ => cases op <;> simp_all [Stmt.typedDefs, Stmt.mBinds]
  | witnessTyped _ _ _ outs _ =>
      simp only [Stmt.typedDefs, List.mem_filterMap] at hv
      obtain ⟨⟨w, ty, r⟩, hm, hw⟩ := hv
      have : w = v := by split at hw <;> simp_all
      subst this
      exact List.mem_map.mpr ⟨_, hm, rfl⟩
  | ledgerTyped _ reads _ =>
      simp only [Stmt.typedDefs, List.mem_filterMap] at hv
      obtain ⟨⟨w, ty, ws⟩, hm, hw⟩ := hv
      have : w = v := by split at hw <;> simp_all
      subst this
      simp only [Stmt.mBinds, ledgerTypedBoundVars, List.mem_flatMap]
      exact ⟨_, hm, by split <;> simp⟩
  | _ => simp [Stmt.typedDefs] at hv

/-- Every variable that may hold a typed value lies below `maxCircuitVar c + 1`. -/
private theorem maxCircuitVar_typed (c : Circuit) : ∀ v ∈ c.typedVars, v < maxCircuitVar c + 1 := by
  intro v hv
  simp only [Circuit.typedVars, List.mem_append, List.mem_filterMap, List.mem_flatMap] at hv
  rcases hv with ⟨i, hi, hiv⟩ | ⟨st, hst, hv⟩
  · have hiv : i.var = v := by split at hiv <;> simp_all
    subst hiv
    have h1 := (foldl_max_ge Input.var c.inputs 0).2 i hi
    exact Nat.lt_succ_of_le (Nat.le_trans h1 (Nat.le_max_left _ _))
  · exact maxCircuitVar_varsBelow c st hst v (List.mem_append_right _ (typedDefs_sub_mBinds st v hv))

/-- Running a statement on a state with other `pub`/`groups` only changes those two fields. -/
private theorem step_reframe {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) (s : Exec.State ω σ)
    (a : List Fr) (b : List Group) (st : Stmt) :
    Exec.step p O { s with pub := a, groups := b } st =
      (Exec.step p O s st).map fun r =>
        { r with pub := a ++ r.pub.drop s.pub.length, groups := b ++ r.groups.drop s.groups.length } := by
  cases st <;> simp only [Exec.step, Option.bind_eq_bind, Option.pure_def] <;>
    simp only [Option.map_bind, Function.comp_def, Option.map_some] <;>
    (congr 1; funext x) <;>
    (repeat (first | split |
      (simp only [Option.map_bind, Function.comp_def, Option.map_some]
       congr 1; funext _))) <;>
    simp [Option.map_bind, Function.comp_def] <;> (congr 1; funext c; split) <;>
    simp [Option.map_bind, Function.comp_def]

private theorem uses_sub_mUses (st : Stmt) : ∀ v ∈ Emit.uses st, v ∈ st.mUses := by
  cases st <;> intro v hv <;> simpa [Emit.uses, Stmt.mUses, opsVars] using hv

private theorem stmt_step_agreeBelow {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {cap : Var} {s₁ s₂ : Exec.State ω σ} (h : AgreeBelow cap s₁ s₂) {st : Stmt}
    (hu : ∀ v ∈ st.mUses, v < cap) :
    AgreeBelowOpt cap (Exec.step p O s₁ st) (Exec.step p O s₂ st) := by
  obtain ⟨e₁, pr, pu, gr, ps, l⟩ := s₁
  obtain ⟨e₂, pr₂, pu₂, gr₂, ps₂, l₂⟩ := s₂
  obtain ⟨hpr, hps, hl, he⟩ := h
  dsimp only at hpr hps hl he
  subst hpr hps hl
  have hr := step_reframe p O { env := e₂, priv := pr, pub := pu, groups := gr, private_ := ps, ledger := l }
    pu₂ gr₂ st
  simp only at hr
  rw [hr]
  have hag : ∀ {e e' : Env}, (∀ v, v < cap → e v = e' v) → Emit.Agree (Emit.uses st ++ List.range cap) e e' :=
    fun he v hv => by
      rcases List.mem_append.mp hv with hv | hv
      · exact he v (hu v (uses_sub_mUses st v hv))
      · exact he v (List.mem_range.mp hv)
  cases h1 : Exec.step p O { env := e₁, priv := pr, pub := pu, groups := gr, private_ := ps, ledger := l } st with
  | some r₁ =>
      obtain ⟨e₂', h2, hag'⟩ := step_congr p O st e₁ e₂ pr pu gr ps l r₁ (hag he) h1
      rw [h2]
      exact ⟨rfl, rfl, rfl, fun v hv => hag' v (List.mem_append_right _ (List.mem_range.mpr hv))⟩
  | none =>
      cases h2 : Exec.step p O { env := e₂, priv := pr, pub := pu, groups := gr, private_ := ps, ledger := l } st with
      | none => trivial
      | some r₂ =>
          obtain ⟨_, h1', _⟩ := step_congr p O st e₂ e₁ pr pu gr ps l r₂
            (hag (fun v hv => (he v hv).symm)) h2
          rw [h1] at h1'; cases h1'

private theorem steps_agreeBelow {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) {cap : Var} :
    ∀ (stmts : List Stmt), VarsBelow cap stmts →
      ∀ s₁ s₂ : Exec.State ω σ, AgreeBelow cap s₁ s₂ →
      AgreeBelowOpt cap (Exec.steps p O stmts s₁) (Exec.steps p O stmts s₂)
  | [], _, _, _, h => h
  | st :: rest, hv, s₁, s₂, h => by
      simp only [Exec.steps, Option.bind_eq_bind]
      have hst := stmt_step_agreeBelow p O h (fun v hvu => hv st (by simp) v (List.mem_append.mpr (Or.inl hvu)))
      cases h1 : Exec.step p O s₁ st with
      | none =>
          cases h2 : Exec.step p O s₂ st with
          | none => simp [AgreeBelowOpt]
          | some _ => rw [h1, h2] at hst; exact False.elim hst
      | some s₁' =>
          cases h2 : Exec.step p O s₂ st with
          | none => rw [h1, h2] at hst; exact False.elim hst
          | some s₂' =>
              rw [h1, h2] at hst
              exact steps_agreeBelow p O rest (fun x hx => hv x (by simp [hx])) s₁' s₂' hst

/-! ## Complementary Guard Evaluation & Commutation -/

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
    · exact Or.inr ⟨hx₁, by simp [he, Expr.eval_select, Expr.eval_const, hx₁, asBool_zero, Fr.ofInt_one]⟩
    · exact Or.inl ⟨hx₁, by simp [he, Expr.eval_select, Expr.eval_const, hx₁, asBool_one, Fr.ofInt_zero]⟩
  · have he := isNot_eval hD hn
    simp only [Expr.eval_select, Expr.eval_const, Option.bind_eq_bind, Option.pure_def, Fr.ofInt_zero, Fr.ofInt_one] at he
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

private theorem opsNonPopeqVars_subset_opsVars : ∀ ops : List (Op Expr),
    ∀ v ∈ opsNonPopeqVars ops, v ∈ opsVars ops := by
  intro ops v hv
  simp only [opsNonPopeqVars, opsVars, List.mem_flatMap] at hv ⊢
  obtain ⟨op, hop, hvop⟩ := hv
  refine ⟨op, hop, ?_⟩
  cases op with
  | popeq c a rs =>
      exfalso
      simp only [Op.blank, Op.encode, List.append_nil] at hvop
      obtain ⟨e, he, hve⟩ := exprList_vars_mem hvop
      simp only [List.mem_cons, List.mem_map] at he
      rcases he with rfl | rfl | ⟨_, _, rfl⟩
      all_goals cases hve
  | _ =>
      simp only [Op.blank] at hvop
      rcases exprList_vars_mem hvop with ⟨e, he, hve⟩
      exact ⟨e, he, hve⟩

private theorem assign_keeps_vars {env env' : Env} {outs : List (Var × Option Range)} {xs : List Fr}
    (ha : Exec.assign env outs xs = some env') : ∀ u, u ∉ outs.map Prod.fst → env' u = env u := by
  induction outs generalizing env xs with
  | nil => cases xs <;> simp [Exec.assign] at ha; subst ha; exact fun _ _ => rfl
  | cons p ps ih =>
      obtain ⟨r, rg⟩ := p
      cases xs with
      | nil => simp [Exec.assign] at ha
      | cons y ys =>
          simp only [List.map_cons, List.mem_cons, not_or]
          intro u hu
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

private theorem step_commute_inactive_witness {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (g₂ : Expr) (rs₂ : List Var) (ops₂ : List (Op Expr)) (hne : ops₂ ≠ [])
    (g : Expr) (name : String) (args : List Expr) (outs : List (Var × Option Range)) (sh : Shape)
    (hc1 : ∀ v ∈ g₂.vars ++ opsVars ops₂, v ∉ outs.map Prod.fst)
    (hc2 : ∀ v ∈ rs₂, v ∉ (g.vars ++ Expr.varsList args) ∧ v ∉ outs.map Prod.fst)
    (s : Exec.State ω σ) (hg0 : g.eval p s.env = some 0) :
    (Exec.step p O s (.witness g name args outs sh)).bind (fun r => Exec.step p O r (.ledger g₂ rs₂ ops₂)) =
      (Exec.step p O s (.ledger g₂ rs₂ ops₂)).bind (fun r => Exec.step p O r (.witness g name args outs sh)) := by
  let x := Stmt.witness g name args outs sh
  let zeros := outs.map fun _ => (0 : Fr)
  let o : Option (Patch ω) :=
    if outs.isEmpty then some ⟨[], fun _ => Zkir.Value.native 0, s.private_, []⟩
    else (Exec.assign s.env outs zeros).map fun env' => ⟨outs.map Prod.fst, env', s.private_, []⟩
  have hW : ∀ P ∈ o, ∀ v ∈ P.W, v ∈ x.mBinds := by
    intro P hP v hv
    simp only [o] at hP
    split at hP
    · simp only [Option.mem_def, Option.some.injEq] at hP; subst hP; cases hv
    · obtain ⟨env', _, hP⟩ := Option.map_eq_some_iff.mp (by simpa using hP)
      subst hP; simpa [x, Stmt.mBinds] using hv
  have assign_match : ∀ (rs : List (Var × Option Range)) (xs : List Fr) (e₁ e₂ env' : Env),
      Exec.assign e₁ rs xs = some env' →
      ∃ out', Exec.assign e₂ rs xs = some out' ∧
        ∀ u, out' u = if u ∈ rs.map Prod.fst then env' u else e₂ u := by
    intro rs
    induction rs with
    | nil =>
        intro xs e₁ e₂ env' ha
        cases xs with
        | cons _ _ => simp [Exec.assign] at ha
        | nil => simp [Exec.assign] at ha ⊢
    | cons hd tl ih =>
        obtain ⟨r, rg⟩ := hd
        intro xs e₁ e₂ env' ha
        cases xs with
        | nil => simp [Exec.assign] at ha
        | cons y ys =>
            cases rg with
            | none =>
                simp only [Exec.assign] at ha ⊢
                obtain ⟨out', ha', hfn⟩ := ih ys (e₁.set r y) (e₂.set r y) env' ha
                refine ⟨out', ha', fun u => ?_⟩
                rw [hfn u]
                simp only [List.map_cons, List.mem_cons]
                by_cases hu : u ∈ tl.map Prod.fst
                · simp [hu]
                · by_cases hur : u = r
                  · subst hur; simp only [hu, ↓reduceIte, true_or]
                    rw [assign_keeps_vars ha u (by simpa using hu)]; simp [Env.set]
                  · simp [hu, hur, Env.set]
            | some rng =>
                simp only [Exec.assign] at ha ⊢
                by_cases hy : rng.holds y
                · simp only [hy, ite_true] at ha ⊢
                  obtain ⟨out', ha', hfn⟩ := ih ys (e₁.set r y) (e₂.set r y) env' ha
                  refine ⟨out', ha', fun u => ?_⟩
                  rw [hfn u]
                  simp only [List.map_cons, List.mem_cons]
                  by_cases hu : u ∈ tl.map Prod.fst
                  · simp [hu]
                  · by_cases hur : u = r
                    · subst hur; simp only [hu, ↓reduceIte, true_or]
                      rw [assign_keeps_vars ha u (by simpa using hu)]; simp [Env.set]
                    · simp [hu, hur, Env.set]
                · simp [hy] at ha
  have assign_none_match : ∀ (rs : List (Var × Option Range)) (xs : List Fr) (e₁ e₂ : Env),
      Exec.assign e₁ rs xs = none → Exec.assign e₂ rs xs = none := by
    intro rs
    induction rs with
    | nil => intro xs e₁ e₂ h; cases xs <;> simp_all [Exec.assign]
    | cons hd tl ih =>
        obtain ⟨r, rg⟩ := hd
        intro xs e₁ e₂ h
        cases xs with
        | nil => rfl
        | cons y ys =>
            cases rg with
            | none => simp only [Exec.assign] at h ⊢; exact ih ys _ _ h
            | some rng =>
                simp only [Exec.assign] at h ⊢
                by_cases hy : rng.holds y <;> simp [hy] at h ⊢
                exact ih ys _ _ h
  have ho : ∀ t : Exec.State ω σ, (∀ v ∈ x.mUses, t.env v = s.env v) →
      t.private_ = s.private_ → Exec.step p O t x = o.map (·.apply t) := by
    intro t ht hpr
    have hgt : g.eval p t.env = some 0 := by
      rw [eval_congr_of (fun v hv => ht v (by simp [x, Stmt.mUses, hv])), hg0]
    simp only [x, Exec.step, hgt, Option.bind_eq_bind, Option.bind_some, o]
    by_cases hoe : outs.isEmpty = true
    · simp only [hoe, ite_true, show (0 : Fr) ≠ 1 from fr_one_ne_zero.symm, ite_false, Option.map_some]
      cases t; simp only at hpr; subst hpr
      simp only [Option.pure_def, Patch.apply, List.append_nil, Option.some.injEq, Exec.State.mk.injEq,
        and_true]
      funext u; simp [Patch.env]
    · simp only [hoe, Bool.false_eq_true, ite_false, asBool_zero, Option.bind_some]
      cases hz : Exec.assign s.env outs zeros with
      | none =>
          rw [assign_none_match outs zeros s.env t.env hz]
          rfl
      | some env' =>
          obtain ⟨out', ha', hfn⟩ := assign_match outs zeros s.env t.env env' hz
          rw [ha']
          simp only [Option.map_some, Option.bind_some, Option.pure_def, Option.some.injEq]
          cases t; simp only at hpr; subst hpr
          simp only [Patch.apply, List.append_nil, Exec.State.mk.injEq, and_true]
          funext u; rw [hfn u]
          by_cases hm : u ∈ outs.map Prod.fst <;> simp [Patch.env, hm]
  rw [ho s (fun _ _ => rfl) rfl]
  have hafter : ∀ r, Exec.step p O s (.ledger g₂ rs₂ ops₂) = some r →
      Exec.step p O r x = o.map (·.apply r) := by
    intro r hr
    apply ho r
    · intro v hv
      apply step_env_frame p O hr v
      intro hvr
      have := (hc2 v (by simpa [Stmt.lrBinds] using hvr)).1
      exact absurd hv (by simpa [x, Stmt.mUses] using this)
    · exact ledger_step_private p O hr
  cases ho_v : o with
  | none =>
      simp only [Option.map_none, Option.bind_none]
      cases h : Exec.step p O s (.ledger g₂ rs₂ ops₂) with
      | none => rfl
      | some r => simp only [Option.bind_some]; rw [hafter r h, ho_v]; rfl
  | some P =>
      simp only [Option.map_some, Option.bind_some]
      have hPW : ∀ v ∈ P.W, v ∈ x.mBinds := hW P ho_v
      rw [step_ledger_patch p O P s g₂ rs₂ ops₂ hne
        (fun v hv hvW => hc1 v hv (by simpa [x, Stmt.mBinds] using hPW v hvW))
        (fun v hv hvW => (hc2 v hv).2 (by simpa [x, Stmt.mBinds] using hPW v hvW))]
      cases h : Exec.step p O s (.ledger g₂ rs₂ ops₂) with
      | none => rfl
      | some r => simp only [Option.bind_some, Option.map_some]; rw [hafter r h, ho_v]; rfl

private theorem assign_set_commute (r : Var) (x : Fr) :
    ∀ (outs : List (Var × Option Range)) (xs : List Fr) (env : Env),
      r ∉ outs.map Prod.fst →
      Exec.assign (env.set r x) outs xs = (Exec.assign env outs xs).map (fun e => e.set r x)
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | (o, rg) :: outs, y :: ys, env, hr => by
      simp only [List.map_cons, List.mem_cons, not_or] at hr
      have hset : (env.set r x).set o y = (env.set o y).set r x := by
        funext u
        simp only [Env.set]
        by_cases huo : u = o <;> by_cases hur : u = r <;> simp_all
      cases rg with
      | none => simp only [Exec.assign, hset]; exact assign_set_commute r x outs ys _ hr.2
      | some rng =>
          by_cases hy : rng.holds y
          · simp only [Exec.assign, hy, ite_true, hset]; exact assign_set_commute r x outs ys _ hr.2
          · simp [Exec.assign, hy]

private theorem assign_zeros_exists : ∀ (rs : List Var) (env : Env),
    ∃ env', Exec.assign env (rs.map fun v => (v, none)) (rs.map fun _ => 0) = some env' ∧
      (∀ u, u ∉ rs → env' u = env u) ∧ (∀ u, u ∈ rs → env' u = .native 0)
  | [], env => ⟨env, rfl, fun _ _ => rfl, fun _ h => by cases h⟩
  | r :: rs, env => by
      obtain ⟨env', ha, hk, hm⟩ := assign_zeros_exists rs (env.set r 0)
      refine ⟨env', ha, fun u hu => ?_, fun u hu => ?_⟩
      · simp only [List.mem_cons, not_or] at hu
        rw [hk u hu.2]; simp [Env.set, hu.1]
      · simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · by_cases hmem : u ∈ rs
          · exact hm u hmem
          · rw [hk u hmem]; simp [Env.set]
        · exact hm u hu

private theorem assign_zeros_commute :
    ∀ (rs : List Var) (outs : List (Var × Option Range)) (xs : List Fr) (env : Env),
      (∀ v ∈ rs, v ∉ outs.map Prod.fst) →
      (Exec.assign env (rs.map fun v => (v, none)) (rs.map fun _ => 0)).bind (fun e₁ => Exec.assign e₁ outs xs) =
        (Exec.assign env outs xs).bind (fun e₂ => Exec.assign e₂ (rs.map fun v => (v, none)) (rs.map fun _ => 0))
  | [], outs, xs, env, _ => by
      simp only [List.map_nil, Exec.assign, Option.bind_some]
      cases Exec.assign env outs xs <;> rfl
  | r :: rs, outs, xs, env, h => by
      simp only [List.map_cons, Exec.assign]
      rw [assign_zeros_commute rs outs xs (env.set r 0) (fun v hv => h v (by simp [hv]))]
      rw [assign_set_commute r 0 outs xs env (h r (by simp))]
      cases Exec.assign env outs xs <;> rfl

private theorem step_commute_inactive_ledger_witness {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (g₂ : Expr) (rs₂ : List Var) (ops₂ : List (Op Expr)) (hne : ops₂ ≠ [])
    (g : Expr) (name : String) (args : List Expr) (outs : List (Var × Option Range)) (sh : Shape)
    (hc1 : ∀ v ∈ g₂.vars ++ opsVars ops₂, v ∉ outs.map Prod.fst)
    (hc2 : ∀ v ∈ rs₂, v ∉ (g.vars ++ Expr.varsList args) ∧ v ∉ outs.map Prod.fst)
    (_hrs2g : ∀ v ∈ rs₂, v ∉ g₂.vars)
    (s : Exec.State ω σ) (hg2 : g₂.eval p s.env = some 0) :
    (Exec.step p O s (.witness g name args outs sh)).bind (fun r => Exec.step p O r (.ledger g₂ rs₂ ops₂)) =
      (Exec.step p O s (.ledger g₂ rs₂ ops₂)).bind (fun r => Exec.step p O r (.witness g name args outs sh)) := by
  have hne' : (rs₂.isEmpty && ops₂.isEmpty) = false := by cases ops₂ <;> simp_all
  obtain ⟨env₂, haz₂, hkeep₂, hm₂⟩ := assign_zeros_exists rs₂ s.env
  have hgu : g.eval p env₂ = g.eval p s.env :=
    eval_congr_of fun u hu => hkeep₂ u (fun hm => (hc2 u hm).1 (by simp [hu]))
  have hau : Expr.evalList p env₂ args = Expr.evalList p s.env args :=
    evalList_congr_of fun u hu => hkeep₂ u (fun hm => (hc2 u hm).1 (by simp [hu]))
  have step_s2_on : ∀ t : Exec.State ω σ, (∀ v ∈ g₂.vars, t.env v = s.env v) →
      Exec.step p O t (.ledger g₂ rs₂ ops₂) =
        (Exec.assign t.env (rs₂.map fun v => (v, none)) (rs₂.map fun _ => 0)).bind fun et =>
          (ledgerGroups p et false ops₂).bind fun gs =>
            some ({ t with env := et, groups := t.groups ++ gs } : Exec.State ω σ) := by
    intro t htg
    have hg2t : g₂.eval p t.env = some 0 := by rw [eval_congr_of htg, hg2]
    simp only [Exec.step, hg2t, hne', Bool.false_eq_true, ite_false, asBool_zero,
      Option.bind_eq_bind, Option.bind_some]
    rfl
  have run_after : ∀ (xs : List Fr) (ew : Env) (pr : List Fr) (pv : ω) (l : σ),
      Exec.assign s.env outs xs = some ew →
      ∃ ew', Exec.assign env₂ outs xs = some ew' ∧
        (Exec.assign ew (rs₂.map fun v => (v, none)) (rs₂.map fun _ => 0)).bind (fun et =>
          (ledgerGroups p et false ops₂).bind fun gs =>
            some ({ env := et, priv := pr, pub := s.pub, groups := s.groups ++ gs, private_ := pv, ledger := l } : Exec.State ω σ)) =
        (ledgerGroups p env₂ false ops₂).bind fun gs =>
          some ({ env := ew', priv := pr, pub := s.pub, groups := s.groups ++ gs, private_ := pv, ledger := l } : Exec.State ω σ) := by
    intro xs ew pr pv l haw
    have hcom := assign_zeros_commute rs₂ outs xs s.env (fun v hv => (hc2 v hv).2)
    rw [haz₂, haw, Option.bind_some] at hcom
    obtain ⟨ew', haw2⟩ : ∃ ew', Exec.assign env₂ outs xs = some ew' := by
      cases h : Exec.assign env₂ outs xs with
      | none =>
          rw [h] at hcom
          obtain ⟨et, het, _⟩ := assign_zeros_exists rs₂ ew
          simp [het] at hcom
      | some ew' => exact ⟨ew', rfl⟩
    rw [haw2, Option.bind_some] at hcom
    obtain ⟨et, het, _⟩ := assign_zeros_exists rs₂ ew
    rw [het] at hcom
    have hew_et : ew' = et := Option.some.inj hcom
    have het_eq : ledgerGroups p et false ops₂ = ledgerGroups p env₂ false ops₂ := by
      apply ledgerGroups_congr' p false ops₂
      intro v hv
      by_cases hmem : v ∈ rs₂
      · have hz1 := (assign_zeros_exists rs₂ ew).choose_spec
        have hzero : et v = .native 0 := by
          have : et = (assign_zeros_exists rs₂ ew).choose := by
            rw [hz1.1] at het; cases het; rfl
          rw [this]; exact hz1.2.2 v hmem
        rw [hzero, hm₂ v hmem]
      · have hk1 : et v = ew v := by
          have h1 := (assign_zeros_exists rs₂ ew).choose_spec
          have : et = (assign_zeros_exists rs₂ ew).choose := by
            rw [h1.1] at het; cases het; rfl
          rw [this]; exact h1.2.1 v hmem
        have hk2 : ew v = s.env v := assign_keeps_vars haw v (fun ho => hc1 v (by simp [hv]) ho)
        rw [hk1, hk2, hkeep₂ v hmem]
    refine ⟨ew', haw2, ?_⟩
    rw [hew_et, het, Option.bind_some, het_eq]
  have step_wit : ∀ t : Exec.State ω σ,
      Exec.step p O t (.witness g name args outs sh) =
        (g.eval p t.env).bind fun gv =>
          if outs.isEmpty = true then
            if gv = 1 then
              (Expr.evalList p t.env args).bind fun av =>
                (O.witness name av t.private_ t.ledger).bind fun wl =>
                  if wl.1.isEmpty = true then
                    some { env := t.env, priv := t.priv, pub := t.pub, groups := t.groups, private_ := wl.2.1, ledger := wl.2.2 }
                  else none
            else some t
          else
            (asBool gv).bind fun b =>
              if b = true then
                (Expr.evalList p t.env args).bind fun av =>
                  (O.witness name av t.private_ t.ledger).bind fun wl =>
                    (Exec.assign t.env outs wl.1).bind fun ew =>
                      some { env := ew, priv := t.priv ++ wl.1, pub := t.pub, groups := t.groups, private_ := wl.2.1, ledger := wl.2.2 }
              else
                (Exec.assign t.env outs (outs.map fun _ => 0)).bind fun ew =>
                  some { env := ew, priv := t.priv, pub := t.pub, groups := t.groups, private_ := t.private_, ledger := t.ledger } :=
    fun _ => rfl
  rw [step_s2_on s (fun _ _ => rfl), haz₂, Option.bind_some, step_wit s]
  cases hg : g.eval p s.env with
  | none =>
      cases hlg : ledgerGroups p env₂ false ops₂ with
      | none => rfl
      | some gs =>
          simp only [Option.bind_some, Option.bind_none]
          rw [step_wit]
          simp only [Option.bind_none, hgu, hg]
  | some gv =>
      simp only [Option.bind_some]
      by_cases hoe : outs.isEmpty = true
      · simp only [hoe, ite_true]
        by_cases hv1 : gv = 1
        · simp only [hv1, ite_true]
          cases ha : Expr.evalList p s.env args with
          | none =>
              cases hlg : ledgerGroups p env₂ false ops₂ with
              | none => rfl
              | some gs =>
                  simp only [Option.bind_some, Option.bind_none]
                  rw [step_wit]
                  simp only [Option.bind_some, Option.bind_none, hgu, hau, hg, hoe, hv1, ha, ite_true]
          | some av =>
              simp only [Option.bind_some]
              cases hw : O.witness name av s.private_ s.ledger with
              | none =>
                  cases hlg : ledgerGroups p env₂ false ops₂ with
                  | none => rfl
                  | some gs =>
                      simp only [Option.bind_some, Option.bind_none]
                      rw [step_wit]
                      simp only [Option.bind_some, Option.bind_none, hgu, hau, hg, hoe, hv1, ha, hw, ite_true]
              | some wl =>
                  by_cases hwe : wl.1.isEmpty = true
                  · simp only [hwe, ite_true, Option.bind_some]
                    rw [step_s2_on ({ env := s.env, priv := s.priv, pub := s.pub, groups := s.groups, private_ := wl.2.1, ledger := wl.2.2 } : Exec.State ω σ) (fun _ _ => rfl), haz₂, Option.bind_some]
                    cases hlg : ledgerGroups p env₂ false ops₂ with
                    | none => rfl
                    | some gs =>
                        simp only [Option.bind_some]
                        rw [step_wit]
                        simp only [Option.bind_some, hgu, hau, hg, hoe, hv1, ha, hw, hwe, ite_true]
                  · simp only [Option.bind_some]
                    rw [ite_eq_right hwe]
                    simp only [Option.bind_none]
                    cases hlg : ledgerGroups p env₂ false ops₂ with
                    | none => rfl
                    | some gs =>
                        simp only [Option.bind_some]
                        rw [step_wit]
                        simp only [Option.bind_some, hgu, hau, hg, hoe, hv1, ha, hw, ite_eq_right hwe, ite_true]
        · simp only [hv1, ite_false, Option.bind_some]
          rw [step_s2_on s (fun _ _ => rfl), haz₂, Option.bind_some]
          cases hlg : ledgerGroups p env₂ false ops₂ with
          | none => rfl
          | some gs =>
              simp only [Option.bind_some]
              rw [step_wit]
              simp only [Option.bind_some, hgu, hg, hoe, ite_eq_right hv1, ite_true]
      · simp only [hoe, Bool.false_eq_true, ite_false]
        cases hb : asBool gv with
        | none =>
            cases hlg : ledgerGroups p env₂ false ops₂ with
            | none => rfl
            | some gs =>
                simp only [Option.bind_some, Option.bind_none]
                rw [step_wit]
                simp only [Option.bind_some, Option.bind_none, hgu, hg, ite_eq_right hoe, hb]
        | some b =>
            cases b
            · simp only [Option.bind_some, Bool.false_eq_true, ite_false]
              cases hz : Exec.assign s.env outs (outs.map fun _ => 0) with
              | none =>
                  have hcom := assign_zeros_commute rs₂ outs (outs.map fun _ => 0) s.env (fun v hv => (hc2 v hv).2)
                  rw [haz₂, hz, Option.bind_some, Option.bind_none] at hcom
                  cases hlg : ledgerGroups p env₂ false ops₂ with
                  | none => rfl
                  | some gs =>
                      simp only [Option.bind_some, Option.bind_none]
                      rw [step_wit]
                      simp only [Option.bind_some, Option.bind_none, hgu, hg, ite_eq_right hoe, hb, hcom, Bool.false_eq_true, ite_false]
              | some ew =>
                  simp only [Option.bind_some]
                  rw [step_s2_on ({ env := ew, priv := s.priv, pub := s.pub, groups := s.groups, private_ := s.private_, ledger := s.ledger })
                    (fun v hv => assign_keeps_vars hz v (fun ho => hc1 v (List.mem_append.mpr (Or.inl hv)) ho))]
                  dsimp only
                  obtain ⟨ew', haw2, heq⟩ := run_after (outs.map fun _ => 0) ew s.priv s.private_ s.ledger hz
                  rw [heq]
                  cases hlg : ledgerGroups p env₂ false ops₂ with
                  | none => simp only [Option.bind_none]
                  | some gs =>
                      simp only [Option.bind_some]
                      rw [step_wit]
                      simp only [Option.bind_some, hgu, hg, ite_eq_right hoe, hb, haw2, Bool.false_eq_true, ite_false]
            · simp only [Option.bind_some, ite_true]
              cases ha : Expr.evalList p s.env args with
              | none =>
                  cases hlg : ledgerGroups p env₂ false ops₂ with
                  | none => rfl
                  | some gs =>
                      simp only [Option.bind_some, Option.bind_none]
                      rw [step_wit]
                      simp only [Option.bind_some, Option.bind_none, hgu, hau, hg, ite_eq_right hoe, hb, ha, ite_true]
              | some av =>
                  simp only [Option.bind_some]
                  cases hw : O.witness name av s.private_ s.ledger with
                  | none =>
                      cases hlg : ledgerGroups p env₂ false ops₂ with
                      | none => rfl
                      | some gs =>
                          simp only [Option.bind_some, Option.bind_none]
                          rw [step_wit]
                          simp only [Option.bind_some, Option.bind_none, hgu, hau, hg, ite_eq_right hoe, hb, ha, hw, ite_true]
                  | some wl =>
                      simp only [Option.bind_some]
                      cases hz : Exec.assign s.env outs wl.1 with
                      | none =>
                          have hcom := assign_zeros_commute rs₂ outs wl.1 s.env (fun v hv => (hc2 v hv).2)
                          rw [haz₂, hz, Option.bind_some, Option.bind_none] at hcom
                          cases hlg : ledgerGroups p env₂ false ops₂ with
                          | none => rfl
                          | some gs =>
                              simp only [Option.bind_some, Option.bind_none]
                              rw [step_wit]
                              simp only [Option.bind_some, Option.bind_none, hgu, hau, hg, ite_eq_right hoe, hb, ha, hw, hcom, ite_true]
                      | some ew =>
                          simp only [Option.bind_some]
                          rw [step_s2_on ({ env := ew, priv := s.priv ++ wl.1, pub := s.pub, groups := s.groups, private_ := wl.2.1, ledger := wl.2.2 })
                            (fun v hv => assign_keeps_vars hz v (fun ho => hc1 v (List.mem_append.mpr (Or.inl hv)) ho))]
                          dsimp only
                          obtain ⟨ew', haw2, heq⟩ := run_after wl.1 ew (s.priv ++ wl.1) wl.2.1 wl.2.2 hz
                          rw [heq]
                          cases hlg : ledgerGroups p env₂ false ops₂ with
                          | none => simp only [Option.bind_none]
                          | some gs =>
                              simp only [Option.bind_some]
                              rw [step_wit]
                              simp only [Option.bind_some, hgu, hau, hg, ite_eq_right hoe, hb, ha, hw, haw2, ite_true]

private theorem mid_commute {ω : Type} (p : Prims) (H : Hooks) (w : WitnessOracle ω LedgerState)
    (hW : WitnessesOK w) (g₁ g₂ : Expr) (rs₂ : List Var) (ops₂ : List (Op Expr))
    (hne : ops₂ ≠ []) (hrs2g : disjointVars rs₂ (g₁.vars ++ g₂.vars) = true) :
    ∀ (mid : List Stmt) (D : Defs) (s : Exec.State ω LedgerState),
      midCommutable D g₁ (.ledger g₂ rs₂ ops₂) mid = true →
      D.Valid p s.env →
      ((g₁.eval p s.env = some 1 ∧ g₂.eval p s.env = some 0) ∨
       (g₁.eval p s.env = some 0 ∧ g₂.eval p s.env = some 1)) →
      Exec.steps p (oracles H w) (mid ++ [.ledger g₂ rs₂ ops₂]) s =
        Exec.steps p (oracles H w) (.ledger g₂ rs₂ ops₂ :: mid) s
  | [], _, _, _, _, _ => by simp [Exec.steps]
  | u :: rest, D, s, hmc, hD, hg => by
      simp only [midCommutable, Bool.and_eq_true] at hmc
      obtain ⟨hcan, hrest⟩ := hmc
      simp only [canCommutePast, Bool.and_eq_true, Bool.not_eq_true'] at hcan
      obtain ⟨⟨⟨hisL, hmatch⟩, hdu⟩, hdb⟩ := hcan
      have hc1 : ∀ v ∈ g₂.vars ++ opsVars ops₂, v ∉ u.mBinds := fun v hv hm =>
        disjointVars_mem hdb v hm (by simp only [List.mem_append, Stmt.mUses] at hv ⊢; exact Or.inl (Or.inr (by simp [hv])))
      have hc2 : ∀ v ∈ rs₂, v ∉ u.mUses ∧ v ∉ u.mBinds := fun v hv =>
        ⟨fun hu => disjointVars_mem hdu v hu (by simpa [Stmt.mBinds] using hv),
         fun hu => disjointVars_mem hdb v hu (by simp [Stmt.mBinds, hv])⟩
      have hcomm : (Exec.step p (oracles H w) s u).bind (fun r => Exec.step p (oracles H w) r (.ledger g₂ rs₂ ops₂)) =
          (Exec.step p (oracles H w) s (.ledger g₂ rs₂ ops₂)).bind (fun r => Exec.step p (oracles H w) r u) := by
        cases u with
        | witness wg name args outs sh =>
            by_cases hisow : isolatedWitness name = true
            · have hiso_u : ∀ g n a o sh', Stmt.witness wg name args outs sh = .witness g n a o sh' →
                  Isolated (oracles H w).witness n := by
                intro _ _ _ _ _ he; cases he; exact hW.isolated (by simpa [isolatedWitness] using hisow)
              have hlc : lcommutes false (.ledger g₂ rs₂ ops₂) (.witness wg name args outs sh) = true := by
                simp only [lcommutes, hisow, Bool.false_and, Bool.or_false, Bool.and_eq_true,
                  Bool.not_eq_true', List.any_eq_false, true_and]
                refine ⟨?_, ?_⟩
                · intro v hv
                  simp only [Stmt.mUses, List.mem_append] at hv
                  by_cases hm : (Stmt.witness wg name args outs sh).mBinds.contains v
                  · have hmem : v ∈ (Stmt.witness wg name args outs sh).mBinds := by simpa using hm
                    exfalso; exact disjointVars_mem hdb v hmem (by simp only [Stmt.mUses, List.mem_append] at hv ⊢; exact Or.inl (Or.inr hv))
                  · simpa using hm
                · intro v hv
                  have hv' : v ∈ rs₂ := by simpa [Stmt.mBinds] using hv
                  have ⟨hu1, hu2⟩ := hc2 v hv'
                  simp [hu1, hu2]
              exact step_commute p (oracles H w) _ hisL hiso_u g₂ rs₂ ops₂ hne false hlc s
            · simp only [beq_iff_eq, hisow, Bool.false_or] at hmatch
              have hwg : wg.eval p s.env = g₁.eval p s.env := by
                rw [← Defs.resolve_eval hD wg, hmatch, Defs.resolve_eval hD g₁]
              rcases hg with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
              · exact step_commute_inactive_ledger_witness p (oracles H w) g₂ rs₂ ops₂ hne wg name args outs sh
                  (by simpa [Stmt.mBinds] using hc1) (by simpa [Stmt.mUses, Stmt.mBinds] using hc2)
                  (fun v hv hmem => disjointVars_mem hrs2g v hv (by simp [hmem])) s hg2
              · exact step_commute_inactive_witness p (oracles H w) g₂ rs₂ ops₂ hne wg name args outs sh
                  (by simpa [Stmt.mBinds] using hc1) (by simpa [Stmt.mUses, Stmt.mBinds] using hc2) s (hwg.trans hg1)
        | ledger _ _ _ => simp [Stmt.isLedger] at hisL
        | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _
        | ledgerTyped _ _ _ => simp at hmatch
        | bind bv bhint be =>
            have hiso_u : ∀ g n a o sh, Stmt.bind bv bhint be = Stmt.witness g n a o sh →
                Isolated (oracles H w).witness n := fun _ _ _ _ _ he => by cases he
            have hlc : lcommutes false (.ledger g₂ rs₂ ops₂) (.bind bv bhint be) = true := by
              simp only [lcommutes, Bool.and_eq_true, Bool.not_eq_true',
                List.any_eq_false, true_and]
              refine ⟨?_, ?_⟩
              · intro v hv
                simp only [Stmt.mUses, List.mem_append] at hv
                by_cases hm : (Stmt.bind bv bhint be).mBinds.contains v
                · have hmem : v ∈ (Stmt.bind bv bhint be).mBinds := by simpa using hm
                  exfalso; exact disjointVars_mem hdb v hmem (by simp only [Stmt.mUses, List.mem_append] at hv ⊢; exact Or.inl (Or.inr hv))
                · simpa using hm
              · intro v hv
                have hv' : v ∈ rs₂ := by simpa [Stmt.mBinds] using hv
                have ⟨hu1, hu2⟩ := hc2 v hv'
                simp [hu1, hu2]
            exact step_commute p (oracles H w) _ hisL hiso_u g₂ rs₂ ops₂ hne false hlc s
        | assert ac amsg =>
            have hiso_u : ∀ g n a o sh, Stmt.assert ac amsg = Stmt.witness g n a o sh →
                Isolated (oracles H w).witness n := fun _ _ _ _ _ he => by cases he
            have hlc : lcommutes false (.ledger g₂ rs₂ ops₂) (.assert ac amsg) = true := by
              simp only [lcommutes, Bool.and_eq_true, Bool.not_eq_true',
                List.any_eq_false, true_and]
              refine ⟨?_, ?_⟩
              · intro v hv
                simp only [Stmt.mUses, List.mem_append] at hv
                by_cases hm : (Stmt.assert ac amsg).mBinds.contains v
                · have hmem : v ∈ (Stmt.assert ac amsg).mBinds := by simpa using hm
                  exfalso; exact disjointVars_mem hdb v hmem (by simp only [Stmt.mUses, List.mem_append] at hv ⊢; exact Or.inl (Or.inr hv))
                · simpa using hm
              · intro v hv
                have hv' : v ∈ rs₂ := by simpa [Stmt.mBinds] using hv
                have ⟨hu1, hu2⟩ := hc2 v hv'
                simp [hu1, hu2]
            exact step_commute p (oracles H w) _ hisL hiso_u g₂ rs₂ ops₂ hne false hlc s
        | constrain ce cr =>
            have hiso_u : ∀ g n a o sh, Stmt.constrain ce cr = Stmt.witness g n a o sh →
                Isolated (oracles H w).witness n := fun _ _ _ _ _ he => by cases he
            have hlc : lcommutes false (.ledger g₂ rs₂ ops₂) (.constrain ce cr) = true := by
              simp only [lcommutes, Bool.and_eq_true, Bool.not_eq_true',
                List.any_eq_false, true_and]
              refine ⟨?_, ?_⟩
              · intro v hv
                simp only [Stmt.mUses, List.mem_append] at hv
                by_cases hm : (Stmt.constrain ce cr).mBinds.contains v
                · have hmem : v ∈ (Stmt.constrain ce cr).mBinds := by simpa using hm
                  exfalso; exact disjointVars_mem hdb v hmem (by simp only [Stmt.mUses, List.mem_append] at hv ⊢; exact Or.inl (Or.inr hv))
                · simpa using hm
              · intro v hv
                have hv' : v ∈ rs₂ := by simpa [Stmt.mBinds] using hv
                have ⟨hu1, hu2⟩ := hc2 v hv'
                simp [hu1, hu2]
            exact step_commute p (oracles H w) _ hisL hiso_u g₂ rs₂ ops₂ hne false hlc s
      simp only [List.cons_append, Exec.steps, Option.bind_eq_bind]
      have hbinds_mb : ∀ v, v ∈ u.binds → v ∈ u.mBinds := fun v hv => by
        cases u <;> simp [Stmt.binds, Stmt.mBinds] at hv ⊢ <;> exact hv
      have hsub1 : ∀ r, (Exec.step p (oracles H w) s u = some r) →
          Exec.steps p (oracles H w) (rest ++ [.ledger g₂ rs₂ ops₂]) r =
            Exec.steps p (oracles H w) (.ledger g₂ rs₂ ops₂ :: rest) r := fun r hr => by
        have hg_r : (g₁.eval p r.env = some 1 ∧ g₂.eval p r.env = some 0) ∨
            (g₁.eval p r.env = some 0 ∧ g₂.eval p r.env = some 1) := by
          have hg1e : g₁.eval p r.env = g₁.eval p s.env := eval_congr_of fun v hv =>
            Stmt.step_keeps u hr v (fun hm => disjointVars_mem hdb v (hbinds_mb v hm) (by simp [hv]))
          have hg2e : g₂.eval p r.env = g₂.eval p s.env := eval_congr_of fun v hv =>
            Stmt.step_keeps u hr v (fun hm => hc1 v (by simp [hv]) (hbinds_mb v hm))
          rw [hg1e, hg2e]; exact hg
        exact mid_commute p H w hW g₁ g₂ rs₂ ops₂ hne hrs2g rest (D.after u) r hrest
          (Defs.valid_after (stepOK_exec p _) hD hr) hg_r
      cases hu : Exec.step p (oracles H w) s u with
      | none =>
          simp only [Option.bind_none]
          have h_assoc : ((Exec.step p (oracles H w) s (.ledger g₂ rs₂ ops₂)).bind fun r =>
              (Exec.step p (oracles H w) r u).bind (Exec.steps p (oracles H w) rest)) =
              ((Exec.step p (oracles H w) s (.ledger g₂ rs₂ ops₂)).bind fun r =>
                Exec.step p (oracles H w) r u).bind (Exec.steps p (oracles H w) rest) := by
            cases Exec.step p (oracles H w) s (.ledger g₂ rs₂ ops₂) <;> rfl
          rw [h_assoc, ← hcomm, hu, Option.bind_none, Option.bind_none]
      | some r =>
          simp only [Option.bind_some]
          rw [hsub1 r hu]
          simp only [Exec.steps, Option.bind_eq_bind]
          have h_assoc : ((Exec.step p (oracles H w) s (.ledger g₂ rs₂ ops₂)).bind fun r =>
              (Exec.step p (oracles H w) r u).bind (Exec.steps p (oracles H w) rest)) =
              ((Exec.step p (oracles H w) s (.ledger g₂ rs₂ ops₂)).bind fun r =>
                Exec.step p (oracles H w) r u).bind (Exec.steps p (oracles H w) rest) := by
            cases Exec.step p (oracles H w) s (.ledger g₂ rs₂ ops₂) <;> rfl
          rw [h_assoc, ← hcomm, hu, Option.bind_some]

/-! ## `zipOps` Evaluation and `mergeBlock_spec` -/

private theorem muxExpr_eval (p : Prims) (env : Env) {g e₁ e₂ : Expr} {gv : Fr}
    (hg : g.eval p env = some gv) (h01 : gv = 0 ∨ gv = 1) :
    (muxExpr g e₁ e₂).eval p env =
      if gv = 1 then
        (e₂.eval p env).bind fun _ => e₁.eval p env
      else
        (e₁.eval p env).bind fun _ => e₂.eval p env := by
  unfold muxExpr
  by_cases he : (e₁ == e₂) = true
  · have hdeq : e₁ = e₂ := eq_of_beq he
    subst hdeq
    simp only [he, ite_true]
    cases _ : e₁.eval p env <;> rcases h01 with rfl | rfl <;> simp [fr_one_ne_zero.symm]
  · simp only [he, Bool.false_eq_true, ite_false]
    rcases h01 with rfl | rfl
    · simp only [fr_one_ne_zero.symm, ite_false, Expr.eval_select, hg, asBool_zero, Option.bind_eq_bind,
        Option.bind_some]
      cases h1 : e₁.eval p env <;> cases h2 : e₂.eval p env <;> simp
    · simp only [ite_true, Expr.eval_select, hg, asBool_one, Option.bind_eq_bind, Option.bind_some]
      cases h1 : e₁.eval p env <;> cases h2 : e₂.eval p env <;> simp

private theorem muxExprs_eval (p : Prims) (env : Env) {g : Expr} {gv : Fr}
    (hg : g.eval p env = some gv) (h01 : gv = 0 ∨ gv = 1) :
    ∀ {xs ys zs : List Expr}, muxExprs g xs ys = some zs →
      if gv = 1 then
        zs.mapM (Expr.eval p env) =
          (Expr.evalList p env ys).bind fun _ => xs.mapM (Expr.eval p env)
      else
        zs.mapM (Expr.eval p env) =
          (Expr.evalList p env xs).bind fun _ => ys.mapM (Expr.eval p env)
  | [], [], zs, h => by
      simp only [muxExprs, Option.some.injEq] at h; subst h
      rcases h01 with rfl | rfl <;> simp [Expr.evalList]
  | x :: xs, y :: ys, zs, h => by
      simp only [muxExprs, Option.map_eq_some_iff] at h
      obtain ⟨rest, hr, rfl⟩ := h
      have ih := muxExprs_eval p env hg h01 hr
      have hm := muxExpr_eval p env hg h01 (e₁ := x) (e₂ := y)
      rcases h01 with rfl | rfl
      · simp only [fr_one_ne_zero.symm, ite_false] at hm ih ⊢
        simp only [List.mapM_cons, Expr.evalList, hm, ih, Option.bind_eq_bind, Option.pure_def]
        cases x.eval p env <;> cases y.eval p env <;> cases xs.mapM (Expr.eval p env) <;>
          cases Expr.evalList p env xs <;> cases ys.mapM (Expr.eval p env) <;> rfl
      · simp only [ite_true] at hm ih ⊢
        simp only [List.mapM_cons, Expr.evalList, hm, ih, Option.bind_eq_bind, Option.pure_def]
        cases x.eval p env <;> cases y.eval p env <;> cases xs.mapM (Expr.eval p env) <;>
          cases Expr.evalList p env ys <;> cases ys.mapM (Expr.eval p env) <;> rfl
  | [], _ :: _, _, h => by simp [muxExprs] at h
  | _ :: _, [], _, h => by simp [muxExprs] at h

private theorem muxExprs_evalList_eq (p : Prims) (env : Env) (xs : List Expr) :
    xs.mapM (Expr.eval p env) = Expr.evalList p env xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, Expr.evalList, ih]

private theorem evalList_cons_const_isSome (p : Prims) (env : Env) (c : Int) (xs : List Expr) :
    (Expr.evalList p env (.const c :: xs)).isSome = (Expr.evalList p env xs).isSome := by
  simp only [Expr.evalList, Expr.eval_const, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  cases Expr.evalList p env xs <;> rfl

private theorem bind_pure_isSome {α β : Type} (m : Option α) (f : α → β) :
    (m.bind fun x => some (f x)).isSome = m.isSome := by cases m <;> rfl

private theorem evalList_append_isSome (p : Prims) (env : Env) :
    ∀ a b : List Expr,
      (Expr.evalList p env (a ++ b)).isSome =
        ((Expr.evalList p env a).isSome && (Expr.evalList p env b).isSome)
  | [], b => by simp [Expr.evalList]
  | x :: a, b => by
      simp only [List.cons_append, Expr.evalList, Option.bind_eq_bind, Option.pure_def]
      cases hx : x.eval p env
      · simp
      · simp [Option.bind_some, bind_pure_isSome, evalList_append_isSome p env a b]

private theorem evalList_consts_append_isSome (p : Prims) (env : Env) (k : Nat) :
    ∀ a b : List Expr, (∀ x ∈ a, ∃ n, x = .const n) →
      (Expr.evalList p env (a ++ b)).isSome = (Expr.evalList p env b).isSome
  | [], _, _ => rfl
  | x :: a, b, h => by
      obtain ⟨n, rfl⟩ := h x (by simp)
      rw [List.cons_append, evalList_cons_const_isSome, evalList_consts_append_isSome p env k a b (fun y hy => h y (by simp [hy]))]

private theorem aligned_mapM_isSome_iff_encode (p : Prims) (env : Env) (k : Aligned Expr) :
    (k.mapM (Expr.eval p env)).isSome = (Expr.evalList p env (k.encode Expr.const)).isSome := by
  rcases k with ⟨al, xs⟩
  simp only [Aligned.mapM, Aligned.encode, Option.bind_eq_bind, Option.pure_def]
  rw [bind_pure_isSome, muxExprs_evalList_eq, List.cons_append, evalList_cons_const_isSome,
      evalList_consts_append_isSome p env 0 (al.map fun a => Expr.const (atomCode a)) xs
        (fun x hx => by simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact ⟨_, rfl⟩)]

mutual
private theorem stateLit_mapM_isSome_iff (p : Prims) (env : Env) : ∀ (v : StateLit Expr),
    (v.mapM (Expr.eval p env)).isSome = (Expr.evalList p env (v.encode Expr.const)).isSome
  | .null => rfl
  | .emptyMap => rfl
  | .emptyMerkleTree _ => rfl
  | .cell v => by
      simp only [StateLit.mapM, StateLit.encode, Option.bind_eq_bind, Option.pure_def]
      rw [bind_pure_isSome, evalList_cons_const_isSome, aligned_mapM_isSome_iff_encode]
  | .array es => by
      simp only [StateLit.mapM, StateLit.encode, Option.bind_eq_bind, Option.pure_def]
      rw [bind_pure_isSome, evalList_cons_const_isSome, stateLitList_mapM_isSome_iff]
private theorem stateLitList_mapM_isSome_iff (p : Prims) (env : Env) : ∀ (es : List (StateLit Expr)),
    (StateLit.mapMList (Expr.eval p env) es).isSome =
      (Expr.evalList p env (StateLit.encodeList Expr.const es)).isSome
  | [] => rfl
  | e :: es => by
      simp only [StateLit.mapMList, StateLit.encodeList, Option.bind_eq_bind, Option.pure_def]
      rw [evalList_append_isSome, ← stateLit_mapM_isSome_iff p env e, ← stateLitList_mapM_isSome_iff p env es]
      cases StateLit.mapM (Expr.eval p env) e <;> cases StateLit.mapMList (Expr.eval p env) es <;> rfl
end

private theorem op_mapM_isSome_iff_encode (p : Prims) (env : Env) :
    ∀ op : Op Expr, (op.mapM (Expr.eval p env)).isSome = (Expr.evalList p env (op.encode Expr.const)).isSome
  | .lt | .eq | .type | .size | .and | .or | .neg | .log | .root | .pop | .add | .sub
  | .member | .ckpt => by
      simp [Op.mapM, Op.encode, Expr.evalList, Expr.eval_const]
  | .pushNull _ | .rem _ | .dup _ | .swap _ | .branch _ | .jmp _ | .concat _ | .concatCached _
  | .ins _ _ => by
      simp [Op.mapM, Op.encode, Expr.evalList, Expr.eval_const]
  | .addi e | .subi e => by
      simp only [Op.mapM, Op.encode, Option.bind_eq_bind, Option.pure_def]
      rw [bind_pure_isSome, evalList_cons_const_isSome]
      simp only [Expr.evalList, Option.bind_eq_bind, Option.pure_def]
      cases e.eval p env <;> rfl
  | .popeq c a rs => by
      simp only [Op.mapM, Op.encode, Option.bind_eq_bind, Option.pure_def]
      rw [bind_pure_isSome, muxExprs_evalList_eq, List.cons_append, evalList_cons_const_isSome,
          List.cons_append, evalList_cons_const_isSome,
          evalList_consts_append_isSome p env 0 _ rs (fun x hx => by
            simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact ⟨_, rfl⟩)]
  | .push s v => by
      simp only [Op.mapM, Op.encode, Option.bind_eq_bind, Option.pure_def]
      rw [bind_pure_isSome, evalList_cons_const_isSome, evalList_cons_const_isSome,
          aligned_mapM_isSome_iff_encode]
  | .pushState s v => by
      simp only [Op.mapM, Op.encode, Option.bind_eq_bind, Option.pure_def]
      rw [bind_pure_isSome, evalList_cons_const_isSome, stateLit_mapM_isSome_iff]
  | .idx c pp path => by
      simp only [Op.mapM, Op.encode, Option.bind_eq_bind, Option.pure_def]
      rw [bind_pure_isSome, evalList_cons_const_isSome]
      induction path with
      | nil => rfl
      | cons k ks ih =>
          simp only [List.mapM_cons, List.flatMap_cons, Option.bind_eq_bind, Option.pure_def]
          rw [evalList_append_isSome, ← aligned_mapM_isSome_iff_encode p env k]
          cases k.mapM (Expr.eval p env)
          · simp
          · simp only [Option.bind_some, Option.isSome_some, Bool.true_and]
            rw [bind_pure_isSome]; exact ih
  | .idxStack path => by
      simp only [Op.mapM, Op.encode, Option.bind_eq_bind, Option.pure_def]
      rw [bind_pure_isSome, List.cons_append, evalList_cons_const_isSome, evalList_append_isSome,
          show (Expr.evalList p env [Expr.const (-1)]).isSome = true by simp [Expr.evalList, Expr.eval_const],
          Bool.and_true]
      induction path with
      | nil => rfl
      | cons k ks ih =>
          simp only [List.mapM_cons, List.flatMap_cons, Option.bind_eq_bind, Option.pure_def]
          rw [evalList_append_isSome, ← aligned_mapM_isSome_iff_encode p env k]
          cases k.mapM (Expr.eval p env)
          · simp
          · simp only [Option.bind_some, Option.isSome_some, Bool.true_and]
            rw [bind_pure_isSome]; exact ih

private theorem request_isSome_iff_ledgerGroups (p : Prims) (env : Env) (act : Bool) :
    ∀ ops : List (Op Expr), (Exec.request p env ops).isSome = (ledgerGroups p env act ops).isSome
  | [] => rfl
  | op :: ops => by
      have ih := request_isSome_iff_ledgerGroups p env act ops
      have hop := op_mapM_isSome_iff_encode p env op
      simp only [Exec.request, ledgerGroups, Option.bind_eq_bind, Option.pure_def]
      cases hm : op.mapM (Expr.eval p env) <;> cases he : Expr.evalList p env (op.encode Expr.const)
      · rfl
      · rw [hm, he] at hop; cases hop
      · rw [hm, he] at hop; cases hop
      · simp only [Option.bind_some, bind_pure_isSome]
        cases hr : Exec.request p env ops <;> cases hg : ledgerGroups p env act ops <;> simp_all

private theorem muxAligned_eval (p : Prims) (env : Env) {g : Expr} {gv : Fr}
    (hg : g.eval p env = some gv) (h01 : gv = 0 ∨ gv = 1)
    {a₁ a₂ am : Aligned Expr} (hm : muxAligned g a₁ a₂ = some am) :
    if gv = 1 then
      am.mapM (Expr.eval p env) = (a₂.mapM (Expr.eval p env)).bind fun _ => a₁.mapM (Expr.eval p env)
    else
      am.mapM (Expr.eval p env) = (a₁.mapM (Expr.eval p env)).bind fun _ => a₂.mapM (Expr.eval p env) := by
  simp only [muxAligned] at hm
  by_cases ha : (a₁.align == a₂.align) = true
  · simp only [ha, ite_true, Option.map_eq_some_iff] at hm
    obtain ⟨vs, hvs, rfl⟩ := hm
    have hev := muxExprs_eval p env hg h01 hvs
    have haeq : a₁.align = a₂.align := eq_of_beq ha
    rcases h01 with rfl | rfl
    · simp only [fr_one_ne_zero.symm, ite_false] at hev ⊢
      simp only [Aligned.mapM, hev, ← muxExprs_evalList_eq, haeq, Option.bind_eq_bind]
      cases a₁.vals.mapM (Expr.eval p env) <;> cases a₂.vals.mapM (Expr.eval p env) <;> rfl
    · simp only [ite_true] at hev ⊢
      simp only [Aligned.mapM, hev, ← muxExprs_evalList_eq, haeq, Option.bind_eq_bind]
      cases a₁.vals.mapM (Expr.eval p env) <;> cases a₂.vals.mapM (Expr.eval p env) <;> rfl
  · simp [ha] at hm

private theorem muxPath_eval (p : Prims) (env : Env) {g : Expr} {gv : Fr}
    (hg : g.eval p env = some gv) (h01 : gv = 0 ∨ gv = 1) :
    ∀ {p₁ p₂ pm : List (Aligned Expr)}, muxPath g p₁ p₂ = some pm →
      if gv = 1 then
        pm.mapM (Aligned.mapM (Expr.eval p env)) =
          (p₂.mapM (Aligned.mapM (Expr.eval p env))).bind fun _ => p₁.mapM (Aligned.mapM (Expr.eval p env))
      else
        pm.mapM (Aligned.mapM (Expr.eval p env)) =
          (p₁.mapM (Aligned.mapM (Expr.eval p env))).bind fun _ => p₂.mapM (Aligned.mapM (Expr.eval p env))
  | [], [], pm, h => by
      simp only [muxPath, Option.some.injEq] at h; subst h
      rcases h01 with rfl | rfl <;> simp
  | a :: as, b :: bs, pm, h => by
      simp only [muxPath, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨ab, hab, h⟩ := bind_some_elim h
      obtain ⟨rest, hr, h⟩ := bind_some_elim h
      simp only [Option.some.injEq] at h; subst h
      have hm := muxAligned_eval p env hg h01 hab
      have ih := muxPath_eval p env hg h01 hr
      rcases h01 with rfl | rfl
      · simp only [fr_one_ne_zero.symm, ite_false] at hm ih ⊢
        simp only [List.mapM_cons, hm, ih, Option.bind_eq_bind, Option.pure_def]
        cases a.mapM (Expr.eval p env) <;> cases b.mapM (Expr.eval p env) <;>
          cases as.mapM (Aligned.mapM (Expr.eval p env)) <;>
          cases bs.mapM (Aligned.mapM (Expr.eval p env)) <;> rfl
      · simp only [ite_true] at hm ih ⊢
        simp only [List.mapM_cons, hm, ih, Option.bind_eq_bind, Option.pure_def]
        cases a.mapM (Expr.eval p env) <;> cases b.mapM (Expr.eval p env) <;>
          cases as.mapM (Aligned.mapM (Expr.eval p env)) <;>
          cases bs.mapM (Aligned.mapM (Expr.eval p env)) <;> rfl
  | [], _ :: _, _, h => by simp [muxPath] at h
  | _ :: _, [], _, h => by simp [muxPath] at h

private theorem blank_popeq_vars (p : Prims) (env : Env) (c : Bool) (a : List Zkir.AlignAtom)
    {r₁ r₂ fSlice : List Expr} (hr1 : ∀ e ∈ r₁, ∃ v x, e = .var v ∧ env v = .native x)
    (hr2 : ∀ e ∈ r₂, ∃ v x, e = .var v ∧ env v = .native x)
    (hf : ∀ e ∈ fSlice, ∃ v x, e = .var v ∧ env v = .native x) {gv : Fr} (h01 : gv = 0 ∨ gv = 1) :
    ((Op.popeq c a fSlice).mapM (Expr.eval p env)).map Exec.blank =
      if gv = 1 then
        ((Op.popeq c a r₂).mapM (Expr.eval p env)).bind fun _ =>
          ((Op.popeq c a r₁).mapM (Expr.eval p env)).map Exec.blank
      else
        ((Op.popeq c a r₁).mapM (Expr.eval p env)).bind fun _ =>
          ((Op.popeq c a r₂).mapM (Expr.eval p env)).map Exec.blank := by
  have eval_vars : ∀ r : List Expr, (∀ e ∈ r, ∃ v x, e = .var v ∧ env v = .native x) →
      ∃ vs, r.mapM (Expr.eval p env) = some vs := by
    intro r hr
    induction r with
    | nil => exact ⟨[], rfl⟩
    | cons e r ih =>
        obtain ⟨v, x, rfl, hx⟩ := hr e (by simp)
        obtain ⟨vs, hvs⟩ := ih (fun x hx => hr x (by simp [hx]))
        exact ⟨x :: vs, by simp [List.mapM_cons, Expr.eval_var, hx, hvs, Zkir.Value.asNative]⟩
  obtain ⟨v1, hv1⟩ := eval_vars r₁ hr1
  obtain ⟨v2, hv2⟩ := eval_vars r₂ hr2
  obtain ⟨vf, hvf⟩ := eval_vars fSlice hf
  rcases h01 with rfl | rfl <;>
    simp [Op.mapM, hv1, hv2, hvf, Exec.blank, fr_one_ne_zero.symm]

private def zipStepProp (g₁ : Expr) (op₁ op₂ opM : Op Expr) (fIn fOut : List Var) : Prop :=
  match op₁, op₂ with
  | .lt, .lt | .eq, .eq | .type, .type | .size, .size | .and, .and | .or, .or
  | .neg, .neg | .log, .log | .root, .root | .pop, .pop | .add, .add | .sub, .sub
  | .member, .member | .ckpt, .ckpt => opM = op₁ ∧ fOut = fIn
  | .dup n, .dup n' | .swap n, .swap n' | .branch n, .branch n' | .jmp n, .jmp n'
  | .concat n, .concat n' | .concatCached n, .concatCached n' => n = n' ∧ opM = op₁ ∧ fOut = fIn
  | .ins c n, .ins c' n' => c = c' ∧ n = n' ∧ opM = op₁ ∧ fOut = fIn
  | .rem c, .rem c' | .pushNull c, .pushNull c' => c = c' ∧ opM = op₁ ∧ fOut = fIn
  | .addi e₁, .addi e₂ => opM = .addi (muxExpr g₁ e₁ e₂) ∧ fOut = fIn
  | .subi e₁, .subi e₂ => opM = .subi (muxExpr g₁ e₁ e₂) ∧ fOut = fIn
  | .push s₁ a₁, .push s₂ a₂ => ∃ am, s₁ = s₂ ∧ muxAligned g₁ a₁ a₂ = some am ∧ opM = .push s₁ am ∧ fOut = fIn
  | .idx c₁ pp₁ p₁, .idx c₂ pp₂ p₂ => ∃ pm, c₁ = c₂ ∧ pp₁ = pp₂ ∧ muxPath g₁ p₁ p₂ = some pm ∧ opM = .idx c₁ pp₁ pm ∧ fOut = fIn
  | .idxStack p₁, .idxStack p₂ => ∃ pm, muxPath g₁ p₁ p₂ = some pm ∧ opM = .idxStack pm ∧ fOut = fIn
  | .popeq c₁ a₁ r₁, .popeq c₂ a₂ r₂ => c₁ = c₂ ∧ a₁ = a₂ ∧ r₁.length = r₂.length ∧ r₁.length ≤ fIn.length ∧
      opM = .popeq c₁ a₁ ((fIn.take r₁.length).map Expr.var) ∧ fOut = fIn.drop r₁.length
  | _, _ => False

private theorem blank_muxed_op (p : Prims) (env : Env) {g₁ : Expr} {gv : Fr}
    (hg : g₁.eval p env = some gv) (h01 : gv = 0 ∨ gv = 1)
    {op₁ op₂ opM : Op Expr} {fIn fOut : List Var}
    (hp1 : ∀ c a r, op₁ = .popeq c a r → ∀ e ∈ r, ∃ v x, e = .var v ∧ env v = .native x)
    (hp2 : ∀ c a r, op₂ = .popeq c a r → ∀ e ∈ r, ∃ v x, e = .var v ∧ env v = .native x)
    (hfn : ∀ v ∈ fIn, ∃ x, env v = .native x)
    (hstep : zipStepProp g₁ op₁ op₂ opM fIn fOut) :
    (opM.mapM (Expr.eval p env)).map Exec.blank =
      if gv = 1 then
        (op₂.mapM (Expr.eval p env)).bind fun _ => (op₁.mapM (Expr.eval p env)).map Exec.blank
      else
        (op₁.mapM (Expr.eval p env)).bind fun _ => (op₂.mapM (Expr.eval p env)).map Exec.blank := by
  cases op₁ <;> cases op₂ <;> simp only [zipStepProp] at hstep
  case addi.addi e₁ e₂ =>
    rcases hstep with ⟨rfl, _⟩
    have hm := muxExpr_eval p env hg h01 (e₁ := e₁) (e₂ := e₂)
    rcases h01 with rfl | rfl <;> simp only [fr_one_ne_zero.symm, ite_false, ite_true] at hm ⊢ <;>
      simp only [Op.mapM, hm, Option.bind_eq_bind] <;>
      cases e₁.eval p env <;> cases e₂.eval p env <;> simp [Exec.blank]
  case subi.subi e₁ e₂ =>
    rcases hstep with ⟨rfl, _⟩
    have hm := muxExpr_eval p env hg h01 (e₁ := e₁) (e₂ := e₂)
    rcases h01 with rfl | rfl <;> simp only [fr_one_ne_zero.symm, ite_false, ite_true] at hm ⊢ <;>
      simp only [Op.mapM, hm, Option.bind_eq_bind] <;>
      cases e₁.eval p env <;> cases e₂.eval p env <;> simp [Exec.blank]
  case push.push s₁ a₁ s₂ a₂ =>
    obtain ⟨am, rfl, hm, rfl, _⟩ := hstep
    have ha := muxAligned_eval p env hg h01 hm
    rcases h01 with rfl | rfl <;> simp only [fr_one_ne_zero.symm, ite_false, ite_true] at ha ⊢ <;>
      simp only [Op.mapM, ha, Option.bind_eq_bind] <;>
      cases a₁.mapM (Expr.eval p env) <;> cases a₂.mapM (Expr.eval p env) <;> simp [Exec.blank]
  case idx.idx c₁ pp₁ p₁ c₂ pp₂ p₂ =>
    obtain ⟨pm, rfl, rfl, hm, rfl, _⟩ := hstep
    have hp := muxPath_eval p env hg h01 hm
    rcases h01 with rfl | rfl <;> simp only [fr_one_ne_zero.symm, ite_false, ite_true] at hp ⊢ <;>
      simp only [Op.mapM, hp, Option.bind_eq_bind] <;>
      cases p₁.mapM (Aligned.mapM (Expr.eval p env)) <;>
      cases p₂.mapM (Aligned.mapM (Expr.eval p env)) <;> simp [Exec.blank]
  case idxStack.idxStack p₁ p₂ =>
    obtain ⟨pm, hm, rfl, _⟩ := hstep
    have hp := muxPath_eval p env hg h01 hm
    rcases h01 with rfl | rfl <;> simp only [fr_one_ne_zero.symm, ite_false, ite_true] at hp ⊢ <;>
      simp only [Op.mapM, hp, Option.bind_eq_bind] <;>
      cases p₁.mapM (Aligned.mapM (Expr.eval p env)) <;>
      cases p₂.mapM (Aligned.mapM (Expr.eval p env)) <;> simp [Exec.blank]
  case popeq.popeq c₁ a₁ r₁ c₂ a₂ r₂ =>
    obtain ⟨rfl, rfl, -, -, rfl, _⟩ := hstep
    exact blank_popeq_vars p env c₁ a₁ (hp1 c₁ a₁ r₁ rfl) (hp2 c₁ a₁ r₂ rfl)
      (fun e he => by
        simp only [List.mem_map] at he; obtain ⟨v, hv, rfl⟩ := he
        obtain ⟨x, hx⟩ := hfn v (List.mem_of_mem_take hv); exact ⟨v, x, rfl, hx⟩) h01
  all_goals
    first
    | exact absurd hstep id
    | (obtain ⟨rfl, rfl, rfl, _⟩ := hstep
       rcases h01 with rfl | rfl <;> simp [Op.mapM, Exec.blank])
    | (obtain ⟨rfl, rfl, _⟩ := hstep
       rcases h01 with rfl | rfl <;> simp [Op.mapM, Exec.blank])
    | (obtain ⟨rfl, _⟩ := hstep
       rcases h01 with rfl | rfl <;> simp [Op.mapM, Exec.blank])

private theorem allResults_all_vars : ∀ (ops : List (Op Expr)) (rs : List Var),
    allResults ops = rs.map Expr.var →
    ∀ op ∈ ops, ∀ c a r, op = .popeq c a r → ∀ e ∈ r, ∃ v, v ∈ rs ∧ e = .var v := by
  intro ops rs h op hop c a r heq e he
  subst heq
  have hm : e ∈ allResults ops := List.mem_flatMap.mpr ⟨_, hop, by simpa [Op.results] using he⟩
  rw [h] at hm
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
  exact ⟨v, hv, rfl⟩

private theorem zipOps_step_cons {g₁ : Expr} {op₁ op₂ : Op Expr} {ops₁ ops₂ : List (Op Expr)}
    {fresh : List Var} {opsM : List (Op Expr)} :
    zipOps g₁ (op₁ :: ops₁) (op₂ :: ops₂) fresh = some opsM →
    ∃ opM opsM' fOut, opsM = opM :: opsM' ∧ zipOps g₁ ops₁ ops₂ fOut = some opsM' ∧
      zipStepProp g₁ op₁ op₂ opM fresh fOut := by
  intro hz
  cases op₁ <;> cases op₂ <;> simp only [zipOps] at hz
  all_goals try cases hz
  case push.push s₁ a₁ s₂ a₂ =>
    split at hz
    · next hs =>
        simp only [beq_iff_eq] at hs
        simp only [Option.bind_eq_bind, Option.pure_def] at hz
        obtain ⟨am, ham, hz⟩ := bind_some_elim hz
        obtain ⟨rest, hr, hz⟩ := bind_some_elim hz
        simp only [Option.some.injEq] at hz; subst hz
        exact ⟨_, rest, fresh, rfl, hr, by simp [zipStepProp, hs, ham]⟩
    · cases hz
  case idx.idx c₁ pp₁ p₁ c₂ pp₂ p₂ =>
    split at hz
    · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        simp only [Option.bind_eq_bind, Option.pure_def] at hz
        obtain ⟨pm, hpm, hz⟩ := bind_some_elim hz
        obtain ⟨rest, hr, hz⟩ := bind_some_elim hz
        simp only [Option.some.injEq] at hz; subst hz
        exact ⟨_, rest, fresh, rfl, hr, by simp [zipStepProp, hc, hpm]⟩
    · cases hz
  case idxStack.idxStack p₁ p₂ =>
    simp only [Option.bind_eq_bind, Option.pure_def] at hz
    obtain ⟨pm, hpm, hz⟩ := bind_some_elim hz
    obtain ⟨rest, hr, hz⟩ := bind_some_elim hz
    simp only [Option.some.injEq] at hz; subst hz
    exact ⟨_, rest, fresh, rfl, hr, by simp [zipStepProp, hpm]⟩
  case popeq.popeq c₁ a₁ r₁ c₂ a₂ r₂ =>
    split at hz
    · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨rest, hr, hreq⟩ := Option.map_eq_some_iff.mp hz
        subst hreq
        exact ⟨_, rest, fresh.drop r₁.length, rfl, hr,
          by simp [zipStepProp, hc]; omega⟩
    · cases hz
  all_goals
    first
    | (obtain ⟨rest, hr, hreq⟩ := Option.map_eq_some_iff.mp hz
       subst hreq
       exact ⟨_, rest, fresh, rfl, hr, by simp [zipStepProp]⟩)
    | (split at hz
       · next hc =>
           simp only [Bool.and_eq_true, beq_iff_eq] at hc
           obtain ⟨rest, hr, hreq⟩ := Option.map_eq_some_iff.mp hz
           subst hreq
           exact ⟨_, rest, fresh, rfl, hr, by simp [zipStepProp, hc]⟩
       · cases hz)

private theorem zipStepProp_fOut {g₁ : Expr} {op₁ op₂ opM : Op Expr} {fIn fOut : List Var}
    (h : zipStepProp g₁ op₁ op₂ opM fIn fOut) : ∀ v ∈ fOut, v ∈ fIn := by
  cases op₁ <;> cases op₂ <;> simp only [zipStepProp] at h
  all_goals
    first
    | (obtain ⟨_, _, _, _, _, rfl⟩ := h)
    | (obtain ⟨_, _, _, _, rfl⟩ := h)
    | (obtain ⟨_, _, _, rfl⟩ := h)
    | (obtain ⟨_, _, rfl⟩ := h)
    | (obtain ⟨_, rfl⟩ := h)
  all_goals first | exact fun _ h => h | exact fun _ h => List.mem_of_mem_drop h

private theorem zipOps_request_aux (p : Prims) (env : Env) {g₁ : Expr} {gv : Fr}
    (hg : g₁.eval p env = some gv) (h01 : gv = 0 ∨ gv = 1) :
    ∀ (ops₁ ops₂ opsM : List (Op Expr)) (fresh : List Var),
      (∀ op ∈ ops₁, ∀ c a r, op = .popeq c a r → ∀ e ∈ r, ∃ v x, e = .var v ∧ env v = .native x) →
      (∀ op ∈ ops₂, ∀ c a r, op = .popeq c a r → ∀ e ∈ r, ∃ v x, e = .var v ∧ env v = .native x) →
      (∀ v ∈ fresh, ∃ x, env v = .native x) →
      zipOps g₁ ops₁ ops₂ fresh = some opsM →
      if gv = 1 then
        Exec.request p env opsM =
          (ledgerGroups p env false ops₂).bind fun _ => Exec.request p env ops₁
      else
        Exec.request p env opsM =
          (ledgerGroups p env false ops₁).bind fun _ => Exec.request p env ops₂
  | [], [], opsM, fresh, _, _, _, hz => by
      cases fresh <;> simp [zipOps] at hz
      subst hz; rcases h01 with rfl | rfl <;> simp [Exec.request, ledgerGroups]
  | [], _ :: _, _, _, _, _, _, hz => by simp [zipOps] at hz
  | _ :: _, [], _, _, _, _, _, hz => by simp [zipOps] at hz
  | op₁ :: ops₁, op₂ :: ops₂, opsM, fresh, hp1, hp2, hfn, hz => by
      obtain ⟨opM, opsM', fOut, rfl, hz', hstep⟩ := zipOps_step_cons hz
      have hfOut := zipStepProp_fOut hstep
      have ih := zipOps_request_aux p env hg h01 ops₁ ops₂ opsM' fOut
        (fun o ho => hp1 o (by simp [ho])) (fun o ho => hp2 o (by simp [ho]))
        (fun v hv => hfn v (hfOut v hv)) hz'
      have hb := blank_muxed_op p env hg h01 (hp1 op₁ (by simp)) (hp2 op₂ (by simp)) hfn hstep
      have hre1 : (op₁.mapM (Expr.eval p env)).isSome = (Expr.evalList p env (op₁.encode Expr.const)).isSome :=
        op_mapM_isSome_iff_encode p env op₁
      have hre2 : (op₂.mapM (Expr.eval p env)).isSome = (Expr.evalList p env (op₂.encode Expr.const)).isSome :=
        op_mapM_isSome_iff_encode p env op₂
      rcases h01 with rfl | rfl
      · simp only [fr_one_ne_zero.symm, ite_false] at hb ih ⊢
        simp only [Exec.request, ledgerGroups, Option.bind_eq_bind, Option.pure_def]
        rw [show (opM.mapM (Expr.eval p env)).bind (fun op' =>
            (Exec.request p env opsM').bind fun rest => some (Exec.blank op' :: rest)) =
            ((opM.mapM (Expr.eval p env)).map Exec.blank).bind fun b' =>
              (Exec.request p env opsM').map (b' :: ·) by
          cases opM.mapM (Expr.eval p env) <;> cases Exec.request p env opsM' <;> rfl]
        rw [hb, ih]
        cases ho1 : op₁.mapM (Expr.eval p env) <;> cases he1 : Expr.evalList p env (op₁.encode Expr.const) <;>
          cases ho2 : op₂.mapM (Expr.eval p env) <;>
          cases hr1 : ledgerGroups p env false ops₁ <;>
          cases hr2 : Exec.request p env ops₂ <;> simp_all
      · simp only [ite_true] at hb ih ⊢
        simp only [Exec.request, ledgerGroups, Option.bind_eq_bind, Option.pure_def]
        rw [show (opM.mapM (Expr.eval p env)).bind (fun op' =>
            (Exec.request p env opsM').bind fun rest => some (Exec.blank op' :: rest)) =
            ((opM.mapM (Expr.eval p env)).map Exec.blank).bind fun b' =>
              (Exec.request p env opsM').map (b' :: ·) by
          cases opM.mapM (Expr.eval p env) <;> cases Exec.request p env opsM' <;> rfl]
        rw [hb, ih]
        cases ho1 : op₁.mapM (Expr.eval p env) <;> cases ho2 : op₂.mapM (Expr.eval p env) <;>
          cases he2 : Expr.evalList p env (op₂.encode Expr.const) <;>
          cases hr1 : Exec.request p env ops₁ <;>
          cases hr2 : ledgerGroups p env false ops₂ <;> simp_all

private theorem mem_varsList_of {e : Expr} {v : Var} (hv : v ∈ e.vars) :
    ∀ {xs : List Expr}, e ∈ xs → v ∈ Expr.varsList xs
  | _ :: _, .head _ => List.mem_append.mpr (Or.inl hv)
  | _ :: _xs, .tail _ h => List.mem_append.mpr (Or.inr (mem_varsList_of hv h))

private theorem op_blank_eq_of_not_popeq : ∀ op : Op Expr,
    (∀ c a r, op ≠ .popeq c a r) → op.blank = op
  | .popeq c a r, h => absurd rfl (h c a r)
  | .lt, _ | .eq, _ | .type, _ | .size, _ | .and, _ | .or, _ | .neg, _ | .log, _
  | .root, _ | .pop, _ | .add, _ | .sub, _ | .member, _ | .ckpt, _
  | .addi _, _ | .subi _, _ | .push _ _, _ | .pushNull _, _ | .rem _, _
  | .dup _, _ | .swap _, _ | .idx _ _ _, _ | .ins _ _, _ | .pushState _ _, _
  | .branch _, _ | .jmp _, _ | .concat _, _ | .idxStack _, _ | .concatCached _, _ => rfl

private theorem ledgerGroups_congr_env {p : Prims} {e₁ e₂ : Env} {act : Bool} {ops : List (Op Expr)}
    (h : ∀ op ∈ ops, ∀ v ∈ Expr.varsList (op.encode Expr.const), e₁ v = e₂ v) :
    ledgerGroups p e₁ act ops = ledgerGroups p e₂ act ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
      simp only [ledgerGroups, Option.bind_eq_bind]
      have hel : Expr.evalList p e₁ (op.encode Expr.const) = Expr.evalList p e₂ (op.encode Expr.const) :=
        evalList_congr_of fun v hv => h op (by simp) v (by
          obtain ⟨x, hx, hvx⟩ := exprList_vars_mem hv
          exact mem_varsList_of hvx hx)
      rw [hel, ih (fun o ho v hv => h o (by simp [ho]) v hv)]

private theorem assign_env_keeps_notin {env env' : Env} {rs : List Var} {xs : List Fr}
    (ha : Exec.assign env (rs.map fun v => (v, none)) xs = some env') :
    ∀ u, u ∉ rs → env' u = env u := fun u hu => by
  exact assign_keeps_vars ha u (by simpa [List.map_map, Function.comp_def] using hu)

private theorem ledgerGroups_fresh_isSome_clean (p : Prims) (act : Bool) {env₁ env₂ : Env} {fresh : List Var}
    (hk : ∀ u, u ∉ fresh → env₂ u = env₁ u) (hfn : ∀ u ∈ fresh, ∃ x, env₂ u = .native x) :
    ∀ opsM : List (Op Expr),
      IR.ledgerProblem fresh opsM = none →
      (Exec.request p env₁ opsM).isSome = true →
      (ledgerGroups p env₂ act opsM).isSome = true := by
  intro opsM hlp hreq
  rw [← request_isSome_iff_ledgerGroups p env₂ act opsM]
  have hall_vars := allResults_all_vars opsM fresh (by
    unfold ledgerProblem at hlp
    split at hlp
    · simp at hlp
    · simp_all)
  have hno_fresh : ∀ op ∈ opsM, ∀ v ∈ Expr.varsList (op.blank.encode Expr.const), v ∉ fresh := by
    unfold ledgerProblem at hlp
    split at hlp
    · simp at hlp
    · split at hlp
      · simp at hlp
      · intro op hop v hv hmem
        cases hf : ((opsM.flatMap fun op => Expr.varsList (op.blank.encode Expr.const)).find? fresh.contains) with
        | some w => simp [hf] at hlp
        | none =>
            have hmem' : v ∈ opsM.flatMap fun op => Expr.varsList (op.blank.encode Expr.const) :=
              List.mem_flatMap.mpr ⟨op, hop, hv⟩
            have hc := List.find?_eq_none.mp hf v hmem'
            simp [hmem] at hc
  have hop_ok : ∀ op ∈ opsM, (op.mapM (Expr.eval p env₁)).isSome = true →
      (op.mapM (Expr.eval p env₂)).isSome = true := by
    intro op hop h1
    rw [op_mapM_isSome_iff_encode]
    by_cases hpq : ∃ c a r, op = .popeq c a r
    · obtain ⟨c, a, r, rfl⟩ := hpq
      simp only [Op.encode]
      rw [List.cons_append, evalList_cons_const_isSome, List.cons_append, evalList_cons_const_isSome,
        evalList_consts_append_isSome p env₂ 0 (a.map fun x => .const (atomCode x)) r
          (fun x hx => by simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact ⟨_, rfl⟩)]
      have hvr := hall_vars (.popeq c a r) hop c a r rfl
      clear h1 hlp hop hreq
      induction r with
      | nil => rfl
      | cons e rs ih_r =>
          obtain ⟨v, hvf, rfl⟩ := hvr e (by simp)
          obtain ⟨x, hx⟩ := hfn v hvf
          obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp (ih_r (fun x hx => hvr x (by simp [hx])))
          simp [Expr.evalList, Expr.eval_var, hx, Zkir.Value.asNative, hys]
    · have hnp : ∀ c a r, op ≠ .popeq c a r := fun c a r h => hpq ⟨c, a, r, h⟩
      have hcongr : Expr.evalList p env₂ (op.encode Expr.const) = Expr.evalList p env₁ (op.encode Expr.const) := by
        apply evalList_congr_of
        intro v hv
        apply hk v (hno_fresh _ hop v (by
          rw [op_blank_eq_of_not_popeq op hnp]
          obtain ⟨x, hx, hvx⟩ := exprList_vars_mem hv
          exact mem_varsList_of hvx hx))
      rw [hcongr, ← op_mapM_isSome_iff_encode p env₁]; exact h1
  have hloop : ∀ (l : List (Op Expr)),
      (∀ op ∈ l, (op.mapM (Expr.eval p env₁)).isSome = true → (op.mapM (Expr.eval p env₂)).isSome = true) →
      (Exec.request p env₁ l).isSome = true →
      (Exec.request p env₂ l).isSome = true := by
    intro l hok hrl
    induction l with
    | nil => rfl
    | cons op l ih =>
        simp only [Exec.request, Option.bind_eq_bind, Option.pure_def] at hrl ⊢
        cases hrop : op.mapM (Expr.eval p env₁) with
        | none => simp [hrop] at hrl
        | some o1 =>
            simp only [hrop, Option.bind_some] at hrl
            cases hrest : Exec.request p env₁ l with
            | none => simp [hrest] at hrl
            | some r1 =>
                obtain ⟨o2, ho2⟩ := Option.isSome_iff_exists.mp (hok op (by simp) (by simp [hrop]))
                obtain ⟨r2, hr2⟩ := Option.isSome_iff_exists.mp
                  (ih (fun o ho => hok o (by simp [ho])) (by simp [hrest]))
                simp [ho2, hr2]
  exact hloop opsM hop_ok hreq

/-! ## Select-Bind Evaluation & `mergeBlock_spec` -/

private theorem assign_none_of_length {rs : List Var} {xs : List Fr} {env : Env}
    (hlen : xs.length = rs.length) :
    ∃ env', Exec.assign env (rs.map fun v => (v, none)) xs = some env' ∧
      (∀ u, u ∉ rs → env' u = env u) := by
  induction rs generalizing xs env with
  | nil => cases xs <;> simp_all [Exec.assign]
  | cons r rs ih =>
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
          obtain ⟨env', ha, hk⟩ := ih (env := env.set r x) (by simpa using hlen)
          refine ⟨env', ha, fun u hu => ?_⟩
          simp only [List.mem_cons, not_or] at hu
          rw [hk u hu.2]; simp [Env.set, hu.1]

private theorem assign_none_get {rs : List Var} {xs : List Fr} {env env' : Env}
    (hnodup : rs.Nodup) (hlen : xs.length = rs.length)
    (ha : Exec.assign env (rs.map fun v => (v, none)) xs = some env') :
    ∀ i (hi : i < rs.length), env' rs[i] = .native (xs[i]'(by omega)) := by
  induction rs generalizing xs env with
  | nil => intro i hi; cases hi
  | cons r rs ih =>
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
          simp only [List.nodup_cons] at hnodup
          simp only [List.map_cons, Exec.assign] at ha
          intro i hi
          cases i with
          | zero =>
              have hkeep := assign_env_keeps_notin ha r hnodup.1
              simpa [Env.set] using hkeep
          | succ j =>
              exact ih hnodup.2 (by simpa using hlen) ha j (by simpa using hi)

private theorem assign_agree_fn {rs : List Var} {xs : List Fr} {e₁ e₂ : Env}
    (hagree : ∀ v, e₁ v = e₂ v) :
    Exec.assign e₁ (rs.map fun v => (v, none)) xs = Exec.assign e₂ (rs.map fun v => (v, none)) xs := by
  have : e₁ = e₂ := funext hagree
  subst this; rfl

private theorem nodup_map_of_inj {α β : Type} (f : α → β) (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
      simp only [List.nodup_cons] at h
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, nodup_map_of_inj f hinj h.2⟩
      simp only [List.mem_map] at hm
      obtain ⟨b, hb, hab⟩ := hm
      exact h.1 (hinj b a hab ▸ hb)

private theorem freshVars_nodup (nextVar k : Nat) : ((List.range k).map (nextVar + ·)).Nodup :=
  nodup_map_of_inj (nextVar + ·) (fun _ _ h => by omega) List.nodup_range

private theorem freshVars_ge (nextVar k : Nat) :
    ∀ fv ∈ (List.range k).map (nextVar + ·), nextVar ≤ fv := by
  intro fv hfv
  simp only [List.mem_map, List.mem_range] at hfv
  obtain ⟨i, _, rfl⟩ := hfv; omega

private theorem steps_select_binds {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (g₁ : Expr) {gv : Fr} (pos : Bool) :
    ∀ (pairs : List (Var × Var)) (s : Exec.State ω σ),
      (pairs.map Prod.fst).Nodup →
      (∀ pair ∈ pairs, pair.1 ∉ g₁.vars) →
      (∀ pair ∈ pairs, pair.1 ∉ pairs.map Prod.snd) →
      (∀ pair ∈ pairs, ∃ x, s.env pair.2 = .native x) →
      g₁.eval p s.env = some gv → (gv = 0 ∨ gv = 1) →
      ∃ env',
        Exec.steps p O (pairs.map fun (r, fv) =>
          .bind r "" (if pos then .select g₁ (.var fv) (.const 0) else .select g₁ (.const 0) (.var fv))) s =
            some { s with env := env' } ∧
        (∀ u, u ∉ pairs.map Prod.fst → env' u = s.env u) ∧
        (∀ pair ∈ pairs, env' pair.1 =
          if (pos = true ∧ gv = 1) ∨ (pos = false ∧ gv = 0) then s.env pair.2 else .native 0)
  | [], s, _, _, _, _, _, _ => ⟨s.env, rfl, fun _ _ => rfl, fun _ h => by cases h⟩
  | (r, fv) :: rest, s, hnd, hng, hn2, hfn, hg, h01 => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hne_rfv : r ≠ fv := by
        intro heq; apply hn2 (r, fv) (by simp); simp [heq]
      obtain ⟨x, hx⟩ := hfn (r, fv) (by simp)
      have hval : (if pos then Expr.select g₁ (.var fv) (.const 0) else Expr.select g₁ (.const 0) (.var fv)).eval p s.env =
          some (if (pos = true ∧ gv = 1) ∨ (pos = false ∧ gv = 0) then x else 0) := by
        cases pos <;> rcases h01 with rfl | rfl <;>
          simp [Expr.eval_select, Expr.eval_const, Expr.eval_var, hx, Zkir.Value.asNative, hg, asBool_zero,
            asBool_one, Fr.ofInt_zero, Option.bind_eq_bind, fr_one_ne_zero, fr_one_ne_zero.symm]
      simp only [List.map_cons, Exec.steps, Exec.step, hval, Option.bind_eq_bind, Option.bind_some]
      let s₁ : Exec.State ω σ := { s with env := s.env.set r (if (pos = true ∧ gv = 1) ∨ (pos = false ∧ gv = 0) then x else 0) }
      have hg₁ : g₁.eval p s₁.env = some gv := by
        rw [eval_congr_of (fun v hv => by
          have := hng (r, fv) (by simp)
          have hvr : v ≠ r := fun hvr => this (hvr ▸ hv)
          simp only [s₁, Env.set, Env.setVal]
          split
          · next he => exact False.elim (hvr (by simpa using he))
          · rfl), hg]
      have hs₁ : ∀ q ∈ rest, s₁.env q.2 = s.env q.2 := fun q hq => by
        have hqfv : q.2 ≠ r := fun heq =>
          hn2 (r, fv) (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, hq, heq⟩))
        simp [s₁, hqfv]
      obtain ⟨env', hsteps, hkeep, hmem⟩ := steps_select_binds p O g₁ pos rest s₁ hnd.2
        (fun q hq => hng q (by simp [hq])) (fun q hq hqmem => hn2 q (by simp [hq]) (by simp [hqmem]))
        (fun q hq => by rw [hs₁ q hq]; exact hfn q (by simp [hq])) hg₁ h01
      refine ⟨env', hsteps, fun u hu => ?_, fun q hq => ?_⟩
      · simp only [List.mem_cons, not_or] at hu
        rw [hkeep u hu.2]; simp [s₁, hu.1]
      · simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · rw [hkeep r hnd.1]; simp only [s₁, Env.set_self, hx]; split <;> rfl
        · rw [hmem q hq, hs₁ q hq]

private theorem zipOps_allResults_vars :
    ∀ {g₁ : Expr} {ops₁ ops₂ opsM : List (Op Expr)} {fresh : List Var},
      zipOps g₁ ops₁ ops₂ fresh = some opsM →
      ∀ op ∈ opsM, ∀ c a r, op = .popeq c a r → ∀ e ∈ r, ∃ v, e = .var v := by
  intro g₁ ops₁ ops₂ opsM fresh hz
  induction ops₁ generalizing ops₂ opsM fresh with
  | nil =>
      cases ops₂ <;> cases fresh <;> simp [zipOps] at hz; subst hz
      intro _ hm; cases hm
  | cons op₁ ops₁ ih =>
      cases ops₂ with
      | nil => simp [zipOps] at hz
      | cons op₂ ops₂ =>
          obtain ⟨opM, opsM', fOut, rfl, hz', hstep⟩ := zipOps_step_cons hz
          intro o ho c a r rfl
          simp only [List.mem_cons] at ho
          rcases ho with ho | ho
          · subst ho
            cases op₁ <;> cases op₂ <;> simp only [zipStepProp] at hstep
            case popeq.popeq c₁ a₁ r₁ c₂ a₂ r₂ =>
              obtain ⟨rfl, rfl, -, -, heq, _⟩ := hstep
              cases heq
              intro e he; simp only [List.mem_map] at he; obtain ⟨v, _, rfl⟩ := he; exact ⟨v, rfl⟩
            all_goals
              first
              | exact absurd hstep id
              | (obtain ⟨_, _, _, _, heq, _⟩ := hstep; cases heq)
              | (obtain ⟨_, _, _, heq, _⟩ := hstep; cases heq)
              | (obtain ⟨_, _, heq, _⟩ := hstep; cases heq)
              | (obtain ⟨_, heq, _⟩ := hstep; cases heq)
              | (obtain ⟨heq, _⟩ := hstep; cases heq)
          · exact ih hz' _ ho c a r rfl

private theorem steps_append_exec {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (a b : List Stmt) (s : Exec.State ω σ),
      Exec.steps p O (a ++ b) s = (Exec.steps p O a s).bind (Exec.steps p O b)
  | [], _, _ => by simp [Exec.steps]
  | st :: a, b, s => by
      simp only [List.cons_append, Exec.steps, Option.bind_eq_bind]
      cases Exec.step p O s st <;> simp [steps_append_exec p O a b]

private theorem zip_fst_snd_eq {α β : Type} :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      (xs.zip ys).map Prod.fst = xs ∧ (xs.zip ys).map Prod.snd = ys
  | [], [], _ => ⟨rfl, rfl⟩
  | _ :: xs, _ :: ys, h => by
      have ih := zip_fst_snd_eq xs ys (by simpa using h)
      exact ⟨by simp [List.zip_cons_cons, ih.1], by simp [List.zip_cons_cons, ih.2]⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem assign_reads_native {env env' : Env} {rs : List Var} {xs : List Fr}
    (ha : Exec.assign env (rs.map fun v => (v, none)) xs = some env') :
    ∀ u ∈ rs, ∃ x, env' u = .native x := fun u hu =>
  Bounds.assign_natives ha u (by simpa [List.map_map, Function.comp_def] using hu)

private theorem ledgerGroups_assign_isSome (p : Prims) {env env' : Env} {rs : List Var} {xs : List Fr}
    (ha : Exec.assign env (rs.map fun v => (v, none)) xs = some env') (act : Bool)
    (hrn : ∀ u ∈ rs, ∃ x, env u = .native x) :
    ∀ ops : List (Op Expr), IR.ledgerProblem rs ops = none →
      (ledgerGroups p env' act ops).isSome = (Exec.request p env ops).isSome := by
  intro ops hlp
  have hk := assign_env_keeps_notin ha
  have h1 := ledgerGroups_fresh_isSome_clean p act hk (assign_reads_native ha) ops hlp
  cases hr : (Exec.request p env ops).isSome
  · have hsym : ∀ u, u ∉ rs → env u = env' u := fun u hu => (hk u hu).symm
    cases hl' : (ledgerGroups p env' act ops).isSome
    · rfl
    · exfalso
      have hreq' : (Exec.request p env' ops).isSome = true := by
        rw [request_isSome_iff_ledgerGroups p env' act ops]; exact hl'
      have hl'' := ledgerGroups_fresh_isSome_clean p act hsym hrn ops hlp hreq'
      rw [← request_isSome_iff_ledgerGroups p env act ops, hr] at hl''
      cases hl''
  · exact h1 hr

private theorem assign_two_agreeBelow {nextVar : Var} {rs₁ rs₂ : List Var} {xs₁ xs₂ : List Fr}
    {env envM env₁ env₂ : Env}
    (hnd1 : rs₁.Nodup) (hnd2 : rs₂.Nodup)
    (hl1 : xs₁.length = rs₁.length) (hl2 : xs₂.length = rs₂.length)
    (_hdisj : ∀ v ∈ rs₁, v ∉ rs₂)
    (ha1 : Exec.assign env (rs₁.map fun v => (v, none)) xs₁ = some env₁)
    (ha2 : Exec.assign env₁ (rs₂.map fun v => (v, none)) xs₂ = some env₂)
    (haM : ∀ u, u ∉ rs₁ → u ∉ rs₂ → u < nextVar → envM u = env u)
    (hM1 : ∀ (i : Nat) (hi : i < rs₁.length), envM rs₁[i] = .native (xs₁[i]'(by omega)))
    (hM2 : ∀ (i : Nat) (hi : i < rs₂.length), envM rs₂[i] = .native (xs₂[i]'(by omega))) :
    ∀ v, v < nextVar → envM v = env₂ v := by
  intro v hv
  by_cases hv2 : v ∈ rs₂
  · obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.mp hv2
    subst hvi
    rw [hM2 i hi, assign_none_get hnd2 hl2 ha2 i hi]
  · by_cases hv1 : v ∈ rs₁
    · obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.mp hv1
      subst hvi
      rw [hM1 i hi, assign_env_keeps_notin ha2 _ hv2, assign_none_get hnd1 hl1 ha1 i hi]
    · rw [haM v hv1 hv2 hv, assign_env_keeps_notin ha2 v hv2, assign_env_keeps_notin ha1 v hv1]

private theorem mergeBlock_spec {ω : Type} (p : Prims) (O : Exec.Oracles ω LedgerState)
    {typed : List Var} {D₁ : Defs} {f₁ : Bounds.UB} {nextVar : Var}
    {g₁ : Expr} {rs₁ : List Var} {ops₁ : List (Op Expr)}
    {g₂ : Expr} {rs₂ : List Var} {ops₂ : List (Op Expr)}
    {block : List Stmt} {k : Nat}
    (htry : tryMergeLedgers typed D₁ f₁ nextVar g₁ rs₁ ops₁ g₂ rs₂ ops₂ = some (block, k))
    (s : Exec.State ω LedgerState)
    (hvars : ∀ v ∈ rs₁ ++ rs₂ ++ g₁.vars ++ g₂.vars ++ opsVars ops₁ ++ opsVars ops₂, v < nextVar)
    (htyl : ∀ v ∈ typed, v < nextVar) (hn : Env.NativesExcept s.env typed)
    (hD : D₁.Valid p s.env) (hf : Bounds.Holds s.env f₁) :
    AgreeBelowOpt nextVar (Exec.steps p O block s) (Exec.steps p O [.ledger g₁ rs₁ ops₁, .ledger g₂ rs₂ ops₂] s) ∧
      ((g₁.eval p s.env = some 1 ∧ g₂.eval p s.env = some 0) ∨
       (g₁.eval p s.env = some 0 ∧ g₂.eval p s.env = some 1)) := by
  unfold tryMergeLedgers at htry
  split at htry
  · next hcond =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne1, hne2⟩, hbit⟩, htot⟩, hnot⟩, hlp1⟩, hlp2⟩, hlen⟩, hbnd⟩, hdisj⟩, hdisj1⟩, hdisj2⟩ :=
      hcond
    have hrnat : ∀ v ∈ rs₁ ++ rs₂, ∃ x, s.env v = .native x := fun v hv => hn v fun ht => by
      simp only [bindable, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hbnd
      exact hbnd.1 v hv (by simpa using ht)
    have hrn1 : ∀ v ∈ rs₁, ∃ x, s.env v = .native x := fun v hv => hrnat v (by simp [hv])
    have hrn2 : ∀ {e : Env}, (∀ u, u ∉ rs₁ → e u = s.env u) → ∀ v ∈ rs₂, ∃ x, e v = .native x :=
      fun he v hv => by
        rw [he v (fun h => disjointVars_mem hdisj v h hv)]; exact hrnat v (by simp [hv])
    have hfnat : ∀ v, nextVar ≤ v → ∃ x, s.env v = .native x := fun v hv =>
      hn v fun ht => absurd (htyl v ht) (Nat.not_lt.mpr hv)
    dsimp only at htry
    cases hz : zipOps g₁ ops₁ ops₂ ((List.range rs₁.length).map (nextVar + ·)) with
    | none => simp [hz] at htry
    | some opsM =>
        simp only [hz] at htry
        obtain ⟨hlpM', hpr⟩ := ite_some_none_eq_some htry
        have hlpM := ((Bool.and_eq_true _ _).mp hlpM').1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpr
        have hcomp := compGuards_eval hD hf hbit htot (by simpa using hnot)
        refine ⟨?_, hcomp⟩
        have hne1' : (rs₁.isEmpty && ops₁.isEmpty) = false := by cases ops₁ <;> simp_all
        have hne2' : (rs₂.isEmpty && ops₂.isEmpty) = false := by cases ops₂ <;> simp_all
        let freshVars := (List.range rs₁.length).map (nextVar + ·)
        have hneM' : (freshVars.isEmpty && opsM.isEmpty) = false := by
          cases ops₁ with
          | nil => simp at hne1
          | cons a₁ r₁ =>
              cases ops₂ with
              | nil => simp at hne2
              | cons a₂ r₂ => obtain ⟨_, _, _, rfl, _⟩ := zipOps_step_cons hz; simp
        have hconst1 : (Expr.const 1).eval p s.env = some 1 := by simp [Expr.eval_const, Fr.ofInt_one]
        have hfnd : freshVars.Nodup := freshVars_nodup nextVar rs₁.length
        have hflen : freshVars.length = rs₁.length := by simp [freshVars]
        have hfge : ∀ fv ∈ freshVars, nextVar ≤ fv := freshVars_ge nextVar rs₁.length
        have hf_notin : ∀ rs : List Var, (∀ v ∈ rs, v < nextVar) → ∀ v ∈ rs, v ∉ freshVars :=
          fun rs hrs v hv hmf => absurd (hfge v hmf) (Nat.not_le.mpr (hrs v hv))
        have hp1 : ∀ op ∈ ops₁, ∀ c a r, op = .popeq c a r → ∀ e ∈ r,
            ∃ v x, e = .var v ∧ s.env v = .native x := fun op hop c a r h e he => by
          obtain ⟨v, hv, rfl⟩ := allResults_all_vars ops₁ rs₁
            (by unfold ledgerProblem at hlp1; split at hlp1 <;> simp_all) op hop c a r h e he
          obtain ⟨x, hx⟩ := hrn1 v hv
          exact ⟨v, x, rfl, hx⟩
        have hp2 : ∀ op ∈ ops₂, ∀ c a r, op = .popeq c a r → ∀ e ∈ r,
            ∃ v x, e = .var v ∧ s.env v = .native x := fun op hop c a r h e he => by
          obtain ⟨v, hv, rfl⟩ := allResults_all_vars ops₂ rs₂
            (by unfold ledgerProblem at hlp2; split at hlp2 <;> simp_all) op hop c a r h e he
          obtain ⟨x, hx⟩ := hrn2 (fun _ _ => rfl) v hv
          exact ⟨v, x, rfl, hx⟩
        have hr1_nd : rs₁.Nodup := by
          unfold ledgerProblem at hlp1
          by_cases h1 : (allResults ops₁ == rs₁.map Expr.var) = true <;>
            by_cases h2 : rs₁.Nodup <;> simp_all
        have hr2_nd : rs₂.Nodup := by
          unfold ledgerProblem at hlp2
          by_cases h1 : (allResults ops₂ == rs₂.map Expr.var) = true <;>
            by_cases h2 : rs₂.Nodup <;> simp_all
        have hr2_len : rs₂.length = rs₁.length := hlen.symm
        have hr1_g : ∀ v ∈ rs₁, v ∉ g₁.vars := fun v hv hm =>
          disjointVars_mem hdisj1 v hv (by simp [hm])
        have hr2_g : ∀ v ∈ rs₂, v ∉ g₁.vars := fun v hv hm =>
          disjointVars_mem hdisj2 v hv (by simp [hm])
        have hr1_r2 : ∀ v ∈ rs₁, v ∉ rs₂ := disjointVars_mem hdisj
        have hbinds_fn := fun (pos : Bool) (rs : List Var) (hr_nd : rs.Nodup) (hr_g : ∀ v ∈ rs, v ∉ g₁.vars)
            (hr_lt : ∀ v ∈ rs, v < nextVar) (hr_len : rs.length = freshVars.length) (s_b : Exec.State ω LedgerState)
            (hfn_b : ∀ fv ∈ freshVars, ∃ x, s_b.env fv = .native x)
            (gv : Fr) (hg_b : g₁.eval p s_b.env = some gv) (h01_b : gv = 0 ∨ gv = 1) =>
          steps_select_binds p O g₁ pos (rs.zip freshVars) s_b
            (by rw [(zip_fst_snd_eq rs freshVars hr_len).1]; exact hr_nd)
            (fun pr hpr => hr_g pr.1 (by rw [← (zip_fst_snd_eq rs freshVars hr_len).1]; exact List.mem_map.mpr ⟨pr, hpr, rfl⟩))
            (fun pr hpr hmem => by
              rw [(zip_fst_snd_eq rs freshVars hr_len).2] at hmem
              have hlt1 := hr_lt pr.1 (by rw [← (zip_fst_snd_eq rs freshVars hr_len).1]; exact List.mem_map.mpr ⟨pr, hpr, rfl⟩)
              exact absurd (hfge pr.1 hmem) (Nat.not_le.mpr hlt1))
            (fun pr hpr => hfn_b pr.2 (by
              rw [← (zip_fst_snd_eq rs freshVars hr_len).2]; exact List.mem_map.mpr ⟨pr, hpr, rfl⟩))
            hg_b h01_b
        have hstep_block_run : ∀ (req : List (Op Fr)) (vals : List Fr) (l' : LedgerState)
            (gv : Fr),
            O.ledger req s.ledger = some (vals, l') →
            ∀ envF (haF : Exec.assign s.env (freshVars.map fun v => (v, none)) vals = some envF),
            ∀ gsM, ledgerGroups p envF true opsM = some gsM →
            g₁.eval p s.env = some gv → (gv = 0 ∨ gv = 1) →
            ∃ envB₂,
              Exec.steps p O ((rs₁.zip freshVars).map (fun (r, fv) => Stmt.bind r "" (.select g₁ (.var fv) (.const 0))) ++
                (rs₂.zip freshVars).map (fun (r, fv) => Stmt.bind r "" (.select g₁ (.const 0) (.var fv))))
                { s with env := envF, pub := s.pub ++ vals, groups := s.groups ++ gsM, ledger := l' } =
                  some { s with env := envB₂, pub := s.pub ++ vals, groups := s.groups ++ gsM, ledger := l' } ∧
              (∀ u, u ∉ rs₁ → u ∉ rs₂ → u < nextVar → envB₂ u = s.env u) ∧
              (∀ i (hi : i < rs₁.length), envB₂ rs₁[i] = .native
                (if gv = 1 then vals[i]'(by have := lm_assign_length haF; simp only [freshVars, List.length_map, List.length_range] at this; omega) else 0)) ∧
              (∀ i (hi : i < rs₂.length), envB₂ rs₂[i] = .native
                (if gv = 0 then vals[i]'(by have := lm_assign_length haF; simp only [freshVars, List.length_map, List.length_range] at this; omega) else 0)) := by
          intro req vals l' gv _ envF haF gsM _ hg_s h01_s
          have hvals_len : vals.length = freshVars.length := by
            simpa [List.length_map] using lm_assign_length haF
          have hgF : g₁.eval p envF = some gv := by
            rw [eval_congr_of fun v hv => assign_env_keeps_notin haF v (fun hm =>
              hf_notin g₁.vars (fun u hu => hvars u (by simp [hu])) v hv hm), hg_s]
          obtain ⟨envB1, hsb1, hkeep1, hmem1⟩ := hbinds_fn true rs₁ hr1_nd hr1_g
            (fun u hu => hvars u (by simp [hu])) hflen.symm
            { s with env := envF, pub := s.pub ++ vals, groups := s.groups ++ gsM, ledger := l' }
            (assign_reads_native haF) gv hgF h01_s
          have hgB1 : g₁.eval p envB1 = some gv := by
            rw [eval_congr_of fun v hv => hkeep1 v (fun hm => hr1_g v (by
              rw [← (zip_fst_snd_eq rs₁ freshVars hflen.symm).1]; exact hm) hv), hgF]
          obtain ⟨envB2, hsb2, hkeep2, hmem2⟩ := hbinds_fn false rs₂ hr2_nd hr2_g
            (fun u hu => hvars u (by simp [hu])) (hr2_len.trans hflen.symm)
            { s with env := envB1, pub := s.pub ++ vals, groups := s.groups ++ gsM, ledger := l' }
            (fun fv hfv => by
              dsimp only
              rw [hkeep1 fv (by
                rw [(zip_fst_snd_eq rs₁ freshVars hflen.symm).1]
                exact fun hm => absurd (hfge fv hfv) (Nat.not_le.mpr (hvars fv (by simp [hm]))))]
              exact assign_reads_native haF fv hfv) gv hgB1 h01_s
          simp only [ite_true] at hsb1
          simp only [Bool.false_eq_true, ite_false] at hsb2
          refine ⟨envB2, ?_, fun u hu1 hu2 hu => ?_, fun i hi => ?_, fun i hi => ?_⟩
          · rw [steps_append_exec, hsb1, Option.bind_some, hsb2]
          · have hu1' : u ∉ (rs₁.zip freshVars).map Prod.fst := by
              rw [(zip_fst_snd_eq rs₁ freshVars hflen.symm).1]; exact hu1
            have hu2' : u ∉ (rs₂.zip freshVars).map Prod.fst := by
              rw [(zip_fst_snd_eq rs₂ freshVars (hr2_len.trans hflen.symm)).1]; exact hu2
            dsimp only at hkeep1 hkeep2 hmem1 hmem2 ⊢
            rw [hkeep2 u hu2', hkeep1 u hu1', assign_env_keeps_notin haF u (fun hm =>
              absurd (hfge u hm) (Nat.not_le.mpr hu))]
          · have hpr : (rs₁[i], freshVars[i]'(by omega)) ∈ rs₁.zip freshVars := by
              rw [List.mem_iff_getElem]
              refine ⟨i, by simp [hflen, hi], by simp [List.getElem_zip]⟩
            have hnotin2 : rs₁[i] ∉ (rs₂.zip freshVars).map Prod.fst := by
              rw [(zip_fst_snd_eq rs₂ freshVars (hr2_len.trans hflen.symm)).1]
              intro hm; exact hr1_r2 _ (by simp) hm
            rw [hkeep2 _ hnotin2]; dsimp only
            rw [hmem1 _ hpr]; dsimp only
            rw [assign_none_get hfnd hvals_len haF i (by omega)]
            by_cases hg1 : gv = 1 <;> simp [hg1]
          · have hpr : (rs₂[i], freshVars[i]'(by omega)) ∈ rs₂.zip freshVars := by
              rw [List.mem_iff_getElem]
              refine ⟨i, by simp [hflen, ← hr2_len, hi], by simp [List.getElem_zip]⟩
            rw [hmem2 _ hpr]; dsimp only
            simp only [Bool.false_eq_true, false_and, true_and, false_or]
            have hfv_notin : freshVars[i]'(by omega) ∉ (rs₁.zip freshVars).map Prod.fst := by
              rw [(zip_fst_snd_eq rs₁ freshVars hflen.symm).1]
              intro hm
              have hlt := hvars _ (by simp only [List.mem_append]; left; left; left; left; left; exact hm)
              have hle := hfge (freshVars[i]'(by omega)) (List.getElem_mem _)
              exact absurd hle (Nat.not_le.mpr hlt)
            rw [hkeep1 _ hfv_notin]; dsimp only
            rw [assign_none_get hfnd hvals_len haF i (by omega)]
            by_cases hg0 : gv = 0 <;> simp [hg0]
        rcases hcomp with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
        · -- Case `g₁ = 1, g₂ = 0`
          have hreqM := zipOps_request_aux p s.env hg1 (Or.inr rfl) ops₁ ops₂ opsM freshVars hp1 hp2
            (fun v hv => hfnat v (hfge v hv)) hz
          simp only [ite_true] at hreqM
          dsimp only [freshVars] at hneM' ⊢
          simp only [List.cons_append, Exec.steps, Exec.step, hconst1, hg1, hneM', hne1',
            Bool.false_eq_true, ite_false, ite_true, asBool_one, Option.bind_eq_bind, Option.bind_some]
          cases hreq₁ : Exec.request p s.env ops₁ with
          | none =>
              have hnone : Exec.request p s.env opsM = none := by
                cases hgf : ledgerGroups p s.env false ops₂ <;> simp [hreqM, hgf, hreq₁]
              simp [hnone, AgreeBelowOpt]
          | some req₁ =>
              simp only [Option.bind_some]
              cases hlg2_pre : ledgerGroups p s.env false ops₂ with
              | none =>
                  have hnone : Exec.request p s.env opsM = none := by simp [hreqM, hlg2_pre]
                  simp only [hnone, Option.bind_none]
                  cases ho : O.ledger req₁ s.ledger with
                  | none => trivial
                  | some vl =>
                      simp only [Option.bind_some]
                      cases ha1 : Exec.assign s.env (rs₁.map fun v => (v, none)) vl.1 with
                      | none => trivial
                      | some env₁ =>
                          simp only [Option.bind_some]
                          have hl1_some : (ledgerGroups p env₁ true ops₁).isSome = true := by
                            rw [ledgerGroups_assign_isSome p ha1 true hrn1 ops₁ (Option.isNone_iff_eq_none.mp (by simpa using hlp1))]
                            simp [hreq₁]
                          obtain ⟨gs1, hl1⟩ := Option.isSome_iff_exists.mp hl1_some
                          rw [hl1, Option.bind_some]
                          have hg2₁ : g₂.eval p env₁ = some 0 := by
                            rw [eval_congr_of fun v hv => assign_env_keeps_notin ha1 v (fun hm =>
                              disjointVars_mem hdisj1 v hm (by simp [hv])), hg2]
                          obtain ⟨env₂, haz₂, _⟩ := assign_zeros_exists rs₂ env₁
                          have hlg2_none : ledgerGroups p env₂ false ops₂ = none := by
                            have his1 : (ledgerGroups p env₁ false ops₂).isSome = false := by
                              rw [ledgerGroups_congr' p false ops₂ fun v hv =>
                                assign_env_keeps_notin ha1 v (fun hm => disjointVars_mem hdisj1 v hm (by simp [hv])), hlg2_pre]
                              rfl
                            have his2 := ledgerGroups_assign_isSome p haz₂ false (hrn2 (assign_env_keeps_notin ha1)) ops₂ (Option.isNone_iff_eq_none.mp (by simpa using hlp2))
                            rw [← request_isSome_iff_ledgerGroups p env₁ false ops₂] at his1
                            rw [his1] at his2
                            exact Option.not_isSome_iff_eq_none.mp (by simpa using his2)
                          simp [hg2₁, hne2', haz₂, hlg2_none, asBool_zero, AgreeBelowOpt]
              | some _ =>
                  have hreqM_eq : Exec.request p s.env opsM = some req₁ := by simp [hreqM, hlg2_pre, hreq₁]
                  rw [hreqM_eq, Option.bind_some]
                  cases ho : O.ledger req₁ s.ledger with
                  | none => simp [AgreeBelowOpt]
                  | some vl =>
                      obtain ⟨vals, l'⟩ := vl
                      simp only [Option.bind_some]
                      cases ha1 : Exec.assign s.env (rs₁.map fun v => (v, none)) vals with
                      | none =>
                          have hne_len : vals.length ≠ rs₁.length := fun h => by
                            obtain ⟨_, heq, _⟩ := assign_none_of_length (rs := rs₁) (xs := vals) (env := s.env) h
                            rw [heq] at ha1; cases ha1
                          have haF : Exec.assign s.env (freshVars.map fun v => (v, none)) vals = none := by
                            cases h : Exec.assign s.env (freshVars.map fun v => (v, none)) vals with
                            | none => rfl
                            | some _ => exact absurd (by simpa [freshVars] using lm_assign_length h) hne_len
                          dsimp only [freshVars] at haF
                          simp only [haF, Option.pure_def, Option.bind_none, AgreeBelowOpt]
                      | some env₁ =>
                          have hvl_len : vals.length = rs₁.length := lm_assign_length ha1
                          obtain ⟨envF, haF, hkF⟩ := assign_none_of_length (rs := freshVars) (xs := vals) (env := s.env) (by omega)
                          have hlM_some : (ledgerGroups p envF true opsM).isSome = true :=
                            ledgerGroups_fresh_isSome_clean p true hkF (assign_reads_native haF) opsM (Option.isNone_iff_eq_none.mp (by simpa using hlpM)) (by simp [hreqM_eq])
                          obtain ⟨gsM, hlM⟩ := Option.isSome_iff_exists.mp hlM_some
                          have hl1_some : (ledgerGroups p env₁ true ops₁).isSome = true := by
                            rw [ledgerGroups_assign_isSome p ha1 true hrn1 ops₁ (Option.isNone_iff_eq_none.mp (by simpa using hlp1))]
                            simp [hreq₁]
                          obtain ⟨gs1, hl1⟩ := Option.isSome_iff_exists.mp hl1_some
                          have hg2₁ : g₂.eval p env₁ = some 0 := by
                            rw [eval_congr_of fun v hv => assign_env_keeps_notin ha1 v (fun hm =>
                              disjointVars_mem hdisj1 v hm (by simp [hv])), hg2]
                          obtain ⟨env₂, haz₂, _⟩ := assign_zeros_exists rs₂ env₁
                          have hl2_some : (ledgerGroups p env₂ false ops₂).isSome = true := by
                            rw [ledgerGroups_assign_isSome p haz₂ false (hrn2 (assign_env_keeps_notin ha1)) ops₂ (Option.isNone_iff_eq_none.mp (by simpa using hlp2))]
                            rw [request_isSome_iff_ledgerGroups p env₁ false ops₂,
                                ledgerGroups_congr' p false ops₂ fun v hv =>
                                  assign_env_keeps_notin ha1 v (fun hm => disjointVars_mem hdisj1 v hm (by simp [hv])), hlg2_pre]
                            rfl
                          obtain ⟨gs2, hl2⟩ := Option.isSome_iff_exists.mp hl2_some
                          obtain ⟨envB2, hsb, hkeepB, hB1, hB2⟩ :=
                            hstep_block_run req₁ vals l' 1 ho envF haF gsM hlM hg1 (Or.inr rfl)
                          dsimp only [freshVars] at haF hsb
                          rw [haF, Option.bind_some, hlM, Option.bind_some]
                          simp only [Option.pure_def, Option.bind_some]
                          rw [hsb, hl1, Option.bind_some]
                          simp only [hg2₁, hne2', Bool.false_eq_true, ite_false, asBool_zero,
                            Option.bind_some, haz₂, hl2]
                          exact ⟨rfl, rfl, rfl, assign_two_agreeBelow hr1_nd hr2_nd hvl_len (by simp)
                            hr1_r2 ha1 haz₂ hkeepB
                            (fun i hi => by simp only; exact hB1 i hi)
                            (fun i hi => by simp only [List.getElem_map]; exact hB2 i (by omega))⟩
        · -- Case `g₁ = 0, g₂ = 1`
          have hreqM := zipOps_request_aux p s.env hg1 (Or.inl rfl) ops₁ ops₂ opsM freshVars hp1 hp2
            (fun v hv => hfnat v (hfge v hv)) hz
          simp only [fr_one_ne_zero.symm, ite_false] at hreqM
          dsimp only [freshVars] at hneM' ⊢
          simp only [List.cons_append, Exec.steps, Exec.step, hconst1, hg1, hneM', hne1',
            Bool.false_eq_true, ite_false, ite_true, asBool_one, asBool_zero, Option.bind_eq_bind, Option.bind_some]
          obtain ⟨env₁, haz₁, hk₁, _⟩ := assign_zeros_exists rs₁ s.env
          rw [haz₁, Option.bind_some]
          have hg2₁ : g₂.eval p env₁ = some 1 := by
            rw [eval_congr_of fun v hv => hk₁ v (fun hm => disjointVars_mem hdisj1 v hm (by simp [hv])), hg2]
          have hreq2₁ : Exec.request p env₁ ops₂ = Exec.request p s.env ops₂ :=
            lm_request_congr p ops₂ fun v hv => hk₁ v (fun hm => disjointVars_mem hdisj1 v hm (by simp [hv]))
          cases hlg1_pre : ledgerGroups p s.env false ops₁ with
          | none =>
              have his1 : (ledgerGroups p env₁ false ops₁).isSome = false := by
                have ha := ledgerGroups_assign_isSome p haz₁ false hrn1 ops₁ (Option.isNone_iff_eq_none.mp (by simpa using hlp1))
                rw [request_isSome_iff_ledgerGroups p s.env false ops₁, hlg1_pre] at ha; exact ha
              have hl1_none : ledgerGroups p env₁ false ops₁ = none := Option.not_isSome_iff_eq_none.mp (by simpa using his1)
              have hnone : Exec.request p s.env opsM = none := by simp [hreqM, hlg1_pre]
              simp [hnone, hl1_none, AgreeBelowOpt]
          | some _ =>
              have his1 : (ledgerGroups p env₁ false ops₁).isSome = true := by
                rw [ledgerGroups_assign_isSome p haz₁ false hrn1 ops₁ (Option.isNone_iff_eq_none.mp (by simpa using hlp1))]
                rw [request_isSome_iff_ledgerGroups p s.env false ops₁, hlg1_pre]; rfl
              obtain ⟨gs1, hl1⟩ := Option.isSome_iff_exists.mp his1
              rw [hl1, Option.bind_some]
              simp only [Option.pure_def]
              simp only [hg2₁, hne2', Bool.false_eq_true, ite_false, ite_true, asBool_one,
                Option.bind_some, hreq2₁]
              cases hreq₂ : Exec.request p s.env ops₂ with
              | none =>
                  have hnone : Exec.request p s.env opsM = none := by simp [hreqM, hlg1_pre, hreq₂]
                  simp only [hnone, Option.bind_none, AgreeBelowOpt]
              | some req₂ =>
                  have hreqM_eq : Exec.request p s.env opsM = some req₂ := by simp [hreqM, hlg1_pre, hreq₂]
                  rw [hreqM_eq, Option.bind_some]
                  simp only [Option.bind_some]
                  cases ho : O.ledger req₂ s.ledger with
                  | none =>
                      simp only [Option.bind_none, AgreeBelowOpt]
                  | some vl =>
                      obtain ⟨vals, l'⟩ := vl
                      simp only [Option.bind_some]
                      cases ha2 : Exec.assign env₁ (rs₂.map fun v => (v, none)) vals with
                      | none =>
                          have hne_len : vals.length ≠ rs₂.length := fun h => by
                            obtain ⟨_, heq, _⟩ := assign_none_of_length (rs := rs₂) (xs := vals) (env := env₁) h
                            rw [heq] at ha2; cases ha2
                          have haF : Exec.assign s.env (freshVars.map fun v => (v, none)) vals = none := by
                            cases h : Exec.assign s.env (freshVars.map fun v => (v, none)) vals with
                            | none => rfl
                            | some _ => exact absurd (by simpa [freshVars] using lm_assign_length h) (by omega)
                          dsimp only [freshVars] at haF
                          simp only [haF, Option.bind_none, AgreeBelowOpt]
                      | some env₂ =>
                          have hvl_len : vals.length = rs₂.length := lm_assign_length ha2
                          obtain ⟨envF, haF, hkF⟩ := assign_none_of_length (rs := freshVars) (xs := vals) (env := s.env) (by omega)
                          have hlM_some : (ledgerGroups p envF true opsM).isSome = true :=
                            ledgerGroups_fresh_isSome_clean p true hkF (assign_reads_native haF) opsM (Option.isNone_iff_eq_none.mp (by simpa using hlpM)) (by simp [hreqM_eq])
                          obtain ⟨gsM, hlM⟩ := Option.isSome_iff_exists.mp hlM_some
                          have hl2_some : (ledgerGroups p env₂ true ops₂).isSome = true := by
                            rw [ledgerGroups_assign_isSome p ha2 true (hrn2 hk₁) ops₂ (Option.isNone_iff_eq_none.mp (by simpa using hlp2)), hreq2₁, hreq₂]
                            rfl
                          obtain ⟨gs2, hl2⟩ := Option.isSome_iff_exists.mp hl2_some
                          obtain ⟨envB2, hsb, hkeepB, hB1, hB2⟩ :=
                            hstep_block_run req₂ vals l' 0 ho envF haF gsM hlM hg1 (Or.inl rfl)
                          dsimp only [freshVars] at haF hsb
                          rw [haF, Option.bind_some, hlM, Option.bind_some]
                          simp only [Option.bind_some]
                          rw [hsb, hl2, Option.bind_some]
                          exact ⟨rfl, rfl, rfl, assign_two_agreeBelow hr1_nd hr2_nd (by simp) hvl_len
                            hr1_r2 haz₁ ha2 hkeepB
                            (fun i hi => by simp only [List.getElem_map]; exact hB1 i hi)
                            (fun i hi => by simp only; exact hB2 i (by omega))⟩
  · simp at htry

/-! ## Partner Search, Scan Soundness, and Ledger Well-Formedness -/

private theorem canCommuteRight_eq (D : Defs) (g₂ : Expr) (s₁ u : Stmt) :
    canCommuteRight D g₂ s₁ u = canCommutePast D g₂ u s₁ := by
  simp only [canCommuteRight, canCommutePast, disjointVars]
  have hdj : s₁.mBinds.all (fun v => !u.mUses.contains v) = u.mUses.all (fun v => !s₁.mBinds.contains v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, Bool.not_eq_true']
    constructor <;> intro h x hx <;> rw [Bool.eq_false_iff] <;> intro hm
    · exact absurd (h x (by simpa using hm)) (by simpa using hx)
    · exact absurd (h x (by simpa using hm)) (by simpa using hx)
  rw [hdj]

private theorem midCommutableRight_eq (g₂ : Expr) (s₁ : Stmt) :
    ∀ (mid : List Stmt) (D : Defs), midCommutableRight D g₂ s₁ mid = midCommutable D g₂ s₁ mid
  | [], _ => rfl
  | u :: rest, D => by
      simp only [midCommutableRight, midCommutable, canCommuteRight_eq, midCommutableRight_eq g₂ s₁ rest (D.after u)]

private theorem steps_commute_right {ω : Type} (p : Prims) (H : Hooks) (w : WitnessOracle ω LedgerState)
    (hW : WitnessesOK w) (g₁ g₂ : Expr) (rs₁ : List Var) (ops₁ : List (Op Expr))
    (hne₁ : ops₁ ≠ []) (hrs1g : disjointVars rs₁ (g₂.vars ++ g₁.vars) = true) :
    ∀ (mid : List Stmt) (D : Defs) (s : Exec.State ω LedgerState),
      midCommutableRight D g₂ (.ledger g₁ rs₁ ops₁) mid = true →
      D.Valid p s.env →
      ((g₁.eval p s.env = some 1 ∧ g₂.eval p s.env = some 0) ∨
       (g₁.eval p s.env = some 0 ∧ g₂.eval p s.env = some 1)) →
      Exec.steps p (oracles H w) (.ledger g₁ rs₁ ops₁ :: mid) s =
        Exec.steps p (oracles H w) (mid ++ [.ledger g₁ rs₁ ops₁]) s := by
  intro mid D s hmc hD hg
  rw [midCommutableRight_eq] at hmc
  exact (mid_commute p H w hW g₂ g₁ rs₁ ops₁ hne₁ hrs1g mid D s hmc hD
    (hg.elim (fun x => Or.inr ⟨x.2, x.1⟩) (fun x => Or.inl ⟨x.2, x.1⟩))).symm

private theorem findPartner_cons_nonledger {typed : List Var} {D₀ : Defs} {f₀ : Bounds.UB} {nextVar : Var}
    {g₁ : Expr} {rs₁ : List Var} {ops₁ : List (Op Expr)} {w : Nat} {t : Stmt} {ts revMid : List Stmt}
    (hL : t.isLedger = false) :
    findPartner typed D₀ f₀ nextVar g₁ rs₁ ops₁ (w + 1) (t :: ts) revMid =
      findPartner typed D₀ f₀ nextVar g₁ rs₁ ops₁ w ts (t :: revMid) := by
  cases t <;> simp [findPartner, Stmt.isLedger] at hL ⊢

private theorem findPartner_spec {typed : List Var} {D₀ : Defs} {f₀ : Bounds.UB} {nextVar : Var}
    {g₁ : Expr} {rs₁ : List Var} {ops₁ : List (Op Expr)} :
    ∀ (w : Nat) (rest revMid : List Stmt) {placeAfter : Bool} {block : List Stmt} {k : Nat}
      {mid tail : List Stmt},
      findPartner typed D₀ f₀ nextVar g₁ rs₁ ops₁ w rest revMid = some (placeAfter, block, k, mid, tail) →
      ∃ g₂ rs₂ ops₂, ∃ mrest : List Stmt,
        rest = mrest ++ .ledger g₂ rs₂ ops₂ :: tail ∧
        mid = revMid.reverse ++ mrest ∧
        (if placeAfter then
          Bounds.isBit f₀ g₁ = true ∧ Bounds.totalB f₀ g₁ = true ∧
          (D₀.isNot g₂ g₁ = true ∨ D₀.isNot g₁ g₂ = true) ∧
          disjointVars rs₁ (g₂.vars ++ g₁.vars) = true ∧
          midCommutableRight D₀ g₂ (.ledger g₁ rs₁ ops₁) mid = true ∧
          tryMergeLedgers typed (defsAfterList D₀ mid) (boundsAfterList f₀ mid) nextVar g₁ rs₁ ops₁ g₂ rs₂ ops₂ = some (block, k)
         else
          midCommutable (D₀.after (.ledger g₁ rs₁ ops₁)) g₁ (.ledger g₂ rs₂ ops₂) mid = true ∧
          tryMergeLedgers typed (D₀.after (.ledger g₁ rs₁ ops₁)) f₀ nextVar g₁ rs₁ ops₁ g₂ rs₂ ops₂ = some (block, k)) ∧
        mid.length + tail.length + 1 = revMid.length + rest.length
  | _, [], _, _, _, _, _, _, h => by simp [findPartner] at h
  | 0, _ :: _, _, _, _, _, _, _, h => by simp [findPartner] at h
  | w + 1, t :: ts, revMid, placeAfter, block, k, mid, tail, h => by
      by_cases hL : t.isLedger = true
      · cases t with
        | ledger g₂ rs₂ ops₂ =>
            simp only [findPartner] at h
            have hcases :
                ((if midCommutable (D₀.after (.ledger g₁ rs₁ ops₁)) g₁ (.ledger g₂ rs₂ ops₂) revMid.reverse then
                    (tryMergeLedgers typed (D₀.after (.ledger g₁ rs₁ ops₁)) f₀ nextVar g₁ rs₁ ops₁ g₂ rs₂ ops₂).map fun x =>
                      (false, x.1, x.2, revMid.reverse, ts)
                  else none) <|>
                  (if Bounds.isBit f₀ g₁ && Bounds.totalB f₀ g₁ &&
                      (D₀.isNot g₂ g₁ || D₀.isNot g₁ g₂) &&
                      disjointVars rs₁ (g₂.vars ++ g₁.vars) &&
                      midCommutableRight D₀ g₂ (.ledger g₁ rs₁ ops₁) revMid.reverse then
                    (tryMergeLedgers typed (defsAfterList D₀ revMid.reverse) (boundsAfterList f₀ revMid.reverse)
                        nextVar g₁ rs₁ ops₁ g₂ rs₂ ops₂).map fun x =>
                      (true, x.1, x.2, revMid.reverse, ts)
                   else none)) = some (placeAfter, block, k, mid, tail) := h
            cases hleft : (if midCommutable (D₀.after (.ledger g₁ rs₁ ops₁)) g₁ (.ledger g₂ rs₂ ops₂) revMid.reverse then
                    (tryMergeLedgers typed (D₀.after (.ledger g₁ rs₁ ops₁)) f₀ nextVar g₁ rs₁ ops₁ g₂ rs₂ ops₂).map fun x =>
                      (false, x.1, x.2, revMid.reverse, ts)
                  else none) with
            | some lres =>
                simp only [hleft] at hcases
                change some lres = some (placeAfter, block, k, mid, tail) at hcases
                have heq := Option.some.inj hcases
                subst heq
                split at hleft
                · next hmc =>
                  cases htry : tryMergeLedgers typed (D₀.after (.ledger g₁ rs₁ ops₁)) f₀ nextVar g₁ rs₁ ops₁ g₂ rs₂ ops₂ with
                  | none => simp [htry] at hleft
                  | some bk =>
                      simp only [htry, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hleft
                      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hleft
                      exact ⟨g₂, rs₂, ops₂, [], rfl, by simp, ⟨hmc, htry⟩, by simp; omega⟩
                · simp at hleft
            | none =>
                simp only [hleft] at hcases
                change (if Bounds.isBit f₀ g₁ && Bounds.totalB f₀ g₁ &&
                      (D₀.isNot g₂ g₁ || D₀.isNot g₁ g₂) &&
                      disjointVars rs₁ (g₂.vars ++ g₁.vars) &&
                      midCommutableRight D₀ g₂ (.ledger g₁ rs₁ ops₁) revMid.reverse then _ else none) = _ at hcases
                by_cases hcond : (Bounds.isBit f₀ g₁ && Bounds.totalB f₀ g₁ &&
                    (D₀.isNot g₂ g₁ || D₀.isNot g₁ g₂) &&
                    disjointVars rs₁ (g₂.vars ++ g₁.vars) &&
                    midCommutableRight D₀ g₂ (.ledger g₁ rs₁ ops₁) revMid.reverse) = true
                · simp only [hcond, ite_true] at hcases
                  simp only [Bool.and_eq_true, Bool.or_eq_true] at hcond
                  obtain ⟨⟨⟨⟨hbit, htot⟩, hnot⟩, hrs1g⟩, hmr⟩ := hcond
                  cases htry : tryMergeLedgers typed (defsAfterList D₀ revMid.reverse) (boundsAfterList f₀ revMid.reverse)
                      nextVar g₁ rs₁ ops₁ g₂ rs₂ ops₂ with
                  | none => simp [htry] at hcases
                  | some bk =>
                      simp only [htry, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcases
                      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hcases
                      exact ⟨g₂, rs₂, ops₂, [], rfl, by simp, ⟨hbit, htot, hnot, hrs1g, hmr, htry⟩, by simp; omega⟩
                · simp only [hcond, ite_false, Bool.false_eq_true] at hcases; cases hcases
        | ledgerTyped _ _ _ => simp [findPartner, Stmt.isLedger] at h
        | _ => simp [Stmt.isLedger] at hL
      · have hLf : t.isLedger = false := by cases htl : t.isLedger <;> simp_all
        rw [findPartner_cons_nonledger hLf] at h
        obtain ⟨g₂, rs₂, ops₂, mrest, hrest, hmid, hpair, hlen⟩ := findPartner_spec w ts (t :: revMid) h
        refine ⟨g₂, rs₂, ops₂, t :: mrest, by simp [hrest], ?_, hpair, by simp at hlen ⊢; omega⟩
        rw [hmid, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem tryMergeLedgers_props {typed : List Var} {D₁ : Defs} {f₁ : Bounds.UB} {nextVar : Var}
    {g₁ : Expr} {rs₁ : List Var} {ops₁ g₂ rs₂ ops₂ block k}
    (htry : tryMergeLedgers typed D₁ f₁ nextVar g₁ rs₁ ops₁ g₂ rs₂ ops₂ = some (block, k)) :
    ops₁ ≠ [] ∧ ops₂ ≠ [] ∧ disjointVars rs₂ (g₁.vars ++ g₂.vars) = true ∧ k = rs₁.length ∧
      ∀ s ∈ block, s.ledgerProblem = none := by
  unfold tryMergeLedgers at htry
  split at htry
  · next hcond =>
    simp only [Bool.and_eq_true] at hcond
    have hne1 : ops₁ ≠ [] := by cases ops₁ <;> simp_all
    have hne2 : ops₂ ≠ [] := by cases ops₂ <;> simp_all
    have hrs2g : disjointVars rs₂ (g₁.vars ++ g₂.vars) = true := by
      have hd2 := hcond.2
      simp only [disjointVars, List.all_eq_true, Bool.not_eq_true'] at hd2 ⊢
      intro v hv
      have := hd2 v hv
      grind
    dsimp only at htry
    cases hz : zipOps g₁ ops₁ ops₂ ((List.range rs₁.length).map (nextVar + ·)) with
    | none => simp [hz] at htry
    | some opsM =>
        simp only [hz] at htry
        obtain ⟨hlpM', hpr⟩ := ite_some_none_eq_some htry
        have hlpM := ((Bool.and_eq_true _ _).mp hlpM').1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpr
        refine ⟨hne1, hne2, hrs2g, rfl, fun s hs => ?_⟩
        simp only [List.mem_cons, List.mem_append, List.mem_map] at hs
        rcases hs with (rfl | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
        · exact Option.isNone_iff_eq_none.mp (by simpa [Stmt.ledgerProblem] using hlpM)
        · rfl
        · rfl
  · simp at htry

private theorem block_typedDefs {typed : List Var} {D₁ : Defs} {f₁ : Bounds.UB} {nextVar : Var}
    {g₁ : Expr} {rs₁ : List Var} {ops₁ g₂ rs₂ ops₂ block k}
    (htry : tryMergeLedgers typed D₁ f₁ nextVar g₁ rs₁ ops₁ g₂ rs₂ ops₂ = some (block, k)) :
    ∀ st ∈ block, ∀ v ∈ st.typedDefs, v ∈ typed := by
  unfold tryMergeLedgers at htry
  split at htry
  · cases hz : zipOps g₁ ops₁ ops₂ ((List.range rs₁.length).map (nextVar + ·)) with
    | none => simp [hz] at htry
    | some opsM =>
        simp only [hz] at htry
        obtain ⟨_, hpr⟩ := ite_some_none_eq_some htry
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpr
        intro st hs
        simp only [List.mem_cons, List.mem_append, List.mem_map] at hs
        rcases hs with (rfl | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp [Stmt.typedDefs]
  · simp at htry

private theorem mergeGo_steps {ω : Type} (p : Prims) (H : Hooks) (w : WitnessOracle ω LedgerState)
    (hW : WitnessesOK w) (cap : Var) (typed : List Var) (htyc : ∀ v ∈ typed, v < cap) :
    ∀ (fuel : Nat) (D : Defs) (f : Bounds.UB) (nextVar : Var) (stmts : List Stmt)
      (sM sO : Exec.State ω LedgerState),
      cap ≤ nextVar → VarsBelow cap stmts →
      AgreeBelow cap sM sO → D.Valid p sM.env → Bounds.Holds sM.env f →
      (∀ st ∈ stmts, ∀ v ∈ st.typedDefs, v ∈ typed) → Env.NativesExcept sM.env typed →
      AgreeBelowOpt cap
        (Exec.steps p (oracles H w) (mergeGo typed fuel D f nextVar stmts) sM)
        (Exec.steps p (oracles H w) stmts sO)
  | 0, _, _, _, _, _, _, _, hvb, hag, _, _, _, _ => steps_agreeBelow p (oracles H w) _ hvb _ _ hag
  | _ + 1, _, _, _, [], _, _, _, _, hag, _, _, _, _ => hag
  | fuel + 1, D, f, nextVar, s₁ :: rest, sM, sO, hcap, hvb, hag, hD, hf, hdefs, hnM => by
      have hdefs_r : ∀ st ∈ rest, ∀ v ∈ st.typedDefs, v ∈ typed := fun st hs => hdefs st (by simp [hs])
      have hstep_same :
          AgreeBelowOpt cap
            (Exec.steps p (oracles H w) (s₁ :: mergeGo typed fuel (D.after s₁) (Bounds.stmt f s₁).2 nextVar rest) sM)
            (Exec.steps p (oracles H w) (s₁ :: rest) sO) := by
        simp only [Exec.steps, Option.bind_eq_bind]
        have hs1 := stmt_step_agreeBelow p (oracles H w) hag (fun v hv => hvb s₁ (by simp) v (List.mem_append.mpr (Or.inl hv)))
        cases hM1 : Exec.step p (oracles H w) sM s₁ with
        | none =>
            cases hO1 : Exec.step p (oracles H w) sO s₁ with
            | none => trivial
            | some sO' => rw [hM1, hO1] at hs1; exact False.elim hs1
        | some sM' =>
            cases hO1 : Exec.step p (oracles H w) sO s₁ with
            | none => rw [hM1, hO1] at hs1; exact False.elim hs1
            | some sO' =>
                rw [hM1, hO1] at hs1
                exact mergeGo_steps p H w hW cap typed htyc fuel (D.after s₁) (Bounds.stmt f s₁).2 nextVar rest
                  sM' sO' hcap (fun x hx => hvb x (by simp [hx])) hs1
                  (Defs.valid_after (stepOK_exec p _) hD hM1) ((Bounds.stmt_step p (oracles H w) hf s₁).2 _ hM1)
                  hdefs_r (Exec.step_nativesExcept hnM (hdefs s₁ (by simp)) hM1)
      unfold mergeGo
      cases s₁ with
      | bind _ _ _ | assert _ _ | constrain _ _ | witness _ _ _ _ _ | bindVal _ _ _ | constrainEq _ _
      | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ => exact hstep_same
      | ledger g₁ rs₁ ops₁ =>
          dsimp only
          cases hfp : findPartner typed D f nextVar g₁ rs₁ ops₁ (mergeWindow + 1) rest [] with
          | none => exact hstep_same
          | some res =>
              obtain ⟨placeAfter, block, k, mid, tail⟩ := res
              obtain ⟨g₂, rs₂, ops₂, mrest, rfl, hmid, hpair, hlen⟩ := findPartner_spec (mergeWindow + 1) rest [] hfp
              simp only [List.reverse_nil, List.nil_append] at hmid
              subst hmid
              have hvb_12 : ∀ v ∈ rs₁ ++ rs₂ ++ g₁.vars ++ g₂.vars ++ opsVars ops₁ ++ opsVars ops₂, v < nextVar := by
                intro v hv
                have hv_lt : v < cap := by
                  simp only [List.mem_append] at hv
                  rcases hv with ((((hv | hv) | hv) | hv) | hv) | hv
                  · exact hvb (.ledger g₁ rs₁ ops₁) (by simp) v (by simp [Stmt.mBinds, hv])
                  · exact hvb (.ledger g₂ rs₂ ops₂) (by simp) v (by simp [Stmt.mBinds, hv])
                  · exact hvb (.ledger g₁ rs₁ ops₁) (by simp) v (by simp [Stmt.mUses, hv])
                  · exact hvb (.ledger g₂ rs₂ ops₂) (by simp) v (by simp [Stmt.mUses, hv])
                  · exact hvb (.ledger g₁ rs₁ ops₁) (by simp) v (by simp [Stmt.mUses, hv])
                  · exact hvb (.ledger g₂ rs₂ ops₂) (by simp) v (by simp [Stmt.mUses, hv])
                exact Nat.lt_of_lt_of_le hv_lt hcap
              have htyl : ∀ v ∈ typed, v < nextVar := fun v hv => Nat.lt_of_lt_of_le (htyc v hv) hcap
              have hstep_o : AgreeBelowOpt cap
                  (Exec.steps p (oracles H w) (.ledger g₁ rs₁ ops₁ :: mid ++ .ledger g₂ rs₂ ops₂ :: tail) sM)
                  (Exec.steps p (oracles H w) (.ledger g₁ rs₁ ops₁ :: mid ++ .ledger g₂ rs₂ ops₂ :: tail) sO) :=
                steps_agreeBelow p (oracles H w) _ hvb sM sO hag
              cases placeAfter
              · simp only [Bool.false_eq_true, ite_false] at hpair ⊢
                obtain ⟨hmc, htry⟩ := hpair
                obtain ⟨_, hne2, hrs2g, _, _⟩ := tryMergeLedgers_props htry
                have ⟨hmblk, hcomp⟩ := mergeBlock_spec p (oracles H w) htry sM hvb_12 htyl hnM
                  (defs_valid_forget p hD g₁ rs₁ ops₁) hf
                have hcomm_m : Exec.steps p (oracles H w) (.ledger g₁ rs₁ ops₁ :: mid ++ .ledger g₂ rs₂ ops₂ :: tail) sM =
                    Exec.steps p (oracles H w) ([.ledger g₁ rs₁ ops₁, .ledger g₂ rs₂ ops₂] ++ mid ++ tail) sM := by
                  simp only [List.cons_append, List.nil_append, Exec.steps, Option.bind_eq_bind]
                  cases hs1 : Exec.step p (oracles H w) sM (.ledger g₁ rs₁ ops₁) with
                  | none => rfl
                  | some sm1 =>
                      simp only [Option.bind_some]
                      have hcomp1 : (g₁.eval p sm1.env = some 1 ∧ g₂.eval p sm1.env = some 0) ∨
                          (g₁.eval p sm1.env = some 0 ∧ g₂.eval p sm1.env = some 1) := by
                        have hg1e : g₁.eval p sm1.env = g₁.eval p sM.env := eval_congr_of fun v hv =>
                          Stmt.step_keeps _ hs1 v (fun hm => by
                            unfold tryMergeLedgers at htry
                            split at htry; · next hcond =>
                              simp only [Bool.and_eq_true] at hcond
                              exact disjointVars_mem hcond.1.2 v (by simpa [Stmt.binds] using hm) (by simp [hv])
                            · simp at htry)
                        have hg2e : g₂.eval p sm1.env = g₂.eval p sM.env := eval_congr_of fun v hv =>
                          Stmt.step_keeps _ hs1 v (fun hm => by
                            unfold tryMergeLedgers at htry
                            split at htry; · next hcond =>
                              simp only [Bool.and_eq_true] at hcond
                              exact disjointVars_mem hcond.1.2 v (by simpa [Stmt.binds] using hm) (by simp [hv])
                            · simp at htry)
                        rw [hg1e, hg2e]; exact hcomp
                      have hmc1 := mid_commute p H w hW g₁ g₂ rs₂ ops₂ hne2 hrs2g mid (D.after (.ledger g₁ rs₁ ops₁)) sm1 hmc
                        (Defs.valid_after (stepOK_exec p _) hD hs1) hcomp1
                      rw [show mid ++ .ledger g₂ rs₂ ops₂ :: tail = (mid ++ [.ledger g₂ rs₂ ops₂]) ++ tail by simp,
                        steps_append_exec, hmc1]
                      simp only [Exec.steps, Option.bind_eq_bind, Option.bind_assoc]
                      cases Exec.step p (oracles H w) sm1 (.ledger g₂ rs₂ ops₂) with
                      | none => rfl
                      | some _ => simp only [Option.bind_some, steps_append_exec]
                rw [steps_append_exec]
                have hr_split : Exec.steps p (oracles H w) ([.ledger g₁ rs₁ ops₁, .ledger g₂ rs₂ ops₂] ++ mid ++ tail) sM =
                    (Exec.steps p (oracles H w) [.ledger g₁ rs₁ ops₁, .ledger g₂ rs₂ ops₂] sM).bind
                      (Exec.steps p (oracles H w) (mid ++ tail)) := by
                  rw [List.append_assoc, steps_append_exec]
                rw [hcomm_m, hr_split] at hstep_o
                have hvb_mt : VarsBelow cap (mid ++ tail) := fun x hx =>
                  hvb x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; rcases hx with h | h <;> simp [h])
                have hind : AgreeBelowOpt cap
                    ((Exec.steps p (oracles H w) block sM).bind (Exec.steps p (oracles H w) (mergeGo typed fuel (defsAfterList D block) (boundsAfterList f block) (nextVar + k) (mid ++ tail))))
                    ((Exec.steps p (oracles H w) [.ledger g₁ rs₁ ops₁, .ledger g₂ rs₂ ops₂] sM).bind (Exec.steps p (oracles H w) (mid ++ tail))) := by
                  cases hb : Exec.steps p (oracles H w) block sM <;>
                    cases ho : Exec.steps p (oracles H w) [.ledger g₁ rs₁ ops₁, .ledger g₂ rs₂ ops₂] sM <;>
                    simp only [hb, ho, Option.bind_none, Option.bind_some] at hmblk ⊢
                  · trivial
                  · cases hmblk
                  · cases hmblk
                  · refine mergeGo_steps p H w hW cap typed htyc fuel (defsAfterList D block) (boundsAfterList f block)
                      (nextVar + k) (mid ++ tail) _ _
                      (Nat.le_trans hcap (Nat.le_add_right nextVar k)) hvb_mt (agreeBelow_mono hcap hmblk)
                      (defsAfterList_valid p _ block D sM _ hD hb)
                      (boundsAfterList_holds p _ block f sM _ hf hb)
                      (fun st hs => hdefs_r st (by
                        simp only [List.mem_append, List.mem_cons] at hs ⊢; rcases hs with h | h <;> simp [h]))
                      (Exec.steps_nativesExcept block sM _ hnM (block_typedDefs htry) hb)
                exact agreeBelowOpt_trans hind hstep_o
              · simp only [ite_true] at hpair ⊢
                obtain ⟨hbit, htot, hnot, hrs1g, hmr, htry⟩ := hpair
                obtain ⟨hne1, _, _, _, _⟩ := tryMergeLedgers_props htry
                have hcomp : (g₁.eval p sM.env = some 1 ∧ g₂.eval p sM.env = some 0) ∨
                    (g₁.eval p sM.env = some 0 ∧ g₂.eval p sM.env = some 1) :=
                  compGuards_eval hD hf hbit htot hnot
                have hcomm_r : Exec.steps p (oracles H w) (.ledger g₁ rs₁ ops₁ :: mid ++ .ledger g₂ rs₂ ops₂ :: tail) sM =
                    (Exec.steps p (oracles H w) mid sM).bind (fun sm =>
                      (Exec.steps p (oracles H w) [.ledger g₁ rs₁ ops₁, .ledger g₂ rs₂ ops₂] sm).bind
                        (Exec.steps p (oracles H w) tail)) := by
                  rw [show .ledger g₁ rs₁ ops₁ :: mid ++ .ledger g₂ rs₂ ops₂ :: tail =
                      (.ledger g₁ rs₁ ops₁ :: mid) ++ (.ledger g₂ rs₂ ops₂ :: tail) by simp]
                  rw [steps_append_exec, steps_commute_right p H w hW g₁ g₂ rs₁ ops₁ hne1 hrs1g mid D sM hmr hD hcomp, steps_append_exec]
                  simp only [Option.bind_assoc]
                  cases hmd : Exec.steps p (oracles H w) mid sM with
                  | none => rfl
                  | some sm =>
                      simp only [Option.bind_some, Exec.steps, Option.bind_eq_bind, Option.bind_assoc]
                rw [hcomm_r] at hstep_o
                rw [steps_append_exec, steps_append_exec]
                have hvb_t : VarsBelow cap tail := fun x hx =>
                  hvb x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; simp [hx])
                have hind : AgreeBelowOpt cap
                    (((Exec.steps p (oracles H w) mid sM).bind (Exec.steps p (oracles H w) block)).bind
                      (Exec.steps p (oracles H w) (mergeGo typed fuel (defsAfterList (defsAfterList D mid) block)
                        (boundsAfterList (boundsAfterList f mid) block) (nextVar + k) tail)))
                    ((Exec.steps p (oracles H w) mid sM).bind (fun sm =>
                      (Exec.steps p (oracles H w) [.ledger g₁ rs₁ ops₁, .ledger g₂ rs₂ ops₂] sm).bind
                        (Exec.steps p (oracles H w) tail))) := by
                  simp only [Option.bind_assoc]
                  cases hmd : Exec.steps p (oracles H w) mid sM with
                  | none => simp only [Option.bind_none, AgreeBelowOpt]
                  | some sm =>
                      simp only [Option.bind_some]
                      have hD_mid := defsAfterList_valid p (oracles H w) mid D sM sm hD hmd
                      have hf_mid := boundsAfterList_holds p (oracles H w) mid f sM sm hf hmd
                      have hn_mid := Exec.steps_nativesExcept mid sM sm hnM
                        (fun st hs => hdefs_r st (by simp [hs])) hmd
                      have ⟨hmblk, _⟩ := mergeBlock_spec p (oracles H w) htry sm hvb_12 htyl hn_mid hD_mid hf_mid
                      cases hb : Exec.steps p (oracles H w) block sm <;>
                        cases ho : Exec.steps p (oracles H w) [.ledger g₁ rs₁ ops₁, .ledger g₂ rs₂ ops₂] sm <;>
                        simp only [hb, ho, Option.bind_none, Option.bind_some] at hmblk ⊢
                      · trivial
                      · cases hmblk
                      · cases hmblk
                      · refine mergeGo_steps p H w hW cap typed htyc fuel
                          (defsAfterList (defsAfterList D mid) block)
                          (boundsAfterList (boundsAfterList f mid) block)
                          (nextVar + k) tail _ _
                          (Nat.le_trans hcap (Nat.le_add_right nextVar k)) hvb_t (agreeBelow_mono hcap hmblk)
                          (defsAfterList_valid p _ block _ sm _ hD_mid hb)
                          (boundsAfterList_holds p _ block _ sm _ hf_mid hb)
                          (fun st hs => hdefs_r st (by simp [hs]))
                          (Exec.steps_nativesExcept block sm _ hn_mid (block_typedDefs htry) hb)
                exact agreeBelowOpt_trans hind hstep_o

private theorem mergeGo_ledgerProblem {typed : List Var} :
    ∀ (fuel : Nat) (D : Defs) (f : Bounds.UB) (nextVar : Var) (stmts : List Stmt),
      (∀ s ∈ stmts, s.ledgerProblem = none) →
      ∀ s ∈ mergeGo typed fuel D f nextVar stmts, s.ledgerProblem = none
  | 0, _, _, _, _, h => h
  | _ + 1, _, _, _, [], h => h
  | fuel + 1, D, f, nextVar, s₁ :: rest, h => by
      have hrest : ∀ s ∈ rest, s.ledgerProblem = none := fun s hs => h s (by simp [hs])
      have hs1 : s₁.ledgerProblem = none := h s₁ (by simp)
      unfold mergeGo
      cases s₁ with
      | bind _ _ _ | assert _ _ | constrain _ _ | witness _ _ _ _ _ | bindVal _ _ _ | constrainEq _ _
      | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
          intro s hs; simp only [List.mem_cons] at hs
          rcases hs with rfl | hs; exact hs1
          exact mergeGo_ledgerProblem fuel (D.after _) (Bounds.stmt f _).2 nextVar rest hrest s hs
      | ledger g₁ rs₁ ops₁ =>
          dsimp only
          cases hfp : findPartner typed D f nextVar g₁ rs₁ ops₁ (mergeWindow + 1) rest [] with
          | none =>
              intro s hs; simp only [List.mem_cons] at hs
              rcases hs with rfl | hs; exact hs1
              exact mergeGo_ledgerProblem fuel (D.after _) (Bounds.stmt f _).2 nextVar rest hrest s hs
          | some res =>
              obtain ⟨placeAfter, block, k, mid, tail⟩ := res
              obtain ⟨g₂, rs₂, ops₂, mrest, rfl, hmid, hpair, _⟩ := findPartner_spec (mergeWindow + 1) rest [] hfp
              simp only [List.reverse_nil, List.nil_append] at hmid
              subst hmid
              have hmid_lp : ∀ s ∈ mid, s.ledgerProblem = none := fun s hs =>
                hrest s (by simp [hs])
              have htail_lp : ∀ s ∈ tail, s.ledgerProblem = none := fun s hs =>
                hrest s (by simp [hs])
              cases placeAfter
              · simp only [Bool.false_eq_true, ite_false] at hpair ⊢
                obtain ⟨_, htry⟩ := hpair
                obtain ⟨_, _, _, _, hblk⟩ := tryMergeLedgers_props htry
                have hmt : ∀ s ∈ mid ++ tail, s.ledgerProblem = none := fun s hs => by
                  simp only [List.mem_append] at hs
                  rcases hs with hs | hs
                  · exact hmid_lp s hs
                  · exact htail_lp s hs
                intro s hs
                simp only [List.mem_append] at hs
                rcases hs with hs | hs
                · exact hblk s hs
                · exact mergeGo_ledgerProblem fuel _ _ _ _ hmt s hs
              · simp only [ite_true] at hpair ⊢
                obtain ⟨_, _, _, _, _, htry⟩ := hpair
                obtain ⟨_, _, _, _, hblk⟩ := tryMergeLedgers_props htry
                intro s hs
                simp only [List.mem_append] at hs
                rcases hs with (hs | hs) | hs
                · exact hmid_lp s hs
                · exact hblk s hs
                · exact mergeGo_ledgerProblem fuel _ _ _ _ htail_lp s hs

end LedgerIfMerge

/-- `Circuit.ledgerIfMerge` is sound against the modelled ledger (`Pass.SoundLedger`). -/
theorem Circuit.ledgerIfMerge_soundLedger : Pass.SoundLedger Circuit.ledgerIfMerge := by
  refine ⟨fun {ω} H p w hW c inputs private_ σ _ => ?_⟩
  unfold Exec.run Circuit.ledgerIfMerge
  dsimp only
  let cap := LedgerIfMerge.maxCircuitVar c + 1
  have hvb := LedgerIfMerge.maxCircuitVar_varsBelow c
  have houts := LedgerIfMerge.maxCircuitVar_outputs c
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      let initSt : Exec.State ω LedgerState := { env := env0, private_ := private_, ledger := σ }
      have hsteps := LedgerIfMerge.mergeGo_steps p H w hW cap c.typedVars (LedgerIfMerge.maxCircuitVar_typed c)
        c.body.size [] (Bounds.init c.inputs []) cap c.body.toList initSt initSt
        (Nat.le_refl cap) hvb ⟨rfl, rfl, rfl, fun _ _ => rfl⟩ (Defs.valid_nil p _)
        (Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb) c.typedDefs_typedVars
        (c.bindInputs_typedVars hb)
      cases h1 : Exec.steps p (oracles H w)
          (LedgerIfMerge.mergeGo c.typedVars c.body.size [] (Bounds.init c.inputs []) cap c.body.toList) initSt with
      | none =>
          cases h2 : Exec.steps p (oracles H w) c.body.toList initSt with
          | none => simp
          | some _ => rw [h1, h2] at hsteps; exact False.elim hsteps
      | some s1 =>
          cases h2 : Exec.steps p (oracles H w) c.body.toList initSt with
          | none => rw [h1, h2] at hsteps; exact False.elim hsteps
          | some s2 =>
              rw [h1, h2] at hsteps
              obtain ⟨hpr, hps, hl, he⟩ := hsteps
              simp only [Option.bind_some]
              have heval_outs : evalOutputs p s1.env c.outputs = evalOutputs p s2.env c.outputs :=
                Emit.evalOutputs_congr p c.outputs fun v hv => by
                  obtain ⟨e, hemem, hve⟩ := List.mem_flatMap.mp hv
                  exact he v (houts e hemem v hve)
              rw [heval_outs]
              cases evalOutputs p s2.env c.outputs <;> simp [Exec.Result.ledgerObservable, hpr, hps, hl]

/-- Every statement after `Circuit.ledgerIfMerge` preserves ledger well-formedness. -/
theorem Circuit.ledgerIfMerge_ledgerProblem (c : Circuit)
    (h : ∀ s ∈ c.body.toList, s.ledgerProblem = none) :
    ∀ s ∈ (Circuit.ledgerIfMerge c).body.toList, s.ledgerProblem = none := by
  unfold Circuit.ledgerIfMerge
  exact LedgerIfMerge.mergeGo_ledgerProblem _ _ _ _ _ (by simpa using h)

/-- `Circuit.ledgerIfMerge` keeps ledger statements well formed (`Pass.KeepsLedger`). -/
theorem Circuit.ledgerIfMerge_checkLedger : Pass.KeepsLedger Circuit.ledgerIfMerge := fun c h => by
  simp only [Circuit.checkLedger] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  exact Circuit.ledgerIfMerge_ledgerProblem c h

end Damp.IR




