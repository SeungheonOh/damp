/-
Soundness and ledger well-formedness of `Circuit.ledgerSink`
(`Damp/Optimize/LedgerSink.lean`, `Pass.SoundLedger`, `Pass.KeepsLedger`).

Also exports the shared VM framing lemmas for `LedgerSink.effectsSlots`
(`effectsSlotsGo_runR`, `effectsSlotsGo_boundedJumps`, `StateRel_init`)
used by both `Circuit.ledgerSink` and `Circuit.ledgerEffectsMerge`.
-/
import Damp.Optimize.LedgerSink
import Damp.Proofs.Optimize.LedgerMerge
import Damp.Proofs.Optimize.LedgerReuseBase
import Damp.Proofs.Optimize.LedgerCheck
import Damp.Proofs.Optimize.LedgerSound
import Damp.Proofs.Ledger.OptEffects
import Damp.Proofs.Ledger.OptFrame
import Damp.Proofs.Ledger.Witnesses

set_option linter.unusedSimpArgs false

namespace Damp.IR
open Damp.Impact Damp.Zkir Damp.Exec Damp.Ledger

namespace LedgerSink

/-! ## Environment and operand congruence helpers -/

private theorem env_set_comm {v₁ v₂ : Var} {x₁ x₂ : Fr} (hne : v₁ ≠ v₂) (env : Env) :
    (env.set v₁ x₁).set v₂ x₂ = (env.set v₂ x₂).set v₁ x₁ := by
  funext w
  simp only [Env.set, Env.setVal]
  split <;> split <;> simp_all

private theorem ne_of_contains_false {l : List Var} {v w : Var}
    (h : l.contains v = false) (hw : w ∈ l) : w ≠ v := by
  intro hweq; subst hweq
  simp_all

private theorem eval_set_unused (p : Prims) {v : Var} {x : Fr} {e : Expr}
    (h : e.vars.contains v = false) (env : Env) :
    e.eval p (env.set v x) = e.eval p env := by
  apply eval_congr_of
  intro w hw
  simp [Env.set, ne_of_contains_false h hw]

private theorem varsList_append (xs ys : List Expr) :
    Expr.varsList (xs ++ ys) = Expr.varsList xs ++ Expr.varsList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Expr.varsList, ih, List.append_assoc]

private theorem varsList_const_map {α : Type} (f : α → Int) :
    ∀ xs : List α, Expr.varsList (xs.map fun a => Expr.const (f a)) = []
  | [] => rfl
  | _ :: xs => by simp [Expr.varsList, Expr.vars, varsList_const_map f xs]

private theorem evalList_mapM_eq (p : Prims) (env : Env) :
    ∀ es : List Expr, es.mapM (Expr.eval p env) = Expr.evalList p env es
  | [] => rfl
  | e :: es => by
      simp only [List.mapM_cons, Expr.evalList, bind]
      cases e.eval p env <;> simp [evalList_mapM_eq p env es]

private theorem mapM_eval_congr (p : Prims) {e₁ e₂ : Env} :
    ∀ {es : List Expr},
      (∀ w ∈ Expr.varsList es, e₁ w = e₂ w) →
      es.mapM (Expr.eval p e₁) = es.mapM (Expr.eval p e₂) := by
  intro es h
  rw [evalList_mapM_eq, evalList_mapM_eq]
  exact evalList_congr_of h

private theorem aligned_mapM_congr (p : Prims) {e₁ e₂ : Env} (a : Aligned Expr)
    (h : ∀ w ∈ Expr.varsList (a.encode Expr.const), e₁ w = e₂ w) :
    a.mapM (Expr.eval p e₁) = a.mapM (Expr.eval p e₂) := by
  simp only [Aligned.mapM]
  have hvals : ∀ w ∈ Expr.varsList a.vals, e₁ w = e₂ w := by
    intro w hw
    apply h
    simp only [Aligned.encode, Expr.varsList, Expr.vars, varsList_append, varsList_const_map,
      List.nil_append]
    exact hw
  rw [mapM_eval_congr p hvals]

mutual
private theorem stateLit_mapM_congr (p : Prims) {e₁ e₂ : Env} :
    ∀ (st : StateLit Expr),
      (∀ w ∈ Expr.varsList (st.encode Expr.const), e₁ w = e₂ w) →
      st.mapM (Expr.eval p e₁) = st.mapM (Expr.eval p e₂)
  | .null, _ | .emptyMap, _ | .emptyMerkleTree _, _ => rfl
  | .cell a, h => by
      simp only [StateLit.mapM]
      have ha : ∀ w ∈ Expr.varsList (a.encode Expr.const), e₁ w = e₂ w := by
        intro w hw; apply h
        simp only [StateLit.encode, Expr.varsList, Expr.vars, List.nil_append]
        exact hw
      rw [aligned_mapM_congr p a ha]
  | .array es, h => by
      simp only [StateLit.mapM]
      have hes : ∀ w ∈ Expr.varsList (StateLit.encodeList Expr.const es), e₁ w = e₂ w := by
        intro w hw; apply h
        simp only [StateLit.encode, Expr.varsList, Expr.vars, List.nil_append]
        exact hw
      rw [stateLit_mapMList_congr p es hes]

private theorem stateLit_mapMList_congr (p : Prims) {e₁ e₂ : Env} :
    ∀ (es : List (StateLit Expr)),
      (∀ w ∈ Expr.varsList (StateLit.encodeList Expr.const es), e₁ w = e₂ w) →
      StateLit.mapMList (Expr.eval p e₁) es = StateLit.mapMList (Expr.eval p e₂) es
  | [], _ => rfl
  | st :: rest, h => by
      simp only [StateLit.mapMList]
      have h1 : ∀ w ∈ Expr.varsList (st.encode Expr.const), e₁ w = e₂ w := by
        intro w hw; apply h
        simp only [StateLit.encodeList, varsList_append]
        exact List.mem_append_left _ hw
      have h2 : ∀ w ∈ Expr.varsList (StateLit.encodeList Expr.const rest), e₁ w = e₂ w := by
        intro w hw; apply h
        simp only [StateLit.encodeList, varsList_append]
        exact List.mem_append_right _ hw
      rw [stateLit_mapM_congr p st h1, stateLit_mapMList_congr p rest h2]
end

private theorem alignedList_mapM_congr (p : Prims) {e₁ e₂ : Env} :
    ∀ (ps : List (Aligned Expr)),
      (∀ w ∈ Expr.varsList (ps.flatMap (Aligned.encode Expr.const)), e₁ w = e₂ w) →
      ps.mapM (fun a => a.mapM (Expr.eval p e₁)) = ps.mapM (fun a => a.mapM (Expr.eval p e₂))
  | [], _ => rfl
  | a :: rest, h => by
      simp only [List.mapM_cons]
      have ha : ∀ w ∈ Expr.varsList (a.encode Expr.const), e₁ w = e₂ w := by
        intro w hw; apply h
        simp only [List.flatMap_cons, varsList_append]
        exact List.mem_append_left _ hw
      have hr : ∀ w ∈ Expr.varsList (rest.flatMap (Aligned.encode Expr.const)), e₁ w = e₂ w := by
        intro w hw; apply h
        simp only [List.flatMap_cons, varsList_append]
        exact List.mem_append_right _ hw
      rw [aligned_mapM_congr p a ha, alignedList_mapM_congr p rest hr]

private theorem op_mapM_congr (p : Prims) {e₁ e₂ : Env} (op : Op Expr)
    (h : ∀ w ∈ opAllVars op, e₁ w = e₂ w) :
    op.mapM (Expr.eval p e₁) = op.mapM (Expr.eval p e₂) := by
  cases op with
  | popeq c a r =>
      simp only [Op.mapM]
      have hr : ∀ w ∈ Expr.varsList r, e₁ w = e₂ w := by
        intro w hw; apply h
        simp only [opAllVars, Op.encode, Expr.varsList, Expr.vars, varsList_append, varsList_const_map,
          List.nil_append]
        exact hw
      rw [mapM_eval_congr p hr]
  | addi i | subi i =>
      simp only [Op.mapM]
      have hi : ∀ w ∈ i.vars, e₁ w = e₂ w := by
        intro w hw; apply h
        simp only [opAllVars, Op.encode, Expr.varsList, Expr.vars, List.nil_append, List.append_nil]
        exact hw
      rw [eval_congr_of hi]
  | push s v =>
      simp only [Op.mapM]
      have hv : ∀ w ∈ Expr.varsList (v.encode Expr.const), e₁ w = e₂ w := by
        intro w hw; apply h
        simp only [opAllVars, Op.encode, Expr.varsList, Expr.vars, List.nil_append]
        exact hw
      rw [aligned_mapM_congr p v hv]
  | pushState s v =>
      simp only [Op.mapM]
      have hv : ∀ w ∈ Expr.varsList (v.encode Expr.const), e₁ w = e₂ w := by
        intro w hw; apply h
        simp only [opAllVars, Op.encode, Expr.varsList, Expr.vars, List.nil_append]
        exact hw
      rw [stateLit_mapM_congr p v hv]
  | idx c pp path =>
      simp only [Op.mapM]
      have hp : ∀ w ∈ Expr.varsList (path.flatMap (Aligned.encode Expr.const)), e₁ w = e₂ w := by
        intro w hw; apply h
        simp only [opAllVars, Op.encode, Expr.varsList, Expr.vars, List.nil_append]
        exact hw
      rw [alignedList_mapM_congr p path hp]
  | idxStack pre =>
      simp only [Op.mapM]
      have hp : ∀ w ∈ Expr.varsList (pre.flatMap (Aligned.encode Expr.const)), e₁ w = e₂ w := by
        intro w hw; apply h
        simp only [opAllVars, Op.encode, Expr.varsList, Expr.vars, varsList_append, List.nil_append,
          List.append_nil]
        exact hw
      rw [alignedList_mapM_congr p pre hp]
  | lt | eq | type | size | and | or | neg | log | root | pop | add | sub | member | ckpt
  | pushNull _ | rem _ | dup _ | swap _ | ins _ _ | branch _ | jmp _ | concat _ | concatCached _ =>
      rfl

private theorem request_env_congr (p : Prims) {e₁ e₂ : Env} :
    ∀ {ops : List (Op Expr)},
      (∀ w ∈ opsAllVars ops, e₁ w = e₂ w) →
      Exec.request p e₁ ops = Exec.request p e₂ ops
  | [], _ => rfl
  | op :: ops, h => by
      have h1 : ∀ w ∈ opAllVars op, e₁ w = e₂ w := fun w hw =>
        h w (by simp [opsAllVars, hw])
      have h2 : ∀ w ∈ opsAllVars ops, e₁ w = e₂ w := fun w hw =>
        h w (by simp only [opsAllVars, List.flatMap_cons, List.mem_append]; exact Or.inr hw)
      simp only [Exec.request]
      rw [op_mapM_congr p op h1, request_env_congr p h2]

private theorem ledgerGroups_env_congr (p : Prims) {e₁ e₂ : Env} (active : Bool) :
    ∀ {ops : List (Op Expr)},
      (∀ w ∈ opsAllVars ops, e₁ w = e₂ w) →
      ledgerGroups p e₁ active ops = ledgerGroups p e₂ active ops
  | [], _ => rfl
  | op :: ops, h => by
      have h1 : ∀ w ∈ Expr.varsList (op.encode Expr.const), e₁ w = e₂ w := fun w hw =>
        h w (by simp [opsAllVars, opAllVars, hw])
      have h2 : ∀ w ∈ opsAllVars ops, e₁ w = e₂ w := fun w hw =>
        h w (by simp only [opsAllVars, List.flatMap_cons, List.mem_append]; exact Or.inr hw)
      simp only [ledgerGroups]
      rw [evalList_congr_of h1, ledgerGroups_env_congr p active h2]

private theorem assign_set_comm :
    ∀ {rs : List Var} {v : Var} {x : Fr} {env : Env} {vals : List Fr},
      rs.contains v = false →
      Exec.assign (env.set v x) (rs.map (·, none)) vals =
        (Exec.assign env (rs.map (·, none)) vals).map fun e' => e'.set v x
  | [], _, _, _, [], _ => rfl
  | [], _, _, _, _ :: _, _ => rfl
  | _ :: _, _, _, _, [], _ => rfl
  | r :: rs, v, x, env, y :: ys, h => by
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
      obtain ⟨hne, hrs⟩ := h
      simp only [List.map_cons, Exec.assign]
      rw [env_set_comm hne env, assign_set_comm hrs]

private theorem assign_preserves_unused :
    ∀ {rs : List Var} {env env' : Env} {vals : List Fr},
      Exec.assign env (rs.map (·, none)) vals = some env' →
      ∀ w, rs.contains w = false → env' w = env w
  | [], _, _, [], h, _, _ => by simp [Exec.assign] at h; subst h; rfl
  | [], _, _, _ :: _, h, _, _ => by simp [Exec.assign] at h
  | _ :: _, _, _, [], h, _, _ => by simp [Exec.assign] at h
  | r :: rs, env, env', y :: ys, h, w, hw => by
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hw
      simp only [List.map_cons, Exec.assign] at h
      have ih := assign_preserves_unused h w hw.2
      rw [ih]; simp [Env.set, hw.1]

private theorem assign_outs_preserves_unused :
    ∀ {outs : List (Var × Option Range)} {env env' : Env} {vals : List Fr},
      Exec.assign env outs vals = some env' →
      ∀ w, outs.all (fun p => p.1 != w) = true → env' w = env w
  | [], _, _, [], h, _, _ => by simp [Exec.assign] at h; subst h; rfl
  | [], _, _, _ :: _, h, _, _ => by simp [Exec.assign] at h
  | _ :: _, _, _, [], h, _, _ => by simp [Exec.assign] at h
  | (v, r) :: outs, env, env', y :: ys, h, w, hw => by
      simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
      simp only [Exec.assign] at h
      cases r with
      | none =>
          have ih := assign_outs_preserves_unused h w hw.2
          rw [ih]; simp [Env.set, Ne.symm hw.1]
      | some rg =>
          simp only at h
          split at h
          · have ih := assign_outs_preserves_unused h w hw.2
            rw [ih]; simp [Env.set, Ne.symm hw.1]
          · cases h

/-! ## Shared effects-only Impact framing lemmas -/

/-- An entry key stays inside cache slot `1` (effects) or is `none`. -/
def EffKeyOk (k : CKey) : Prop := k = none ∨ ∃ p, k = some (1, p)

private theorem EffKeyOk.push {k : CKey} (hk : EffKeyOk k) (kv : AV) : EffKeyOk (k.push kv) := by
  rcases hk with rfl | ⟨p, rfl⟩
  · left; rfl
  · right; exact ⟨p ++ [kv], rfl⟩

private theorem list_set_getElem_eq {α : Type} :
    ∀ (l : List α) (i : Nat) (x : α), l[i]? = some x → l.set i x = l
  | [], _, _, h => by simp at h
  | a :: l, 0, x, h => by simp at h; subst h; rfl
  | a :: l, i + 1, x, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, list_set_getElem_eq l i x h]

private theorem cache_visit_effKey {c : Cache} (hc : c[1]? = some .full) {k : CKey} (hk : EffKeyOk k) :
    c.visit k = (c, true) := by
  rcases hk with rfl | ⟨p, rfl⟩
  · rfl
  · simp only [Cache.visit, hc, CTree.visit]
    rw [list_set_getElem_eq c 1 .full hc]

private theorem cache_contains_effKey {c : Cache} (hc : c[1]? = some .full) {k : CKey} (hk : EffKeyOk k) :
    c.contains k = true := by
  rcases hk with rfl | ⟨p, rfl⟩
  · rfl
  · simp [Cache.contains, hc, CTree.contains]

private theorem cache_get_effKey {c : Cache} (hc : c[1]? = some .full) {k : CKey} (hk : EffKeyOk k) :
    c.get k = .full := by
  rcases hk with rfl | ⟨p, rfl⟩
  · rfl
  · simp [Cache.get, hc, CTree.get]

/-- Two non-effects entries represent the same VM value and strength, with well-formed cache keys. -/
def LocEquiv (e₁ e₂ : Entry) : Prop :=
  e₁.val = e₂.val ∧ e₁.strong = e₂.strong ∧ EffKeyOk e₁.key ∧ EffKeyOk e₂.key

/-- Pointwise relation between concrete VM stack entries in two effects-related runs. -/
def EntryRel (S : List Nat) (l₁ l₂ : LedgerState) (es₁ es₂ : List SV) :
    AKind → Entry → Entry → Prop
  | .st, e₁, e₂ =>
      e₁ = { val := l₁.state, strong := true, key := some (2, []) } ∧
      e₂ = { val := l₂.state, strong := true, key := some (2, []) }
  | .ctx, e₁, e₂ =>
      e₁ = { val := l₁.context, strong := false, key := some (0, []) } ∧
      e₂ = { val := l₂.context, strong := false, key := some (0, []) }
  | .eff, e₁, e₂ =>
      e₁.strong = false ∧ e₂.strong = false ∧ EffKeyOk e₁.key ∧ EffKeyOk e₂.key ∧
      ∃ a₁ a₂ : List SV, e₁.val = .array a₁ ∧ e₂.val = .array a₂ ∧ a₁.length = 9 ∧ a₂.length = 9 ∧
        (∀ i ∈ S, a₁[i]? = a₂[i]?) ∧ (∀ j, j ∉ S → a₁[j]? = es₁[j]? ∧ a₂[j]? = es₂[j]?)
  | .slotKey k, e₁, e₂ =>
      k < 9 ∧ LocEquiv e₁ e₂ ∧ ∃ v : AV, e₁.val = .cell v ∧ v.toU8 = some k
  | .loc, e₁, e₂ =>
      LocEquiv e₁ e₂

/-- Stack relation indexed by `List AKind`. -/
def StackRel (S : List Nat) (l₁ l₂ : LedgerState) (es₁ es₂ : List SV) :
    List AKind → List Entry → List Entry → Prop
  | [], [], [] => True
  | k :: ks, e₁ :: s₁, e₂ :: s₂ =>
      EntryRel S l₁ l₂ es₁ es₂ k e₁ e₂ ∧ StackRel S l₁ l₂ es₁ es₂ ks s₁ s₂
  | _, _, _ => False

/-- Full VM state relation for effects-only framing. -/
def StateRel (S : List Nat) (l₁ l₂ : LedgerState) (es₁ es₂ : List SV)
    (stk : List AKind) (s₁ s₂ : VmState) : Prop :=
  StackRel S l₁ l₂ es₁ es₂ stk s₁.stack s₂.stack ∧
  s₁.cache[1]? = some .full ∧ s₂.cache[1]? = some .full ∧ s₁.reads = s₂.reads

private theorem EntryRel.loc_eq {S l₁ l₂ es₁ es₂} {k : AKind} {e₁ e₂ : Entry}
    (hk : k.isLoc = true) (h : EntryRel S l₁ l₂ es₁ es₂ k e₁ e₂) :
    LocEquiv e₁ e₂ := by
  cases k with
  | loc => exact h
  | slotKey _ => exact h.2.1
  | st | ctx | eff => simp [AKind.isLoc] at hk

private theorem StackRel.length {S l₁ l₂ es₁ es₂} :
    ∀ {stk : List AKind} {s₁ s₂ : List Entry},
      StackRel S l₁ l₂ es₁ es₂ stk s₁ s₂ → s₁.length = stk.length ∧ s₂.length = stk.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: ks, _ :: s₁, _ :: s₂, ⟨_, hr⟩ => by
      obtain ⟨h1, h2⟩ := StackRel.length hr
      exact ⟨by simp [h1], by simp [h2]⟩

private theorem StackRel.get {S l₁ l₂ es₁ es₂} :
    ∀ {stk : List AKind} {s₁ s₂ : List Entry},
      StackRel S l₁ l₂ es₁ es₂ stk s₁ s₂ → ∀ (n : Nat) {k : AKind},
        stk[n]? = some k → ∃ e₁ e₂, s₁[n]? = some e₁ ∧ s₂[n]? = some e₂ ∧ EntryRel S l₁ l₂ es₁ es₂ k e₁ e₂
  | [], _, _, _, _, _, hk => by simp at hk
  | a :: ks, e₁ :: s₁, e₂ :: s₂, ⟨he, hr⟩, n, k, hk => by
      cases n with
      | zero => simp at hk; subst hk; exact ⟨e₁, e₂, rfl, rfl, he⟩
      | succ n' => exact StackRel.get hr n' hk

private theorem StackRel.set {S l₁ l₂ es₁ es₂} :
    ∀ {stk : List AKind} {s₁ s₂ : List Entry},
      StackRel S l₁ l₂ es₁ es₂ stk s₁ s₂ → ∀ (n : Nat) {k : AKind} {e₁ e₂ : Entry},
        EntryRel S l₁ l₂ es₁ es₂ k e₁ e₂ →
        StackRel S l₁ l₂ es₁ es₂ (stk.set n k) (s₁.set n e₁) (s₂.set n e₂)
  | [], [], [], _, _, _, _, _, _ => trivial
  | a :: ks, x₁ :: s₁, x₂ :: s₂, ⟨hx, hr⟩, n, k, e₁, e₂, he => by
      cases n with
      | zero => exact ⟨he, hr⟩
      | succ n' => exact ⟨hx, StackRel.set hr n' he⟩

private theorem list_mapM_drop {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (l' : List β) (k : Nat),
      l.mapM f = some l' → (l.drop k).mapM f = some (l'.drop k)
  | [], [], _, _ => by simp
  | _ :: _, _, 0, h => h
  | a :: l, l', k + 1, h => by
      simp only [List.mapM_cons, Option.bind_eq_bind] at h
      cases fa : f a with
      | none => simp [fa] at h
      | some b =>
          cases fl : l.mapM f with
          | none => simp [fa, fl] at h
          | some r =>
              simp [fa, fl] at h
              subst h
              exact list_mapM_drop f l r k fl

private theorem list_mapM_length {α β : Type} (f : α → Option β) :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length
  | [], r, h => by cases h; rfl
  | a :: as, r, h => by
      simp only [List.mapM_cons, Option.bind_eq_bind] at h
      cases fa : f a with
      | none => simp [fa] at h
      | some v =>
          cases fl : as.mapM f with
          | none => simp [fa, fl] at h
          | some vs =>
              simp only [fa, fl, Option.bind_some, Option.pure_def, Option.some.injEq] at h
              subst h; simp [list_mapM_length f fl]

private theorem list_mapM_append {α β : Type} (f : α → Option β) :
    ∀ {l₁ l₂ : List α} {r₁ r₂ : List β},
      l₁.mapM f = some r₁ → l₂.mapM f = some r₂ → (l₁ ++ l₂).mapM f = some (r₁ ++ r₂)
  | [], _, [], _, h1, h2 => by simp_all
  | [], _, _ :: _, _, h1, _ => by simp at h1
  | a :: as, _, [], _, h1, _ => by
      simp only [List.mapM_cons, Option.bind_eq_bind] at h1
      cases fa : f a <;> cases fl : as.mapM f <;> simp [fa, fl] at h1
  | a :: as, bs, b :: rs, r₂, h1, h2 => by
      simp only [List.mapM_cons, List.cons_append, Option.bind_eq_bind] at h1 ⊢
      cases fa : f a with
      | none => simp [fa] at h1
      | some v =>
          cases fl : as.mapM f with
          | none => simp [fa, fl] at h1
          | some vs =>
              simp [fa, fl] at h1
              obtain ⟨rfl, rfl⟩ := h1
              rw [list_mapM_append f fl h2]
              rfl

private theorem popLocs_rel {S l₁ l₂ es₁ es₂} :
    ∀ {n : Nat} {stk stk' : List AKind} {s₁ s₂ : List Entry},
      popLocs n stk = some stk' → StackRel S l₁ l₂ es₁ es₂ stk s₁ s₂ →
      StackRel S l₁ l₂ es₁ es₂ stk' (s₁.drop n) (s₂.drop n)
  | 0, _, _, _, _, h, hr => by cases h; exact hr
  | n + 1, k :: stk, stk', e₁ :: s₁, e₂ :: s₂, h, ⟨_, hr⟩ => by
      simp only [popLocs] at h
      split at h
      · exact @popLocs_rel S l₁ l₂ es₁ es₂ n stk stk' s₁ s₂ h hr
      · cases h
  | _ + 1, [], _, _, _, h, _ => by simp [popLocs] at h

private inductive KeysRel : List Entry → List Entry → Prop
  | nil : KeysRel [] []
  | cons {a b as bs} : LocEquiv a b → KeysRel as bs → KeysRel (a :: as) (b :: bs)

private theorem KeysRel.refl_of : ∀ (l : List Entry), (∀ e ∈ l, LocEquiv e e) → KeysRel l l
  | [], _ => .nil
  | e :: es, h => .cons (h e (List.mem_cons_self ..)) (KeysRel.refl_of es fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem idxWalk_loc {S l₁ l₂ es₁ es₂ ks} (cached : Bool) :
    ∀ (keys₁ keys₂ : List Entry) (s₁ s₂ : VmState) (curr₁ curr₂ : Entry),
      KeysRel keys₁ keys₂ →
      LocEquiv curr₁ curr₂ →
      StateRel S l₁ l₂ es₁ es₂ ks s₁ s₂ →
      (idxWalk cached false keys₁ s₁ curr₁ = none ∧ idxWalk cached false keys₂ s₂ curr₂ = none) ∨
      (∃ res₁ res₂ : Entry, LocEquiv res₁ res₂ ∧
        idxWalk cached false keys₁ s₁ curr₁ = some { s₁ with stack := res₁ :: s₁.stack } ∧
        idxWalk cached false keys₂ s₂ curr₂ = some { s₂ with stack := res₂ :: s₂.stack })
  | [], [], _, _, curr₁, curr₂, .nil, hck, _ =>
      Or.inr ⟨curr₁, curr₂, hck, rfl, rfl⟩
  | key₁ :: keys₁, key₂ :: keys₂, s₁, s₂, curr₁, curr₂, .cons hkey hkeys, hck, hrel => by
      simp only [idxWalk, Bool.false_eq_true, ite_false, Option.bind_eq_bind]
      obtain ⟨hkv, _, _, _⟩ := hkey
      obtain ⟨hcv, hcstr, hck1, hck2⟩ := hck
      cases hka : key₁.val.asCell with
      | none => left; simp [hka, ← hkv]
      | some kv =>
          have hka2 : key₂.val.asCell = some kv := by rw [← hkv, hka]
          have hc1 : s₁.cache[1]? = some .full := hrel.2.1
          have hc2 : s₂.cache[1]? = some .full := hrel.2.2.1
          have hv1 := cache_visit_effKey hc1 (hck1.push kv)
          have hv2 := cache_visit_effKey hc2 (hck2.push kv)
          have hs1c : ({ s₁ with cache := s₁.cache } : VmState) = s₁ := by cases s₁; rfl
          have hs2c : ({ s₂ with cache := s₂.cache } : VmState) = s₂ := by cases s₂; rfl
          cases hcval : curr₁.val with
          | null | cell _ =>
              have hcval2 : curr₂.val = curr₁.val := hcv.symm
              rw [hcval] at hcval2
              left; exact ⟨by simp [hka, idxOne, hcval, Option.bind_eq_bind],
                by simp [hka2, idxOne, hcval2, Option.bind_eq_bind]⟩
          | array es =>
              have hcval2 : curr₂.val = .array es := hcv.symm.trans hcval
              simp only [hka, hka2, idxOne, hv1, hv2, hcval, hcval2, Option.bind_eq_bind, Option.bind_some,
                Option.pure_def, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
              cases hku : kv.toU8 with
              | none => left; simp [hku]
              | some i =>
                  simp only [hku, Option.bind_some]
                  cases hge : es[i]? with
                  | none => left; simp [hge]
                  | some resVal =>
                      simp only [hge, Option.bind_some, Option.pure_def, hs1c, hs2c]
                      exact idxWalk_loc cached keys₁ keys₂ s₁ s₂
                        { val := resVal, strong := curr₁.strong, key := curr₁.key.push kv }
                        { val := resVal, strong := curr₂.strong, key := curr₂.key.push kv }
                        hkeys ⟨rfl, hcstr, hck1.push kv, hck2.push kv⟩ hrel
          | map m =>
              have hcval2 : curr₂.val = .map m := hcv.symm.trans hcval
              simp only [hka, hka2, idxOne, hv1, hv2, hcval, hcval2, Option.bind_eq_bind, Option.bind_some,
                Option.pure_def, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, hs1c, hs2c]
              exact idxWalk_loc cached keys₁ keys₂ s₁ s₂
                { val := (assocGet kv m).getD .null, strong := curr₁.strong, key := curr₁.key.push kv }
                { val := (assocGet kv m).getD .null, strong := curr₂.strong, key := curr₂.key.push kv }
                hkeys ⟨rfl, hcstr, hck1.push kv, hck2.push kv⟩ hrel
          | bmt h leaves =>
              have hcval2 : curr₂.val = .bmt h leaves := hcv.symm.trans hcval
              simp only [hka, hka2, idxOne, hv1, hv2, hcval, hcval2, Option.bind_eq_bind, Option.bind_some,
                Option.pure_def, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
              cases hku : kv.toU64 with
              | none => left; simp [hku]
              | some i =>
                  simp only [hku, Option.bind_some]
                  by_cases hbd : h < 64 ∧ 2 ^ h ≤ i
                  · left; simp [hbd]
                  · simp only [hbd, ite_false, Option.pure_def, Option.bind_some, hs1c, hs2c]
                    exact idxWalk_loc cached keys₁ keys₂ s₁ s₂
                      { val := match assocGet i leaves with | some hash => .cell (AV.ofHash hash) | none => .null,
                        strong := curr₁.strong, key := curr₁.key.push kv }
                      { val := match assocGet i leaves with | some hash => .cell (AV.ofHash hash) | none => .null,
                        strong := curr₂.strong, key := curr₂.key.push kv }
                      hkeys ⟨rfl, hcstr, hck1.push kv, hck2.push kv⟩ hrel

private theorem EntryRel.eff_set {S l₁ l₂ es₁ es₂ e₁ e₂}
    (he : EntryRel S l₁ l₂ es₁ es₂ .eff e₁ e₂) {a₁ a₂ : List SV}
    (ha₁ : e₁.val = .array a₁) (ha₂ : e₂.val = .array a₂)
    {slot : Nat} (hsl : slot ∈ S) (hs9 : slot < 9) (v : SV) (st : Bool) :
    EntryRel S l₁ l₂ es₁ es₂ .eff
      { val := .array (a₁.set slot v), strong := st && e₁.strong, key := none }
      { val := .array (a₂.set slot v), strong := st && e₂.strong, key := none } := by
  obtain ⟨hs1, hs2, _, _, a₁', a₂', ha1', ha2', hl1, hl2, hagree, hpres⟩ := he
  rw [ha1'] at ha₁; cases ha₁
  rw [ha2'] at ha₂; cases ha₂
  refine ⟨by simp [hs1], by simp [hs2], Or.inl rfl, Or.inl rfl, a₁.set slot v, a₂.set slot v, rfl, rfl,
    by simpa using hl1, by simpa using hl2, ?_, ?_⟩
  · intro i hi
    by_cases heq : i = slot
    · subst i
      have h1 : (a₁.set slot v)[slot]? = some v := List.getElem?_set_self (by omega)
      have h2 : (a₂.set slot v)[slot]? = some v := List.getElem?_set_self (by omega)
      rw [h1, h2]
    · simp [List.getElem?_set_ne (Ne.symm heq), hagree i hi]
  · intro j hj
    have hne : slot ≠ j := fun heq => hj (heq ▸ hsl)
    simp only [List.getElem?_set_ne hne]
    exact hpres j hj

private theorem EntryRel.with_key_none {S l₁ l₂ es₁ es₂} {res : AKind} {r₁ r₂ : Entry}
    (hres : res = .eff ∨ res = .loc) (h : EntryRel S l₁ l₂ es₁ es₂ res r₁ r₂) :
    EntryRel S l₁ l₂ es₁ es₂ res { r₁ with key := none } { r₂ with key := none } := by
  rcases hres with rfl | rfl
  · obtain ⟨hs1, hs2, _, _, hr⟩ := h
    exact ⟨hs1, hs2, Or.inl rfl, Or.inl rfl, hr⟩
  · obtain ⟨hv, hst, _, _⟩ := h
    exact ⟨hv, hst, Or.inl rfl, Or.inl rfl⟩

private def insOneBody (cached : Bool) (curr : Entry) (s : VmState) : Option (VmState × Entry × CTree) := do
  let (key, s) ← s.pop
  let (container, s) ← s.pop
  let kv ← key.val.asCell
  let hit := s.cache.contains (container.key.push kv)
  let isArray := match container.val with | .array _ => true | _ => false
  if cached && !hit && !isArray then none
  else
    let next ← match container.val with
      | .array es => do let i ← kv.toU8; if i < es.length then some (SV.array (es.set i curr.val)) else none
      | .map m => some (SV.map (assocSet kv curr.val m))
      | .bmt h leaves => do
          let i ← kv.toU64
          if h < 64 ∧ 2 ^ h ≤ i then none
          else do let cv ← curr.val.asCell; let hash ← cv.toHash; some (SV.bmt h (assocSet i hash leaves))
      | _ => none
    pure (s, { val := next, strong := curr.strong && container.strong, key := curr.key },
      insCache (s.cache.get container.key) kv .full)

private theorem insLoop_succ (cached : Bool) (n : Nat) (s : VmState) (curr : Entry) :
    insLoop cached (n + 1) s curr .full = (insOneBody cached curr s).bind fun (s', curr', cc') =>
      insLoop cached n s' curr' cc' := by
  simp only [insLoop, insOneBody, Option.bind_eq_bind]
  cases hp1 : s.pop with
  | none => rfl
  | some p1 =>
      simp only [Option.bind_some]
      cases hp2 : p1.2.pop with
      | none => rfl
      | some p2 =>
          simp only [Option.bind_some]
          cases hkv : p1.1.val.asCell with
          | none => rfl
          | some kv =>
              simp only [Option.bind_some]
              cases hval : p2.1.val with
              | array es =>
                  simp only [Option.bind_eq_bind]
                  cases hku : kv.toU8 <;> simp [Option.bind_eq_bind]
                  split <;> simp [Option.bind_eq_bind]
              | map _ | cell _ | null =>
                  cases hc : cached <;> cases hhit : p2.2.cache.contains (p2.1.key.push kv) <;>
                    simp [hc, hhit, Option.bind_eq_bind, Option.bind_assoc, Option.pure_def]
              | bmt h leaves =>
                  cases hc : cached <;> cases hhit : p2.2.cache.contains (p2.1.key.push kv) <;>
                    simp only [hc, hhit, Option.bind_eq_bind, Option.bind_assoc, Option.pure_def,
                      Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
                      Bool.false_and, Bool.false_eq_true, eq_self_iff_true, ite_true, ite_false]
                  all_goals (
                    try (cases hku : kv.toU64 with
                      | none => simp
                      | some ui =>
                          simp only [Option.bind_some]
                          by_cases hbd : h < 64 ∧ 2 ^ h ≤ ui <;>
                            simp [hbd, Option.bind_eq_bind, Option.bind_assoc, Option.pure_def]))

private theorem insOneBody_loc (cached : Bool) {k₁ k₂ c₁ c₂ curr₁ curr₂ : Entry} {s₁ s₂ : VmState}
    {tail₁ tail₂ : List Entry}
    (hs1 : s₁.stack = k₁ :: c₁ :: tail₁) (hs2 : s₂.stack = k₂ :: c₂ :: tail₂)
    (hc1 : s₁.cache[1]? = some .full) (hc2 : s₂.cache[1]? = some .full)
    (hkk : LocEquiv k₁ k₂) (hck : LocEquiv c₁ c₂) (hcc : LocEquiv curr₁ curr₂) :
    (insOneBody cached curr₁ s₁ = none ∧ insOneBody cached curr₂ s₂ = none) ∨
    (∃ r₁ r₂ : Entry, LocEquiv r₁ r₂ ∧
      insOneBody cached curr₁ s₁ = some ({ s₁ with stack := tail₁ }, r₁, .full) ∧
      insOneBody cached curr₂ s₂ = some ({ s₂ with stack := tail₂ }, r₂, .full)) := by
  obtain ⟨hkval, _, _, _⟩ := hkk
  obtain ⟨hcval_eq, hcstr_eq, hck1, hck2⟩ := hck
  obtain ⟨hcv_eq, hcs_eq, hcc1, hcc2⟩ := hcc
  have hp1 : s₁.pop = some (k₁, { s₁ with stack := c₁ :: tail₁ }) := by cases s₁; simp at hs1; subst hs1; rfl
  have hp2 : s₂.pop = some (k₂, { s₂ with stack := c₂ :: tail₂ }) := by cases s₂; simp at hs2; subst hs2; rfl
  have hpc1 : ({ s₁ with stack := c₁ :: tail₁ } : VmState).pop = some (c₁, { s₁ with stack := tail₁ }) := rfl
  have hpc2 : ({ s₂ with stack := c₂ :: tail₂ } : VmState).pop = some (c₂, { s₂ with stack := tail₂ }) := rfl
  simp only [insOneBody, hp1, hp2, hpc1, hpc2, Option.bind_eq_bind, Option.bind_some]
  cases hkv : k₁.val.asCell with
  | none => left; simp [hkv, ← hkval]
  | some kv =>
      have hkv2 : k₂.val.asCell = some kv := by rw [← hkval, hkv]
      have hhit1 := cache_contains_effKey hc1 (hck1.push kv)
      have hhit2 := cache_contains_effKey hc2 (hck2.push kv)
      have hget1 := cache_get_effKey hc1 hck1
      have hget2 := cache_get_effKey hc2 hck2
      simp only [hkv2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      simp only [hhit1, hhit2, hget1, hget2, insCache, Bool.not_true, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, ite_false]
      cases hcval : c₁.val with
      | null | cell _ =>
          have hcval2 : c₂.val = c₁.val := hcval_eq.symm
          rw [hcval] at hcval2
          left; simp [hcval2]
      | map m =>
          have hcval2 : c₂.val = .map m := hcval_eq.symm.trans hcval
          right
          refine ⟨⟨.map (assocSet kv curr₁.val m), curr₁.strong && c₁.strong, curr₁.key⟩,
            ⟨.map (assocSet kv curr₂.val m), curr₂.strong && c₂.strong, curr₂.key⟩,
            ⟨by rw [hcv_eq], by rw [hcs_eq, hcstr_eq], hcc1, hcc2⟩, rfl, by simp [hcval2]⟩
      | array es =>
          have hcval2 : c₂.val = .array es := hcval_eq.symm.trans hcval
          simp only [hcval2, Option.bind_eq_bind]
          cases hku : kv.toU8 with
          | none => left; simp [hku]
          | some i =>
              simp only [hku, Option.bind_some]
              by_cases hilt : i < es.length
              · right
                refine ⟨⟨.array (es.set i curr₁.val), curr₁.strong && c₁.strong, curr₁.key⟩,
                  ⟨.array (es.set i curr₂.val), curr₂.strong && c₂.strong, curr₂.key⟩,
                  ⟨by rw [hcv_eq], by rw [hcs_eq, hcstr_eq], hcc1, hcc2⟩,
                  by simp [hilt], by simp [hilt]⟩
              · left; simp [hilt]
      | bmt h leaves =>
          have hcval2 : c₂.val = .bmt h leaves := hcval_eq.symm.trans hcval
          simp only [hcval2, Option.bind_eq_bind]
          cases hku : kv.toU64 with
          | none => left; simp [hku]
          | some i =>
              simp only [hku, Option.bind_some]
              by_cases hbd : h < 64 ∧ 2 ^ h ≤ i
              · left; simp [hbd]
              · simp only [hbd, ite_false]
                cases hca : curr₁.val.asCell with
                | none => left; simp [hca, ← hcv_eq]
                | some cv =>
                    have hca2 : curr₂.val.asCell = some cv := by rw [← hcv_eq, hca]
                    simp only [hca2, Option.bind_some]
                    cases hch : cv.toHash with
                    | none => left; simp [hch]
                    | some hs =>
                        right
                        refine ⟨⟨.bmt h (assocSet i hs leaves), curr₁.strong && c₁.strong, curr₁.key⟩,
                          ⟨.bmt h (assocSet i hs leaves), curr₂.strong && c₂.strong, curr₂.key⟩,
                          ⟨rfl, by rw [hcs_eq, hcstr_eq], hcc1, hcc2⟩, rfl, rfl⟩

private theorem insLoop_eff {S l₁ l₂ es₁ es₂} (cached : Bool) :
    ∀ (n : Nat) (stk stk' : List AKind) (s_ins : List Nat) (s₁ s₂ : VmState) (curr₁ curr₂ : Entry),
      insLoopEff n stk = some (s_ins, stk') →
      (∀ x ∈ s_ins, x ∈ S) →
      LocEquiv curr₁ curr₂ →
      StateRel S l₁ l₂ es₁ es₂ stk s₁ s₂ →
      (insLoop cached n s₁ curr₁ .full = none ∧ insLoop cached n s₂ curr₂ .full = none) ∨
      (∃ s₁' s₂' r₁ r₂ res stkTail,
        (res = .eff ∨ res = .loc) ∧
        insLoop cached n s₁ curr₁ .full = some (s₁', r₁, .full) ∧
        insLoop cached n s₂ curr₂ .full = some (s₂', r₂, .full) ∧
        EntryRel S l₁ l₂ es₁ es₂ res r₁ r₂ ∧
        stk' = res :: stkTail ∧
        StateRel S l₁ l₂ es₁ es₂ stkTail s₁' s₂')
  | 0, _, _, _, _, _, _, _, hloop, _, _, _ => by simp [insLoopEff] at hloop
  | 1, key :: cont :: stk, stk', s_ins, s₁, s₂, curr₁, curr₂, hloop, hsin, hcc_curr, hrel => by
      rcases hrel with ⟨hstk, hc1, hc2, hreads⟩
      obtain ⟨hl1_s, hl2_s⟩ := StackRel.length hstk
      cases hst1 : s₁.stack with
      | nil => simp [hst1] at hl1_s
      | cons k1 t1 =>
        cases t1 with
        | nil => simp [hst1] at hl1_s
        | cons c1 tail1 =>
          cases hst2 : s₂.stack with
          | nil => simp [hst2] at hl2_s
          | cons k2 t2 =>
            cases t2 with
            | nil => simp [hst2] at hl2_s
            | cons c2 tail2 =>
              rw [hst1, hst2] at hstk
              obtain ⟨hkey, hcont, hrest⟩ := hstk
              change EntryRel S l₁ l₂ es₁ es₂ key k1 k2 at hkey
              change EntryRel S l₁ l₂ es₁ es₂ cont c1 c2 at hcont
              change StackRel S l₁ l₂ es₁ es₂ stk tail1 tail2 at hrest
              by_cases hse : ∃ slot, key = .slotKey slot ∧ cont = .eff
              · obtain ⟨slot, rfl, rfl⟩ := hse
                simp only [insLoopEff] at hloop
                cases hloop
                have hslS : slot ∈ S := hsin slot (List.mem_cons_self ..)
                obtain ⟨hs9, ⟨hkval_eq, _, _, _⟩, kv, hkval, hku8⟩ := hkey
                obtain ⟨hs1, hs2, hck1, hck2, a1, a2, ha1, ha2, hl1, hl2, hagree, hpres⟩ := hcont
                obtain ⟨hcv_eq, _, hcc1, hcc2⟩ := hcc_curr
                have hp1 : s₁.pop = some (k1, { s₁ with stack := c1 :: tail1 }) := by
                  cases s₁; simp at hst1; subst hst1; rfl
                have hp2 : s₂.pop = some (k2, { s₂ with stack := c2 :: tail2 }) := by
                  cases s₂; simp at hst2; subst hst2; rfl
                have hpc1 : ({ s₁ with stack := c1 :: tail1 } : VmState).pop = some (c1, { s₁ with stack := tail1 }) := rfl
                have hpc2 : ({ s₂ with stack := c2 :: tail2 } : VmState).pop = some (c2, { s₂ with stack := tail2 }) := rfl
                have hkcell1 : k1.val.asCell = some kv := by rw [hkval]; rfl
                have hkcell2 : k2.val.asCell = some kv := by rw [← hkval_eq, hkval]; rfl
                have hlen1 : slot < a1.length := by omega
                have hlen2 : slot < a2.length := by omega
                have hret1 : insLoop cached 1 s₁ curr₁ .full =
                    some ({ s₁ with stack := tail1 },
                      { val := .array (a1.set slot curr₁.val), strong := curr₁.strong && c1.strong, key := curr₁.key }, .full) := by
                  simp only [insLoop, hp1, hpc1, Option.bind_eq_bind, Option.bind_some, hkcell1,
                    cache_get_effKey hc1 hck1, insCache]
                  simp [ha1, hku8, hlen1]
                have hret2 : insLoop cached 1 s₂ curr₂ .full =
                    some ({ s₂ with stack := tail2 },
                      { val := .array (a2.set slot curr₁.val), strong := curr₂.strong && c2.strong, key := curr₂.key }, .full) := by
                  simp only [insLoop, hp2, hpc2, Option.bind_eq_bind, Option.bind_some, hkcell2,
                    cache_get_effKey hc2 hck2, insCache]
                  simp [ha2, hku8, hlen2, hcv_eq]
                refine Or.inr ⟨{ s₁ with stack := tail1 }, { s₂ with stack := tail2 },
                  _, _, .eff, stk, Or.inl rfl, hret1, hret2, ?_, rfl, ⟨hrest, hc1, hc2, hreads⟩⟩
                refine ⟨by simp [hs1], by simp [hs2], hcc1, hcc2, a1.set slot curr₁.val, a2.set slot curr₁.val,
                  rfl, rfl, by simpa using hl1, by simpa using hl2, ?_, ?_⟩
                · intro i hi
                  by_cases heq : i = slot
                  · subst heq; simp [hlen1, hlen2]
                  · simp [List.getElem?_set_ne (Ne.symm heq), hagree i hi]
                · intro j hj
                  have hne : slot ≠ j := fun heq => hj (heq ▸ hslS)
                  simp only [List.getElem?_set_ne hne]
                  exact hpres j hj
              · have ⟨hboth, hloop'⟩ : (key.isLoc = true ∧ cont.isLoc = true) ∧ stk' = .loc :: stk := by
                  cases key <;> cases cont <;> simp only [insLoopEff, AKind.isLoc] at hloop
                  all_goals first
                    | (exfalso; exact hse ⟨_, rfl, rfl⟩; done)
                    | (exfalso
                       simp only [Bool.and_self, Bool.and_true, Bool.true_and, Bool.false_and,
                         eq_self_iff_true, ite_true, ite_false] at hloop
                       cases hloop; done)
                    | (simp only [Bool.and_self, Bool.and_true, Bool.true_and, Bool.false_and,
                         eq_self_iff_true, ite_true, ite_false, Option.some.injEq] at hloop
                       cases hloop; exact ⟨by simp [AKind.isLoc], rfl⟩; done)
                subst hloop'
                have hkk := EntryRel.loc_eq hboth.1 hkey
                have hck := EntryRel.loc_eq hboth.2 hcont
                rcases insOneBody_loc cached hst1 hst2 hc1 hc2 hkk hck hcc_curr with
                  ⟨hnone1, hnone2⟩ | ⟨r₁, r₂, hr_eq, hsome1, hsome2⟩
                · left
                  rw [insLoop_succ, insLoop_succ, hnone1, hnone2]; exact ⟨rfl, rfl⟩
                · right
                  refine ⟨{ s₁ with stack := tail1 }, { s₂ with stack := tail2 }, r₁, r₂, .loc, stk,
                    Or.inr rfl, ?_, ?_, hr_eq, rfl, ⟨hrest, hc1, hc2, hreads⟩⟩
                  · rw [insLoop_succ, hsome1]; rfl
                  · rw [insLoop_succ, hsome2]; rfl
  | 1, [], _, _, _, _, _, _, hloop, _, _, _ => by simp [insLoopEff] at hloop
  | 1, [_], _, _, _, _, _, _, hloop, _, _, _ => by simp [insLoopEff] at hloop
  | n + 2, key :: cont :: stk, stk', s_ins, s₁, s₂, curr₁, curr₂, hloop, hsin, hcc_curr, hrel => by
      simp only [insLoopEff] at hloop
      split at hloop
      · next hboth =>
        simp only [Bool.and_eq_true] at hboth
        rcases hrel with ⟨hstk, hc1, hc2, hreads⟩
        obtain ⟨hl1_s, hl2_s⟩ := StackRel.length hstk
        cases hst1 : s₁.stack with
        | nil => simp [hst1] at hl1_s
        | cons k1 t1 =>
          cases t1 with
          | nil => simp [hst1] at hl1_s
          | cons c1 tail1 =>
            cases hst2 : s₂.stack with
            | nil => simp [hst2] at hl2_s
            | cons k2 t2 =>
              cases t2 with
              | nil => simp [hst2] at hl2_s
              | cons c2 tail2 =>
                rw [hst1, hst2] at hstk
                obtain ⟨hkey, hcont, hrest⟩ := hstk
                change EntryRel S l₁ l₂ es₁ es₂ key k1 k2 at hkey
                change EntryRel S l₁ l₂ es₁ es₂ cont c1 c2 at hcont
                change StackRel S l₁ l₂ es₁ es₂ stk tail1 tail2 at hrest
                have hkk := EntryRel.loc_eq hboth.1 hkey
                have hck := EntryRel.loc_eq hboth.2 hcont
                rcases insOneBody_loc cached hst1 hst2 hc1 hc2 hkk hck hcc_curr with
                  ⟨hnone1, hnone2⟩ | ⟨r₁, r₂, hr_eq, hsome1, hsome2⟩
                · left
                  rw [insLoop_succ, insLoop_succ, hnone1, hnone2]; exact ⟨rfl, rfl⟩
                · have hih := insLoop_eff cached (n + 1) stk stk' s_ins
                    { s₁ with stack := tail1 } { s₂ with stack := tail2 } r₁ r₂ hloop hsin hr_eq ⟨hrest, hc1, hc2, hreads⟩
                  rcases hih with ⟨hi1, hi2⟩ | ⟨s₁', s₂', res₁, res₂, res, stkTail, hres, ho1, ho2, her, hstk, hrel'⟩
                  · left
                    rw [insLoop_succ, insLoop_succ, hsome1, hsome2]
                    exact ⟨hi1, hi2⟩
                  · right
                    refine ⟨s₁', s₂', res₁, res₂, res, stkTail, hres, ?_, ?_, her, hstk, hrel'⟩
                    · rw [insLoop_succ, hsome1]; exact ho1
                    · rw [insLoop_succ, hsome2]; exact ho2
      · cases hloop
  | _ + 2, [], _, _, _, _, _, _, hloop, _, _, _ => by simp [insLoopEff] at hloop
  | _ + 2, [_], _, _, _, _, _, _, hloop, _, _, _ => by simp [insLoopEff] at hloop

private theorem insLoopEff_length_le :
    ∀ {n : Nat} {stk stk' : List AKind} {s_ins : List Nat},
      insLoopEff n stk = some (s_ins, stk') → 2 * n ≤ stk.length
  | 0, _, _, _, h => by simp [insLoopEff] at h
  | 1, _ :: _ :: _, _, _, _ => by simp
  | 1, [], _, _, h => by simp [insLoopEff] at h
  | 1, [_], _, _, h => by simp [insLoopEff] at h
  | n + 2, _ :: _ :: stk, _, _, h => by
      simp only [insLoopEff] at h
      split at h
      · have ih := insLoopEff_length_le h
        simp only [List.length_cons]; omega
      · cases h
  | _ + 2, [], _, _, h => by simp [insLoopEff] at h
  | _ + 2, [_], _, _, h => by simp [insLoopEff] at h

private theorem stepEffOp_runR (H : Hooks) (p : Prims) (env : Env) {S l₁ l₂ es₁ es₂} :
    ∀ {op : Op Expr} {fop : Op Fr} {rop : ROp} {stk stk' : List AKind} {s_op : List Nat}
      {s₁ s₂ : VmState},
      stepEffOp op stk = some (s_op, stk') →
      (∀ x ∈ s_op, x ∈ S) →
      op.mapM (Expr.eval p env) = some fop →
      Op.toR fop = some rop →
      StateRel S l₁ l₂ es₁ es₂ stk s₁ s₂ →
      (rop.exec H s₁ = none ∧ rop.exec H s₂ = none) ∨
      (∃ s₁' s₂',
        rop.exec H s₁ = some (s₁', 0) ∧
        rop.exec H s₂ = some (s₂', 0) ∧
        StateRel S l₁ l₂ es₁ es₂ stk' s₁' s₂')
  | op, fop, rop, stk, stk', s_op, s₁, s₂, hstep, hsub, hm, htor, hrel => by
      obtain ⟨hstk, hc1, hc2, hreads⟩ := hrel
      obtain ⟨hl1, hl2⟩ := StackRel.length hstk
      cases op with
      | popeq _ _ _ | rem _ | root | log | ckpt | branch _ | jmp _ =>
          simp [stepEffOp] at hstep
      | swap n =>
          simp only [stepEffOp, Option.map_eq_some_iff] at hstep
          obtain ⟨stk0, hsw, rfl, rfl⟩ := hstep
          simp only [swapEff, Option.bind_eq_bind] at hsw
          cases h0 : stk[0]? with
          | none => simp [h0] at hsw
          | some topK =>
            cases hn : stk[n + 1]? with
            | none => simp [h0, hn] at hsw
            | some othK =>
              simp only [h0, hn, Option.bind_some, Option.pure_def, Option.some.injEq] at hsw
              subst hsw
              cases hm; cases htor
              have hnlt : n + 1 < stk.length := by
                have := List.getElem?_eq_some_iff.mp hn; exact this.1
              have hreq : ¬(s₁.stack.length < (ROp.swap n).stackReq) := by
                simp only [ROp.stackReq, hl1]; omega
              have hreq2 : ¬(s₂.stack.length < (ROp.swap n).stackReq) := by
                simp only [ROp.stackReq, hl2]; omega
              obtain ⟨t1, t2, ht1, ht2, htop⟩ := StackRel.get hstk 0 h0
              obtain ⟨o1, o2, ho1, ho2, hoth⟩ := StackRel.get hstk (n + 1) hn
              right
              refine ⟨{ s₁ with stack := (s₁.stack.set 0 o1).set (n + 1) t1 },
                { s₂ with stack := (s₂.stack.set 0 o2).set (n + 1) t2 }, ?_, ?_, ?_, hc1, hc2, hreads⟩
              · simp [ROp.exec, hreq, ht1, ho1]
              · simp [ROp.exec, hreq2, ht2, ho2]
              · exact StackRel.set (StackRel.set hstk 0 hoth) (n + 1) htop
      | dup n =>
          simp only [stepEffOp] at hstep
          cases hn : stk[n]? with
          | none => simp [hn] at hstep
          | some k =>
            rw [hn] at hstep
            dsimp only at hstep
            split at hstep
            · next hloc =>
              cases hstep
              cases hm; cases htor
              have hnlt : n < stk.length := (List.getElem?_eq_some_iff.mp hn).1
              have hreq1 : ¬(s₁.stack.length < (ROp.dup n).stackReq) := by simp [ROp.stackReq, hl1]; omega
              have hreq2 : ¬(s₂.stack.length < (ROp.dup n).stackReq) := by simp [ROp.stackReq, hl2]; omega
              obtain ⟨e1, e2, he1, he2, he⟩ := StackRel.get hstk n hn
              right
              exact ⟨s₁.push e1, s₂.push e2, by simp [ROp.exec, hreq1, he1],
                by simp [ROp.exec, hreq2, he2], ⟨he, hstk⟩, hc1, hc2, hreads⟩
            · cases hstep
      | pop =>
          cases stk with
          | nil => simp [stepEffOp] at hstep
          | cons k ks =>
            simp only [stepEffOp] at hstep
            split at hstep
            · cases hstep; cases hm; cases htor
              cases hs1 : s₁.stack with
              | nil => simp [hs1] at hl1
              | cons e1 t1 =>
                cases hs2 : s₂.stack with
                | nil => simp [hs2] at hl2
                | cons e2 t2 =>
                  rw [hs1, hs2] at hstk
                  have hreq1 : ¬(s₁.stack.length < ROp.pop.stackReq) := by simp [hs1, ROp.stackReq]
                  have hreq2 : ¬(s₂.stack.length < ROp.pop.stackReq) := by simp [hs2, ROp.stackReq]
                  have hpop1 : s₁.pop = some (e1, { s₁ with stack := t1 }) := by
                    cases s₁; simp at hs1; subst hs1; rfl
                  have hpop2 : s₂.pop = some (e2, { s₂ with stack := t2 }) := by
                    cases s₂; simp at hs2; subst hs2; rfl
                  right
                  exact ⟨{ s₁ with stack := t1 }, { s₂ with stack := t2 },
                    by simp [ROp.exec, hreq1, hpop1],
                    by simp [ROp.exec, hreq2, hpop2], hstk.2, hc1, hc2, hreads⟩
            · cases hstep
      | push storage a =>
          simp only [Op.mapM, Option.bind_eq_bind] at hm
          cases ha : a.mapM (Expr.eval p env) with
          | none => simp [ha] at hm
          | some af =>
            simp only [ha, Option.bind_some, Option.pure_def, Option.some.injEq] at hm
            subst hm
            simp only [Op.toR, Option.bind_eq_bind] at htor
            cases hav : AV.ofAligned af with
            | none => simp [hav] at htor
            | some av =>
              simp only [hav, Option.bind_some, Option.pure_def, Option.some.injEq] at htor
              subst htor
              simp only [stepEffOp] at hstep
              cases hcs : constSlot? a with
              | none =>
                rw [hcs] at hstep; cases hstep
                right
                exact ⟨s₁.push { val := .cell av, strong := storage, key := none },
                  s₂.push { val := .cell av, strong := storage, key := none },
                  by simp [ROp.exec, ROp.stackReq], by simp [ROp.exec, ROp.stackReq],
                  ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk⟩, hc1, hc2, hreads⟩
              | some k =>
                rw [hcs] at hstep; cases hstep
                simp only [constSlot?, Option.bind_eq_bind] at hcs
                cases hca : constAV a with
                | none => simp [hca] at hcs
                | some kv =>
                  simp only [hca, Option.bind_some] at hcs
                  cases hku : kv.toU8 with
                  | none => simp [hku] at hcs
                  | some k' =>
                    simp only [hku, Option.bind_some] at hcs
                    split at hcs
                    · next hk9 =>
                      cases hcs
                      have heq := constAV_eval hca ha
                      rw [hav] at heq; cases heq
                      right
                      exact ⟨s₁.push { val := .cell av, strong := storage, key := none },
                        s₂.push { val := .cell av, strong := storage, key := none },
                        by simp [ROp.exec, ROp.stackReq], by simp [ROp.exec, ROp.stackReq],
                        ⟨⟨hk9, ⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, av, rfl, hku⟩, hstk⟩, hc1, hc2, hreads⟩
                    · cases hcs
      | pushNull storage =>
          simp only [stepEffOp] at hstep; cases hstep; cases hm; cases htor
          right
          exact ⟨s₁.push { val := .null, strong := storage, key := none },
            s₂.push { val := .null, strong := storage, key := none },
            by simp [ROp.exec, ROp.stackReq], by simp [ROp.exec, ROp.stackReq],
            ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk⟩, hc1, hc2, hreads⟩
      | pushState storage lit =>
          simp only [Op.mapM, Option.bind_eq_bind] at hm
          cases hl : lit.mapM (Expr.eval p env) with
          | none => simp [hl] at hm
          | some lf =>
            simp only [hl, Option.bind_some, Option.pure_def, Option.some.injEq] at hm
            subst hm
            simp only [Op.toR, Option.bind_eq_bind] at htor
            cases hsv : SV.ofLit lf with
            | none => simp [hsv] at htor
            | some sv =>
              simp only [hsv, Option.bind_some, Option.pure_def, Option.some.injEq] at htor
              subst htor
              simp only [stepEffOp] at hstep; cases hstep
              right
              exact ⟨s₁.push { val := sv, strong := storage, key := none },
                s₂.push { val := sv, strong := storage, key := none },
                by simp [ROp.exec, ROp.stackReq], by simp [ROp.exec, ROp.stackReq],
                ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk⟩, hc1, hc2, hreads⟩
      | addi imm_e =>
          simp only [stepEffOp, Option.map_eq_some_iff] at hstep
          obtain ⟨stk1, hpop, rfl, rfl⟩ := hstep
          cases stk with
          | nil => simp [popLocs] at hpop
          | cons k ks =>
            by_cases hk : k.isLoc
            · simp only [popLocs, hk, ite_true, Option.some.injEq] at hpop
              cases hpop
              cases hs1 : s₁.stack with
              | nil => simp [hs1] at hl1
              | cons e1 t1 =>
                cases hs2 : s₂.stack with
                | nil => simp [hs2] at hl2
                | cons e2 t2 =>
                  rw [hs1, hs2] at hstk
                  obtain ⟨hv, _, _, _⟩ := EntryRel.loc_eq hk hstk.1
                  simp only [Op.mapM, Option.bind_eq_bind] at hm
                  cases hev : Expr.eval p env imm_e with
                  | none => simp [hev] at hm
                  | some fv =>
                    simp only [hev, Option.bind_some, Option.pure_def, Option.some.injEq] at hm
                    subst hm
                    simp only [Op.toR, Option.bind_eq_bind] at htor
                    cases himm : immOf fv with
                    | none => simp [himm] at htor
                    | some imm =>
                      simp only [himm, Option.bind_some, Option.pure_def, Option.some.injEq] at htor
                      subst htor
                      have hreq1 : ¬(s₁.stack.length < (ROp.addi imm).stackReq) := by simp [hs1, ROp.stackReq]
                      have hreq2 : ¬(s₂.stack.length < (ROp.addi imm).stackReq) := by simp [hs2, ROp.stackReq]
                      cases hav : e1.val.asCell with
                      | none =>
                          left; simp [ROp.exec, hreq1, hreq2, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2,
                            ← hv, hav, Option.bind_eq_bind]
                      | some av =>
                        cases hu : av.toU64 with
                        | none =>
                            left; simp [ROp.exec, hreq1, hreq2, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2,
                              ← hv, hav, hu, Option.bind_eq_bind]
                        | some u =>
                          by_cases hlt : u + imm < 2 ^ 64
                          · right
                            refine ⟨{ s₁ with stack := { val := .cell (AV.ofU64 (u + imm)), strong := true, key := none } :: t1 },
                              { s₂ with stack := { val := .cell (AV.ofU64 (u + imm)), strong := true, key := none } :: t2 },
                              ?_, ?_, ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk.2⟩, hc1, hc2, hreads⟩
                            · simp [ROp.exec, ROp.stackReq, hreq1, VmState.popU64, VmState.popCell, VmState.pop, hs1,
                                hav, hu, hlt, VmState.pushNew, VmState.push, Option.bind_eq_bind]
                            · simp [ROp.exec, ROp.stackReq, hreq2, VmState.popU64, VmState.popCell, VmState.pop, hs2,
                                ← hv, hav, hu, hlt, VmState.pushNew, VmState.push, Option.bind_eq_bind]
                          · left
                            simp [ROp.exec, hreq1, hreq2, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2,
                              ← hv, hav, hu, hlt, Option.bind_eq_bind]
            · simp [popLocs, hk] at hpop
      | subi imm_e =>
          simp only [stepEffOp, Option.map_eq_some_iff] at hstep
          obtain ⟨stk1, hpop, rfl, rfl⟩ := hstep
          cases stk with
          | nil => simp [popLocs] at hpop
          | cons k ks =>
            by_cases hk : k.isLoc
            · simp only [popLocs, hk, ite_true, Option.some.injEq] at hpop
              cases hpop
              cases hs1 : s₁.stack with
              | nil => simp [hs1] at hl1
              | cons e1 t1 =>
                cases hs2 : s₂.stack with
                | nil => simp [hs2] at hl2
                | cons e2 t2 =>
                  rw [hs1, hs2] at hstk
                  obtain ⟨hv, _, _, _⟩ := EntryRel.loc_eq hk hstk.1
                  simp only [Op.mapM, Option.bind_eq_bind] at hm
                  cases hev : Expr.eval p env imm_e with
                  | none => simp [hev] at hm
                  | some fv =>
                    simp only [hev, Option.bind_some, Option.pure_def, Option.some.injEq] at hm
                    subst hm
                    simp only [Op.toR, Option.bind_eq_bind] at htor
                    cases himm : immOf fv with
                    | none => simp [himm] at htor
                    | some imm =>
                      simp only [himm, Option.bind_some, Option.pure_def, Option.some.injEq] at htor
                      subst htor
                      have hreq1 : ¬(s₁.stack.length < (ROp.subi imm).stackReq) := by simp [hs1, ROp.stackReq]
                      have hreq2 : ¬(s₂.stack.length < (ROp.subi imm).stackReq) := by simp [hs2, ROp.stackReq]
                      cases hav : e1.val.asCell with
                      | none =>
                          left; simp [ROp.exec, hreq1, hreq2, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2,
                            ← hv, hav, Option.bind_eq_bind]
                      | some av =>
                        cases hu : av.toU64 with
                        | none =>
                            left; simp [ROp.exec, hreq1, hreq2, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2,
                              ← hv, hav, hu, Option.bind_eq_bind]
                        | some u =>
                          by_cases hle : imm ≤ u
                          · right
                            refine ⟨{ s₁ with stack := { val := .cell (AV.ofU64 (u - imm)), strong := true, key := none } :: t1 },
                              { s₂ with stack := { val := .cell (AV.ofU64 (u - imm)), strong := true, key := none } :: t2 },
                              ?_, ?_, ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk.2⟩, hc1, hc2, hreads⟩
                            · simp [ROp.exec, ROp.stackReq, hreq1, VmState.popU64, VmState.popCell, VmState.pop, hs1,
                                hav, hu, hle, VmState.pushNew, VmState.push, Option.bind_eq_bind]
                            · simp [ROp.exec, ROp.stackReq, hreq2, VmState.popU64, VmState.popCell, VmState.pop, hs2,
                                ← hv, hav, hu, hle, VmState.pushNew, VmState.push, Option.bind_eq_bind]
                          · left
                            simp [ROp.exec, hreq1, hreq2, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2,
                              ← hv, hav, hu, hle, Option.bind_eq_bind]
            · simp [popLocs, hk] at hpop
      | neg =>
          simp only [stepEffOp, Option.map_eq_some_iff] at hstep
          obtain ⟨stk1, hpop, rfl, rfl⟩ := hstep
          cases stk with
          | nil => simp [popLocs] at hpop
          | cons k ks =>
            by_cases hk : k.isLoc
            · simp only [popLocs, hk, ite_true, Option.some.injEq] at hpop
              cases hpop
              cases hs1 : s₁.stack with
              | nil => simp [hs1] at hl1
              | cons e1 t1 =>
                cases hs2 : s₂.stack with
                | nil => simp [hs2] at hl2
                | cons e2 t2 =>
                  rw [hs1, hs2] at hstk
                  obtain ⟨hv, _, _, _⟩ := EntryRel.loc_eq hk hstk.1
                  cases hm; cases htor
                  have hreq1 : ¬(s₁.stack.length < ROp.neg.stackReq) := by simp [hs1, ROp.stackReq]
                  have hreq2 : ¬(s₂.stack.length < ROp.neg.stackReq) := by simp [hs2, ROp.stackReq]
                  cases hav : e1.val.asCell with
                  | none => left; simp [ROp.exec, hreq1, hreq2, VmState.popBool, VmState.popCell, VmState.pop, hs1, hs2, ← hv, hav, Option.bind_eq_bind]
                  | some av =>
                    cases hb : av.toBool with
                    | none => left; simp [ROp.exec, hreq1, hreq2, VmState.popBool, VmState.popCell, VmState.pop, hs1, hs2, ← hv, hav, hb, Option.bind_eq_bind]
                    | some b =>
                      right
                      refine ⟨{ s₁ with stack := { val := .cell (AV.ofBool (!b)), strong := true, key := none } :: t1 },
                        { s₂ with stack := { val := .cell (AV.ofBool (!b)), strong := true, key := none } :: t2 },
                        ?_, ?_, ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk.2⟩, hc1, hc2, hreads⟩
                      · simp [ROp.exec, ROp.stackReq, hreq1, VmState.popBool, VmState.popCell, VmState.pop, hs1, hav, hb, VmState.pushNew, VmState.push, Option.bind_eq_bind]
                      · simp [ROp.exec, ROp.stackReq, hreq2, VmState.popBool, VmState.popCell, VmState.pop, hs2, ← hv, hav, hb, VmState.pushNew, VmState.push, Option.bind_eq_bind]
            · simp [popLocs, hk] at hpop
      | type =>
          simp only [stepEffOp, Option.map_eq_some_iff] at hstep
          obtain ⟨stk1, hpop, rfl, rfl⟩ := hstep
          cases stk with
          | nil => simp [popLocs] at hpop
          | cons k ks =>
            by_cases hk : k.isLoc
            · simp only [popLocs, hk, ite_true, Option.some.injEq] at hpop
              cases hpop
              cases hs1 : s₁.stack with
              | nil => simp [hs1] at hl1
              | cons e1 t1 =>
                cases hs2 : s₂.stack with
                | nil => simp [hs2] at hl2
                | cons e2 t2 =>
                  rw [hs1, hs2] at hstk
                  obtain ⟨hv, _, _, _⟩ := EntryRel.loc_eq hk hstk.1
                  cases hm; cases htor
                  have hreq1 : ¬(s₁.stack.length < ROp.type.stackReq) := by simp [hs1, ROp.stackReq]
                  have hreq2 : ¬(s₂.stack.length < ROp.type.stackReq) := by simp [hs2, ROp.stackReq]
                  cases ht : typeTag e1.val with
                  | none => left; simp [ROp.exec, hreq1, hreq2, VmState.pop, hs1, hs2, ← hv, ht, Option.bind_eq_bind]
                  | some t =>
                    right
                    refine ⟨{ s₁ with stack := { val := .cell (AV.ofU8 t), strong := true, key := none } :: t1 },
                      { s₂ with stack := { val := .cell (AV.ofU8 t), strong := true, key := none } :: t2 },
                      ?_, ?_, ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk.2⟩, hc1, hc2, hreads⟩
                    · simp [ROp.exec, ROp.stackReq, hreq1, VmState.pop, hs1, ht, VmState.pushNew, VmState.push, Option.bind_eq_bind]
                    · simp [ROp.exec, ROp.stackReq, hreq2, VmState.pop, hs2, ← hv, ht, VmState.pushNew, VmState.push, Option.bind_eq_bind]
            · simp [popLocs, hk] at hpop
      | size =>
          simp only [stepEffOp, Option.map_eq_some_iff] at hstep
          obtain ⟨stk1, hpop, rfl, rfl⟩ := hstep
          cases stk with
          | nil => simp [popLocs] at hpop
          | cons k ks =>
            by_cases hk : k.isLoc
            · simp only [popLocs, hk, ite_true, Option.some.injEq] at hpop
              cases hpop
              cases hs1 : s₁.stack with
              | nil => simp [hs1] at hl1
              | cons e1 t1 =>
                cases hs2 : s₂.stack with
                | nil => simp [hs2] at hl2
                | cons e2 t2 =>
                  rw [hs1, hs2] at hstk
                  obtain ⟨hv, _, _, _⟩ := EntryRel.loc_eq hk hstk.1
                  cases hm; cases htor
                  have hreq1 : ¬(s₁.stack.length < ROp.size.stackReq) := by simp [hs1, ROp.stackReq]
                  have hreq2 : ¬(s₂.stack.length < ROp.size.stackReq) := by simp [hs2, ROp.stackReq]
                  cases hval : e1.val with
                  | null | cell _ =>
                      left; simp [ROp.exec, ROp.stackReq, hreq1, hreq2, VmState.pop, hs1, hs2, ← hv, hval, Option.bind_eq_bind]
                  | map m =>
                      right
                      refine ⟨{ s₁ with stack := { val := .cell (AV.ofU64 m.length), strong := true, key := none } :: t1 },
                        { s₂ with stack := { val := .cell (AV.ofU64 m.length), strong := true, key := none } :: t2 },
                        ?_, ?_, ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk.2⟩, hc1, hc2, hreads⟩
                      · simp [ROp.exec, ROp.stackReq, hreq1, VmState.pop, hs1, hval, VmState.pushNew, VmState.push, Option.bind_eq_bind]
                      · simp [ROp.exec, ROp.stackReq, hreq2, VmState.pop, hs2, ← hv, hval, VmState.pushNew, VmState.push, Option.bind_eq_bind]
                  | bmt h _ =>
                      right
                      refine ⟨{ s₁ with stack := { val := .cell (AV.ofU64 h), strong := true, key := none } :: t1 },
                        { s₂ with stack := { val := .cell (AV.ofU64 h), strong := true, key := none } :: t2 },
                        ?_, ?_, ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk.2⟩, hc1, hc2, hreads⟩
                      · simp [ROp.exec, ROp.stackReq, hreq1, VmState.pop, hs1, hval, VmState.pushNew, VmState.push, Option.bind_eq_bind]
                      · simp [ROp.exec, ROp.stackReq, hreq2, VmState.pop, hs2, ← hv, hval, VmState.pushNew, VmState.push, Option.bind_eq_bind]
                  | array es =>
                      right
                      refine ⟨{ s₁ with stack := { val := .cell (AV.ofU64 es.length), strong := true, key := none } :: t1 },
                        { s₂ with stack := { val := .cell (AV.ofU64 es.length), strong := true, key := none } :: t2 },
                        ?_, ?_, ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk.2⟩, hc1, hc2, hreads⟩
                      · simp [ROp.exec, ROp.stackReq, hreq1, VmState.pop, hs1, hval, VmState.pushNew, VmState.push, Option.bind_eq_bind]
                      · simp [ROp.exec, ROp.stackReq, hreq2, VmState.pop, hs2, ← hv, hval, VmState.pushNew, VmState.push, Option.bind_eq_bind]
            · simp [popLocs, hk] at hpop
      | add =>
          simp only [stepEffOp, Option.map_eq_some_iff] at hstep
          obtain ⟨stk1, hpop, rfl, rfl⟩ := hstep
          cases stk with
          | nil => simp [popLocs] at hpop
          | cons k1 ks1 =>
            cases ks1 with
            | nil => simp only [popLocs] at hpop; split at hpop <;> simp [popLocs] at hpop
            | cons k2 ks =>
              by_cases hk1 : k1.isLoc <;> by_cases hk2 : k2.isLoc
              · simp only [popLocs, hk1, hk2, ite_true, Option.some.injEq] at hpop
                cases hpop
                cases hs1 : s₁.stack with
                | nil => simp [hs1] at hl1
                | cons e11 t1' =>
                  cases t1' with
                  | nil => simp [hs1] at hl1
                  | cons e12 t1 =>
                    cases hs2 : s₂.stack with
                    | nil => simp [hs2] at hl2
                    | cons e21 t2' =>
                      cases t2' with
                      | nil => simp [hs2] at hl2
                      | cons e22 t2 =>
                        rw [hs1, hs2] at hstk
                        obtain ⟨hv1, _, _, _⟩ := EntryRel.loc_eq hk1 hstk.1
                        obtain ⟨hv2, _, _, _⟩ := EntryRel.loc_eq hk2 hstk.2.1
                        cases hm; cases htor
                        cases hav1 : e11.val.asCell with
                        | none => left; simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, hav1, Option.bind_eq_bind]
                        | some av1 =>
                          cases hu1 : av1.toU64 with
                          | none => left; simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, hav1, hu1, Option.bind_eq_bind]
                          | some u1 =>
                            cases hav2 : e12.val.asCell with
                            | none => left; simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, ← hv2, hav1, hu1, hav2, Option.bind_eq_bind]
                            | some av2 =>
                              cases hu2 : av2.toU64 with
                              | none => left; simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, ← hv2, hav1, hu1, hav2, hu2, Option.bind_eq_bind]
                              | some u2 =>
                                by_cases hlt : u1 + u2 < 2 ^ 64
                                · right
                                  refine ⟨{ s₁ with stack := { val := .cell (AV.ofU64 (u1 + u2)), strong := true, key := none } :: t1 },
                                    { s₂ with stack := { val := .cell (AV.ofU64 (u1 + u2)), strong := true, key := none } :: t2 },
                                    ?_, ?_, ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk.2.2⟩, hc1, hc2, hreads⟩
                                  · simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, VmState.pushNew, VmState.push, hs1, hav1, hu1, hav2, hu2, hlt, Option.bind_eq_bind]
                                  · simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, VmState.pushNew, VmState.push, hs2, ← hv1, ← hv2, hav1, hu1, hav2, hu2, hlt, Option.bind_eq_bind]
                                · left; simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, ← hv2, hav1, hu1, hav2, hu2, hlt, Option.bind_eq_bind]
              all_goals simp [popLocs, hk1, hk2] at hpop
      | sub =>
          simp only [stepEffOp, Option.map_eq_some_iff] at hstep
          obtain ⟨stk1, hpop, rfl, rfl⟩ := hstep
          cases stk with
          | nil => simp [popLocs] at hpop
          | cons k1 ks1 =>
            cases ks1 with
            | nil => simp only [popLocs] at hpop; split at hpop <;> simp [popLocs] at hpop
            | cons k2 ks =>
              by_cases hk1 : k1.isLoc <;> by_cases hk2 : k2.isLoc
              · simp only [popLocs, hk1, hk2, ite_true, Option.some.injEq] at hpop
                cases hpop
                cases hs1 : s₁.stack with
                | nil => simp [hs1] at hl1
                | cons e11 t1' =>
                  cases t1' with
                  | nil => simp [hs1] at hl1
                  | cons e12 t1 =>
                    cases hs2 : s₂.stack with
                    | nil => simp [hs2] at hl2
                    | cons e21 t2' =>
                      cases t2' with
                      | nil => simp [hs2] at hl2
                      | cons e22 t2 =>
                        rw [hs1, hs2] at hstk
                        obtain ⟨hv1, _, _, _⟩ := EntryRel.loc_eq hk1 hstk.1
                        obtain ⟨hv2, _, _, _⟩ := EntryRel.loc_eq hk2 hstk.2.1
                        cases hm; cases htor
                        cases hav1 : e11.val.asCell with
                        | none => left; simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, hav1, Option.bind_eq_bind]
                        | some av1 =>
                          cases hu1 : av1.toU64 with
                          | none => left; simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, hav1, hu1, Option.bind_eq_bind]
                          | some u1 =>
                            cases hav2 : e12.val.asCell with
                            | none => left; simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, ← hv2, hav1, hu1, hav2, Option.bind_eq_bind]
                            | some av2 =>
                              cases hu2 : av2.toU64 with
                              | none => left; simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, ← hv2, hav1, hu1, hav2, hu2, Option.bind_eq_bind]
                              | some u2 =>
                                by_cases hle : u1 ≤ u2
                                · right
                                  refine ⟨{ s₁ with stack := { val := .cell (AV.ofU64 (u2 - u1)), strong := true, key := none } :: t1 },
                                    { s₂ with stack := { val := .cell (AV.ofU64 (u2 - u1)), strong := true, key := none } :: t2 },
                                    ?_, ?_, ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk.2.2⟩, hc1, hc2, hreads⟩
                                  · simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, VmState.pushNew, VmState.push, hs1, hav1, hu1, hav2, hu2, hle, Option.bind_eq_bind]
                                  · simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, VmState.pushNew, VmState.push, hs2, ← hv1, ← hv2, hav1, hu1, hav2, hu2, hle, Option.bind_eq_bind]
                                · left; simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, ← hv2, hav1, hu1, hav2, hu2, hle, Option.bind_eq_bind]
              all_goals simp [popLocs, hk1, hk2] at hpop
      | lt =>
          simp only [stepEffOp, Option.map_eq_some_iff] at hstep
          obtain ⟨stk1, hpop, rfl, rfl⟩ := hstep
          cases stk with
          | nil => simp [popLocs] at hpop
          | cons k1 ks1 =>
            cases ks1 with
            | nil => simp only [popLocs] at hpop; split at hpop <;> simp [popLocs] at hpop
            | cons k2 ks =>
              by_cases hk1 : k1.isLoc <;> by_cases hk2 : k2.isLoc
              · simp only [popLocs, hk1, hk2, ite_true, Option.some.injEq] at hpop
                cases hpop
                cases hs1 : s₁.stack with
                | nil => simp [hs1] at hl1
                | cons e11 t1' =>
                  cases t1' with
                  | nil => simp [hs1] at hl1
                  | cons e12 t1 =>
                    cases hs2 : s₂.stack with
                    | nil => simp [hs2] at hl2
                    | cons e21 t2' =>
                      cases t2' with
                      | nil => simp [hs2] at hl2
                      | cons e22 t2 =>
                        rw [hs1, hs2] at hstk
                        obtain ⟨hv1, _, _, _⟩ := EntryRel.loc_eq hk1 hstk.1
                        obtain ⟨hv2, _, _, _⟩ := EntryRel.loc_eq hk2 hstk.2.1
                        cases hm; cases htor
                        cases hav1 : e11.val.asCell with
                        | none => left; simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, hav1, Option.bind_eq_bind]
                        | some av1 =>
                          cases hu1 : av1.toU64 with
                          | none => left; simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, hav1, hu1, Option.bind_eq_bind]
                          | some u1 =>
                            cases hav2 : e12.val.asCell with
                            | none => left; simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, ← hv2, hav1, hu1, hav2, Option.bind_eq_bind]
                            | some av2 =>
                              cases hu2 : av2.toU64 with
                              | none => left; simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, ← hv2, hav1, hu1, hav2, hu2, Option.bind_eq_bind]
                              | some u2 =>
                                  right
                                  refine ⟨{ s₁ with stack := { val := .cell (AV.ofBool (decide (u2 < u1))), strong := true, key := none } :: t1 },
                                    { s₂ with stack := { val := .cell (AV.ofBool (decide (u2 < u1))), strong := true, key := none } :: t2 },
                                    ?_, ?_, ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk.2.2⟩, hc1, hc2, hreads⟩
                                  · simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, VmState.pushNew, VmState.push, hs1, hav1, hu1, hav2, hu2, Option.bind_eq_bind]
                                  · simp [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, VmState.pushNew, VmState.push, hs2, ← hv1, ← hv2, hav1, hu1, hav2, hu2, Option.bind_eq_bind]
              all_goals simp [popLocs, hk1, hk2] at hpop
      | eq =>
          simp only [stepEffOp, Option.map_eq_some_iff] at hstep
          obtain ⟨stk1, hpop, rfl, rfl⟩ := hstep
          cases stk with
          | nil => simp [popLocs] at hpop
          | cons k1 ks1 =>
            cases ks1 with
            | nil => simp only [popLocs] at hpop; split at hpop <;> simp [popLocs] at hpop
            | cons k2 ks =>
              by_cases hk1 : k1.isLoc <;> by_cases hk2 : k2.isLoc
              · simp only [popLocs, hk1, hk2, ite_true, Option.some.injEq] at hpop
                cases hpop
                cases hs1 : s₁.stack with
                | nil => simp [hs1] at hl1
                | cons e11 t1' =>
                  cases t1' with
                  | nil => simp [hs1] at hl1
                  | cons e12 t1 =>
                    cases hs2 : s₂.stack with
                    | nil => simp [hs2] at hl2
                    | cons e21 t2' =>
                      cases t2' with
                      | nil => simp [hs2] at hl2
                      | cons e22 t2 =>
                        rw [hs1, hs2] at hstk
                        obtain ⟨hv1, _, _, _⟩ := EntryRel.loc_eq hk1 hstk.1
                        obtain ⟨hv2, _, _, _⟩ := EntryRel.loc_eq hk2 hstk.2.1
                        cases hm; cases htor
                        cases ha : e11.val.asCell with
                        | none => left; simp [ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, ha, Option.bind_eq_bind]
                        | some a =>
                          cases hb : e12.val.asCell with
                          | none => left; simp [ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, ← hv2, ha, hb, Option.bind_eq_bind]
                          | some b =>
                            cases hsa : decide (a.size ≤ 64) <;> cases hsb : decide (b.size ≤ 64)
                            · left; simp [ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, ← hv2, ha, hb, hsa, hsb, Option.bind_eq_bind]
                            · right
                              refine ⟨{ s₁ with stack := { val := .cell (AV.ofBool false), strong := true, key := none } :: t1 },
                                { s₂ with stack := { val := .cell (AV.ofBool false), strong := true, key := none } :: t2 },
                                ?_, ?_, ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk.2.2⟩, hc1, hc2, hreads⟩
                              · simp [ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, hs1, ha, hb, hsa, hsb, VmState.pushNew, VmState.push, Option.bind_eq_bind]
                              · simp [ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, hs2, ← hv1, ← hv2, ha, hb, hsa, hsb, VmState.pushNew, VmState.push, Option.bind_eq_bind]
                            · right
                              refine ⟨{ s₁ with stack := { val := .cell (AV.ofBool false), strong := true, key := none } :: t1 },
                                { s₂ with stack := { val := .cell (AV.ofBool false), strong := true, key := none } :: t2 },
                                ?_, ?_, ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk.2.2⟩, hc1, hc2, hreads⟩
                              · simp [ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, hs1, ha, hb, hsa, hsb, VmState.pushNew, VmState.push, Option.bind_eq_bind]
                              · simp [ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, hs2, ← hv1, ← hv2, ha, hb, hsa, hsb, VmState.pushNew, VmState.push, Option.bind_eq_bind]
                            · right
                              refine ⟨{ s₁ with stack := { val := .cell (AV.ofBool (decide (a = b))), strong := true, key := none } :: t1 },
                                { s₂ with stack := { val := .cell (AV.ofBool (decide (a = b))), strong := true, key := none } :: t2 },
                                ?_, ?_, ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk.2.2⟩, hc1, hc2, hreads⟩
                              · simp [ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, hs1, ha, hb, hsa, hsb, VmState.pushNew, VmState.push, Option.bind_eq_bind]
                              · simp [ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, hs2, ← hv1, ← hv2, ha, hb, hsa, hsb, VmState.pushNew, VmState.push, Option.bind_eq_bind]
              all_goals simp [popLocs, hk1, hk2] at hpop
      | and =>
          simp only [stepEffOp, Option.map_eq_some_iff] at hstep
          obtain ⟨stk1, hpop, rfl, rfl⟩ := hstep
          cases stk with
          | nil => simp [popLocs] at hpop
          | cons k1 ks1 =>
            cases ks1 with
            | nil => simp only [popLocs] at hpop; split at hpop <;> simp [popLocs] at hpop
            | cons k2 ks =>
              by_cases hk1 : k1.isLoc <;> by_cases hk2 : k2.isLoc
              · simp only [popLocs, hk1, hk2, ite_true, Option.some.injEq] at hpop
                cases hpop
                cases hs1 : s₁.stack with
                | nil => simp [hs1] at hl1
                | cons e11 t1' =>
                  cases t1' with
                  | nil => simp [hs1] at hl1
                  | cons e12 t1 =>
                    cases hs2 : s₂.stack with
                    | nil => simp [hs2] at hl2
                    | cons e21 t2' =>
                      cases t2' with
                      | nil => simp [hs2] at hl2
                      | cons e22 t2 =>
                        rw [hs1, hs2] at hstk
                        obtain ⟨hv1, _, _, _⟩ := EntryRel.loc_eq hk1 hstk.1
                        obtain ⟨hv2, _, _, _⟩ := EntryRel.loc_eq hk2 hstk.2.1
                        cases hm; cases htor
                        cases hav1 : e11.val.asCell with
                        | none =>
                            left; simp [ROp.exec, ROp.stackReq, VmState.popBool, VmState.popCell, VmState.pop,
                              hs1, hs2, ← hv1, hav1, Option.bind_eq_bind]
                        | some av1 =>
                          cases hb1 : av1.toBool with
                          | none =>
                              left; simp [ROp.exec, ROp.stackReq, VmState.popBool, VmState.popCell, VmState.pop,
                                hs1, hs2, ← hv1, hav1, hb1, Option.bind_eq_bind]
                          | some b1 =>
                            cases hav2 : e12.val.asCell with
                            | none =>
                                left; simp [ROp.exec, ROp.stackReq, VmState.popBool, VmState.popCell, VmState.pop,
                                  hs1, hs2, ← hv1, ← hv2, hav1, hb1, hav2, Option.bind_eq_bind]
                            | some av2 =>
                              cases hb2 : av2.toBool with
                              | none =>
                                  left; simp [ROp.exec, ROp.stackReq, VmState.popBool, VmState.popCell, VmState.pop,
                                    hs1, hs2, ← hv1, ← hv2, hav1, hb1, hav2, hb2, Option.bind_eq_bind]
                              | some b2 =>
                                  right
                                  refine ⟨{ s₁ with stack := { val := .cell (AV.ofBool (b1 && b2)), strong := true, key := none } :: t1 },
                                    { s₂ with stack := { val := .cell (AV.ofBool (b1 && b2)), strong := true, key := none } :: t2 },
                                    ?_, ?_, ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk.2.2⟩, hc1, hc2, hreads⟩
                                  · simp [ROp.exec, ROp.stackReq, VmState.popBool, VmState.popCell, VmState.pop, VmState.pushNew, VmState.push, hs1, hav1, hb1, hav2, hb2, Option.bind_eq_bind]
                                  · simp [ROp.exec, ROp.stackReq, VmState.popBool, VmState.popCell, VmState.pop, VmState.pushNew, VmState.push, hs2, ← hv1, ← hv2, hav1, hb1, hav2, hb2, Option.bind_eq_bind]
              all_goals simp [popLocs, hk1, hk2] at hpop
      | or =>
          simp only [stepEffOp, Option.map_eq_some_iff] at hstep
          obtain ⟨stk1, hpop, rfl, rfl⟩ := hstep
          cases stk with
          | nil => simp [popLocs] at hpop
          | cons k1 ks1 =>
            cases ks1 with
            | nil => simp only [popLocs] at hpop; split at hpop <;> simp [popLocs] at hpop
            | cons k2 ks =>
              by_cases hk1 : k1.isLoc <;> by_cases hk2 : k2.isLoc
              · simp only [popLocs, hk1, hk2, ite_true, Option.some.injEq] at hpop
                cases hpop
                cases hs1 : s₁.stack with
                | nil => simp [hs1] at hl1
                | cons e11 t1' =>
                  cases t1' with
                  | nil => simp [hs1] at hl1
                  | cons e12 t1 =>
                    cases hs2 : s₂.stack with
                    | nil => simp [hs2] at hl2
                    | cons e21 t2' =>
                      cases t2' with
                      | nil => simp [hs2] at hl2
                      | cons e22 t2 =>
                        rw [hs1, hs2] at hstk
                        obtain ⟨hv1, _, _, _⟩ := EntryRel.loc_eq hk1 hstk.1
                        obtain ⟨hv2, _, _, _⟩ := EntryRel.loc_eq hk2 hstk.2.1
                        cases hm; cases htor
                        cases hav1 : e11.val.asCell with
                        | none =>
                            left; simp [ROp.exec, ROp.stackReq, VmState.popBool, VmState.popCell, VmState.pop,
                              hs1, hs2, ← hv1, hav1, Option.bind_eq_bind]
                        | some av1 =>
                          cases hb1 : av1.toBool with
                          | none =>
                              left; simp [ROp.exec, ROp.stackReq, VmState.popBool, VmState.popCell, VmState.pop,
                                hs1, hs2, ← hv1, hav1, hb1, Option.bind_eq_bind]
                          | some b1 =>
                            cases hav2 : e12.val.asCell with
                            | none =>
                                left; simp [ROp.exec, ROp.stackReq, VmState.popBool, VmState.popCell, VmState.pop,
                                  hs1, hs2, ← hv1, ← hv2, hav1, hb1, hav2, Option.bind_eq_bind]
                            | some av2 =>
                              cases hb2 : av2.toBool with
                              | none =>
                                  left; simp [ROp.exec, ROp.stackReq, VmState.popBool, VmState.popCell, VmState.pop,
                                    hs1, hs2, ← hv1, ← hv2, hav1, hb1, hav2, hb2, Option.bind_eq_bind]
                              | some b2 =>
                                  right
                                  refine ⟨{ s₁ with stack := { val := .cell (AV.ofBool (b1 || b2)), strong := true, key := none } :: t1 },
                                    { s₂ with stack := { val := .cell (AV.ofBool (b1 || b2)), strong := true, key := none } :: t2 },
                                    ?_, ?_, ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk.2.2⟩, hc1, hc2, hreads⟩
                                  · simp [ROp.exec, ROp.stackReq, VmState.popBool, VmState.popCell, VmState.pop, VmState.pushNew, VmState.push, hs1, hav1, hb1, hav2, hb2, Option.bind_eq_bind]
                                  · simp [ROp.exec, ROp.stackReq, VmState.popBool, VmState.popCell, VmState.pop, VmState.pushNew, VmState.push, hs2, ← hv1, ← hv2, hav1, hb1, hav2, hb2, Option.bind_eq_bind]
              all_goals simp [popLocs, hk1, hk2] at hpop
      | member =>
          simp only [stepEffOp, Option.map_eq_some_iff] at hstep
          obtain ⟨stk1, hpop, rfl, rfl⟩ := hstep
          cases stk with
          | nil => simp [popLocs] at hpop
          | cons k1 ks1 =>
            cases ks1 with
            | nil => simp only [popLocs] at hpop; split at hpop <;> simp [popLocs] at hpop
            | cons k2 ks =>
              by_cases hk1 : k1.isLoc <;> by_cases hk2 : k2.isLoc
              · simp only [popLocs, hk1, hk2, ite_true, Option.some.injEq] at hpop
                cases hpop
                cases hs1 : s₁.stack with
                | nil => simp [hs1] at hl1
                | cons e11 t1' =>
                  cases t1' with
                  | nil => simp [hs1] at hl1
                  | cons e12 t1 =>
                    cases hs2 : s₂.stack with
                    | nil => simp [hs2] at hl2
                    | cons e21 t2' =>
                      cases t2' with
                      | nil => simp [hs2] at hl2
                      | cons e22 t2 =>
                        rw [hs1, hs2] at hstk
                        obtain ⟨hv1, _, _, _⟩ := EntryRel.loc_eq hk1 hstk.1
                        obtain ⟨hv2, _, _, _⟩ := EntryRel.loc_eq hk2 hstk.2.1
                        cases hm; cases htor
                        cases hav : e11.val.asCell with
                        | none =>
                            left; simp [ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, hav,
                              Option.bind_eq_bind]
                        | some k =>
                            cases hval : e12.val with
                            | cell _ | array _ | bmt _ _ | null =>
                                left; simp [ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, hav,
                                  ← hv2, hval, Option.bind_eq_bind]
                            | map m =>
                                right
                                refine ⟨{ s₁ with stack := { val := .cell (AV.ofBool (assocGet k m).isSome), strong := true, key := none } :: t1 },
                                  { s₂ with stack := { val := .cell (AV.ofBool (assocGet k m).isSome), strong := true, key := none } :: t2 },
                                  ?_, ?_, ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk.2.2⟩, hc1, hc2, hreads⟩
                                · simp [ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, VmState.pushNew,
                                    VmState.push, hs1, hav, hval, Option.bind_eq_bind]
                                · simp [ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, VmState.pushNew,
                                    VmState.push, hs2, ← hv1, hav, ← hv2, hval, Option.bind_eq_bind]
              all_goals simp [popLocs, hk1, hk2] at hpop
      | concat bound | concatCached bound =>
          all_goals
            simp only [stepEffOp, Option.map_eq_some_iff] at hstep
            obtain ⟨stk1, hpop, rfl, rfl⟩ := hstep
            cases stk with
            | nil => simp [popLocs] at hpop
            | cons k1 ks1 =>
              cases ks1 with
              | nil => simp only [popLocs] at hpop; split at hpop <;> simp [popLocs] at hpop
              | cons k2 ks =>
                by_cases hk1 : k1.isLoc <;> by_cases hk2 : k2.isLoc
                · simp only [popLocs, hk1, hk2, ite_true, Option.some.injEq] at hpop
                  cases hpop
                  cases hs1 : s₁.stack with
                  | nil => simp [hs1] at hl1
                  | cons e11 t1' =>
                    cases t1' with
                    | nil => simp [hs1] at hl1
                    | cons e12 t1 =>
                      cases hs2 : s₂.stack with
                      | nil => simp [hs2] at hl2
                      | cons e21 t2' =>
                        cases t2' with
                        | nil => simp [hs2] at hl2
                        | cons e22 t2 =>
                          rw [hs1, hs2] at hstk
                          obtain ⟨hv1, _, _, _⟩ := EntryRel.loc_eq hk1 hstk.1
                          obtain ⟨hv2, _, _, _⟩ := EntryRel.loc_eq hk2 hstk.2.1
                          cases hm; cases htor
                          have hreq1 : ∀ b, ¬(s₁.stack.length < (ROp.concat b bound).stackReq) := fun _ => by simp [hs1, ROp.stackReq]
                          have hreq2 : ∀ b, ¬(s₂.stack.length < (ROp.concat b bound).stackReq) := fun _ => by simp [hs2, ROp.stackReq]
                          by_cases hb : bound > cellBound
                          · left; simp [ROp.exec, hreq1 _, hreq2 _, hb]
                          · cases ha : e11.val.asCell with
                            | none => left; simp [ROp.exec, hreq1 _, hreq2 _, hb, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, ha, Option.bind_eq_bind]
                            | some a =>
                              cases hb2 : e12.val.asCell with
                              | none => left; simp [ROp.exec, hreq1 _, hreq2 _, hb, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, ← hv2, ha, hb2, Option.bind_eq_bind]
                              | some b =>
                                by_cases hsz : a.size + b.size ≤ bound
                                · right
                                  refine ⟨{ s₁ with stack := { val := .cell ⟨b.align ++ a.align, b.atoms ++ a.atoms⟩, strong := true, key := none } :: t1 },
                                    { s₂ with stack := { val := .cell ⟨b.align ++ a.align, b.atoms ++ a.atoms⟩, strong := true, key := none } :: t2 },
                                    ?_, ?_, ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, hstk.2.2⟩, hc1, hc2, hreads⟩
                                  · simp [ROp.exec, ROp.stackReq, hreq1 _, hb, VmState.popCell, VmState.pop, hs1, ha, hb2, hsz, VmState.pushNew, VmState.push, Option.bind_eq_bind]
                                  · simp [ROp.exec, ROp.stackReq, hreq2 _, hb, VmState.popCell, VmState.pop, hs2, ← hv1, ← hv2, ha, hb2, hsz, VmState.pushNew, VmState.push, Option.bind_eq_bind]
                                · left; simp [ROp.exec, hreq1 _, hreq2 _, hb, VmState.popCell, VmState.pop, hs1, hs2, ← hv1, ← hv2, ha, hb2, hsz, Option.bind_eq_bind]
                all_goals simp [popLocs, hk1, hk2] at hpop
      | idx c pp path =>
          cases pp with
          | true =>
              cases stk with
              | nil => simp [stepEffOp] at hstep
              | cons k ks =>
                cases k <;> simp only [stepEffOp] at hstep
                all_goals try cases hstep
                cases path with
                | nil => cases hstep
                | cons slotExpr pathRest =>
                  cases pathRest with
                  | cons _ _ => cases hstep
                  | nil =>
                    simp only [stepEffOp] at hstep
                    cases hcs : constSlot? slotExpr with
                    | none => rw [hcs] at hstep; cases hstep
                    | some slot =>
                      rw [hcs] at hstep; cases hstep
                      have hslS : slot ∈ S := hsub slot (List.mem_cons_self ..)
                      simp only [constSlot?, Option.bind_eq_bind] at hcs
                      cases hca : constAV slotExpr with
                      | none => simp [hca] at hcs
                      | some kv0 =>
                        simp only [hca, Option.bind_some] at hcs
                        cases hku : kv0.toU8 with
                        | none => simp [hku] at hcs
                        | some slot' =>
                          simp only [hku, Option.bind_some] at hcs
                          split at hcs
                          · next hs9 =>
                            cases hcs
                            simp only [Op.mapM, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
                              Option.pure_def] at hm
                            cases hsl_ev : slotExpr.mapM (Expr.eval p env) with
                            | none => simp [hsl_ev] at hm
                            | some sf =>
                              simp only [hsl_ev, Option.bind_some, Option.some.injEq] at hm
                              subst hm
                              simp only [Op.toR, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
                                Option.pure_def] at htor
                              cases hav : AV.ofAligned sf with
                              | none => simp [hav] at htor
                              | some kv =>
                                simp only [hav, Option.bind_some, Option.some.injEq] at htor
                                subst htor
                                have hkveq := constAV_eval hca hsl_ev
                                rw [hav, Option.some.injEq] at hkveq
                                have hku' : kv.toU8 = some slot := by rw [hkveq]; exact hku
                                cases hs1 : s₁.stack with
                                | nil => rw [hs1] at hstk; exact False.elim hstk
                                | cons e1 t1 =>
                                  cases hs2 : s₂.stack with
                                  | nil => rw [hs1, hs2] at hstk; exact False.elim hstk
                                  | cons e2 t2 =>
                                    rw [hs1, hs2] at hstk
                                    obtain ⟨hs_s1, hs_s2, hck1, hck2, a1, a2, ha1, ha2, hal1, hal2, hagree, hpres⟩ := hstk.1
                                    have hlt1 : slot < a1.length := by omega
                                    have hlt2 : slot < a2.length := by omega
                                    have hchild : a1[slot]? = a2[slot]? := hagree slot hslS
                                    cases hget1 : a1[slot]? with
                                    | none =>
                                        have hle : a1.length ≤ slot := List.getElem?_eq_none_iff.mp hget1
                                        exfalso; omega
                                    | some child =>
                                      have hget2 : a2[slot]? = some child := by rw [← hchild, hget1]
                                      have hv1 := cache_visit_effKey hc1 (hck1.push kv)
                                      have hv2 := cache_visit_effKey hc2 (hck2.push kv)
                                      have hs1c : ({ s₁ with cache := s₁.cache } : VmState) = s₁ := by cases s₁; rfl
                                      have hs2c : ({ s₂ with cache := s₂.cache } : VmState) = s₂ := by cases s₂; rfl
                                      have hs1_eq : ({ stack := s₁.stack, cache := s₁.cache, reads := s₁.reads, ckpts := s₁.ckpts } : VmState) = s₁ := by
                                        cases s₁; rfl
                                      have hs2_eq : ({ stack := s₂.stack, cache := s₂.cache, reads := s₂.reads, ckpts := s₂.ckpts } : VmState) = s₂ := by
                                        cases s₂; rfl
                                      have hreq1 : ¬(s₁.stack.length < (ROp.idx c true [Key.value kv]).stackReq) := by
                                        simp [ROp.stackReq, hs1]
                                      have hreq2 : ¬(s₂.stack.length < (ROp.idx c true [Key.value kv]).stackReq) := by
                                        simp [ROp.stackReq, hs2]
                                      have hpop1 : s₁.pop = some (e1, { s₁ with stack := t1 }) := by
                                        cases s₁; simp at hs1; subst hs1; rfl
                                      have hpop2 : s₂.pop = some (e2, { s₂ with stack := t2 }) := by
                                        cases s₂; simp at hs2; subst hs2; rfl
                                      have hkcell : (({ val := .cell kv, strong := false, key := none } : Entry).val.asCell) = some kv := rfl
                                      have hr1 : (ROp.idx c true [Key.value kv]).exec H s₁ =
                                          some ({ s₁ with
                                            stack := { val := child, strong := e1.strong, key := e1.key.push kv } ::
                                              { val := .cell kv, strong := false, key := none } :: e1 :: t1 }, 0) := by
                                        simp only [ROp.exec, hreq1, List.filter, List.length_nil, List.drop_zero,
                                          List.take_zero, List.foldl, List.nil_append, ite_false, Option.bind_eq_bind]
                                        rw [hs1_eq, hpop1]
                                        simp only [Option.bind_some, idxWalk, ite_true, VmState.push, hkcell,
                                          Option.bind_eq_bind]
                                        simp only [Option.bind_some, idxOne, hv1, ha1, hku', hget1, Option.bind_eq_bind,
                                          Option.pure_def, Bool.not_true, Bool.and_false, Bool.false_eq_true, hs1c, ite_false]
                                      have hr2 : (ROp.idx c true [Key.value kv]).exec H s₂ =
                                          some ({ s₂ with
                                            stack := { val := child, strong := e2.strong, key := e2.key.push kv } ::
                                              { val := .cell kv, strong := false, key := none } :: e2 :: t2 }, 0) := by
                                        simp only [ROp.exec, hreq2, List.filter, List.length_nil, List.drop_zero,
                                          List.take_zero, List.foldl, List.nil_append, ite_false, Option.bind_eq_bind]
                                        rw [hs2_eq, hpop2]
                                        simp only [Option.bind_some, idxWalk, ite_true, VmState.push, hkcell,
                                          Option.bind_eq_bind]
                                        simp only [Option.bind_some, idxOne, hv2, ha2, hku', hget2, Option.bind_eq_bind,
                                          Option.pure_def, Bool.not_true, Bool.and_false, Bool.false_eq_true, hs2c, ite_false]
                                      right
                                      refine ⟨{ s₁ with
                                        stack := { val := child, strong := e1.strong, key := e1.key.push kv } ::
                                          { val := .cell kv, strong := false, key := none } :: e1 :: t1 },
                                        { s₂ with
                                          stack := { val := child, strong := e2.strong, key := e2.key.push kv } ::
                                            { val := .cell kv, strong := false, key := none } :: e2 :: t2 },
                                        hr1, hr2, ?_, hc1, hc2, hreads⟩
                                      exact ⟨⟨rfl, by simp [hs_s1, hs_s2], hck1.push kv, hck2.push kv⟩,
                                        ⟨hs9, ⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, kv, rfl, hku'⟩, hstk.1, hstk.2⟩
                          · cases hcs
          | false =>
              cases stk with
              | nil => simp [stepEffOp] at hstep
              | cons k ks =>
                simp only [stepEffOp] at hstep
                split at hstep
                · next hlocp =>
                  cases hstep
                  simp only [Bool.and_eq_true] at hlocp
                  simp only [Op.mapM, Option.bind_eq_bind] at hm
                  cases hpf : path.mapM (fun a => a.mapM (Expr.eval p env)) with
                  | none => simp [hpf] at hm
                  | some pf =>
                    simp only [hpf, Option.bind_some, Option.pure_def, Option.some.injEq] at hm
                    subst hm
                    simp only [Op.toR, Option.bind_eq_bind] at htor
                    cases hkvs : pf.mapM AV.ofAligned with
                    | none => simp [hkvs] at htor
                    | some kvs =>
                      simp only [hkvs, Option.bind_some, Option.pure_def, Option.some.injEq] at htor
                      subst htor
                      cases hs1 : s₁.stack with
                      | nil => rw [hs1] at hstk; exact False.elim hstk
                      | cons e1 t1 =>
                        cases hs2 : s₂.stack with
                        | nil => rw [hs1, hs2] at hstk; exact False.elim hstk
                        | cons e2 t2 =>
                          rw [hs1, hs2] at hstk
                          have hek := EntryRel.loc_eq hlocp.1 hstk.1
                          have hnflt' (f : Key → Bool) (hf : ∀ v, f (.value v) = false) :
                              (kvs.map Key.value).filter f = [] :=
                            List.filter_eq_nil_iff.mpr (by intro a ha; rcases List.mem_map.mp ha with ⟨v, _, rfl⟩; simp [hf v])
                          have hreq1 : ¬((e1 :: t1).length < (ROp.idx c false (kvs.map Key.value)).stackReq) := by
                            simp only [ROp.stackReq]; rw [hnflt' _ (fun _ => rfl)]; simp
                          have hreq2 : ¬((e2 :: t2).length < (ROp.idx c false (kvs.map Key.value)).stackReq) := by
                            simp only [ROp.stackReq]; rw [hnflt' _ (fun _ => rfl)]; simp
                          have hs1_eq : ({ stack := e1 :: t1, cache := s₁.cache, reads := s₁.reads, ckpts := s₁.ckpts } : VmState) = s₁ := by
                            cases s₁; simp at hs1; subst hs1; rfl
                          have hs2_eq : ({ stack := e2 :: t2, cache := s₂.cache, reads := s₂.reads, ckpts := s₂.ckpts } : VmState) = s₂ := by
                            cases s₂; simp at hs2; subst hs2; rfl
                          have hpop1 : s₁.pop = some (e1, { s₁ with stack := t1 }) := by
                            cases s₁; simp at hs1; subst hs1; rfl
                          have hpop2 : s₂.pop = some (e2, { s₂ with stack := t2 }) := by
                            cases s₂; simp at hs2; subst hs2; rfl
                          have hkeys : KeysRel
                              (kvs.map fun v => ({ val := .cell v, strong := false, key := none } : Entry))
                              (kvs.map fun v => ({ val := .cell v, strong := false, key := none } : Entry)) :=
                            KeysRel.refl_of _ (fun e he => by rcases List.mem_map.mp he with ⟨_, _, rfl⟩; exact ⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩)
                          have hfld (f : List Entry × List Entry → Key → List Entry × List Entry)
                              (hf : ∀ acc v, f acc (.value v) =
                                (acc.1 ++ [{ val := .cell v, strong := false, key := none }], acc.2)) :
                              ∀ (xs : List AV) (acc st : List Entry),
                                (List.foldl f (acc, st) (xs.map Key.value)).1 =
                                  acc ++ xs.map fun v => ({ val := .cell v, strong := false, key := none } : Entry) := by
                            intro xs; induction xs with
                            | nil => intros; simp
                            | cons x xs ih =>
                                intros; simp only [List.map_cons, List.foldl_cons, hf, ih,
                                  List.append_assoc, List.cons_append, List.nil_append]
                          have hrel_t : StateRel S l₁ l₂ es₁ es₂ ks { s₁ with stack := t1 } { s₂ with stack := t2 } :=
                            ⟨hstk.2, hc1, hc2, hreads⟩
                          rcases idxWalk_loc c (kvs.map fun v => { val := .cell v, strong := false, key := none })
                              (kvs.map fun v => { val := .cell v, strong := false, key := none })
                              { s₁ with stack := t1 } { s₂ with stack := t2 }
                              e1 e2 hkeys hek hrel_t with ⟨hn1, hn2⟩ | ⟨res₁, res₂, hresk, hs_1, hs_2⟩
                          · left
                            constructor
                            · simp only [ROp.exec, hs1, hreq1, ite_false]
                              rw [hnflt' _ (fun _ => rfl)]
                              simp only [List.length_nil, List.drop_zero, List.take_zero, Option.bind_eq_bind]
                              rw [hs1_eq, hpop1, hfld _ (fun _ _ => rfl)]
                              simp only [List.nil_append, Option.bind_some, hn1]; rfl
                            · simp only [ROp.exec, hs2, hreq2, ite_false]
                              rw [hnflt' _ (fun _ => rfl)]
                              simp only [List.length_nil, List.drop_zero, List.take_zero, Option.bind_eq_bind]
                              rw [hs2_eq, hpop2, hfld _ (fun _ _ => rfl)]
                              simp only [List.nil_append, Option.bind_some, hn2]; rfl
                          · right
                            refine ⟨{ s₁ with stack := res₁ :: t1 }, { s₂ with stack := res₂ :: t2 }, ?_, ?_,
                              ⟨hresk, hstk.2⟩, hc1, hc2, hreads⟩
                            · simp only [ROp.exec, hs1, hreq1, ite_false]
                              rw [hnflt' _ (fun _ => rfl)]
                              simp only [List.length_nil, List.drop_zero, List.take_zero, Option.bind_eq_bind]
                              rw [hs1_eq, hpop1, hfld _ (fun _ _ => rfl)]
                              simp only [List.nil_append, Option.bind_some, hs_1, Option.pure_def]
                            · simp only [ROp.exec, hs2, hreq2, ite_false]
                              rw [hnflt' _ (fun _ => rfl)]
                              simp only [List.length_nil, List.drop_zero, List.take_zero, Option.bind_eq_bind]
                              rw [hs2_eq, hpop2, hfld _ (fun _ _ => rfl)]
                              simp only [List.nil_append, Option.bind_some, hs_2, Option.pure_def]
                · cases hstep
      | idxStack pre =>
          cases pre with
          | cons _ _ => simp [stepEffOp] at hstep
          | nil =>
            cases stk with
            | nil => simp [stepEffOp] at hstep
            | cons k1 ks1 =>
              cases ks1 with
              | nil => simp [stepEffOp] at hstep
              | cons k2 ks =>
                simp only [stepEffOp] at hstep
                split at hstep
                · next hk =>
                  cases hstep
                  simp only [Bool.and_eq_true] at hk
                  cases hm; cases htor
                  cases hs1 : s₁.stack with
                  | nil => simp [hs1] at hl1
                  | cons e11 t1' =>
                    cases t1' with
                    | nil => simp [hs1] at hl1
                    | cons e12 t1 =>
                      cases hs2 : s₂.stack with
                      | nil => simp [hs2] at hl2
                      | cons e21 t2' =>
                        cases t2' with
                        | nil => simp [hs2] at hl2
                        | cons e22 t2 =>
                          rw [hs1, hs2] at hstk
                          have hek1 := EntryRel.loc_eq hk.1 hstk.1
                          have hek2 := EntryRel.loc_eq hk.2 hstk.2.1
                          have hreq1 : ¬(t1.length + 1 + 1 < (ROp.idx true false [Key.stack]).stackReq) := by
                            simp [ROp.stackReq]
                          have hreq2 : ¬(t2.length + 1 + 1 < (ROp.idx true false [Key.stack]).stackReq) := by
                            simp [ROp.stackReq]
                          have hkeys : KeysRel [e11] [e21] := KeysRel.cons hek1 KeysRel.nil
                          have hst1_eq : ({ stack := List.drop (0 + 1) (e11 :: e12 :: t1), cache := s₁.cache, reads := s₁.reads, ckpts := s₁.ckpts } : VmState) = { s₁ with stack := (e11 :: e12 :: t1).drop 1 } := rfl
                          have hst2_eq : ({ stack := List.drop (0 + 1) (e21 :: e22 :: t2), cache := s₂.cache, reads := s₂.reads, ckpts := s₂.ckpts } : VmState) = { s₂ with stack := (e21 :: e22 :: t2).drop 1 } := rfl
                          have hdrop1 : ({ s₁ with stack := (e11 :: e12 :: t1).drop 1 } : VmState).pop =
                              some (e12, { s₁ with stack := t1 }) := by
                            cases s₁; rfl
                          have hdrop2 : ({ s₂ with stack := (e21 :: e22 :: t2).drop 1 } : VmState).pop =
                              some (e22, { s₂ with stack := t2 }) := by
                            cases s₂; rfl
                          have hrel_t : StateRel S l₁ l₂ es₁ es₂ ks { s₁ with stack := t1 } { s₂ with stack := t2 } :=
                            ⟨hstk.2.2, hc1, hc2, hreads⟩
                          rcases idxWalk_loc true [e11] [e21] { s₁ with stack := t1 } { s₂ with stack := t2 }
                              e12 e22 hkeys hek2 hrel_t with ⟨hn1, hn2⟩ | ⟨res₁, res₂, hresk, hs_1, hs_2⟩
                          · left
                            constructor
                            · simp only [ROp.exec, hs1, List.reverse_nil, List.map_nil, List.nil_append, List.filter,
                                List.length_cons, List.length_nil, Nat.zero_add, List.take_succ_cons, List.take_zero,
                                hreq1, ite_false, List.foldl_cons, List.foldl_nil, List.nil_append, Option.bind_eq_bind]
                              rw [hst1_eq, hdrop1]; simp only [Option.bind_some, hn1]; rfl
                            · simp only [ROp.exec, hs2, List.reverse_nil, List.map_nil, List.nil_append, List.filter,
                                List.length_cons, List.length_nil, Nat.zero_add, List.take_succ_cons, List.take_zero,
                                hreq2, ite_false, List.foldl_cons, List.foldl_nil, List.nil_append, Option.bind_eq_bind]
                              rw [hst2_eq, hdrop2]; simp only [Option.bind_some, hn2]; rfl
                          · right
                            refine ⟨{ s₁ with stack := res₁ :: t1 }, { s₂ with stack := res₂ :: t2 }, ?_, ?_,
                              ⟨hresk, hstk.2.2⟩, hc1, hc2, hreads⟩
                            · simp only [ROp.exec, hs1, List.reverse_nil, List.map_nil, List.nil_append, List.filter,
                                List.length_cons, List.length_nil, Nat.zero_add, List.take_succ_cons, List.take_zero,
                                hreq1, ite_false, List.foldl_cons, List.foldl_nil, List.nil_append, Option.bind_eq_bind]
                              rw [hst1_eq, hdrop1]; simp only [Option.bind_some]; rw [hs_1]; rfl
                            · simp only [ROp.exec, hs2, List.reverse_nil, List.map_nil, List.nil_append, List.filter,
                                List.length_cons, List.length_nil, Nat.zero_add, List.take_succ_cons, List.take_zero,
                                hreq2, ite_false, List.foldl_cons, List.foldl_nil, List.nil_append, Option.bind_eq_bind]
                              rw [hst2_eq, hdrop2]; simp only [Option.bind_some]; rw [hs_2]; rfl
                · cases hstep
      | ins c n =>
          cases stk with
          | nil => simp [stepEffOp] at hstep
          | cons currK stkRest =>
            simp only [stepEffOp] at hstep
            split at hstep
            · next hcurrloc =>
              cases hm; cases htor
              have hlen_ins := insLoopEff_length_le hstep
              have hreq1 : ¬(s₁.stack.length < (ROp.ins c n).stackReq) := by
                simp only [ROp.stackReq, hl1, List.length_cons]; omega
              have hreq2 : ¬(s₂.stack.length < (ROp.ins c n).stackReq) := by
                simp only [ROp.stackReq, hl2, List.length_cons]; omega
              cases hs1 : s₁.stack with
              | nil => simp [hs1] at hl1
              | cons e1 t1 =>
                cases hs2 : s₂.stack with
                | nil => simp [hs2] at hl2
                | cons e2 t2 =>
                  rw [hs1, hs2] at hstk
                  have hck := EntryRel.loc_eq hcurrloc hstk.1
                  have hrel_t : StateRel S l₁ l₂ es₁ es₂ stkRest { s₁ with stack := t1 } { s₂ with stack := t2 } :=
                    ⟨hstk.2, hc1, hc2, hreads⟩
                  have hpop1 : s₁.pop = some (e1, { s₁ with stack := t1 }) := by
                    cases s₁; simp at hs1; subst hs1; rfl
                  have hpop2 : s₂.pop = some (e2, { s₂ with stack := t2 }) := by
                    cases s₂; simp at hs2; subst hs2; rfl
                  have hget1 := cache_get_effKey hc1 hck.2.2.1
                  have hget2 := cache_get_effKey hc2 hck.2.2.2
                  rcases insLoop_eff c n stkRest stk' s_op { s₁ with stack := t1 } { s₂ with stack := t2 }
                      e1 e2 hstep hsub hck hrel_t with
                    ⟨hn1, hn2⟩ | ⟨s₁', s₂', r₁, r₂, res, stkTail, hres, ho1, ho2, her, rfl, hrel'⟩
                  · left
                    constructor <;> simp [ROp.exec, hreq1, hreq2, hpop1, hpop2, hget1, hget2, hn1, hn2,
                      Option.bind_eq_bind]
                  · right
                    refine ⟨{ s₁' with stack := { r₁ with key := none } :: s₁'.stack },
                      { s₂' with stack := { r₂ with key := none } :: s₂'.stack },
                      ?_, ?_, ⟨EntryRel.with_key_none hres her, hrel'.1⟩, hrel'.2.1, hrel'.2.2.1, hrel'.2.2.2⟩
                    · simp [ROp.exec, hreq1, hpop1, hget1, ho1, Cache.keyFor, Option.bind_eq_bind]
                    · simp [ROp.exec, hreq2, hpop2, hget2, ho2, Cache.keyFor, Option.bind_eq_bind]
            · cases hstep

/-- Main framing induction on `ops` for `effectsSlotsGo`. -/
theorem effectsSlotsGo_runR (H : Hooks) (p : Prims) (env : Env) {S l₁ l₂ es₁ es₂} :
    ∀ (n : Nat) (ops : List (Op Expr)) (fops : List (Op Fr)) (rops : List ROp)
      (stk : List AKind) (s_eff : List Nat) (s₁ s₂ : VmState),
      ops.length ≤ n →
      effectsSlotsGo ops stk = some s_eff →
      (∀ x ∈ s_eff, x ∈ S) →
      ops.mapM (Op.mapM (Expr.eval p env)) = some fops →
      fops.mapM Op.toR = some rops →
      StateRel S l₁ l₂ es₁ es₂ stk s₁ s₂ →
      (runR H rops s₁ = none ∧ runR H rops s₂ = none) ∨
      (∃ s₁' s₂',
        runR H rops s₁ = some s₁' ∧
        runR H rops s₂ = some s₂' ∧
        StateRel S l₁ l₂ es₁ es₂ [.st, .eff, .ctx] s₁' s₂')
  | _, [], fops, rops, stk, s_eff, s₁, s₂, _, heff, _, hm, htor, hrel => by
      simp only [effectsSlotsGo] at heff
      split at heff
      · next hstk =>
        have rfl_stk : stk = [.st, .eff, .ctx] := by simpa using hstk
        subst rfl_stk
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
        subst hm
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at htor
        subst htor
        right; exact ⟨s₁, s₂, by simp [runR], by simp [runR], hrel⟩
      · cases heff
  | 0, _ :: _, _, _, _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | n + 1, op :: rest, fops, rops, stk, s_eff, s₁, s₂, hlen, heff, hsub, hm, htor, hrel => by
      simp only [List.mapM_cons, Option.bind_eq_bind] at hm
      cases hop_f : op.mapM (Expr.eval p env) with
      | none => simp [hop_f] at hm
      | some fop =>
        cases hrest_f : rest.mapM (Op.mapM (Expr.eval p env)) with
        | none => simp [hop_f, hrest_f] at hm
        | some frest =>
          simp only [hop_f, hrest_f, Option.bind_some, Option.pure_def, Option.some.injEq] at hm
          subst hm
          simp only [List.mapM_cons, Option.bind_eq_bind] at htor
          cases hop_r : Op.toR fop with
          | none => simp [hop_r] at htor
          | some rop =>
            cases hrest_r : frest.mapM Op.toR with
            | none => simp [hop_r, hrest_r] at htor
            | some rrest =>
              simp only [hop_r, hrest_r, Option.bind_some, Option.pure_def, Option.some.injEq] at htor
              subst htor
              have hlen_f : frest.length = rest.length := list_mapM_length _ hrest_f
              have hlen_r : rrest.length = rest.length := by rw [list_mapM_length _ hrest_r, hlen_f]
              cases op with
              | branch skip =>
                  cases stk with
                  | nil => simp [effectsSlotsGo] at heff
                  | cons condK stk' =>
                    simp only [effectsSlotsGo] at heff
                    split at heff
                    · next hcond =>
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                      cases hf1 : effectsSlotsGo rest stk' with
                      | none => rw [hf1] at heff; cases heff
                      | some sl1 =>
                        cases hf2 : effectsSlotsGo (rest.drop skip) stk' with
                        | none => rw [hf1, hf2] at heff; cases heff
                        | some sl2 =>
                          rw [hf1, hf2] at heff
                          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at heff
                          subst heff
                          simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hop_f
                          subst hop_f
                          simp only [Op.toR, Option.some.injEq] at hop_r
                          subst hop_r
                          rcases hrel with ⟨hstk, hc1, hc2, hreads⟩
                          cases hs1 : s₁.stack with
                          | nil => rw [hs1] at hstk; exact False.elim hstk
                          | cons c1 t1 =>
                            cases hs2 : s₂.stack with
                            | nil => rw [hs1, hs2] at hstk; exact False.elim hstk
                            | cons c2 t2 =>
                              rw [hs1, hs2] at hstk
                              obtain ⟨hv, _, _, _⟩ := EntryRel.loc_eq hcond.1 hstk.1
                              simp only [runR, ROp.exec, ROp.stackReq, hs1, hs2, List.length_cons,
                                Nat.not_lt.mpr (by omega : 1 ≤ t1.length + 1),
                                Nat.not_lt.mpr (by omega : 1 ≤ t2.length + 1), ite_false,
                                VmState.popCell, VmState.pop, Option.bind_eq_bind]
                              cases hcv : c1.val.asCell with
                              | none => left; simp [hcv, ← hv]
                              | some cv =>
                                have hcv2 : c2.val.asCell = some cv := by rw [← hv, hcv]
                                simp only [hcv, hcv2, Option.bind_some, Option.pure_def]
                                have hstkl1 : t1.length = stk'.length := (StackRel.length hstk.2).1
                                have hstkl2 : t2.length = stk'.length := (StackRel.length hstk.2).2
                                have ht12 : t1.length = t2.length := by omega
                                by_cases hzero : cv.atoms = [0]
                                · simp only [hzero, ite_true, hlen_r, Nat.not_lt.mpr (Nat.zero_le _),
                                    ite_false, List.drop_zero, ht12]
                                  by_cases hmax : t2.length > maxStackHeight
                                  · left; simp [ht12, hmax]
                                  · simp only [hmax, ite_false]
                                    have hrel' : StateRel S l₁ l₂ es₁ es₂ stk' { s₁ with stack := t1 } { s₂ with stack := t2 } :=
                                      ⟨hstk.2, hc1, hc2, hreads⟩
                                    exact effectsSlotsGo_runR H p env n rest frest rrest stk' sl1 _ _ (by simp at hlen; omega)
                                      hf1 (fun x hx => hsub x (List.mem_append_left _ hx)) hrest_f hrest_r hrel'
                                · simp only [hzero, ite_false, hlen_r, Nat.not_lt.mpr (hcond.2 : skip ≤ rest.length), ht12]
                                  by_cases hmax : t2.length > maxStackHeight
                                  · left; simp [ht12, hmax]
                                  · simp only [hmax, ite_false]
                                    have hrel' : StateRel S l₁ l₂ es₁ es₂ stk' { s₁ with stack := t1 } { s₂ with stack := t2 } :=
                                      ⟨hstk.2, hc1, hc2, hreads⟩
                                    exact effectsSlotsGo_runR H p env n (rest.drop skip) (frest.drop skip) (rrest.drop skip)
                                      stk' sl2 _ _ (by simp at hlen; simp only [List.length_drop]; omega)
                                      hf2 (fun x hx => hsub x (List.mem_append_right _ hx))
                                      (list_mapM_drop _ rest frest skip hrest_f)
                                      (list_mapM_drop Op.toR frest rrest skip hrest_r) hrel'
                    · cases heff
              | jmp skip =>
                  simp only [effectsSlotsGo] at heff
                  split at heff
                  · next hskip =>
                    have hsk : skip ≤ rest.length := hskip
                    simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hop_f
                    subst hop_f
                    simp only [Op.toR, Option.some.injEq] at hop_r
                    subst hop_r
                    have hstkl1 := (StackRel.length hrel.1).1
                    have hstkl2 := (StackRel.length hrel.1).2
                    have hs1l : s₁.stack.length = s₂.stack.length := by simp [hstkl1, hstkl2]
                    simp only [runR, ROp.exec, ROp.stackReq, Nat.not_lt_zero, ite_false, Option.pure_def,
                      Option.bind_eq_bind, Option.bind_some, hlen_r, Nat.not_lt.mpr hsk, hs1l]
                    by_cases hmax : s₂.stack.length > maxStackHeight
                    · left; simp [hmax]
                    · simp only [hmax, ite_false]
                      exact effectsSlotsGo_runR H p env n (rest.drop skip) (frest.drop skip) (rrest.drop skip)
                        stk s_eff _ _ (by simp at hlen; simp only [List.length_drop]; omega)
                        heff hsub (list_mapM_drop _ rest frest skip hrest_f)
                        (list_mapM_drop Op.toR frest rrest skip hrest_r) hrel
                  · cases heff
              | swap _ | dup _ | pop | push _ _ | pushNull _ | pushState _ _
              | addi _ | subi _ | neg | type | size
              | add | sub | lt | eq | and | or | member | concat _ | concatCached _
              | idx _ _ _ | idxStack _ | ins _ _ | popeq _ _ _ | rem _ | root | log | ckpt =>
                  all_goals
                    simp only [effectsSlotsGo] at heff
                    cases hst : stepEffOp _ stk with
                    | none => rw [hst] at heff; cases heff
                    | some res =>
                      simp only [hst, Option.bind_eq_bind, Option.bind_some] at heff
                      cases hf2 : effectsSlotsGo rest res.2 with
                      | none => rw [hf2] at heff; cases heff
                      | some s2 =>
                        rw [hf2] at heff; simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at heff
                        subst heff
                        rcases stepEffOp_runR H p env hst (fun x hx => hsub x (List.mem_append_left _ hx))
                            hop_f hop_r hrel with ⟨hn1, hn2⟩ | ⟨s₁', s₂', hr1, hr2, hrel'⟩
                        · left
                          constructor <;> simp [runR, hn1, hn2]
                        · simp only [runR, hr1, hr2, hlen_r, Nat.not_lt.mpr (Nat.zero_le _),
                            ite_false, List.drop_zero, Option.bind_eq_bind, Option.bind_some]
                          have hstkl1 := (StackRel.length hrel'.1).1
                          have hstkl2 := (StackRel.length hrel'.1).2
                          have hs1l : s₁'.stack.length = s₂'.stack.length := by simp [hstkl1, hstkl2]
                          rw [hs1l]
                          by_cases hmax : s₂'.stack.length > maxStackHeight
                          · left; simp [hmax]
                          · simp only [hmax, ite_false]
                            exact effectsSlotsGo_runR H p env n rest frest rrest res.2 s2 s₁' s₂'
                              (by simp at hlen; omega) hf2 (fun x hx => hsub x (List.mem_append_right _ hx))
                              hrest_f hrest_r hrel'

/-- Concatenating `rops₁` (whose jumps stay internal per `effectsSlotsGo`) with `rops₂`
    runs `rops₁` then `rops₂`. -/
theorem effectsSlotsGo_boundedJumps (H : Hooks) (p : Prims) (env : Env) {S l₁ l₂ es₁ es₂} :
    ∀ (n : Nat) (ops : List (Op Expr)) (fops : List (Op Fr)) (rops rops₂ : List ROp)
      (stk : List AKind) (s_eff : List Nat) (s₁ s₂ : VmState),
      ops.length ≤ n →
      effectsSlotsGo ops stk = some s_eff →
      (∀ x ∈ s_eff, x ∈ S) →
      ops.mapM (Op.mapM (Expr.eval p env)) = some fops →
      fops.mapM Op.toR = some rops →
      StateRel S l₁ l₂ es₁ es₂ stk s₁ s₂ →
      runR H (rops ++ rops₂) s₁ = (runR H rops s₁).bind (runR H rops₂)
  | _, [], fops, rops, rops₂, stk, s_eff, s₁, _, _, heff, _, hm, htor, _ => by
      cases hm; cases htor; simp [runR]
  | 0, _ :: _, _, _, _, _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | n + 1, op :: rest, fops, rops, rops₂, stk, s_eff, s₁, s₂, hlen, heff, hsub, hm, htor, hrel => by
      simp only [List.mapM_cons, Option.bind_eq_bind] at hm
      cases hop_f : op.mapM (Expr.eval p env) with
      | none => simp [hop_f] at hm
      | some fop =>
        cases hrest_f : rest.mapM (Op.mapM (Expr.eval p env)) with
        | none => simp [hop_f, hrest_f] at hm
        | some frest =>
          simp only [hop_f, hrest_f, Option.bind_some, Option.pure_def, Option.some.injEq] at hm
          subst hm
          simp only [List.mapM_cons, Option.bind_eq_bind] at htor
          cases hop_r : Op.toR fop with
          | none => simp [hop_r] at htor
          | some rop =>
            cases hrest_r : frest.mapM Op.toR with
            | none => simp [hop_r, hrest_r] at htor
            | some rrest =>
              simp only [hop_r, hrest_r, Option.bind_some, Option.pure_def, Option.some.injEq] at htor
              subst htor
              have hlen_f : frest.length = rest.length := list_mapM_length _ hrest_f
              have hlen_r : rrest.length = rest.length := by rw [list_mapM_length _ hrest_r, hlen_f]
              cases op with
              | branch skip =>
                  cases stk with
                  | nil => simp [effectsSlotsGo] at heff
                  | cons condK stk' =>
                    simp only [effectsSlotsGo] at heff
                    split at heff
                    · next hcond =>
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                      cases hf1 : effectsSlotsGo rest stk' with
                      | none => rw [hf1] at heff; cases heff
                      | some sl1 =>
                        cases hf2 : effectsSlotsGo (rest.drop skip) stk' with
                        | none => rw [hf1, hf2] at heff; cases heff
                        | some sl2 =>
                          rw [hf1, hf2] at heff
                          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at heff
                          subst heff
                          simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hop_f
                          subst hop_f
                          simp only [Op.toR, Option.some.injEq] at hop_r
                          subst hop_r
                          rcases hrel with ⟨hstk, hc1, hc2, hreads⟩
                          simp only [List.cons_append, runR, Option.bind_eq_bind]
                          cases hx : ROp.exec H s₁ (.branch skip) with
                          | none => rfl
                          | some res =>
                            rcases res with ⟨s₁', k⟩
                            have hk : k = 0 ∨ k = skip := by
                              simp only [ROp.exec, Option.bind_eq_bind] at hx
                              split at hx
                              · cases hx
                              · cases hp : s₁.popCell with
                                | none => simp [hp] at hx
                                | some vp =>
                                    simp only [hp, Option.bind_some, Option.pure_def, Option.some.injEq,
                                      Prod.mk.injEq] at hx
                                    split at hx
                                    · exact Or.inl hx.2.symm
                                    · exact Or.inr hx.2.symm
                            have hkle : k ≤ rrest.length := by rw [hlen_r]; rcases hk with rfl | rfl <;> omega
                            have hkle2 : ¬(k > (rrest ++ rops₂).length) := by
                              simp only [List.length_append]; omega
                            have hkn : ¬(k > rrest.length) := by omega
                            simp only [Option.bind_some, hkle2, hkn, ite_false, List.drop_append_of_le_length hkle]
                            by_cases hmax : s₁'.stack.length > maxStackHeight
                            · simp [hmax]
                            · simp only [hmax, ite_false]
                              cases hs1 : s₁.stack with
                              | nil => rw [hs1] at hstk; exact False.elim hstk
                              | cons c1 t1 =>
                                cases hs2 : s₂.stack with
                                | nil => rw [hs1, hs2] at hstk; exact False.elim hstk
                                | cons c2 t2 =>
                                  rw [hs1, hs2] at hstk
                                  have hs1' : s₁' = { s₁ with stack := t1 } := by
                                    simp only [ROp.exec, ROp.stackReq, hs1, List.length_cons,
                                      Nat.not_lt.mpr (by omega : 1 ≤ t1.length + 1), ite_false,
                                      VmState.popCell, VmState.pop, Option.bind_eq_bind] at hx
                                    cases hca : c1.val.asCell with
                                    | none => simp [hca] at hx
                                    | some v =>
                                        simp only [hca, Option.bind_some, Option.pure_def, Option.some.injEq,
                                          Prod.mk.injEq] at hx
                                        rw [← hx.1]
                                  subst hs1'
                                  have hrel' : StateRel S l₁ l₂ es₁ es₂ stk' { s₁ with stack := t1 } { s₂ with stack := t2 } :=
                                    ⟨hstk.2, hc1, hc2, hreads⟩
                                  rcases hk with rfl | hks
                                  · exact effectsSlotsGo_boundedJumps H p env n rest frest rrest rops₂ stk' sl1 _ _
                                      (by simp at hlen; omega) hf1 (fun x hx => hsub x (List.mem_append_left _ hx))
                                      hrest_f hrest_r hrel'
                                  · rw [hks]
                                    exact effectsSlotsGo_boundedJumps H p env n (rest.drop skip) (frest.drop skip)
                                      (rrest.drop skip) rops₂ stk' sl2 _ _
                                      (by simp at hlen; simp only [List.length_drop]; omega) hf2
                                      (fun x hx => hsub x (List.mem_append_right _ hx))
                                      (list_mapM_drop _ rest frest skip hrest_f)
                                      (list_mapM_drop Op.toR frest rrest skip hrest_r) hrel'
                    · cases heff
              | jmp skip =>
                  simp only [effectsSlotsGo] at heff
                  split at heff
                  · next hskip =>
                    have hsk : skip ≤ rrest.length := by rw [hlen_r]; exact hskip
                    have hsk2 : skip ≤ (rrest ++ rops₂).length := by simp only [List.length_append]; omega
                    simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hop_f
                    subst hop_f
                    simp only [Op.toR, Option.some.injEq] at hop_r
                    subst hop_r
                    simp only [List.cons_append, runR, ROp.exec, ROp.stackReq, Nat.not_lt_zero, ite_false,
                      Option.pure_def, Option.bind_eq_bind, Option.bind_some, Nat.not_lt.mpr hsk,
                      Nat.not_lt.mpr hsk2, List.drop_append_of_le_length hsk]
                    by_cases hmax : s₁.stack.length > maxStackHeight
                    · simp [hmax]
                    · simp only [hmax, ite_false]
                      exact effectsSlotsGo_boundedJumps H p env n (rest.drop skip) (frest.drop skip)
                        (rrest.drop skip) rops₂ stk s_eff s₁ s₂
                        (by simp at hlen; simp only [List.length_drop]; omega)
                        heff hsub (list_mapM_drop _ rest frest skip hrest_f)
                        (list_mapM_drop Op.toR frest rrest skip hrest_r) hrel
                  · cases heff
              | swap _ | dup _ | pop | push _ _ | pushNull _ | pushState _ _
              | addi _ | subi _ | neg | type | size
              | add | sub | lt | eq | and | or | member | concat _ | concatCached _
              | idx _ _ _ | idxStack _ | ins _ _ | popeq _ _ _ | rem _ | root | log | ckpt =>
                  all_goals
                    simp only [effectsSlotsGo] at heff
                    cases hst : stepEffOp _ stk with
                    | none => rw [hst] at heff; cases heff
                    | some res =>
                      simp only [hst, Option.bind_eq_bind, Option.bind_some] at heff
                      cases hf2 : effectsSlotsGo rest res.2 with
                      | none => rw [hf2] at heff; cases heff
                      | some s2 =>
                        rw [hf2] at heff; simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at heff
                        subst heff
                        simp only [List.cons_append, runR, Option.bind_eq_bind]
                        rcases stepEffOp_runR H p env hst (fun x hx => hsub x (List.mem_append_left _ hx))
                            hop_f hop_r hrel with ⟨hn1, _⟩ | ⟨s₁', s₂', hr1, _, hrel'⟩
                        · simp [hn1]
                        · simp only [hr1, Nat.zero_le, List.drop_zero,
                            Nat.not_lt.mpr (Nat.zero_le _), ite_false, Option.bind_some]
                          by_cases hmax : s₁'.stack.length > maxStackHeight
                          · simp [hmax]
                          · simp only [hmax, ite_false]
                            exact effectsSlotsGo_boundedJumps H p env n rest frest rrest rops₂ res.2 s2 s₁' s₂'
                              (by simp at hlen; omega) hf2 (fun x hx => hsub x (List.mem_append_right _ hx))
                              hrest_f hrest_r hrel'

theorem effectsSlots_noPopeq {ops : List (Op Expr)} {S : List Nat}
    (h : effectsSlots ops = some S) :
    (∀ op ∈ ops, ∀ c a r, op ≠ .popeq c a r) ∧ effectsSlotsGo ops [.st, .eff, .ctx] = some S := by
  simp only [effectsSlots] at h
  split at h
  · cases h
  · next hany =>
    have hno : ∀ op ∈ ops, ∀ c a r, op ≠ .popeq c a r := by
      intro op hmem c a r heq
      subst heq
      have : ops.any (fun | .popeq .. => true | _ => false) = true :=
        List.any_eq_true.mpr ⟨.popeq c a r, hmem, rfl⟩
      exact hany ((Bool.or_eq_true _ _).mpr (Or.inl this))
    exact ⟨hno, h⟩

/-- An effects-only program has no `ckpt`. -/
theorem effectsSlots_noCkpt {ops : List (Op Expr)} {S : List Nat}
    (h : effectsSlots ops = some S) : noCkpt ops = true := by
  simp only [effectsSlots] at h
  split at h
  · cases h
  · next hany =>
    cases hn : noCkpt ops with
    | true => rfl
    | false => exact absurd (by simp [hn]) hany

private theorem op_mapM_not_popeq (p : Prims) (env : Env) {op : Op Expr} {fop : Op Fr}
    (hno : ∀ c a r, op ≠ .popeq c a r) (hm : op.mapM (Expr.eval p env) = some fop) :
    ∀ c a r, fop ≠ .popeq c a r := by
  intro c a r hfeq
  subst hfeq
  cases op with
  | popeq c0 a0 r0 => exact absurd rfl (hno c0 a0 r0)
  | _ => simp [Op.mapM, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm

theorem noPopeq_popeqAligns (p : Prims) (env : Env) :
    ∀ {ops : List (Op Expr)} {fops : List (Op Fr)},
      (∀ op ∈ ops, ∀ c a r, op ≠ .popeq c a r) →
      ops.mapM (Op.mapM (Expr.eval p env)) = some fops →
      popeqAligns fops = []
  | [], fops, _, hm => by cases hm; rfl
  | op :: ops, fops, hno, hm => by
      simp only [List.mapM_cons, Option.bind_eq_bind] at hm
      cases hop : op.mapM (Expr.eval p env) with
      | none => simp [hop] at hm
      | some fop =>
          cases hrest : ops.mapM (Op.mapM (Expr.eval p env)) with
          | none => simp [hop, hrest] at hm
          | some frest =>
              simp only [hop, hrest, Option.bind_some, Option.pure_def, Option.some.injEq] at hm
              subst hm
              have hnf := op_mapM_not_popeq p env (fun c a r => hno op (List.mem_cons_self ..) c a r) hop
              have ih := noPopeq_popeqAligns p env (fun o ho => hno o (List.mem_cons_of_mem _ ho)) hrest
              cases fop with
              | popeq c a r => exact absurd rfl (hnf c a r)
              | _ => simpa [popeqAligns] using ih

theorem noPopeq_toR (p : Prims) (env : Env) :
    ∀ {ops : List (Op Expr)} {fops : List (Op Fr)} {rops : List ROp},
      (∀ op ∈ ops, ∀ c a r, op ≠ .popeq c a r) →
      ops.mapM (Op.mapM (Expr.eval p env)) = some fops →
      fops.mapM Op.toR = some rops →
      ∀ rop ∈ rops, ∀ c, rop ≠ .popeq c
  | [], fops, rops, _, hm, htor => by cases hm; cases htor; simp
  | op :: ops, fops, rops, hno, hm, htor => by
      simp only [List.mapM_cons, Option.bind_eq_bind] at hm
      cases hop : op.mapM (Expr.eval p env) with
      | none => simp [hop] at hm
      | some fop =>
          cases hrest : ops.mapM (Op.mapM (Expr.eval p env)) with
          | none => simp [hop, hrest] at hm
          | some frest =>
              simp only [hop, hrest, Option.bind_some, Option.pure_def, Option.some.injEq] at hm
              subst hm
              simp only [List.mapM_cons, Option.bind_eq_bind] at htor
              cases hrf : Op.toR fop with
              | none => simp [hrf] at htor
              | some rop =>
                  cases hrrest : frest.mapM Op.toR with
                  | none => simp [hrf, hrrest] at htor
                  | some rrest =>
                      simp only [hrf, hrrest, Option.bind_some, Option.pure_def, Option.some.injEq] at htor
                      subst htor
                      intro r hr c hreq
                      rcases List.mem_cons.mp hr with rfl | hr
                      · subst hreq
                        have hnf := op_mapM_not_popeq p env (fun c a r => hno op (List.mem_cons_self ..) c a r) hop
                        cases fop with
                        | popeq c0 a0 r0 => exact absurd rfl (hnf c0 a0 r0)
                        | addi _ | subi _ | push _ _ | pushState _ _ | idx _ _ _ | idxStack _ =>
                            simp only [Op.toR, Option.bind_eq_bind, Option.bind_eq_some_iff,
                              Option.pure_def, Option.some.injEq] at hrf
                            rcases hrf with ⟨_, _, h⟩; cases h
                        | pushNull _ | concat _ | concatCached _ | ins _ _ | rem _ | branch _
                        | jmp _ | dup _ | swap _ | lt | eq | type | size | and | or | neg
                        | log | root | pop | add | sub | member | ckpt =>
                            simp [Op.toR] at hrf
                      · exact noPopeq_toR p env (fun o ho => hno o (List.mem_cons_of_mem _ ho)) hrest hrrest r hr c hreq

private theorem idxWalk_reads (cached pushPath : Bool) :
    ∀ (keys : List Entry) (s s' : VmState) (curr : Entry),
      idxWalk cached pushPath keys s curr = some s' → s'.reads = s.reads
  | [], s, s', curr, h => by simp [idxWalk] at h; subst h; rfl
  | key :: keys, s, s', curr, h => by
      simp only [idxWalk, Option.bind_eq_bind] at h
      cases hca : key.val.asCell with
      | none =>
          rw [hca] at h; split at h <;> simp at h
      | some kv =>
          cases pushPath with
          | true =>
              simp only [ite_true, hca, Option.bind_some, VmState.push] at h
              cases hidx : idxOne s.cache curr kv cached with
              | none => simp [hidx] at h
              | some res =>
                  rcases res with ⟨cache', curr'⟩
                  simp only [hidx, Option.bind_some] at h
                  exact (idxWalk_reads cached true keys _ s' curr' h).trans rfl
          | false =>
              simp only [Bool.false_eq_true, ite_false, hca, Option.bind_some] at h
              cases hidx : idxOne s.cache curr kv cached with
              | none => simp [hidx] at h
              | some res =>
                  rcases res with ⟨cache', curr'⟩
                  simp only [hidx, Option.bind_some] at h
                  exact (idxWalk_reads cached false keys _ s' curr' h).trans rfl

private theorem pop_preserves_reads {s s' : VmState} {e : Entry} (h : s.pop = some (e, s')) :
    s'.reads = s.reads := by
  rcases s with ⟨stk, ch, rds⟩; simp only [VmState.pop] at h
  cases hst : stk with
  | nil => simp [hst] at h
  | cons a r => simp [hst] at h; rcases h with ⟨_, rfl⟩; rfl

private theorem popCell_preserves_reads {s s' : VmState} {a : AV} (h : s.popCell = some (a, s')) :
    s'.reads = s.reads := by
  simp only [VmState.popCell, Option.bind_eq_bind] at h
  cases hp : s.pop with
  | none => simp [hp] at h
  | some p =>
      simp only [hp, Option.bind_some] at h
      cases hca : p.1.val.asCell <;> simp [hca] at h
      rcases h with ⟨_, rfl⟩; exact pop_preserves_reads hp

private theorem popU64_preserves_reads {s s' : VmState} {u : Nat} (h : s.popU64 = some (u, s')) :
    s'.reads = s.reads := by
  simp only [VmState.popU64, Option.bind_eq_bind] at h
  cases hp : s.popCell with
  | none => simp [hp] at h
  | some p =>
      simp only [hp, Option.bind_some] at h
      cases hu : p.1.toU64 <;> simp [hu] at h
      rcases h with ⟨_, rfl⟩; exact popCell_preserves_reads hp

private theorem popBool_preserves_reads {s s' : VmState} {b : Bool} (h : s.popBool = some (b, s')) :
    s'.reads = s.reads := by
  simp only [VmState.popBool, Option.bind_eq_bind] at h
  cases hp : s.popCell with
  | none => simp [hp] at h
  | some p =>
      simp only [hp, Option.bind_some] at h
      cases hb : p.1.toBool <;> simp [hb] at h
      rcases h with ⟨_, rfl⟩; exact popCell_preserves_reads hp

private theorem insLoop_reads (cached : Bool) :
    ∀ (n : Nat) (s s' : VmState) (curr curr' : Entry) (cc cc' : CTree),
      insLoop cached n s curr cc = some (s', curr', cc') → s'.reads = s.reads
  | 0, s, s', _, _, _, _, h => by simp [insLoop] at h; exact h.1 ▸ rfl
  | n + 1, s, s', curr, curr', cc, cc', h => by
      simp only [insLoop, Option.bind_eq_bind] at h
      cases hp1 : s.pop with
      | none => simp [hp1] at h
      | some p1 =>
          rcases p1 with ⟨k1, s1⟩
          cases hp2 : s1.pop with
          | none => simp [hp1, hp2] at h
          | some p2 =>
              rcases p2 with ⟨c2, s2⟩
              simp only [hp1, hp2, Option.bind_some] at h
              cases hk : k1.val.asCell with
              | none => simp [hk] at h
              | some kv =>
                  simp only [hk, Option.bind_some] at h
                  have hr1 : s1.reads = s.reads := pop_preserves_reads hp1
                  have hr2 : s2.reads = s1.reads := pop_preserves_reads hp2
                  cases hval : c2.val with
                  | cell _ | null =>
                      simp only [hval] at h
                      split at h
                      · simp only [Option.bind_none] at h; cases h
                      · simp at h
                  | array es =>
                      simp only [hval, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
                        Option.bind_eq_bind] at h
                      cases hku : kv.toU8 with
                      | none => simp [hku] at h
                      | some i =>
                          simp only [hku, Option.bind_some] at h
                          by_cases hi : i < es.length
                          · simp only [hi, ite_true] at h
                            exact (insLoop_reads cached n s2 s' _ curr' _ cc' h).trans (hr2.trans hr1)
                          · simp [hi] at h
                  | map m =>
                      simp only [hval] at h
                      by_cases hguard : (cached && !s2.cache.contains (c2.key.push kv) && !false) = true
                      · simp only [hguard, ite_true, Option.bind_none] at h; cases h
                      · simp only [hguard, ite_false] at h
                        exact (insLoop_reads cached n s2 s' _ curr' _ cc' h).trans (hr2.trans hr1)
                  | bmt hh leaves =>
                      simp only [hval, Option.bind_eq_bind] at h
                      by_cases hguard : (cached && !s2.cache.contains (c2.key.push kv) && !false) = true
                      · simp only [hguard, ite_true, Option.bind_none] at h; cases h
                      · simp only [hguard, ite_false] at h
                        cases hku : kv.toU64 with
                        | none => simp [hku] at h
                        | some i =>
                            simp only [hku, Option.bind_some] at h
                            by_cases hbd : hh < 64 ∧ 2 ^ hh ≤ i
                            · simp [hbd] at h
                            · simp only [hbd, ite_false] at h
                              cases hca : curr.val.asCell with
                              | none => simp [hca] at h
                              | some cv =>
                                  simp only [hca, Option.bind_some] at h
                                  cases hch : cv.toHash with
                                  | none => simp [hch] at h
                                  | some hs =>
                                      simp only [hch, Option.bind_some] at h
                                      exact (insLoop_reads cached n s2 s' _ curr' _ cc' h).trans (hr2.trans hr1)

private theorem rop_exec_preserves_reads (H : Hooks) {op : ROp} (hnp : ∀ c, op ≠ .popeq c)
    {s s' : VmState} {k : Nat} (hex : op.exec H s = some (s', k)) : s'.reads = s.reads := by
  simp only [ROp.exec, Option.bind_eq_bind] at hex
  split at hex
  · simp at hex
  · cases op with
    | popeq c => exact absurd rfl (hnp c)
    | branch _ =>
        cases hp : s.popCell with
        | none => simp [hp] at hex
        | some p =>
            simp only [hp, Option.bind_some, Option.pure_def] at hex
            split at hex <;> (simp only [Option.some.injEq, Prod.mk.injEq] at hex; rw [← hex.1, popCell_preserves_reads hp])
    | jmp _ | ckpt =>
        all_goals (simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hex; rw [← hex.1])
    | push _ _ =>
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq, VmState.push] at hex; rw [← hex.1]
    | log =>
        cases hp : s.pop with
        | none => simp [hp] at hex
        | some p =>
            simp only [hp, Option.bind_some] at hex
            cases hca : p.1.val.asCell <;>
              (simp only [hca, Option.bind_none, Option.bind_some, Option.pure_def,
                Option.some.injEq, Prod.mk.injEq] at hex
               rw [← hex.1, pop_preserves_reads hp])
    | pop =>
        cases hp : s.pop with
        | none => simp [hp] at hex
        | some p => simp only [hp, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hex; rw [← hex.1, pop_preserves_reads hp]
    | root =>
        cases hp : s.pop with
        | none => simp [hp, Option.bind_eq_bind] at hex
        | some p =>
            simp only [hp, Option.bind_eq_bind, Option.bind_some] at hex
            cases hval : p.1.val with
            | cell _ | array _ | map _ | null => simp [hval] at hex
            | bmt h leaves =>
                simp only [hval] at hex
                cases hr : H.root h leaves with
                | none => simp [hr] at hex
                | some _ =>
                    simp only [hr, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
                      VmState.pushNew, VmState.push] at hex
                    rw [← hex.1]; dsimp only; exact pop_preserves_reads hp
    | dup n =>
        cases hg : s.stack[n]? with
        | none => simp [hg] at hex
        | some _ =>
            simp only [hg, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq, VmState.push] at hex
            rw [← hex.1]
    | swap n =>
        cases h0 : s.stack[0]? with
        | none => simp [h0] at hex
        | some _ =>
            cases h1 : s.stack[n + 1]? with
            | none => simp [h0, h1] at hex
            | some _ =>
                simp only [h0, h1, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hex
                rw [← hex.1]
    | rem c =>
        simp only [Option.bind_eq_bind] at hex
        cases hp1 : s.popCell with
        | none => simp [hp1] at hex
        | some p1 =>
            simp only [hp1, Option.bind_some] at hex
            cases hp2 : p1.2.pop with
            | none => simp [hp2] at hex
            | some p2 =>
                simp only [hp2, Option.bind_some] at hex
                split at hex
                · simp at hex
                · cases hval : p2.1.val with
                  | array _ | cell _ | null => simp [hval] at hex
                  | map m =>
                      simp only [hval, Option.pure_def, Option.some.injEq, Prod.mk.injEq, VmState.push] at hex
                      rw [← hex.1]; dsimp only; exact (pop_preserves_reads hp2).trans (popCell_preserves_reads hp1)
                  | bmt h leaves =>
                      simp only [hval, Option.bind_eq_bind] at hex
                      cases hku : p1.1.toU64 with
                      | none => simp [hku] at hex
                      | some i =>
                          simp only [hku, Option.bind_some] at hex
                          split at hex
                          · simp at hex
                          · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq, VmState.push] at hex
                            rw [← hex.1]; dsimp only; exact (pop_preserves_reads hp2).trans (popCell_preserves_reads hp1)
    | type =>
        cases hp : s.pop with
        | none => simp [hp] at hex
        | some p =>
            simp only [hp, Option.bind_some] at hex
            cases ht : typeTag p.1.val with
            | none => simp [ht] at hex
            | some _ =>
                simp only [ht, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
                  VmState.pushNew, VmState.push] at hex
                rw [← hex.1]; dsimp only; exact pop_preserves_reads hp
    | size =>
        cases hp : s.pop with
        | none => simp [hp] at hex
        | some p =>
            simp only [hp, Option.bind_some] at hex
            cases hval : p.1.val with
            | cell _ | null => simp [hval] at hex
            | map _ | bmt _ _ | array _ =>
                all_goals
                  simp only [hval, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
                    VmState.pushNew, VmState.push] at hex
                  rw [← hex.1]; dsimp only; exact pop_preserves_reads hp
    | neg =>
        cases hp1 : s.popBool with
        | none => simp [hp1] at hex
        | some p1 =>
            simp only [hp1, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
              VmState.pushNew, VmState.push] at hex
            rw [← hex.1]; dsimp only; exact popBool_preserves_reads hp1
    | and | or =>
        all_goals
          cases hp1 : s.popBool with
          | none => simp [hp1] at hex
          | some p1 =>
              simp only [hp1, Option.bind_some] at hex
              cases hp2 : p1.2.popBool with
              | none => simp [hp2] at hex
              | some p2 =>
                  simp only [hp2, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
                    VmState.pushNew, VmState.push] at hex
                  rw [← hex.1]; dsimp only; exact (popBool_preserves_reads hp2).trans (popBool_preserves_reads hp1)
    | addi _ | subi _ =>
        all_goals
          cases hp1 : s.popU64 with
          | none => simp [hp1] at hex
          | some p1 =>
              simp only [hp1, Option.bind_some] at hex
              split at hex
              · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq, VmState.pushNew, VmState.push] at hex
                rw [← hex.1]; dsimp only; exact popU64_preserves_reads hp1
              · simp at hex
    | lt =>
        cases hp1 : s.popU64 with
        | none => simp [hp1] at hex
        | some p1 =>
            simp only [hp1, Option.bind_some] at hex
            cases hp2 : p1.2.popU64 with
            | none => simp [hp2] at hex
            | some p2 =>
                simp only [hp2, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
                  VmState.pushNew, VmState.push] at hex
                rw [← hex.1]; dsimp only; exact (popU64_preserves_reads hp2).trans (popU64_preserves_reads hp1)
    | add | sub =>
        all_goals
          cases hp1 : s.popU64 with
          | none => simp [hp1] at hex
          | some p1 =>
              simp only [hp1, Option.bind_some] at hex
              cases hp2 : p1.2.popU64 with
              | none => simp [hp2] at hex
              | some p2 =>
                  simp only [hp2, Option.bind_some] at hex
                  split at hex
                  · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq, VmState.pushNew, VmState.push] at hex
                    rw [← hex.1]; dsimp only; exact (popU64_preserves_reads hp2).trans (popU64_preserves_reads hp1)
                  · simp at hex
    | eq =>
        cases hp1 : s.popCell with
        | none => simp [hp1] at hex
        | some p1 =>
            simp only [hp1, Option.bind_some] at hex
            cases hp2 : p1.2.popCell with
            | none => simp [hp2] at hex
            | some p2 =>
                simp only [hp2, Option.bind_some] at hex
                cases hm : decide (p1.1.size ≤ 64) <;> cases hn : decide (p2.1.size ≤ 64) <;>
                  simp only [hm, hn, Option.bind_none, Option.bind_some, Option.pure_def,
                    Option.some.injEq, Prod.mk.injEq, VmState.pushNew, VmState.push] at hex
                · cases hex
                · rw [← hex.1]; dsimp only; exact (popCell_preserves_reads hp2).trans (popCell_preserves_reads hp1)
                · rw [← hex.1]; dsimp only; exact (popCell_preserves_reads hp2).trans (popCell_preserves_reads hp1)
                · rw [← hex.1]; dsimp only; exact (popCell_preserves_reads hp2).trans (popCell_preserves_reads hp1)
    | member =>
        cases hp1 : s.popCell with
        | none => simp [hp1] at hex
        | some p1 =>
            simp only [hp1, Option.bind_some] at hex
            cases hp2 : p1.2.pop with
            | none => simp [hp2] at hex
            | some p2 =>
                simp only [hp2, Option.bind_some] at hex
                cases hv : p2.1.val with
                | array _ | bmt _ _ | cell _ | null => simp [hv] at hex
                | map _ =>
                    simp only [hv, Option.pure_def, Option.some.injEq, Prod.mk.injEq, VmState.pushNew, VmState.push] at hex
                    rw [← hex.1]; dsimp only; exact (pop_preserves_reads hp2).trans (popCell_preserves_reads hp1)
    | concat b =>
        cases hp1 : s.popCell with
        | none => simp [hp1] at hex
        | some p1 =>
            simp only [hp1, Option.bind_some] at hex
            cases hp2 : p1.2.popCell with
            | none => simp [hp2] at hex
            | some p2 =>
                simp only [hp2, Option.bind_some] at hex
                split at hex
                · simp at hex
                · split at hex
                  · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq, VmState.pushNew, VmState.push] at hex
                    rw [← hex.1]; dsimp only; exact (popCell_preserves_reads hp2).trans (popCell_preserves_reads hp1)
                  · simp at hex
    | idx c pp path =>
        simp only [Option.bind_eq_bind] at hex
        rw [Option.bind_eq_some_iff] at hex
        rcases hex with ⟨⟨curr, st1⟩, hp, hi⟩
        rw [Option.bind_eq_some_iff] at hi
        rcases hi with ⟨s2, hi, hs2⟩
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs2
        rw [← hs2.1, idxWalk_reads c pp _ st1 s2 curr hi, pop_preserves_reads hp]
    | ins c n =>
        simp only [Option.bind_eq_bind] at hex
        cases hp : s.pop with
        | none => simp [hp] at hex
        | some p1 =>
            rcases p1 with ⟨curr, st1⟩
            simp only [hp, Option.bind_some] at hex
            cases hi : insLoop c n st1 curr (st1.cache.get curr.key) with
            | none => simp [hi] at hex
            | some p2 =>
                rcases p2 with ⟨s2, curr2, cc2⟩
                simp only [hi, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hex
                rw [← hex.1]
                exact (insLoop_reads c n st1 s2 curr curr2 _ cc2 hi).trans (pop_preserves_reads hp)

theorem noPopeq_runR_reads (H : Hooks) :
    ∀ {rops : List ROp} {s s' : VmState},
      (∀ rop ∈ rops, ∀ c, rop ≠ .popeq c) →
      runR H rops s = some s' →
      s'.reads = s.reads
  | [], s, s', _, h => by simp [runR] at h; subst h; rfl
  | rop :: rest, s, s', hnp, h => by
      simp only [runR, Option.bind_eq_bind] at h
      cases hex : rop.exec H s with
      | none => simp [hex] at h
      | some p =>
          simp only [hex, Option.bind_some] at h
          split at h
          · simp at h
          · split at h
            · simp at h
            · have ih := noPopeq_runR_reads H
                (fun r hr => hnp r (List.mem_cons_of_mem _ (List.mem_of_mem_drop hr))) h
              exact ih.trans (rop_exec_preserves_reads H (fun c => hnp rop (List.mem_cons_self ..) c) hex)
termination_by rops => rops.length
decreasing_by simp_wf; omega

/-- Initial VM state satisfies `StateRel` when effects arrays match on `S`. -/
theorem StateRel_init {S : List Nat} {l₁ l₂ : LedgerState} {es₁ es₂ : List SV}
    (he1 : l₁.effects = .array es₁) (he2 : l₂.effects = .array es₂)
    (hl1 : es₁.length = 9) (hl2 : es₂.length = 9)
    (hagree : ∀ i ∈ S, es₁[i]? = es₂[i]?) :
    StateRel S l₁ l₂ es₁ es₂ [.st, .eff, .ctx] l₁.vm l₂.vm := by
  refine ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl, Or.inr ⟨[], rfl⟩, Or.inr ⟨[], rfl⟩, es₁, es₂, he1, he2, hl1, hl2, hagree,
    fun j _ => ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩, trivial⟩, rfl, rfl, rfl⟩

/-- An effects-only `ops` preserves `state` and `context`, reads `[]`, depends only on `effects`,
    and behaves identically on any `l₂` with the same `effects`. -/
theorem isEffectsOnly_ledgerOracle (H : Hooks) (p : Prims) (env : Env)
    {ops : List (Op Expr)} {fops : List (Op Fr)} {S : List Nat}
    (heff : effectsSlots ops = some S)
    (hreq : ops.mapM (Op.mapM (Expr.eval p env)) = some fops)
    {l₁ l₂ : LedgerState} (hl1wf : l₁.WF) (hefeq : l₁.effects = l₂.effects) :
    (ledgerOracle H fops l₁ = none ∧ ledgerOracle H fops l₂ = none) ∨
    (∃ eff' : SV, decodeEffects eff' = some eff' ∧
      ledgerOracle H fops l₁ = some ([], { l₁ with effects := eff' }) ∧
      ledgerOracle H fops l₂ = some ([], { l₂ with effects := eff' })) := by
  cases htor : fops.mapM Op.toR with
  | none => left; simp [ledgerOracle, htor]
  | some rops =>
      have hdec : decodeEffects l₁.effects = some l₁.effects := hl1wf
      cases hefl : l₁.effects with
      | null | cell _ | map _ | bmt _ _ => rw [hefl] at hdec; simp [decodeEffects] at hdec
      | array es =>
          rw [hefl] at hdec
          have hlen : es.length = 9 := by
            simp only [decodeEffects] at hdec
            split at hdec <;> simp_all
          have hefl2 : l₂.effects = .array es := hefeq ▸ hefl
          have hinit := StateRel_init (S := S) hefl hefl2 hlen hlen (fun _ _ => rfl)
          obtain ⟨hnoPop, hgo⟩ := effectsSlots_noPopeq heff
          rcases effectsSlotsGo_runR H p env ops.length ops fops rops [.st, .eff, .ctx] S l₁.vm l₂.vm
              (Nat.le_refl _) hgo (fun _ h => h) hreq htor hinit with ⟨hn1, hn2⟩ | ⟨s₁', s₂', hr1, hr2, hrel⟩
          · left; simp [ledgerOracle, htor, query, hn1, hn2]
          · rcases hrel with ⟨hstk, _, _, hreads⟩
            obtain ⟨hl1, hl2⟩ := StackRel.length hstk
            cases hs1 : s₁'.stack with
            | nil => simp [hs1] at hl1
            | cons e1 t1 =>
              cases t1 with
              | nil => simp [hs1] at hl1
              | cons e2 t2 =>
                cases t2 with
                | nil => simp [hs1] at hl1
                | cons e3 t3 =>
                  cases t3 with
                  | cons _ _ => simp [hs1] at hl1
                  | nil =>
                    cases hs2 : s₂'.stack with
                    | nil => simp [hs2] at hl2
                    | cons f1 u1 =>
                      cases u1 with
                      | nil => simp [hs2] at hl2
                      | cons f2 u2 =>
                        cases u2 with
                        | nil => simp [hs2] at hl2
                        | cons f3 u3 =>
                          cases u3 with
                          | cons _ _ => simp [hs2] at hl2
                          | nil =>
                            rw [hs1, hs2] at hstk
                            obtain ⟨⟨he1s, hf1s⟩, ⟨_, _, _, _, a1, a2, ha1, ha2, hl1, hl2, hagree, hpres⟩, _, _⟩ := hstk
                            have haeq : a1 = a2 := by
                              apply List.ext_getElem?
                              intro i
                              by_cases hi : i ∈ S
                              · exact hagree i hi
                              · exact (hpres i hi).1.trans (hpres i hi).2.symm
                            have hvaleq : e2.val = f2.val := by rw [ha1, ha2, haeq]
                            have hst1 : e1.val = l₁.state ∧ e1.strong = true := by simp [he1s]
                            have hst2 : f1.val = l₂.state ∧ f1.strong = true := by simp [hf1s]
                            have hrds1 : s₁'.reads = [] := by
                              have hrds_eq := noPopeq_runR_reads H (noPopeq_toR p env hnoPop hreq htor) hr1
                              simpa [LedgerState.vm, VmState.init] using hrds_eq
                            have hnck := noCkpt_toR (effectsSlots_noCkpt heff) hreq htor
                            have hck1 : s₁'.ckpts = [] := runR_ckpts_eq H _ rops (Nat.le_refl _) hnck _ _ hr1
                            have hck2 : s₂'.ckpts = [] := runR_ckpts_eq H _ rops (Nat.le_refl _) hnck _ _ hr2
                            cases hd : decodeEffects e2.val with
                            | none =>
                                left
                                simp [ledgerOracle, htor, query, hr1, hr2, hs1, hs2, hst1.2, hst2.2, ← hvaleq, hd]
                            | some eff' =>
                                have hpeq : popeqAligns fops = [] := noPopeq_popeqAligns p env hnoPop hreq
                                right
                                refine ⟨eff', decodeEffects_idem hd, ?_, ?_⟩
                                · simp [ledgerOracle, htor, query, hr1, hs1, hst1, hd, hpeq, readBack, hrds1, hck1]
                                · simp [ledgerOracle, htor, query, hr2, hs2, hst2, ← hvaleq, hd, hpeq, ← hreads, hrds1,
                                    readBack, hck2]

/-! ## Non-effects VM framing (`isNonEffects`) -/

private def EntryNE (l₁ l₂ : LedgerState) : NEKind → Entry → Entry → Prop
  | .eff, e₁, e₂ =>
      e₁ = { val := l₁.effects, strong := false, key := some (1, []) } ∧
      e₂ = { val := l₂.effects, strong := false, key := some (1, []) }
  | .other, e₁, e₂ => e₁ = e₂

private def StackNE (l₁ l₂ : LedgerState) : List NEKind → List Entry → List Entry → Prop
  | [], [], [] => True
  | k :: ks, e₁ :: s₁, e₂ :: s₂ => EntryNE l₁ l₂ k e₁ e₂ ∧ StackNE l₁ l₂ ks s₁ s₂
  | _, _, _ => False

private def NonEffRel (l₁ l₂ : LedgerState) (stk : List NEKind) (s₁ s₂ : VmState) : Prop :=
  StackNE l₁ l₂ stk s₁.stack s₂.stack ∧ s₁.cache = s₂.cache ∧ s₁.reads = s₂.reads

private theorem NonEffRel.push_other {l₁ l₂ stk s₁ s₂} (h : NonEffRel l₁ l₂ stk s₁ s₂) (e : Entry) :
    NonEffRel l₁ l₂ (.other :: stk) (s₁.push e) (s₂.push e) :=
  ⟨⟨rfl, h.1⟩, h.2.1, h.2.2⟩

private theorem NonEffRel.pushNew_other {l₁ l₂ stk s₁ s₂} (h : NonEffRel l₁ l₂ stk s₁ s₂) (v : SV) :
    NonEffRel l₁ l₂ (.other :: stk) (s₁.pushNew v) (s₂.pushNew v) :=
  h.push_other _

private theorem NonEffRel.push_tail {l₁ l₂ stk t₁ t₂} {s₁ s₂ : VmState}
    (ht : StackNE l₁ l₂ stk t₁ t₂) (hc : s₁.cache = s₂.cache) (hr : s₁.reads = s₂.reads) (e : Entry) :
    NonEffRel l₁ l₂ (.other :: stk) ({ s₁ with stack := t₁ }.push e) ({ s₂ with stack := t₂ }.push e) :=
  ⟨⟨rfl, ht⟩, hc, hr⟩

private theorem NonEffRel.pushNew_tail {l₁ l₂ stk t₁ t₂} {s₁ s₂ : VmState}
    (ht : StackNE l₁ l₂ stk t₁ t₂) (hc : s₁.cache = s₂.cache) (hr : s₁.reads = s₂.reads) (v : SV) :
    NonEffRel l₁ l₂ (.other :: stk) ({ s₁ with stack := t₁ }.pushNew v) ({ s₂ with stack := t₂ }.pushNew v) :=
  NonEffRel.push_tail ht hc hr _

private theorem list_replicate_add {α : Type} (x : α) :
    ∀ a b : Nat, List.replicate (a + b) x = List.replicate a x ++ List.replicate b x
  | 0, b => by simp
  | a + 1, b => by simp only [Nat.succ_add, List.replicate_succ]; rw [list_replicate_add x a b, List.cons_append]

private theorem StackNE.length {l₁ l₂} :
    ∀ {stk : List NEKind} {s₁ s₂ : List Entry},
      StackNE l₁ l₂ stk s₁ s₂ → s₁.length = stk.length ∧ s₂.length = stk.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: ks, _ :: s₁, _ :: s₂, ⟨_, hr⟩ => by
      obtain ⟨h1, h2⟩ := StackNE.length hr
      exact ⟨by simp [h1], by simp [h2]⟩

private theorem StackNE.get {l₁ l₂} :
    ∀ {stk : List NEKind} {s₁ s₂ : List Entry},
      StackNE l₁ l₂ stk s₁ s₂ → ∀ (n : Nat) {k : NEKind},
        stk[n]? = some k → ∃ e₁ e₂, s₁[n]? = some e₁ ∧ s₂[n]? = some e₂ ∧ EntryNE l₁ l₂ k e₁ e₂
  | [], _, _, _, _, _, hk => by simp at hk
  | _ :: ks, e₁ :: s₁, e₂ :: s₂, ⟨he, hr⟩, n, k, hk => by
      cases n with
      | zero => simp at hk; subst hk; exact ⟨e₁, e₂, rfl, rfl, he⟩
      | succ n' => exact StackNE.get hr n' hk

private theorem StackNE.set {l₁ l₂} :
    ∀ {stk : List NEKind} {s₁ s₂ : List Entry},
      StackNE l₁ l₂ stk s₁ s₂ → ∀ (n : Nat) {k : NEKind} {e₁ e₂ : Entry},
        EntryNE l₁ l₂ k e₁ e₂ →
        StackNE l₁ l₂ (stk.set n k) (s₁.set n e₁) (s₂.set n e₂)
  | [], [], [], _, _, _, _, _, _ => trivial
  | _ :: ks, _ :: s₁, _ :: s₂, ⟨hx, hr⟩, n, k, e₁, e₂, he => by
      cases n with
      | zero => exact ⟨he, hr⟩
      | succ n' => exact ⟨hx, StackNE.set hr n' he⟩

private theorem StackNE.append_other {l₁ l₂} :
    ∀ (xs : List Entry) {stk : List NEKind} {s₁ s₂ : List Entry},
      StackNE l₁ l₂ stk s₁ s₂ →
      StackNE l₁ l₂ (List.replicate xs.length .other ++ stk) (xs ++ s₁) (xs ++ s₂)
  | [], _, _, _, h => h
  | x :: xs, stk, s₁, s₂, h => by
      simp only [List.length_cons, List.replicate_succ, List.cons_append]
      exact ⟨rfl, StackNE.append_other xs h⟩

private theorem StackNE.popOthers_elim {l₁ l₂} :
    ∀ (n : Nat) {stk stk' : List NEKind} {s₁ s₂ : List Entry},
      popOthers n stk = some stk' → StackNE l₁ l₂ stk s₁ s₂ →
      ∃ (xs : List Entry) (t₁ t₂ : List Entry),
        xs.length = n ∧ s₁ = xs ++ t₁ ∧ s₂ = xs ++ t₂ ∧ StackNE l₁ l₂ stk' t₁ t₂
  | 0, _, _, s₁, s₂, hp, hstk => by
      simp only [popOthers, Option.some.injEq] at hp; subst hp
      exact ⟨[], s₁, s₂, rfl, rfl, rfl, hstk⟩
  | n + 1, k :: stk, stk', e₁ :: s₁, e₂ :: s₂, hp, ⟨he, hstk⟩ => by
      cases k with
      | eff => simp [popOthers] at hp
      | other =>
          have heq : e₁ = e₂ := he
          subst heq
          obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim n hp hstk
          exact ⟨e₁ :: xs, t₁, t₂, by simp [hlen], by simp [hs1], by simp [hs2], htail⟩
  | _ + 1, [], _, _, _, hp, _ => by simp [popOthers] at hp
  | _ + 1, _ :: _, _, [], _, hp, hstk => by cases hstk
  | _ + 1, _ :: _, _, _ :: _, [], hp, hstk => by cases hstk

private theorem popOthers_add :
    ∀ (a b : Nat) (stk stk' : List NEKind),
      popOthers (a + b) stk = some stk' →
      ∃ stk_mid, popOthers a stk = some stk_mid ∧ popOthers b stk_mid = some stk'
  | 0, b, stk, stk', h => ⟨stk, rfl, by simpa using h⟩
  | a + 1, b, [], _, h => by rw [Nat.succ_add] at h; simp [popOthers] at h
  | a + 1, b, .eff :: _, _, h => by rw [Nat.succ_add] at h; simp [popOthers] at h
  | a + 1, b, .other :: stk, stk', h => by
      rw [Nat.succ_add] at h
      simp only [popOthers] at h
      exact popOthers_add a b stk stk' h

theorem NonEffRel_init {l₁ l₂ : LedgerState}
    (hst : l₁.state = l₂.state) (hctx : l₁.context = l₂.context) :
    NonEffRel l₁ l₂ [.other, .eff, .other] l₁.vm l₂.vm := by
  refine ⟨?_, rfl, rfl⟩
  simp only [LedgerState.vm, VmState.init, StackNE, EntryNE, hst, hctx]
  exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial⟩

private theorem idxWalk_nonEff {l₁ l₂ : LedgerState} (cached pushPath : Bool) :
    ∀ (keys : List Entry) (stk' : List NEKind) (s₁ s₂ : VmState) (curr : Entry),
      NonEffRel l₁ l₂ stk' s₁ s₂ →
      (idxWalk cached pushPath keys s₁ curr = none ∧ idxWalk cached pushPath keys s₂ curr = none) ∨
      (∃ s₁' s₂',
        idxWalk cached pushPath keys s₁ curr = some s₁' ∧
        idxWalk cached pushPath keys s₂ curr = some s₂' ∧
        NonEffRel l₁ l₂ (List.replicate (if pushPath then 2 * keys.length + 1 else 1) .other ++ stk') s₁' s₂')
  | [], stk', s₁, s₂, curr, hrel => by
      right
      refine ⟨s₁.push curr, s₂.push curr, rfl, rfl, ?_⟩
      have hlen : (if pushPath then 2 * ([] : List Entry).length + 1 else 1) = 1 := by
        cases pushPath <;> rfl
      rw [hlen]
      exact ⟨⟨rfl, hrel.1⟩, hrel.2.1, hrel.2.2⟩
  | key :: keys, stk', s₁, s₂, curr, hrel => by
      cases pushPath
      · simp only [idxWalk, Bool.false_eq_true, ite_false, Option.bind_eq_bind]
        cases hka : key.val.asCell with
        | none => left; simp
        | some kv =>
            simp only [Option.bind_some]
            cases hio : idxOne s₁.cache curr kv cached with
            | none => left; simp [← hrel.2.1, hio]
            | some p_io =>
                rcases p_io with ⟨c', curr'⟩
                have hio2 : idxOne s₂.cache curr kv cached = some (c', curr') := by
                  rw [← hrel.2.1]; exact hio
                simp only [hio, hio2, Option.bind_some]
                exact idxWalk_nonEff cached false keys stk' { s₁ with cache := c' }
                  { s₂ with cache := c' } curr' ⟨hrel.1, rfl, hrel.2.2⟩
      · simp only [idxWalk, ite_true, Option.bind_eq_bind]
        cases hka : key.val.asCell with
        | none => left; simp
        | some kv =>
            simp only [Option.bind_some]
            have hsc : ((s₂.push curr).push { key with key := none }).cache =
                ((s₁.push curr).push { key with key := none }).cache := hrel.2.1.symm
            cases hio : idxOne ((s₁.push curr).push { key with key := none }).cache curr kv cached with
            | none =>
                left; simp [hio, hsc]
            | some p_io =>
                rcases p_io with ⟨c', curr'⟩
                have hio2 : idxOne ((s₂.push curr).push { key with key := none }).cache curr kv cached =
                    some (c', curr') := by
                  rw [hsc]; exact hio
                simp only [hio, hio2, Option.bind_some]
                have hrec := idxWalk_nonEff cached true keys (.other :: .other :: stk')
                  { (s₁.push curr).push { key with key := none } with cache := c' }
                  { (s₂.push curr).push { key with key := none } with cache := c' }
                  curr' ⟨⟨rfl, rfl, hrel.1⟩, rfl, hrel.2.2⟩
                rcases hrec with ⟨hn1, hn2⟩ | ⟨r₁, r₂, hs1, hs2, hrel'⟩
                · left; exact ⟨hn1, hn2⟩
                · right
                  refine ⟨r₁, r₂, hs1, hs2, ?_⟩
                  simp only [ite_true, List.length_cons] at hrel' ⊢
                  rw [show 2 * (keys.length + 1) + 1 = (2 * keys.length + 1) + 2 from by omega,
                    list_replicate_add, List.append_assoc]
                  exact hrel'

private theorem insLoop_succ_frame (cached : Bool) (n : Nat) (s : VmState) (k c : Entry)
    (t : List Entry) (curr : Entry) (cc : CTree) (hs : s.stack = k :: c :: t) :
    insLoop cached (n + 1) s curr cc =
      (insLoop cached 1 { stack := [k, c], cache := s.cache, reads := s.reads } curr cc).bind
        fun (_, curr', cc') => insLoop cached n { s with stack := t } curr' cc' := by
  have hp1 : s.pop = some (k, { s with stack := c :: t }) := by cases s; simp at hs; subst hs; rfl
  have hp2 : ({ s with stack := c :: t } : VmState).pop = some (c, { s with stack := t }) := by
    cases s; rfl
  have h1p1 : ({ stack := [k, c], cache := s.cache, reads := s.reads } : VmState).pop =
      some (k, { stack := [c], cache := s.cache, reads := s.reads }) := rfl
  have h1p2 : ({ stack := [c], cache := s.cache, reads := s.reads } : VmState).pop =
      some (c, { stack := [], cache := s.cache, reads := s.reads }) := rfl
  simp only [insLoop, Option.bind_eq_bind, hp1, hp2, h1p1, h1p2, Option.bind_some]
  cases hk : k.val.asCell with
  | none => rfl
  | some kv =>
      simp only [Option.bind_some]
      cases hc : c.val with
      | cell _ | null =>
          simp only
          split <;> simp [Option.bind_none]
      | array es =>
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
          cases hku : kv.toU8 with
          | none => rfl
          | some i =>
              simp only [Option.bind_some]
              by_cases hlt : i < es.length <;> simp [hlt, insLoop]
      | map m =>
          simp only
          split <;> simp [insLoop]
      | bmt h leaves =>
          simp only
          by_cases hguard : (cached && !s.cache.contains (c.key.push kv)) = true
          · simp [hguard, Option.bind_none]
          · simp only [hguard, Bool.not_false, Bool.and_true, ite_false]
            cases hku : kv.toU64 with
            | none => rfl
            | some i =>
                simp only [Option.bind_some]
                by_cases hbd : h < 64 ∧ 2 ^ h ≤ i
                · simp [hbd]
                · simp only [hbd, ite_false]
                  cases hca : curr.val.asCell with
                  | none => rfl
                  | some cv =>
                      simp only [Option.bind_some]
                      cases hch : cv.toHash <;> simp [insLoop]

private theorem insLoop_nonEff {l₁ l₂ : LedgerState} (cached : Bool) :
    ∀ (n : Nat) (stk stk' : List NEKind) (s₁ s₂ : VmState) (curr : Entry) (cc : CTree),
      popOthers (2 * n) stk = some stk' →
      NonEffRel l₁ l₂ stk s₁ s₂ →
      (insLoop cached n s₁ curr cc = none ∧ insLoop cached n s₂ curr cc = none) ∨
      (∃ s₁' s₂' curr' cc',
        insLoop cached n s₁ curr cc = some (s₁', curr', cc') ∧
        insLoop cached n s₂ curr cc = some (s₂', curr', cc') ∧
        NonEffRel l₁ l₂ stk' s₁' s₂')
  | 0, stk, stk', s₁, s₂, curr, cc, hp, hrel => by
      simp only [Nat.mul_zero, popOthers, Option.some.injEq] at hp; subst hp
      right; exact ⟨s₁, s₂, curr, cc, rfl, rfl, hrel⟩
  | n + 1, stk, stk', s₁, s₂, curr, cc, hp, hrel => by
      have hp' : popOthers (2 + 2 * n) stk = some stk' := by
        simpa [Nat.mul_succ, Nat.add_comm] using hp
      obtain ⟨stk_mid, hp2, hp2n⟩ := popOthers_add 2 (2 * n) stk stk' hp'
      obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 2 hp2 hrel.1
      rcases xs with _ | ⟨k, _ | ⟨c, _ | _⟩⟩ <;> try (simp at hlen; done)
      have hstate_eq : ({ stack := [k, c], cache := s₂.cache, reads := s₂.reads } : VmState) =
          { stack := [k, c], cache := s₁.cache, reads := s₁.reads } := by
        simp [hrel.2.1, hrel.2.2]
      rw [insLoop_succ_frame cached n s₁ k c t₁ curr cc hs1,
        insLoop_succ_frame cached n s₂ k c t₂ curr cc hs2, hstate_eq]
      cases h1 : insLoop cached 1 { stack := [k, c], cache := s₁.cache, reads := s₁.reads } curr cc with
      | none => left; simp
      | some res1 =>
          rcases res1 with ⟨_, curr', cc'⟩
          simp only [Option.bind_some]
          exact insLoop_nonEff cached n stk_mid stk' { s₁ with stack := t₁ } { s₂ with stack := t₂ }
            curr' cc' hp2n ⟨htail, hrel.2.1, hrel.2.2⟩

private theorem filter_key_values (xs : List AV) {q : Key → Bool} (hq : ∀ v, q (.value v) = false) :
    (xs.map Key.value).filter q = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.filter_cons, hq x, ih]

private theorem filter_key_stack {q : Key → Bool} (hq : q .stack = true) :
    [Key.stack].filter q = [Key.stack] := by
  simp [List.filter_cons, hq]

private theorem foldl_key_values (xs : List AV) (acc st : List Entry)
    {step : List Entry × List Entry → Key → List Entry × List Entry}
    (hs : ∀ a s v, step (a, s) (.value v) = (a ++ [{ val := .cell v, strong := false, key := none }], s)) :
    List.foldl step (acc, st) (xs.map Key.value) =
      (acc ++ xs.map (fun v => { val := .cell v, strong := false, key := none }), st) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons, hs, ih,
        List.append_assoc, List.cons_append, List.nil_append]

private theorem stepNonEffOp_rel {l₁ l₂ : LedgerState} (p : Prims) (H : Hooks) (env : Env)
    {op : Op Expr} {fop : Op Fr} {rop : ROp} {stk stk' : List NEKind} {s₁ s₂ : VmState}
    (hstep : stepNonEffOp op stk = some stk')
    (hm : op.mapM (Expr.eval p env) = some fop)
    (htor : Op.toR fop = some rop)
    (hrel : NonEffRel l₁ l₂ stk s₁ s₂) :
    (rop.exec H s₁ = none ∧ rop.exec H s₂ = none) ∨
    (∃ s₁' s₂',
      rop.exec H s₁ = some (s₁', 0) ∧
      rop.exec H s₂ = some (s₂', 0) ∧
      NonEffRel l₁ l₂ stk' s₁' s₂') := by
  obtain ⟨hl1, hl2⟩ := StackNE.length hrel.1
  have hlen_eq : s₁.stack.length = s₂.stack.length := hl1.trans hl2.symm
  by_cases hreq : s₁.stack.length < rop.stackReq
  · left
    have hreq2 : s₂.stack.length < rop.stackReq := hlen_eq ▸ hreq
    simp [ROp.exec, hreq, hreq2]
  · have hreq2 : ¬(s₂.stack.length < rop.stackReq) := hlen_eq ▸ hreq
    cases op with
    | branch _ | jmp _ => simp [stepNonEffOp] at hstep
    | ckpt => simp [stepNonEffOp] at hstep
    | swap n =>
        simp only [stepNonEffOp, swapNE, Option.bind_eq_bind] at hstep
        cases hk0 : stk[0]? with
        | none => simp [hk0] at hstep
        | some k0 =>
          cases hkn : stk[n + 1]? with
          | none => simp [hk0, hkn] at hstep
          | some kn =>
            simp only [hk0, hkn, Option.bind_some, Option.pure_def, Option.some.injEq] at hstep
            subst hstep
            simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
            simp only [Op.toR, Option.some.injEq] at htor; subst htor
            obtain ⟨e0₁, e0₂, he01, he02, hk0rel⟩ := StackNE.get hrel.1 0 hk0
            obtain ⟨en₁, en₂, hen1, hen2, hknrel⟩ := StackNE.get hrel.1 (n + 1) hkn
            right
            refine ⟨{ s₁ with stack := (s₁.stack.set 0 en₁).set (n + 1) e0₁ },
              { s₂ with stack := (s₂.stack.set 0 en₂).set (n + 1) e0₂ },
              ?_, ?_, ⟨StackNE.set (StackNE.set hrel.1 0 hknrel) (n + 1) hk0rel, hrel.2.1, hrel.2.2⟩⟩
            · simp [ROp.exec, hreq, he01, hen1]
            · simp [ROp.exec, hreq2, he02, hen2]
    | dup n =>
        simp only [stepNonEffOp, Option.map_eq_map] at hstep
        cases hkn : stk[n]? with
        | none => simp [hkn] at hstep
        | some kn =>
          simp only [hkn, Option.map_some, Option.some.injEq] at hstep; subst hstep
          simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.some.injEq] at htor; subst htor
          obtain ⟨e₁, e₂, he1, he2, hknrel⟩ := StackNE.get hrel.1 n hkn
          right
          exact ⟨s₁.push e₁, s₂.push e₂, by simp [ROp.exec, hreq, he1], by simp [ROp.exec, hreq2, he2],
            ⟨⟨hknrel, hrel.1⟩, hrel.2.1, hrel.2.2⟩⟩
    | push storage a =>
        simp only [stepNonEffOp, Option.some.injEq] at hstep; subst hstep
        simp only [Op.mapM, Option.bind_eq_bind] at hm
        cases ha : a.mapM (Expr.eval p env) with
        | none => simp [ha] at hm
        | some fa =>
          simp only [ha, Option.bind_some, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.bind_eq_bind] at htor
          cases hav : AV.ofAligned fa with
          | none => simp [hav] at htor
          | some av =>
            simp only [hav, Option.bind_some, Option.pure_def, Option.some.injEq] at htor; subst htor
            right
            let e : Entry := { val := .cell av, strong := storage, key := none }
            exact ⟨s₁.push e, s₂.push e, by simp [ROp.exec, hreq, e], by simp [ROp.exec, hreq2, e],
              ⟨⟨rfl, hrel.1⟩, hrel.2.1, hrel.2.2⟩⟩
    | pushNull storage =>
        simp only [stepNonEffOp, Option.some.injEq] at hstep; subst hstep
        simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
        simp only [Op.toR, Option.some.injEq] at htor; subst htor
        right
        let e : Entry := { val := .null, strong := storage, key := none }
        exact ⟨s₁.push e, s₂.push e, by simp [ROp.exec, hreq, e], by simp [ROp.exec, hreq2, e],
          ⟨⟨rfl, hrel.1⟩, hrel.2.1, hrel.2.2⟩⟩
    | pushState storage v =>
        simp only [stepNonEffOp, Option.some.injEq] at hstep; subst hstep
        simp only [Op.mapM, Option.bind_eq_bind] at hm
        cases hv : v.mapM (Expr.eval p env) with
        | none => simp [hv] at hm
        | some fv =>
          simp only [hv, Option.bind_some, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.bind_eq_bind] at htor
          cases hsv : SV.ofLit fv with
          | none => simp [hsv] at htor
          | some sv =>
            simp only [hsv, Option.bind_some, Option.pure_def, Option.some.injEq] at htor; subst htor
            right
            let e : Entry := { val := sv, strong := storage, key := none }
            exact ⟨s₁.push e, s₂.push e, by simp [ROp.exec, hreq, e], by simp [ROp.exec, hreq2, e],
              ⟨⟨rfl, hrel.1⟩, hrel.2.1, hrel.2.2⟩⟩
    | pop | log =>
        simp only [stepNonEffOp] at hstep
        obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 1 hstep hrel.1
        rcases xs with _ | ⟨e, _ | _⟩ <;> try (simp at hlen; done)
        have hp1 : s₁.pop = some (e, { s₁ with stack := t₁ }) := by cases s₁; simp at hs1; subst hs1; rfl
        have hp2 : s₂.pop = some (e, { s₂ with stack := t₂ }) := by cases s₂; simp at hs2; subst hs2; rfl
        simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
        simp only [Op.toR, Option.some.injEq] at htor; subst htor
        right; exact ⟨{ s₁ with stack := t₁ }, { s₂ with stack := t₂ },
          by simp [ROp.exec, hreq, hp1], by simp [ROp.exec, hreq2, hp2], ⟨htail, hrel.2.1, hrel.2.2⟩⟩
    | popeq _ _ result =>
        simp only [stepNonEffOp] at hstep
        obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 1 hstep hrel.1
        rcases xs with _ | ⟨e, _ | _⟩ <;> try (simp at hlen; done)
        have hp1 : s₁.pop = some (e, { s₁ with stack := t₁ }) := by cases s₁; simp at hs1; subst hs1; rfl
        have hp2 : s₂.pop = some (e, { s₂ with stack := t₂ }) := by cases s₂; simp at hs2; subst hs2; rfl
        simp only [Op.mapM, Option.bind_eq_bind] at hm
        cases hr_res : result.mapM (Expr.eval p env) with
        | none => simp [hr_res] at hm
        | some _ =>
          simp only [hr_res, Option.bind_some, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.some.injEq] at htor; subst htor
          have hpc1 : s₁.popCell = e.val.asCell.bind fun v => pure (v, { s₁ with stack := t₁ }) := by
            simp [VmState.popCell, hp1]
          have hpc2 : s₂.popCell = e.val.asCell.bind fun v => pure (v, { s₂ with stack := t₂ }) := by
            simp [VmState.popCell, hp2]
          cases hac : e.val.asCell with
          | none => left; simp [ROp.exec, hreq, hreq2, hpc1, hpc2, hac]
          | some v =>
            right; refine ⟨{ s₁ with stack := t₁, reads := s₁.reads ++ [v] },
              { s₂ with stack := t₂, reads := s₂.reads ++ [v] }, ?_, ?_,
              ⟨htail, hrel.2.1, by simp [hrel.2.2]⟩⟩ <;>
              simp [ROp.exec, hreq, hreq2, hpc1, hpc2, hac]
    | addi expr =>
        simp only [stepNonEffOp] at hstep
        cases hp0 : popOthers 1 stk with
        | none => simp [hp0] at hstep
        | some stk0 =>
          simp only [hp0, Option.map_some, Option.some.injEq] at hstep; subst hstep
          obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 1 hp0 hrel.1
          rcases xs with _ | ⟨e, _ | _⟩ <;> try (simp at hlen; done)
          have hp1 : s₁.pop = some (e, { s₁ with stack := t₁ }) := by cases s₁; simp at hs1; subst hs1; rfl
          have hp2 : s₂.pop = some (e, { s₂ with stack := t₂ }) := by cases s₂; simp at hs2; subst hs2; rfl
          have hpc1 : s₁.popCell = e.val.asCell.bind fun v => pure (v, { s₁ with stack := t₁ }) := by
            simp [VmState.popCell, hp1]
          have hpc2 : s₂.popCell = e.val.asCell.bind fun v => pure (v, { s₂ with stack := t₂ }) := by
            simp [VmState.popCell, hp2]
          simp only [Op.mapM, Option.bind_eq_bind] at hm
          cases hev : Expr.eval p env expr with | none => simp [hev] at hm | some iv =>
          simp only [hev, Option.bind_some, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.bind_eq_bind] at htor
          cases him : immOf iv with | none => simp [him] at htor | some imm =>
          simp only [him, Option.bind_some, Option.pure_def, Option.some.injEq] at htor; subst htor
          cases hac : e.val.asCell with
          | none => left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1, hpc2, hac]
          | some cv =>
            cases hu : cv.toU64 with
            | none => left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1, hpc2, hac, hu]
            | some a =>
              by_cases hlt : a + imm < 2 ^ 64
              · right; refine ⟨{ s₁ with stack := t₁ }.pushNew (.cell (AV.ofU64 (a + imm))),
                    { s₂ with stack := t₂ }.pushNew (.cell (AV.ofU64 (a + imm))),
                    by simp [ROp.exec, hreq, VmState.popU64, hpc1, hac, hu, hlt],
                    by simp [ROp.exec, hreq2, VmState.popU64, hpc2, hac, hu, hlt],
                    NonEffRel.pushNew_tail htail hrel.2.1 hrel.2.2 _⟩
              · left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1, hpc2, hac, hu, hlt]
    | subi expr =>
        simp only [stepNonEffOp] at hstep
        cases hp0 : popOthers 1 stk with
        | none => simp [hp0] at hstep
        | some stk0 =>
          simp only [hp0, Option.map_some, Option.some.injEq] at hstep; subst hstep
          obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 1 hp0 hrel.1
          rcases xs with _ | ⟨e, _ | _⟩ <;> try (simp at hlen; done)
          have hp1 : s₁.pop = some (e, { s₁ with stack := t₁ }) := by cases s₁; simp at hs1; subst hs1; rfl
          have hp2 : s₂.pop = some (e, { s₂ with stack := t₂ }) := by cases s₂; simp at hs2; subst hs2; rfl
          have hpc1 : s₁.popCell = e.val.asCell.bind fun v => pure (v, { s₁ with stack := t₁ }) := by
            simp [VmState.popCell, hp1]
          have hpc2 : s₂.popCell = e.val.asCell.bind fun v => pure (v, { s₂ with stack := t₂ }) := by
            simp [VmState.popCell, hp2]
          simp only [Op.mapM, Option.bind_eq_bind] at hm
          cases hev : Expr.eval p env expr with | none => simp [hev] at hm | some iv =>
          simp only [hev, Option.bind_some, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.bind_eq_bind] at htor
          cases him : immOf iv with | none => simp [him] at htor | some imm =>
          simp only [him, Option.bind_some, Option.pure_def, Option.some.injEq] at htor; subst htor
          cases hac : e.val.asCell with
          | none => left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1, hpc2, hac]
          | some cv =>
            cases hu : cv.toU64 with
            | none => left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1, hpc2, hac, hu]
            | some a =>
              by_cases hle : imm ≤ a
              · right; refine ⟨{ s₁ with stack := t₁ }.pushNew (.cell (AV.ofU64 (a - imm))),
                    { s₂ with stack := t₂ }.pushNew (.cell (AV.ofU64 (a - imm))),
                    by simp [ROp.exec, hreq, VmState.popU64, hpc1, hac, hu, hle],
                    by simp [ROp.exec, hreq2, VmState.popU64, hpc2, hac, hu, hle],
                    NonEffRel.pushNew_tail htail hrel.2.1 hrel.2.2 _⟩
              · left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1, hpc2, hac, hu, hle]
    | neg =>
        simp only [stepNonEffOp] at hstep
        cases hp0 : popOthers 1 stk with
        | none => simp [hp0] at hstep
        | some stk0 =>
          simp only [hp0, Option.map_some, Option.some.injEq] at hstep; subst hstep
          obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 1 hp0 hrel.1
          rcases xs with _ | ⟨e, _ | _⟩ <;> try (simp at hlen; done)
          have hp1 : s₁.pop = some (e, { s₁ with stack := t₁ }) := by cases s₁; simp at hs1; subst hs1; rfl
          have hp2 : s₂.pop = some (e, { s₂ with stack := t₂ }) := by cases s₂; simp at hs2; subst hs2; rfl
          have hpc1 : s₁.popCell = e.val.asCell.bind fun v => pure (v, { s₁ with stack := t₁ }) := by
            simp [VmState.popCell, hp1]
          have hpc2 : s₂.popCell = e.val.asCell.bind fun v => pure (v, { s₂ with stack := t₂ }) := by
            simp [VmState.popCell, hp2]
          simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.some.injEq] at htor; subst htor
          cases hac : e.val.asCell with
          | none => left; simp [ROp.exec, hreq, hreq2, VmState.popBool, hpc1, hpc2, hac]
          | some cv =>
            cases hb : cv.toBool with
            | none => left; simp [ROp.exec, hreq, hreq2, VmState.popBool, hpc1, hpc2, hac, hb]
            | some b =>
              right; refine ⟨{ s₁ with stack := t₁ }.pushNew (.cell (AV.ofBool !b)),
                { s₂ with stack := t₂ }.pushNew (.cell (AV.ofBool !b)),
                by simp [ROp.exec, hreq, VmState.popBool, hpc1, hac, hb],
                by simp [ROp.exec, hreq2, VmState.popBool, hpc2, hac, hb],
                NonEffRel.pushNew_tail htail hrel.2.1 hrel.2.2 _⟩
    | type =>
        simp only [stepNonEffOp] at hstep
        cases hp0 : popOthers 1 stk with
        | none => simp [hp0] at hstep
        | some stk0 =>
          simp only [hp0, Option.map_some, Option.some.injEq] at hstep; subst hstep
          obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 1 hp0 hrel.1
          rcases xs with _ | ⟨e, _ | _⟩ <;> try (simp at hlen; done)
          have hp1 : s₁.pop = some (e, { s₁ with stack := t₁ }) := by cases s₁; simp at hs1; subst hs1; rfl
          have hp2 : s₂.pop = some (e, { s₂ with stack := t₂ }) := by cases s₂; simp at hs2; subst hs2; rfl
          simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.some.injEq] at htor; subst htor
          cases ht : typeTag e.val with
          | none => left; simp [ROp.exec, hreq, hreq2, hp1, hp2, ht]
          | some t =>
            right; refine ⟨{ s₁ with stack := t₁ }.pushNew (.cell (AV.ofU8 t)),
              { s₂ with stack := t₂ }.pushNew (.cell (AV.ofU8 t)),
              by simp [ROp.exec, hreq, hp1, ht],
              by simp [ROp.exec, hreq2, hp2, ht], NonEffRel.pushNew_tail htail hrel.2.1 hrel.2.2 _⟩
    | size =>
        simp only [stepNonEffOp] at hstep
        cases hp0 : popOthers 1 stk with
        | none => simp [hp0] at hstep
        | some stk0 =>
          simp only [hp0, Option.map_some, Option.some.injEq] at hstep; subst hstep
          obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 1 hp0 hrel.1
          rcases xs with _ | ⟨e, _ | _⟩ <;> try (simp at hlen; done)
          have hp1 : s₁.pop = some (e, { s₁ with stack := t₁ }) := by cases s₁; simp at hs1; subst hs1; rfl
          have hp2 : s₂.pop = some (e, { s₂ with stack := t₂ }) := by cases s₂; simp at hs2; subst hs2; rfl
          simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.some.injEq] at htor; subst htor
          cases hev : e.val with
          | cell _ | null => left; simp [ROp.exec, hreq, hreq2, hp1, hp2, hev]
          | map m =>
            right; refine ⟨{ s₁ with stack := t₁ }.pushNew (.cell (AV.ofU64 m.length)),
              { s₂ with stack := t₂ }.pushNew (.cell (AV.ofU64 m.length)),
              by simp [ROp.exec, hreq, hp1, hev],
              by simp [ROp.exec, hreq2, hp2, hev], NonEffRel.pushNew_tail htail hrel.2.1 hrel.2.2 _⟩
          | bmt h _ =>
            right; refine ⟨{ s₁ with stack := t₁ }.pushNew (.cell (AV.ofU64 h)),
              { s₂ with stack := t₂ }.pushNew (.cell (AV.ofU64 h)),
              by simp [ROp.exec, hreq, hp1, hev],
              by simp [ROp.exec, hreq2, hp2, hev], NonEffRel.pushNew_tail htail hrel.2.1 hrel.2.2 _⟩
          | array es =>
            right; refine ⟨{ s₁ with stack := t₁ }.pushNew (.cell (AV.ofU64 es.length)),
              { s₂ with stack := t₂ }.pushNew (.cell (AV.ofU64 es.length)),
              by simp [ROp.exec, hreq, hp1, hev],
              by simp [ROp.exec, hreq2, hp2, hev], NonEffRel.pushNew_tail htail hrel.2.1 hrel.2.2 _⟩
    | root =>
        simp only [stepNonEffOp] at hstep
        cases hp0 : popOthers 1 stk with
        | none => simp [hp0] at hstep
        | some stk0 =>
          simp only [hp0, Option.map_some, Option.some.injEq] at hstep; subst hstep
          obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 1 hp0 hrel.1
          rcases xs with _ | ⟨e, _ | _⟩ <;> try (simp at hlen; done)
          have hp1 : s₁.pop = some (e, { s₁ with stack := t₁ }) := by cases s₁; simp at hs1; subst hs1; rfl
          have hp2 : s₂.pop = some (e, { s₂ with stack := t₂ }) := by cases s₂; simp at hs2; subst hs2; rfl
          simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.some.injEq] at htor; subst htor
          cases hev : e.val with
          | cell _ | null | array _ | map _ => left; simp [ROp.exec, hreq, hreq2, hp1, hp2, hev]
          | bmt bh bl =>
            cases hr : H.root bh bl with
            | none => left; simp [ROp.exec, hreq, hreq2, hp1, hp2, hev, hr]
            | some rv =>
              right; refine ⟨{ s₁ with stack := t₁ }.pushNew (.cell rv),
                { s₂ with stack := t₂ }.pushNew (.cell rv),
                by simp [ROp.exec, hreq, hp1, hev, hr],
                by simp [ROp.exec, hreq2, hp2, hev, hr], NonEffRel.pushNew_tail htail hrel.2.1 hrel.2.2 _⟩
    | add =>
        simp only [stepNonEffOp] at hstep
        cases hp0 : popOthers 2 stk with
        | none => simp [hp0] at hstep
        | some stk0 =>
          simp only [hp0, Option.map_some, Option.some.injEq] at hstep; subst hstep
          obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 2 hp0 hrel.1
          rcases xs with _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩ <;> try (simp at hlen; done)
          have hp1_1 : s₁.pop = some (e1, { s₁ with stack := e2 :: t₁ }) := by cases s₁; simp at hs1; subst hs1; rfl
          have hp2_1 : s₂.pop = some (e1, { s₂ with stack := e2 :: t₂ }) := by cases s₂; simp at hs2; subst hs2; rfl
          have hp1_2 : ({ s₁ with stack := e2 :: t₁ } : VmState).pop = some (e2, { s₁ with stack := t₁ }) := by cases s₁; rfl
          have hp2_2 : ({ s₂ with stack := e2 :: t₂ } : VmState).pop = some (e2, { s₂ with stack := t₂ }) := by cases s₂; rfl
          have hpc1_1 : s₁.popCell = e1.val.asCell.bind fun v => pure (v, { s₁ with stack := e2 :: t₁ }) := by simp [VmState.popCell, hp1_1]
          have hpc2_1 : s₂.popCell = e1.val.asCell.bind fun v => pure (v, { s₂ with stack := e2 :: t₂ }) := by simp [VmState.popCell, hp2_1]
          have hpc1_2 : ({ s₁ with stack := e2 :: t₁ } : VmState).popCell = e2.val.asCell.bind fun v => pure (v, { s₁ with stack := t₁ }) := by simp [VmState.popCell, hp1_2]
          have hpc2_2 : ({ s₂ with stack := e2 :: t₂ } : VmState).popCell = e2.val.asCell.bind fun v => pure (v, { s₂ with stack := t₂ }) := by simp [VmState.popCell, hp2_2]
          simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.some.injEq] at htor; subst htor
          cases hac1 : e1.val.asCell with
          | none => left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1_1, hpc2_1, hac1]
          | some cv1 =>
            cases hu1 : cv1.toU64 with
            | none => left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1_1, hpc2_1, hac1, hu1]
            | some a =>
              cases hac2 : e2.val.asCell with
              | none => left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1_1, hpc2_1, hpc1_2, hpc2_2, hac1, hu1, hac2]
              | some cv2 =>
                cases hu2 : cv2.toU64 with
                | none => left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1_1, hpc2_1, hpc1_2, hpc2_2, hac1, hu1, hac2, hu2]
                | some b =>
                  by_cases hlt : a + b < 2 ^ 64
                  · right; refine ⟨{ s₁ with stack := t₁ }.pushNew (.cell (AV.ofU64 (a + b))),
                      { s₂ with stack := t₂ }.pushNew (.cell (AV.ofU64 (a + b))),
                      by simp [ROp.exec, hreq, VmState.popU64, hpc1_1, hpc1_2, hac1, hu1, hac2, hu2, hlt],
                      by simp [ROp.exec, hreq2, VmState.popU64, hpc2_1, hpc2_2, hac1, hu1, hac2, hu2, hlt],
                      NonEffRel.pushNew_tail htail hrel.2.1 hrel.2.2 _⟩
                  · left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1_1, hpc2_1, hpc1_2, hpc2_2, hac1, hu1, hac2, hu2, hlt]
    | sub =>
        simp only [stepNonEffOp] at hstep
        cases hp0 : popOthers 2 stk with
        | none => simp [hp0] at hstep
        | some stk0 =>
          simp only [hp0, Option.map_some, Option.some.injEq] at hstep; subst hstep
          obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 2 hp0 hrel.1
          rcases xs with _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩ <;> try (simp at hlen; done)
          have hp1_1 : s₁.pop = some (e1, { s₁ with stack := e2 :: t₁ }) := by cases s₁; simp at hs1; subst hs1; rfl
          have hp2_1 : s₂.pop = some (e1, { s₂ with stack := e2 :: t₂ }) := by cases s₂; simp at hs2; subst hs2; rfl
          have hp1_2 : ({ s₁ with stack := e2 :: t₁ } : VmState).pop = some (e2, { s₁ with stack := t₁ }) := by cases s₁; rfl
          have hp2_2 : ({ s₂ with stack := e2 :: t₂ } : VmState).pop = some (e2, { s₂ with stack := t₂ }) := by cases s₂; rfl
          have hpc1_1 : s₁.popCell = e1.val.asCell.bind fun v => pure (v, { s₁ with stack := e2 :: t₁ }) := by simp [VmState.popCell, hp1_1]
          have hpc2_1 : s₂.popCell = e1.val.asCell.bind fun v => pure (v, { s₂ with stack := e2 :: t₂ }) := by simp [VmState.popCell, hp2_1]
          have hpc1_2 : ({ s₁ with stack := e2 :: t₁ } : VmState).popCell = e2.val.asCell.bind fun v => pure (v, { s₁ with stack := t₁ }) := by simp [VmState.popCell, hp1_2]
          have hpc2_2 : ({ s₂ with stack := e2 :: t₂ } : VmState).popCell = e2.val.asCell.bind fun v => pure (v, { s₂ with stack := t₂ }) := by simp [VmState.popCell, hp2_2]
          simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.some.injEq] at htor; subst htor
          cases hac1 : e1.val.asCell with
          | none => left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1_1, hpc2_1, hac1]
          | some cv1 =>
            cases hu1 : cv1.toU64 with
            | none => left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1_1, hpc2_1, hac1, hu1]
            | some a =>
              cases hac2 : e2.val.asCell with
              | none => left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1_1, hpc2_1, hpc1_2, hpc2_2, hac1, hu1, hac2]
              | some cv2 =>
                cases hu2 : cv2.toU64 with
                | none => left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1_1, hpc2_1, hpc1_2, hpc2_2, hac1, hu1, hac2, hu2]
                | some b =>
                  by_cases hle : a ≤ b
                  · right; refine ⟨{ s₁ with stack := t₁ }.pushNew (.cell (AV.ofU64 (b - a))),
                      { s₂ with stack := t₂ }.pushNew (.cell (AV.ofU64 (b - a))),
                      by simp [ROp.exec, hreq, VmState.popU64, hpc1_1, hpc1_2, hac1, hu1, hac2, hu2, hle],
                      by simp [ROp.exec, hreq2, VmState.popU64, hpc2_1, hpc2_2, hac1, hu1, hac2, hu2, hle],
                      NonEffRel.pushNew_tail htail hrel.2.1 hrel.2.2 _⟩
                  · left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1_1, hpc2_1, hpc1_2, hpc2_2, hac1, hu1, hac2, hu2, hle]
    | lt =>
        simp only [stepNonEffOp] at hstep
        cases hp0 : popOthers 2 stk with
        | none => simp [hp0] at hstep
        | some stk0 =>
          simp only [hp0, Option.map_some, Option.some.injEq] at hstep; subst hstep
          obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 2 hp0 hrel.1
          rcases xs with _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩ <;> try (simp at hlen; done)
          have hp1_1 : s₁.pop = some (e1, { s₁ with stack := e2 :: t₁ }) := by cases s₁; simp at hs1; subst hs1; rfl
          have hp2_1 : s₂.pop = some (e1, { s₂ with stack := e2 :: t₂ }) := by cases s₂; simp at hs2; subst hs2; rfl
          have hp1_2 : ({ s₁ with stack := e2 :: t₁ } : VmState).pop = some (e2, { s₁ with stack := t₁ }) := by cases s₁; rfl
          have hp2_2 : ({ s₂ with stack := e2 :: t₂ } : VmState).pop = some (e2, { s₂ with stack := t₂ }) := by cases s₂; rfl
          have hpc1_1 : s₁.popCell = e1.val.asCell.bind fun v => pure (v, { s₁ with stack := e2 :: t₁ }) := by simp [VmState.popCell, hp1_1]
          have hpc2_1 : s₂.popCell = e1.val.asCell.bind fun v => pure (v, { s₂ with stack := e2 :: t₂ }) := by simp [VmState.popCell, hp2_1]
          have hpc1_2 : ({ s₁ with stack := e2 :: t₁ } : VmState).popCell = e2.val.asCell.bind fun v => pure (v, { s₁ with stack := t₁ }) := by simp [VmState.popCell, hp1_2]
          have hpc2_2 : ({ s₂ with stack := e2 :: t₂ } : VmState).popCell = e2.val.asCell.bind fun v => pure (v, { s₂ with stack := t₂ }) := by simp [VmState.popCell, hp2_2]
          simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.some.injEq] at htor; subst htor
          cases hac1 : e1.val.asCell with
          | none => left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1_1, hpc2_1, hac1]
          | some cv1 =>
            cases hu1 : cv1.toU64 with
            | none => left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1_1, hpc2_1, hac1, hu1]
            | some b =>
              cases hac2 : e2.val.asCell with
              | none => left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1_1, hpc2_1, hpc1_2, hpc2_2, hac1, hu1, hac2]
              | some cv2 =>
                cases hu2 : cv2.toU64 with
                | none => left; simp [ROp.exec, hreq, hreq2, VmState.popU64, hpc1_1, hpc2_1, hpc1_2, hpc2_2, hac1, hu1, hac2, hu2]
                | some a =>
                  right; refine ⟨{ s₁ with stack := t₁ }.pushNew (.cell (AV.ofBool (decide (a < b)))),
                    { s₂ with stack := t₂ }.pushNew (.cell (AV.ofBool (decide (a < b)))),
                    by simp [ROp.exec, hreq, VmState.popU64, hpc1_1, hpc1_2, hac1, hu1, hac2, hu2],
                    by simp [ROp.exec, hreq2, VmState.popU64, hpc2_1, hpc2_2, hac1, hu1, hac2, hu2],
                    NonEffRel.pushNew_tail htail hrel.2.1 hrel.2.2 _⟩
    | eq =>
        simp only [stepNonEffOp] at hstep
        cases hp0 : popOthers 2 stk with
        | none => simp [hp0] at hstep
        | some stk0 =>
          simp only [hp0, Option.map_some, Option.some.injEq] at hstep; subst hstep
          obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 2 hp0 hrel.1
          rcases xs with _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩ <;> try (simp at hlen; done)
          have hp1_1 : s₁.pop = some (e1, { s₁ with stack := e2 :: t₁ }) := by cases s₁; simp at hs1; subst hs1; rfl
          have hp2_1 : s₂.pop = some (e1, { s₂ with stack := e2 :: t₂ }) := by cases s₂; simp at hs2; subst hs2; rfl
          have hp1_2 : ({ s₁ with stack := e2 :: t₁ } : VmState).pop = some (e2, { s₁ with stack := t₁ }) := by cases s₁; rfl
          have hp2_2 : ({ s₂ with stack := e2 :: t₂ } : VmState).pop = some (e2, { s₂ with stack := t₂ }) := by cases s₂; rfl
          have hpc1_1 : s₁.popCell = e1.val.asCell.bind fun v => pure (v, { s₁ with stack := e2 :: t₁ }) := by simp [VmState.popCell, hp1_1]
          have hpc2_1 : s₂.popCell = e1.val.asCell.bind fun v => pure (v, { s₂ with stack := e2 :: t₂ }) := by simp [VmState.popCell, hp2_1]
          have hpc1_2 : ({ s₁ with stack := e2 :: t₁ } : VmState).popCell = e2.val.asCell.bind fun v => pure (v, { s₁ with stack := t₁ }) := by simp [VmState.popCell, hp1_2]
          have hpc2_2 : ({ s₂ with stack := e2 :: t₂ } : VmState).popCell = e2.val.asCell.bind fun v => pure (v, { s₂ with stack := t₂ }) := by simp [VmState.popCell, hp2_2]
          simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.some.injEq] at htor; subst htor
          cases hac1 : e1.val.asCell with
          | none => left; simp [ROp.exec, hreq, hreq2, hpc1_1, hpc2_1, hac1]
          | some cv1 =>
            cases hac2 : e2.val.asCell with
            | none => left; simp [ROp.exec, hreq, hreq2, hpc1_1, hpc2_1, hpc1_2, hpc2_2, hac1, hac2]
            | some cv2 =>
              cases hs1' : decide (cv1.size ≤ 64) <;> cases hs2' : decide (cv2.size ≤ 64)
              · left; simp [ROp.exec, hreq, hreq2, hpc1_1, hpc2_1, hpc1_2, hpc2_2, hac1, hac2, hs1', hs2']
              · right; refine ⟨{ s₁ with stack := t₁ }.pushNew (.cell (AV.ofBool false)),
                  { s₂ with stack := t₂ }.pushNew (.cell (AV.ofBool false)),
                  by simp [ROp.exec, hreq, hpc1_1, hpc1_2, hac1, hac2, hs1', hs2'],
                  by simp [ROp.exec, hreq2, hpc2_1, hpc2_2, hac1, hac2, hs1', hs2'],
                  NonEffRel.pushNew_tail htail hrel.2.1 hrel.2.2 _⟩
              · right; refine ⟨{ s₁ with stack := t₁ }.pushNew (.cell (AV.ofBool false)),
                  { s₂ with stack := t₂ }.pushNew (.cell (AV.ofBool false)),
                  by simp [ROp.exec, hreq, hpc1_1, hpc1_2, hac1, hac2, hs1', hs2'],
                  by simp [ROp.exec, hreq2, hpc2_1, hpc2_2, hac1, hac2, hs1', hs2'],
                  NonEffRel.pushNew_tail htail hrel.2.1 hrel.2.2 _⟩
              · right; refine ⟨{ s₁ with stack := t₁ }.pushNew (.cell (AV.ofBool (decide (cv1 = cv2)))),
                  { s₂ with stack := t₂ }.pushNew (.cell (AV.ofBool (decide (cv1 = cv2)))),
                  by simp [ROp.exec, hreq, hpc1_1, hpc1_2, hac1, hac2, hs1', hs2'],
                  by simp [ROp.exec, hreq2, hpc2_1, hpc2_2, hac1, hac2, hs1', hs2'],
                  NonEffRel.pushNew_tail htail hrel.2.1 hrel.2.2 _⟩
    | and =>
        simp only [stepNonEffOp] at hstep
        cases hp0 : popOthers 2 stk with
        | none => simp [hp0] at hstep
        | some stk0 =>
          simp only [hp0, Option.map_some, Option.some.injEq] at hstep; subst hstep
          obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 2 hp0 hrel.1
          rcases xs with _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩ <;> try (simp at hlen; done)
          have hp1_1 : s₁.pop = some (e1, { s₁ with stack := e2 :: t₁ }) := by cases s₁; simp at hs1; subst hs1; rfl
          have hp2_1 : s₂.pop = some (e1, { s₂ with stack := e2 :: t₂ }) := by cases s₂; simp at hs2; subst hs2; rfl
          have hp1_2 : ({ s₁ with stack := e2 :: t₁ } : VmState).pop = some (e2, { s₁ with stack := t₁ }) := by cases s₁; rfl
          have hp2_2 : ({ s₂ with stack := e2 :: t₂ } : VmState).pop = some (e2, { s₂ with stack := t₂ }) := by cases s₂; rfl
          have hpc1_1 : s₁.popCell = e1.val.asCell.bind fun v => pure (v, { s₁ with stack := e2 :: t₁ }) := by simp [VmState.popCell, hp1_1]
          have hpc2_1 : s₂.popCell = e1.val.asCell.bind fun v => pure (v, { s₂ with stack := e2 :: t₂ }) := by simp [VmState.popCell, hp2_1]
          have hpc1_2 : ({ s₁ with stack := e2 :: t₁ } : VmState).popCell = e2.val.asCell.bind fun v => pure (v, { s₁ with stack := t₁ }) := by simp [VmState.popCell, hp1_2]
          have hpc2_2 : ({ s₂ with stack := e2 :: t₂ } : VmState).popCell = e2.val.asCell.bind fun v => pure (v, { s₂ with stack := t₂ }) := by simp [VmState.popCell, hp2_2]
          simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.some.injEq] at htor; subst htor
          cases hac1 : e1.val.asCell with
          | none => left; simp [ROp.exec, hreq, hreq2, VmState.popBool, hpc1_1, hpc2_1, hac1]
          | some cv1 =>
            cases hb1 : cv1.toBool with
            | none => left; simp [ROp.exec, hreq, hreq2, VmState.popBool, hpc1_1, hpc2_1, hac1, hb1]
            | some a =>
              cases hac2 : e2.val.asCell with
              | none => left; simp [ROp.exec, hreq, hreq2, VmState.popBool, hpc1_1, hpc2_1, hpc1_2, hpc2_2, hac1, hb1, hac2]
              | some cv2 =>
                cases hb2 : cv2.toBool with
                | none => left; simp [ROp.exec, hreq, hreq2, VmState.popBool, hpc1_1, hpc2_1, hpc1_2, hpc2_2, hac1, hb1, hac2, hb2]
                | some b =>
                  right; refine ⟨{ s₁ with stack := t₁ }.pushNew (.cell (AV.ofBool (a && b))),
                    { s₂ with stack := t₂ }.pushNew (.cell (AV.ofBool (a && b))),
                    by simp [ROp.exec, hreq, VmState.popBool, hpc1_1, hpc1_2, hac1, hb1, hac2, hb2],
                    by simp [ROp.exec, hreq2, VmState.popBool, hpc2_1, hpc2_2, hac1, hb1, hac2, hb2],
                    NonEffRel.pushNew_tail htail hrel.2.1 hrel.2.2 _⟩
    | or =>
        simp only [stepNonEffOp] at hstep
        cases hp0 : popOthers 2 stk with
        | none => simp [hp0] at hstep
        | some stk0 =>
          simp only [hp0, Option.map_some, Option.some.injEq] at hstep; subst hstep
          obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 2 hp0 hrel.1
          rcases xs with _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩ <;> try (simp at hlen; done)
          have hp1_1 : s₁.pop = some (e1, { s₁ with stack := e2 :: t₁ }) := by cases s₁; simp at hs1; subst hs1; rfl
          have hp2_1 : s₂.pop = some (e1, { s₂ with stack := e2 :: t₂ }) := by cases s₂; simp at hs2; subst hs2; rfl
          have hp1_2 : ({ s₁ with stack := e2 :: t₁ } : VmState).pop = some (e2, { s₁ with stack := t₁ }) := by cases s₁; rfl
          have hp2_2 : ({ s₂ with stack := e2 :: t₂ } : VmState).pop = some (e2, { s₂ with stack := t₂ }) := by cases s₂; rfl
          have hpc1_1 : s₁.popCell = e1.val.asCell.bind fun v => pure (v, { s₁ with stack := e2 :: t₁ }) := by simp [VmState.popCell, hp1_1]
          have hpc2_1 : s₂.popCell = e1.val.asCell.bind fun v => pure (v, { s₂ with stack := e2 :: t₂ }) := by simp [VmState.popCell, hp2_1]
          have hpc1_2 : ({ s₁ with stack := e2 :: t₁ } : VmState).popCell = e2.val.asCell.bind fun v => pure (v, { s₁ with stack := t₁ }) := by simp [VmState.popCell, hp1_2]
          have hpc2_2 : ({ s₂ with stack := e2 :: t₂ } : VmState).popCell = e2.val.asCell.bind fun v => pure (v, { s₂ with stack := t₂ }) := by simp [VmState.popCell, hp2_2]
          simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.some.injEq] at htor; subst htor
          cases hac1 : e1.val.asCell with
          | none => left; simp [ROp.exec, hreq, hreq2, VmState.popBool, hpc1_1, hpc2_1, hac1]
          | some cv1 =>
            cases hb1 : cv1.toBool with
            | none => left; simp [ROp.exec, hreq, hreq2, VmState.popBool, hpc1_1, hpc2_1, hac1, hb1]
            | some a =>
              cases hac2 : e2.val.asCell with
              | none => left; simp [ROp.exec, hreq, hreq2, VmState.popBool, hpc1_1, hpc2_1, hpc1_2, hpc2_2, hac1, hb1, hac2]
              | some cv2 =>
                cases hb2 : cv2.toBool with
                | none => left; simp [ROp.exec, hreq, hreq2, VmState.popBool, hpc1_1, hpc2_1, hpc1_2, hpc2_2, hac1, hb1, hac2, hb2]
                | some b =>
                  right; refine ⟨{ s₁ with stack := t₁ }.pushNew (.cell (AV.ofBool (a || b))),
                    { s₂ with stack := t₂ }.pushNew (.cell (AV.ofBool (a || b))),
                    by simp [ROp.exec, hreq, VmState.popBool, hpc1_1, hpc1_2, hac1, hb1, hac2, hb2],
                    by simp [ROp.exec, hreq2, VmState.popBool, hpc2_1, hpc2_2, hac1, hb1, hac2, hb2],
                    NonEffRel.pushNew_tail htail hrel.2.1 hrel.2.2 _⟩
    | member =>
        simp only [stepNonEffOp] at hstep
        cases hp0 : popOthers 2 stk with
        | none => simp [hp0] at hstep
        | some stk0 =>
          simp only [hp0, Option.map_some, Option.some.injEq] at hstep; subst hstep
          obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 2 hp0 hrel.1
          rcases xs with _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩ <;> try (simp at hlen; done)
          have hp1_1 : s₁.pop = some (e1, { s₁ with stack := e2 :: t₁ }) := by cases s₁; simp at hs1; subst hs1; rfl
          have hp2_1 : s₂.pop = some (e1, { s₂ with stack := e2 :: t₂ }) := by cases s₂; simp at hs2; subst hs2; rfl
          have hp1_2 : ({ s₁ with stack := e2 :: t₁ } : VmState).pop = some (e2, { s₁ with stack := t₁ }) := by cases s₁; rfl
          have hp2_2 : ({ s₂ with stack := e2 :: t₂ } : VmState).pop = some (e2, { s₂ with stack := t₂ }) := by cases s₂; rfl
          have hpc1_1 : s₁.popCell = e1.val.asCell.bind fun v => pure (v, { s₁ with stack := e2 :: t₁ }) := by simp [VmState.popCell, hp1_1]
          have hpc2_1 : s₂.popCell = e1.val.asCell.bind fun v => pure (v, { s₂ with stack := e2 :: t₂ }) := by simp [VmState.popCell, hp2_1]
          simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.some.injEq] at htor; subst htor
          cases hac1 : e1.val.asCell with
          | none => left; simp [ROp.exec, hreq, hreq2, hpc1_1, hpc2_1, hac1]
          | some cv1 =>
            cases hv2 : e2.val with
            | cell _ | null | array _ | bmt _ _ => left; simp [ROp.exec, hreq, hreq2, hpc1_1, hpc2_1, hp1_2, hp2_2, hac1, hv2]
            | map m =>
              right; refine ⟨{ s₁ with stack := t₁ }.pushNew (.cell (AV.ofBool (assocGet cv1 m).isSome)),
                { s₂ with stack := t₂ }.pushNew (.cell (AV.ofBool (assocGet cv1 m).isSome)),
                by simp [ROp.exec, hreq, hpc1_1, hp1_2, hac1, hv2],
                by simp [ROp.exec, hreq2, hpc2_1, hp2_2, hac1, hv2],
                NonEffRel.pushNew_tail htail hrel.2.1 hrel.2.2 _⟩
    | rem cached =>
        simp only [stepNonEffOp] at hstep
        cases hp0 : popOthers 2 stk with
        | none => simp [hp0] at hstep
        | some stk0 =>
          simp only [hp0, Option.map_some, Option.some.injEq] at hstep; subst hstep
          obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 2 hp0 hrel.1
          rcases xs with _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩ <;> try (simp at hlen; done)
          have hp1_1 : s₁.pop = some (e1, { s₁ with stack := e2 :: t₁ }) := by cases s₁; simp at hs1; subst hs1; rfl
          have hp2_1 : s₂.pop = some (e1, { s₂ with stack := e2 :: t₂ }) := by cases s₂; simp at hs2; subst hs2; rfl
          have hp1_2 : ({ s₁ with stack := e2 :: t₁ } : VmState).pop = some (e2, { s₁ with stack := t₁ }) := by cases s₁; rfl
          have hp2_2 : ({ s₂ with stack := e2 :: t₂ } : VmState).pop = some (e2, { s₂ with stack := t₂ }) := by cases s₂; rfl
          have hpc1_1 : s₁.popCell = e1.val.asCell.bind fun v => pure (v, { s₁ with stack := e2 :: t₁ }) := by simp [VmState.popCell, hp1_1]
          have hpc2_1 : s₂.popCell = e1.val.asCell.bind fun v => pure (v, { s₂ with stack := e2 :: t₂ }) := by simp [VmState.popCell, hp2_1]
          simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.some.injEq] at htor; subst htor
          cases hac1 : e1.val.asCell with
          | none => left; simp [ROp.exec, hreq, hreq2, hpc1_1, hpc2_1, hac1]
          | some k =>
            have hlen1 : ¬s₁.stack.length < 2 := hreq
            have hlen2 : ¬s₂.stack.length < 2 := hreq2
            cases hca : cached <;> cases hct : s₁.cache.contains (e2.key.push k)
            · have hct2 : s₂.cache.contains (e2.key.push k) = false := by rw [← hrel.2.1]; exact hct
              cases he2v : e2.val with
              | cell _ | null | array _ =>
                  left; simp [ROp.exec, ROp.stackReq, hlen1, hlen2, hpc1_1, hpc2_1, hp1_2, hp2_2, hac1, hca, he2v]
              | map m =>
                  right; refine ⟨{ s₁ with stack := t₁ }.push { e2 with val := SV.map (assocErase k m) },
                    { s₂ with stack := t₂ }.push { e2 with val := SV.map (assocErase k m) },
                    by simp [ROp.exec, ROp.stackReq, hlen1, hpc1_1, hp1_2, hac1, hca, he2v],
                    by simp [ROp.exec, ROp.stackReq, hlen2, hpc2_1, hp2_2, hac1, hca, he2v],
                    NonEffRel.push_tail htail hrel.2.1 hrel.2.2 _⟩
              | bmt hh leaves =>
                  cases hku : k.toU64 with
                  | none => left; simp [ROp.exec, ROp.stackReq, hlen1, hlen2, hpc1_1, hpc2_1, hp1_2, hp2_2, hac1, hca, he2v, hku]
                  | some i =>
                      by_cases hbd : hh < 64 ∧ 2 ^ hh ≤ i
                      · left; simp [ROp.exec, ROp.stackReq, hlen1, hlen2, hpc1_1, hpc2_1, hp1_2, hp2_2, hac1, hca, he2v, hku, hbd]
                      · right; refine ⟨{ s₁ with stack := t₁ }.push { e2 with val := SV.bmt hh (assocSet i 0 leaves) },
                          { s₂ with stack := t₂ }.push { e2 with val := SV.bmt hh (assocSet i 0 leaves) },
                          by simp [ROp.exec, ROp.stackReq, hlen1, hpc1_1, hp1_2, hac1, hca, he2v, hku, hbd],
                          by simp [ROp.exec, ROp.stackReq, hlen2, hpc2_1, hp2_2, hac1, hca, he2v, hku, hbd],
                          NonEffRel.push_tail htail hrel.2.1 hrel.2.2 _⟩
            · have hct2 : s₂.cache.contains (e2.key.push k) = true := by rw [← hrel.2.1]; exact hct
              cases he2v : e2.val with
              | cell _ | null | array _ =>
                  left; simp [ROp.exec, ROp.stackReq, hlen1, hlen2, hpc1_1, hpc2_1, hp1_2, hp2_2, hac1, hca, he2v]
              | map m =>
                  right; refine ⟨{ s₁ with stack := t₁ }.push { e2 with val := SV.map (assocErase k m) },
                    { s₂ with stack := t₂ }.push { e2 with val := SV.map (assocErase k m) },
                    by simp [ROp.exec, ROp.stackReq, hlen1, hpc1_1, hp1_2, hac1, hca, he2v],
                    by simp [ROp.exec, ROp.stackReq, hlen2, hpc2_1, hp2_2, hac1, hca, he2v],
                    NonEffRel.push_tail htail hrel.2.1 hrel.2.2 _⟩
              | bmt hh leaves =>
                  cases hku : k.toU64 with
                  | none => left; simp [ROp.exec, ROp.stackReq, hlen1, hlen2, hpc1_1, hpc2_1, hp1_2, hp2_2, hac1, hca, he2v, hku]
                  | some i =>
                      by_cases hbd : hh < 64 ∧ 2 ^ hh ≤ i
                      · left; simp [ROp.exec, ROp.stackReq, hlen1, hlen2, hpc1_1, hpc2_1, hp1_2, hp2_2, hac1, hca, he2v, hku, hbd]
                      · right; refine ⟨{ s₁ with stack := t₁ }.push { e2 with val := SV.bmt hh (assocSet i 0 leaves) },
                          { s₂ with stack := t₂ }.push { e2 with val := SV.bmt hh (assocSet i 0 leaves) },
                          by simp [ROp.exec, ROp.stackReq, hlen1, hpc1_1, hp1_2, hac1, hca, he2v, hku, hbd],
                          by simp [ROp.exec, ROp.stackReq, hlen2, hpc2_1, hp2_2, hac1, hca, he2v, hku, hbd],
                          NonEffRel.push_tail htail hrel.2.1 hrel.2.2 _⟩
            · have hct2 : s₂.cache.contains (e2.key.push k) = false := by rw [← hrel.2.1]; exact hct
              left; simp [ROp.exec, ROp.stackReq, hlen1, hlen2, hpc1_1, hpc2_1, hp1_2, hp2_2, hac1, hca, hct, hct2]
            · have hct2 : s₂.cache.contains (e2.key.push k) = true := by rw [← hrel.2.1]; exact hct
              cases he2v : e2.val with
              | cell _ | null | array _ =>
                  left; simp [ROp.exec, ROp.stackReq, hlen1, hlen2, hpc1_1, hpc2_1, hp1_2, hp2_2, hac1, hca, hct, hct2, he2v]
              | map m =>
                  right; refine ⟨{ s₁ with stack := t₁ }.push { e2 with val := SV.map (assocErase k m) },
                    { s₂ with stack := t₂ }.push { e2 with val := SV.map (assocErase k m) },
                    by simp [ROp.exec, ROp.stackReq, hlen1, hpc1_1, hp1_2, hac1, hca, hct, he2v],
                    by simp [ROp.exec, ROp.stackReq, hlen2, hpc2_1, hp2_2, hac1, hca, hct2, he2v],
                    NonEffRel.push_tail htail hrel.2.1 hrel.2.2 _⟩
              | bmt hh leaves =>
                  cases hku : k.toU64 with
                  | none => left; simp [ROp.exec, ROp.stackReq, hlen1, hlen2, hpc1_1, hpc2_1, hp1_2, hp2_2, hac1, hca, hct, hct2, he2v, hku]
                  | some i =>
                      by_cases hbd : hh < 64 ∧ 2 ^ hh ≤ i
                      · left; simp [ROp.exec, ROp.stackReq, hlen1, hlen2, hpc1_1, hpc2_1, hp1_2, hp2_2, hac1, hca, hct, hct2, he2v, hku, hbd]
                      · right; refine ⟨{ s₁ with stack := t₁ }.push { e2 with val := SV.bmt hh (assocSet i 0 leaves) },
                          { s₂ with stack := t₂ }.push { e2 with val := SV.bmt hh (assocSet i 0 leaves) },
                          by simp [ROp.exec, ROp.stackReq, hlen1, hpc1_1, hp1_2, hac1, hca, hct, he2v, hku, hbd],
                          by simp [ROp.exec, ROp.stackReq, hlen2, hpc2_1, hp2_2, hac1, hca, hct2, he2v, hku, hbd],
                          NonEffRel.push_tail htail hrel.2.1 hrel.2.2 _⟩
    | concat n | concatCached n =>
        simp only [stepNonEffOp] at hstep
        cases hp0 : popOthers 2 stk with
        | none => simp [hp0] at hstep
        | some stk0 =>
          simp only [hp0, Option.map_some, Option.some.injEq] at hstep; subst hstep
          obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 2 hp0 hrel.1
          rcases xs with _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩ <;> try (simp at hlen; done)
          have hp1_1 : s₁.pop = some (e1, { s₁ with stack := e2 :: t₁ }) := by cases s₁; simp at hs1; subst hs1; rfl
          have hp2_1 : s₂.pop = some (e1, { s₂ with stack := e2 :: t₂ }) := by cases s₂; simp at hs2; subst hs2; rfl
          have hp1_2 : ({ s₁ with stack := e2 :: t₁ } : VmState).pop = some (e2, { s₁ with stack := t₁ }) := by cases s₁; rfl
          have hp2_2 : ({ s₂ with stack := e2 :: t₂ } : VmState).pop = some (e2, { s₂ with stack := t₂ }) := by cases s₂; rfl
          have hpc1_1 : s₁.popCell = e1.val.asCell.bind fun v => pure (v, { s₁ with stack := e2 :: t₁ }) := by simp [VmState.popCell, hp1_1]
          have hpc2_1 : s₂.popCell = e1.val.asCell.bind fun v => pure (v, { s₂ with stack := e2 :: t₂ }) := by simp [VmState.popCell, hp2_1]
          have hpc1_2 : ({ s₁ with stack := e2 :: t₁ } : VmState).popCell = e2.val.asCell.bind fun v => pure (v, { s₁ with stack := t₁ }) := by simp [VmState.popCell, hp1_2]
          have hpc2_2 : ({ s₂ with stack := e2 :: t₂ } : VmState).popCell = e2.val.asCell.bind fun v => pure (v, { s₂ with stack := t₂ }) := by simp [VmState.popCell, hp2_2]
          simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.some.injEq] at htor; subst htor
          by_cases hn : n > cellBound
          · left; simp [ROp.exec, hreq, hreq2, hn]
          · cases hac1 : e1.val.asCell with
            | none => left; simp [ROp.exec, hreq, hreq2, hn, hpc1_1, hpc2_1, hac1]
            | some a =>
              cases hac2 : e2.val.asCell with
              | none => left; simp [ROp.exec, hreq, hreq2, hn, hpc1_1, hpc2_1, hpc1_2, hpc2_2, hac1, hac2]
              | some b =>
                by_cases hsz : a.size + b.size ≤ n
                · right; refine ⟨{ s₁ with stack := t₁ }.pushNew (.cell ⟨b.align ++ a.align, b.atoms ++ a.atoms⟩),
                    { s₂ with stack := t₂ }.pushNew (.cell ⟨b.align ++ a.align, b.atoms ++ a.atoms⟩),
                    by simp [ROp.exec, hreq, hn, hpc1_1, hpc1_2, hac1, hac2, hsz],
                    by simp [ROp.exec, hreq2, hn, hpc2_1, hpc2_2, hac1, hac2, hsz],
                    NonEffRel.pushNew_tail htail hrel.2.1 hrel.2.2 _⟩
                · left; simp [ROp.exec, hreq, hreq2, hn, hpc1_1, hpc2_1, hpc1_2, hpc2_2, hac1, hac2, hsz]
    | idx cached pushPath path =>
        simp only [stepNonEffOp] at hstep
        cases hp0 : popOthers 1 stk with
        | none => simp [hp0] at hstep
        | some stk0 =>
          simp only [hp0, Option.map_some, Option.some.injEq] at hstep; subst hstep
          obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 1 hp0 hrel.1
          rcases xs with _ | ⟨e, _ | _⟩ <;> try (simp at hlen; done)
          simp only [Op.mapM, Option.bind_eq_bind] at hm
          cases hpth : path.mapM (fun a => a.mapM (Expr.eval p env)) with
          | none => simp [hpth] at hm
          | some fpath =>
            simp only [hpth, Option.bind_some, Option.pure_def, Option.some.injEq] at hm; subst hm
            simp only [Op.toR, Option.bind_eq_bind] at htor
            cases havs : fpath.mapM AV.ofAligned with
            | none => simp [havs] at htor
            | some kvs =>
              simp only [havs, Option.bind_some, Option.pure_def, Option.some.injEq] at htor; subst htor
              have hkvs_len : kvs.length = path.length :=
                (list_mapM_length _ havs).trans (list_mapM_length _ hpth)
              have hsr : (ROp.idx cached pushPath (kvs.map Key.value)).stackReq = 1 := by
                simp only [ROp.stackReq]; rw [filter_key_values kvs (fun _ => rfl)]; rfl
              have hs1' : s₁.stack = e :: t₁ := hs1
              have hs2' : s₂.stack = e :: t₂ := hs2
              have hp1 : ({ s₁ with stack := e :: t₁ } : VmState).pop =
                  some (e, { s₁ with stack := t₁ }) := by cases s₁; rfl
              have hp2 : ({ s₂ with stack := e :: t₂ } : VmState).pop =
                  some (e, { s₂ with stack := t₂ }) := by cases s₂; rfl
              have hrel_t : NonEffRel l₁ l₂ stk0 { s₁ with stack := t₁ } { s₂ with stack := t₂ } :=
                ⟨htail, hrel.2.1, hrel.2.2⟩
              rcases idxWalk_nonEff cached pushPath
                  (kvs.map fun v => { val := .cell v, strong := false, key := none })
                  stk0 { s₁ with stack := t₁ } { s₂ with stack := t₂ } e hrel_t with
                ⟨hn1, hn2⟩ | ⟨s₁', s₂', hw1, hw2, hrel'⟩
              · left
                have he1 : ROp.exec H s₁ (ROp.idx cached pushPath (kvs.map Key.value)) = none := by
                  simp only [ROp.exec, hs1', hsr, List.length_cons, Nat.not_lt.mpr (by omega : 1 ≤ t₁.length + 1),
                    ite_false, Option.bind_eq_bind]
                  rw [filter_key_values kvs (fun _ => rfl)]
                  simp only [List.length_nil, List.take_zero, List.drop_zero]
                  rw [foldl_key_values kvs [] [] ?_]
                  · simp only [List.nil_append, hp1, Option.bind_some, hn1]; rfl
                  · intros; rfl
                have he2 : ROp.exec H s₂ (ROp.idx cached pushPath (kvs.map Key.value)) = none := by
                  simp only [ROp.exec, hs2', hsr, List.length_cons, Nat.not_lt.mpr (by omega : 1 ≤ t₂.length + 1),
                    ite_false, Option.bind_eq_bind]
                  rw [filter_key_values kvs (fun _ => rfl)]
                  simp only [List.length_nil, List.take_zero, List.drop_zero]
                  rw [foldl_key_values kvs [] [] ?_]
                  · simp only [List.nil_append, hp2, Option.bind_some, hn2]; rfl
                  · intros; rfl
                exact ⟨he1, he2⟩
              · right
                refine ⟨s₁', s₂', ?_, ?_, ?_⟩
                · simp only [ROp.exec, hs1', hsr, List.length_cons, Nat.not_lt.mpr (by omega : 1 ≤ t₁.length + 1),
                    ite_false, Option.bind_eq_bind]
                  rw [filter_key_values kvs (fun _ => rfl)]
                  simp only [List.length_nil, List.take_zero, List.drop_zero]
                  rw [foldl_key_values kvs [] [] ?_]
                  · simp only [List.nil_append, hp1, Option.bind_some, hw1]; rfl
                  · intros; rfl
                · simp only [ROp.exec, hs2', hsr, List.length_cons, Nat.not_lt.mpr (by omega : 1 ≤ t₂.length + 1),
                    ite_false, Option.bind_eq_bind]
                  rw [filter_key_values kvs (fun _ => rfl)]
                  simp only [List.length_nil, List.take_zero, List.drop_zero]
                  rw [foldl_key_values kvs [] [] ?_]
                  · simp only [List.nil_append, hp2, Option.bind_some, hw2]; rfl
                  · intros; rfl
                · simpa [hkvs_len] using hrel'
    | idxStack pre =>
        simp only [stepNonEffOp] at hstep
        cases hp0 : popOthers 2 stk with
        | none => simp [hp0] at hstep
        | some stk0 =>
          simp only [hp0, Option.map_some, Option.some.injEq] at hstep; subst hstep
          obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 2 hp0 hrel.1
          rcases xs with _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩ <;> try (simp at hlen; done)
          simp only [Op.mapM, Option.bind_eq_bind] at hm
          cases hpth : pre.mapM (fun a => a.mapM (Expr.eval p env)) with
          | none => simp [hpth] at hm
          | some fpre =>
            simp only [hpth, Option.bind_some, Option.pure_def, Option.some.injEq] at hm; subst hm
            simp only [Op.toR, Option.bind_eq_bind] at htor
            cases havs : fpre.mapM AV.ofAligned with
            | none => simp [havs] at htor
            | some kvs =>
              simp only [havs, Option.bind_some, Option.pure_def, Option.some.injEq] at htor; subst htor
              have hsr : (ROp.idx true false (kvs.map Key.value ++ [.stack])).stackReq = 2 := by
                simp only [ROp.stackReq, List.filter_append]; rw [filter_key_values kvs (fun _ => rfl)]; rfl
              have hs1' : s₁.stack = e1 :: e2 :: t₁ := hs1
              have hs2' : s₂.stack = e1 :: e2 :: t₂ := hs2
              have hd1 : ({ s₁ with stack := e2 :: t₁ } : VmState).pop =
                  some (e2, { s₁ with stack := t₁ }) := by cases s₁; rfl
              have hd2 : ({ s₂ with stack := e2 :: t₂ } : VmState).pop =
                  some (e2, { s₂ with stack := t₂ }) := by cases s₂; rfl
              have hrel_t : NonEffRel l₁ l₂ stk0 { s₁ with stack := t₁ } { s₂ with stack := t₂ } :=
                ⟨htail, hrel.2.1, hrel.2.2⟩
              rcases idxWalk_nonEff true false
                  (kvs.map (fun v => { val := .cell v, strong := false, key := none }) ++ [e1])
                  stk0 { s₁ with stack := t₁ } { s₂ with stack := t₂ } e2 hrel_t with
                ⟨hn1, hn2⟩ | ⟨s₁', s₂', hw1, hw2, hrel'⟩
              · left
                have he1 : ROp.exec H s₁ (ROp.idx true false (kvs.map Key.value ++ [.stack])) = none := by
                  simp only [ROp.exec, hs1', hsr, List.length_cons, Nat.not_lt.mpr (by omega : 2 ≤ t₁.length + 1 + 1),
                    ite_false, Option.bind_eq_bind, List.filter_append]
                  rw [filter_key_values kvs (fun _ => rfl), List.nil_append, filter_key_stack ?_]
                  · simp only [List.length_singleton, List.take_succ_cons, List.take_zero,
                      List.drop_succ_cons, List.drop_zero, List.foldl_append]
                    rw [foldl_key_values kvs [] [e1] ?_]
                    · simp only [List.nil_append, List.foldl_cons, List.foldl_nil, hd1, Option.bind_some, hn1]; rfl
                    · intros; rfl
                  · rfl
                have he2 : ROp.exec H s₂ (ROp.idx true false (kvs.map Key.value ++ [.stack])) = none := by
                  simp only [ROp.exec, hs2', hsr, List.length_cons, Nat.not_lt.mpr (by omega : 2 ≤ t₂.length + 1 + 1),
                    ite_false, Option.bind_eq_bind, List.filter_append]
                  rw [filter_key_values kvs (fun _ => rfl), List.nil_append, filter_key_stack ?_]
                  · simp only [List.length_singleton, List.take_succ_cons, List.take_zero,
                      List.drop_succ_cons, List.drop_zero, List.foldl_append]
                    rw [foldl_key_values kvs [] [e1] ?_]
                    · simp only [List.nil_append, List.foldl_cons, List.foldl_nil, hd2, Option.bind_some, hn2]; rfl
                    · intros; rfl
                  · rfl
                exact ⟨he1, he2⟩
              · right
                refine ⟨s₁', s₂', ?_, ?_, ?_⟩
                · simp only [ROp.exec, hs1', hsr, List.length_cons, Nat.not_lt.mpr (by omega : 2 ≤ t₁.length + 1 + 1),
                    ite_false, Option.bind_eq_bind, List.filter_append]
                  rw [filter_key_values kvs (fun _ => rfl), List.nil_append, filter_key_stack ?_]
                  · simp only [List.length_singleton, List.take_succ_cons, List.take_zero,
                      List.drop_succ_cons, List.drop_zero, List.foldl_append]
                    rw [foldl_key_values kvs [] [e1] ?_]
                    · simp only [List.nil_append, List.foldl_cons, List.foldl_nil, hd1, Option.bind_some, hw1]; rfl
                    · intros; rfl
                  · rfl
                · simp only [ROp.exec, hs2', hsr, List.length_cons, Nat.not_lt.mpr (by omega : 2 ≤ t₂.length + 1 + 1),
                    ite_false, Option.bind_eq_bind, List.filter_append]
                  rw [filter_key_values kvs (fun _ => rfl), List.nil_append, filter_key_stack ?_]
                  · simp only [List.length_singleton, List.take_succ_cons, List.take_zero,
                      List.drop_succ_cons, List.drop_zero, List.foldl_append]
                    rw [foldl_key_values kvs [] [e1] ?_]
                    · simp only [List.nil_append, List.foldl_cons, List.foldl_nil, hd2, Option.bind_some, hw2]; rfl
                    · intros; rfl
                  · rfl
                · simpa using hrel'
    | ins cached n =>
        simp only [stepNonEffOp] at hstep
        cases hp0 : popOthers (2 * n + 1) stk with
        | none => simp [hp0] at hstep
        | some stk0 =>
          simp only [hp0, Option.map_some, Option.some.injEq] at hstep; subst hstep
          obtain ⟨stk_mid, hp1_k, hp2n⟩ := popOthers_add 1 (2 * n) stk stk0 (by simpa [Nat.add_comm] using hp0)
          obtain ⟨xs, t₁, t₂, hlen, hs1, hs2, htail⟩ := StackNE.popOthers_elim 1 hp1_k hrel.1
          rcases xs with _ | ⟨curr, _ | _⟩ <;> try (simp at hlen; done)
          simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.some.injEq] at htor; subst htor
          have hp1 : s₁.pop = some (curr, { s₁ with stack := t₁ }) := by cases s₁; simp at hs1; subst hs1; rfl
          have hp2 : s₂.pop = some (curr, { s₂ with stack := t₂ }) := by cases s₂; simp at hs2; subst hs2; rfl
          have hrel_t : NonEffRel l₁ l₂ stk_mid { s₁ with stack := t₁ } { s₂ with stack := t₂ } :=
            ⟨htail, hrel.2.1, hrel.2.2⟩
          have hcg : s₂.cache.get curr.key = s₁.cache.get curr.key := by rw [← hrel.2.1]
          rcases insLoop_nonEff cached n stk_mid stk0 { s₁ with stack := t₁ } { s₂ with stack := t₂ }
              curr (s₁.cache.get curr.key) hp2n hrel_t with
            ⟨hn1, hn2⟩ | ⟨s₁', s₂', curr', cc', hi1, hi2, hrel'⟩
          · left
            have hn2' : insLoop cached n { s₂ with stack := t₂ } curr (s₂.cache.get curr.key) = none := by
              rw [hcg]; exact hn2
            simp [ROp.exec, hreq, hreq2, hp1, hp2, hn1, hn2']
          · right
            have hi2' : insLoop cached n { s₂ with stack := t₂ } curr (s₂.cache.get curr.key) =
                some (s₂', curr', cc') := by
              rw [hcg]; exact hi2
            rcases hkf : s₁'.cache.keyFor cc' with ⟨cache'', k''⟩
            have hkf2 : s₂'.cache.keyFor cc' = (cache'', k'') := by rw [← hrel'.2.1]; exact hkf
            exact ⟨{ s₁' with cache := cache'', stack := { curr' with key := k'' } :: s₁'.stack },
              { s₂' with cache := cache'', stack := { curr' with key := k'' } :: s₂'.stack },
              by simp [ROp.exec, hreq, hp1, hi1, hkf],
              by simp [ROp.exec, hreq2, hp2, hi2', hkf2],
              ⟨⟨rfl, hrel'.1⟩, rfl, hrel'.2.2⟩⟩

private theorem nonEffGo_runR (H : Hooks) (p : Prims) (env : Env) {l₁ l₂ : LedgerState} :
    ∀ (n : Nat) (ops : List (Op Expr)) (fops : List (Op Fr)) (rops : List ROp)
      (stk : List NEKind) (s₁ s₂ : VmState),
      ops.length ≤ n →
      nonEffGo ops stk = true →
      ops.mapM (Op.mapM (Expr.eval p env)) = some fops →
      fops.mapM Op.toR = some rops →
      NonEffRel l₁ l₂ stk s₁ s₂ →
      (runR H rops s₁ = none ∧ runR H rops s₂ = none) ∨
      (∃ s₁' s₂',
        runR H rops s₁ = some s₁' ∧
        runR H rops s₂ = some s₂' ∧
        NonEffRel l₁ l₂ [.other, .eff, .other] s₁' s₂')
  | _, [], fops, rops, stk, s₁, s₂, _, hne, hm, htor, hrel => by
      simp only [nonEffGo, beq_iff_eq] at hne; subst hne
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm; subst hm
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at htor; subst htor
      right; exact ⟨s₁, s₂, by simp [runR], by simp [runR], hrel⟩
  | 0, _ :: _, _, _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | n + 1, op :: rest, fops, rops, stk, s₁, s₂, hlen, hne, hm, htor, hrel => by
      simp only [List.mapM_cons, Option.bind_eq_bind] at hm
      cases hop_f : op.mapM (Expr.eval p env) with
      | none => simp [hop_f] at hm
      | some fop =>
        cases hrest_f : rest.mapM (Op.mapM (Expr.eval p env)) with
        | none => simp [hop_f, hrest_f] at hm
        | some frest =>
          simp only [hop_f, hrest_f, Option.bind_some, Option.pure_def, Option.some.injEq] at hm
          subst hm
          simp only [List.mapM_cons, Option.bind_eq_bind] at htor
          cases hop_r : Op.toR fop with
          | none => simp [hop_r] at htor
          | some rop =>
            cases hrest_r : frest.mapM Op.toR with
            | none => simp [hop_r, hrest_r] at htor
            | some rrest =>
              simp only [hop_r, hrest_r, Option.bind_some, Option.pure_def, Option.some.injEq] at htor
              subst htor
              have hlen_f : frest.length = rest.length := list_mapM_length _ hrest_f
              have hlen_r : rrest.length = rest.length := by rw [list_mapM_length _ hrest_r, hlen_f]
              cases op with
              | branch skip =>
                  cases stk with
                  | nil => simp [nonEffGo] at hne
                  | cons condK stk' =>
                    cases condK with
                    | eff => simp [nonEffGo] at hne
                    | other =>
                      simp only [nonEffGo, Bool.and_eq_true, decide_eq_true_eq] at hne
                      obtain ⟨⟨hskip, hne1⟩, hne2⟩ := hne
                      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hop_f; subst hop_f
                      simp only [Op.toR, Option.some.injEq] at hop_r; subst hop_r
                      have hstk_rel := hrel.1
                      cases hs1 : s₁.stack with
                      | nil => rw [hs1] at hstk_rel; exact False.elim hstk_rel
                      | cons c1 t1 =>
                        cases hs2 : s₂.stack with
                        | nil => rw [hs1, hs2] at hstk_rel; exact False.elim hstk_rel
                        | cons c2 t2 =>
                          rw [hs1, hs2] at hstk_rel
                          have hceq : c1 = c2 := hstk_rel.1
                          subst hceq
                          have hstkl := StackNE.length hstk_rel.2
                          have ht12 : t1.length = t2.length := by omega
                          simp only [runR, ROp.exec, ROp.stackReq, hs1, hs2, List.length_cons,
                            Nat.not_lt.mpr (by omega : 1 ≤ t1.length + 1),
                            Nat.not_lt.mpr (by omega : 1 ≤ t2.length + 1), ite_false,
                            VmState.popCell, VmState.pop, Option.bind_eq_bind]
                          cases hcv : c1.val.asCell with
                          | none => left; simp [hcv]
                          | some cv =>
                            simp only [hcv, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
                            by_cases hzero : cv.atoms = [0]
                            · have h0n : (rrest.length < 0) = False := eq_false (Nat.not_lt_zero _)
                              simp only [hzero, ite_true, h0n, ite_false, List.drop_zero]
                              rw [ht12]
                              by_cases hmax : t2.length > maxStackHeight
                              · have hm' : (maxStackHeight < t2.length) = True := eq_true hmax
                                left; simp only [hm', ite_true, Option.bind_none, and_self]
                              · have hm' : (maxStackHeight < t2.length) = False := eq_false hmax
                                simp only [hm', ite_false, Option.bind_some]
                                exact nonEffGo_runR H p env n rest frest rrest stk'
                                  { s₁ with stack := t1 } { s₂ with stack := t2 }
                                  (by simp at hlen; omega) hne1 hrest_f hrest_r
                                  ⟨hstk_rel.2, hrel.2.1, hrel.2.2⟩
                            · have hzf : (cv.atoms = [0]) = False := eq_false hzero
                              have hnskip : (rrest.length < skip) = False := eq_false (by omega)
                              simp only [hzf, ite_false, hnskip]
                              rw [ht12]
                              by_cases hmax : t2.length > maxStackHeight
                              · have hm' : (maxStackHeight < t2.length) = True := eq_true hmax
                                left; simp only [hm', ite_true, Option.bind_none, and_self]
                              · have hm' : (maxStackHeight < t2.length) = False := eq_false hmax
                                simp only [hm', ite_false, Option.bind_some]
                                exact nonEffGo_runR H p env n (rest.drop skip) (frest.drop skip)
                                  (rrest.drop skip) stk' { s₁ with stack := t1 } { s₂ with stack := t2 }
                                  (by simp at hlen; simp only [List.length_drop]; omega)
                                  hne2 (list_mapM_drop _ rest frest skip hrest_f)
                                  (list_mapM_drop Op.toR frest rrest skip hrest_r)
                                  ⟨hstk_rel.2, hrel.2.1, hrel.2.2⟩
              | jmp skip =>
                  simp only [nonEffGo, Bool.and_eq_true, decide_eq_true_eq] at hne
                  obtain ⟨hskip, hne'⟩ := hne
                  simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hop_f; subst hop_f
                  simp only [Op.toR, Option.some.injEq] at hop_r; subst hop_r
                  have hstkl := StackNE.length hrel.1
                  have hs1l : s₁.stack.length = s₂.stack.length := by omega
                  simp only [runR, ROp.exec, ROp.stackReq, Nat.not_lt_zero, ite_false,
                    Option.pure_def, Option.bind_eq_bind, Option.bind_some, hlen_r,
                    Nat.not_lt.mpr hskip, hs1l]
                  by_cases hmax : s₂.stack.length > maxStackHeight
                  · left; simp [hs1l, hmax]
                  · simp only [hmax, ite_false]
                    exact nonEffGo_runR H p env n (rest.drop skip) (frest.drop skip)
                      (rrest.drop skip) stk s₁ s₂
                      (by simp at hlen; simp only [List.length_drop]; omega)
                      hne' (list_mapM_drop _ rest frest skip hrest_f)
                      (list_mapM_drop Op.toR frest rrest skip hrest_r) hrel
              | _ =>
                  all_goals
                    simp only [nonEffGo] at hne
                    split at hne
                    · next stk' hst =>
                      rcases stepNonEffOp_rel p H env hst hop_f hop_r hrel with
                        ⟨hn1, hn2⟩ | ⟨s₁', s₂', he1, he2, hrel'⟩
                      · left; simp [runR, hn1, hn2]
                      · have hstkl' := StackNE.length hrel'.1
                        have hs1l' : s₁'.stack.length = s₂'.stack.length := by omega
                        have h0n : (rrest.length < 0) = False := eq_false (Nat.not_lt_zero _)
                        simp only [runR, he1, he2, Option.bind_eq_bind, Option.bind_some, h0n,
                          ite_false, List.drop_zero]
                        by_cases hmax : s₂'.stack.length > maxStackHeight
                        · have hm1 : (maxStackHeight < s₁'.stack.length) = True := eq_true (by omega)
                          have hm2 : (maxStackHeight < s₂'.stack.length) = True := eq_true hmax
                          left; simp only [hm1, hm2, ite_true, Option.bind_none, and_self]
                        · have hm1 : (maxStackHeight < s₁'.stack.length) = False := eq_false (by omega)
                          have hm2 : (maxStackHeight < s₂'.stack.length) = False := eq_false hmax
                          simp only [hm1, hm2, ite_false, Option.bind_some]
                          exact nonEffGo_runR H p env n rest frest rrest stk' s₁' s₂'
                            (by simp at hlen; omega) hne hrest_f hrest_r hrel'
                    · cases hne

private theorem exec_request_eq_mapM_blank (p : Prims) (env : Env) :
    ∀ ops : List (Op Expr),
      Exec.request p env ops = (ops.mapM (Op.mapM (Expr.eval p env))).map (List.map Exec.blank)
  | [] => rfl
  | op :: ops => by
      simp only [Exec.request, List.mapM_cons, Option.bind_eq_bind]
      cases op.mapM (Expr.eval p env) with
      | none => simp
      | some fop =>
          simp only [Option.bind_some, exec_request_eq_mapM_blank p env ops]
          cases ops.mapM (Op.mapM (Expr.eval p env)) <;> rfl

private theorem toR_blank (fop : Op Fr) : Op.toR (Exec.blank fop) = Op.toR fop := by
  cases fop <;> rfl

private theorem mapM_toR_blank :
    ∀ fops : List (Op Fr), (fops.map Exec.blank).mapM Op.toR = fops.mapM Op.toR
  | [] => rfl
  | fop :: fops => by
      simp only [List.map_cons, List.mapM_cons, toR_blank, mapM_toR_blank fops]

private theorem popeqAligns_blank :
    ∀ fops : List (Op Fr), popeqAligns (fops.map Exec.blank) = popeqAligns fops
  | [] => rfl
  | op :: fops => by
      cases op <;> simp [List.map_cons, Exec.blank, popeqAligns, popeqAligns_blank fops]

theorem isNonEffects_ledgerOracle (H : Hooks) (p : Prims) (env : Env)
    {ops : List (Op Expr)} {req : List (Op Fr)}
    (hne : isNonEffects ops = true) (hreq : Exec.request p env ops = some req)
    {l₁ l₂ : LedgerState} (hl1wf : l₁.WF) (hl2wf : l₂.WF)
    (hst : l₁.state = l₂.state) (hctx : l₁.context = l₂.context) :
    (ledgerOracle H req l₁ = none ∧ ledgerOracle H req l₂ = none) ∨
    (∃ vals st',
      ledgerOracle H req l₁ = some (vals, { l₁ with state := st' }) ∧
      ledgerOracle H req l₂ = some (vals, { l₂ with state := st' })) := by
  rw [exec_request_eq_mapM_blank] at hreq
  obtain ⟨fops, hfops, rfl⟩ := Option.map_eq_some_iff.mp hreq
  have hmr : (fops.map Exec.blank).mapM Op.toR = fops.mapM Op.toR := mapM_toR_blank fops
  simp only [isNonEffects, Bool.and_eq_true] at hne
  obtain ⟨hnck, hne⟩ := hne
  cases htor : fops.mapM Op.toR with
  | none =>
      left; simp only [ledgerOracle, Option.bind_eq_bind, hmr, htor, Option.bind_none, and_self]
  | some rops =>
      rcases nonEffGo_runR H p env ops.length ops fops rops [.other, .eff, .other] l₁.vm l₂.vm
          (Nat.le_refl _) hne hfops htor (NonEffRel_init hst hctx) with
        ⟨hn1, hn2⟩ | ⟨s₁', s₂', hr1, hr2, hrel⟩
      · left; simp only [ledgerOracle, query, Option.bind_eq_bind, hmr, htor, hn1, hn2, Option.bind_some, Option.bind_none, and_self]
      · rcases hrel with ⟨hstk, _, hreads⟩
        -- the program has no `ckpt`: neither run records a checkpoint
        have hnr := noCkpt_toR hnck hfops htor
        have hck1 : s₁'.ckpts = [] := runR_ckpts_eq H _ rops (Nat.le_refl _) hnr _ _ hr1
        have hck2 : s₂'.ckpts = [] := runR_ckpts_eq H _ rops (Nat.le_refl _) hnr _ _ hr2
        obtain ⟨hl1, hl2⟩ := StackNE.length hstk
        cases hs1 : s₁'.stack with
        | nil => simp [hs1] at hl1
        | cons e1 t1 =>
          cases t1 with
          | nil => simp [hs1] at hl1
          | cons e2 t2 =>
            cases t2 with
            | nil => simp [hs1] at hl1
            | cons e3 t3 =>
              cases t3 with
              | cons _ _ => simp [hs1] at hl1
              | nil =>
                cases hs2 : s₂'.stack with
                | nil => simp [hs2] at hl2
                | cons f1 u1 =>
                  cases u1 with
                  | nil => simp [hs2] at hl2
                  | cons f2 u2 =>
                    cases u2 with
                    | nil => simp [hs2] at hl2
                    | cons f3 u3 =>
                      cases u3 with
                      | cons _ _ => simp [hs2] at hl2
                      | nil =>
                        rw [hs1, hs2] at hstk
                        obtain ⟨h1eq, ⟨he2, hf2⟩, _, _⟩ := hstk
                        have hst_eq : f1 = e1 := h1eq.symm
                        subst hst_eq
                        have hd1 : decodeEffects e2.val = some l₁.effects := by
                          rw [he2]; exact hl1wf
                        have hd2 : decodeEffects f2.val = some l₂.effects := by
                          rw [hf2]; exact hl2wf
                        cases hstr : f1.strong with
                        | false =>
                            left
                            simp only [ledgerOracle, query, Option.bind_eq_bind, hmr, htor, hr1, hr2, hs1, hs2,
                              hstr, Bool.false_eq_true, ite_false, Option.bind_some, Option.bind_none, and_self]
                        | true =>
                            cases hrb : readBack (popeqAligns (fops.map Exec.blank)) s₁'.reads with
                            | none =>
                                left
                                simp only [ledgerOracle, query, Option.bind_eq_bind, hmr, htor, hr1, hr2, hs1, hs2,
                                  hstr, ite_true, hd1, hd2, ← hreads, hrb, Option.bind_some, Option.pure_def,
                                  Option.bind_none, and_self]
                            | some vals =>
                                right
                                refine ⟨vals, f1.val, ?_, ?_⟩
                                · simp only [ledgerOracle, query, Option.bind_eq_bind, hmr, htor, hr1, hs1, hstr, ite_true, hd1, hrb, Option.bind_some, Option.pure_def, hck1, List.append_nil]
                                · simp only [ledgerOracle, query, Option.bind_eq_bind, hmr, htor, hr2, hs2, hstr, ite_true, hd2, ← hreads, hrb, Option.bind_some, Option.pure_def, hck2, List.append_nil]

/-! ## Witness footprint on effects and ledgerSink SoundLedger proof -/

theorem WitnessesOK.effectsMap {ω : Type} {w : WitnessOracle ω LedgerState} (hw : WitnessesOK w)
    (name : String) (args : List Fr) (x : ω) (l : LedgerState) (eff' : SV) :
    (w name args x { l with effects := eff' } =
      (w name args x l).map fun (r, x', l') => (r, x', { l' with effects := eff' })) ∧
    (∀ r x' l', w name args x l = some (r, x', l') → l'.effects = l.effects) := by
  cases hc : witnessClass name with
  | isolated =>
      obtain ⟨g, hg⟩ := hw.isolated hc
      rw [hg, hg]
      cases g args x <;> simp
  | zswapOutput =>
      obtain ⟨g, hg, _⟩ := hw.zswapOutput hc
      rw [hg, hg]
      cases g args x l.context <;> simp
  | user =>
      obtain ⟨g, hg⟩ := hw.user hc
      rw [hg, hg]
      cases g args x l.context l.state <;> simp

theorem step_preserves_wf {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    (hw : WitnessesOK w) {s s' : Exec.State ω LedgerState} {st : Stmt}
    (hs : Exec.step p (oracles H w) s st = some s') (hwf : s.ledger.WF) : s'.ledger.WF := by
  exact step_wf p H w hw hs hwf

theorem exec_request_eq_mapM (p : Prims) (env : Env) :
    ∀ {ops : List (Op Expr)}, (∀ op ∈ ops, ∀ c a r, op ≠ .popeq c a r) →
      Exec.request p env ops = ops.mapM (Op.mapM (Expr.eval p env))
  | [], _ => rfl
  | op :: ops, hno => by
      simp only [Exec.request, List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
      cases hop : op.mapM (Expr.eval p env) with
      | none => simp
      | some fop =>
          have hnf := op_mapM_not_popeq p env (fun c a r => hno op (List.mem_cons_self ..) c a r) hop
          have hbl : blank fop = fop := by
            cases fop with
            | popeq c a r => exact absurd rfl (hnf c a r)
            | _ => rfl
          rw [exec_request_eq_mapM p env (fun o ho => hno o (List.mem_cons_of_mem _ ho))]
          simp only [Option.bind_some, hbl]

private theorem varsList_eq_flatMap : ∀ xs : List Expr, Expr.varsList xs = xs.flatMap Expr.vars
  | [] => rfl
  | x :: xs => by simp [Expr.varsList, varsList_eq_flatMap xs]

private theorem opsAllVars_eq_opsVars (ops : List (Op Expr)) : opsAllVars ops = opsVars ops := by
  simp only [opsAllVars, opsVars]
  induction ops with
  | nil => rfl
  | cons op ops ih => simp [opAllVars, varsList_eq_flatMap, ih]

private theorem witness_preserves_vars {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (wg : Expr) (name : String) (args : List Expr) (outs : List (Var × Option Range)) (hint : Shape)
    {s s' : Exec.State ω σ} (hst : Exec.step p O s (.witness wg name args outs hint) = some s') :
    (∀ u, outs.all (fun q => q.1 != u) = true → s'.env u = s.env u) ∧
      s'.pub = s.pub ∧ s'.groups = s.groups := by
  refine ⟨fun u hu => Stmt.step_keeps _ hst u ?_, ?_, ?_⟩
  · simp only [Stmt.binds, List.mem_map]
    rintro ⟨⟨v, r⟩, hmem, rfl⟩
    have hq := List.all_eq_true.mp hu (v, r) hmem
    simp at hq
  all_goals
    simp only [Exec.step, Option.bind_eq_bind] at hst
    cases hg : wg.eval p s.env with
    | none => simp [hg] at hst
    | some gv =>
        simp only [hg, Option.bind_some] at hst
        by_cases hem : outs.isEmpty
        · simp only [hem, ite_true] at hst
          by_cases h1 : gv = 1
          · simp only [h1, ite_true] at hst
            cases hargs : Expr.evalList p s.env args with
            | none => simp [hargs] at hst
            | some av =>
                simp only [hargs, Option.bind_some] at hst
                cases hw : O.witness name av s.private_ s.ledger with
                | none => simp [hw] at hst
                | some r =>
                    simp only [hw, Option.bind_some, Option.pure_def] at hst
                    split at hst
                    · simp only [Option.some.injEq] at hst; cases hst; rfl
                    · cases hst
          · simp [h1] at hst; subst hst; rfl
        · simp only [hem, Bool.false_eq_true, ite_false] at hst
          cases hb : asBool gv with
          | none => simp [hb] at hst
          | some act =>
              cases act
              · simp only [hb, Bool.false_eq_true, ite_false, Option.bind_some] at hst
                cases ha : Exec.assign s.env outs (outs.map fun _ => 0) with
                | none => simp [ha] at hst
                | some env' => simp only [ha, Option.bind_some, Option.pure_def, Option.some.injEq] at hst; cases hst; rfl
              · simp only [hb, ite_true, Option.bind_some] at hst
                cases hargs : Expr.evalList p s.env args with
                | none => simp [hargs] at hst
                | some av =>
                    simp only [hargs, Option.bind_some] at hst
                    cases hw : O.witness name av s.private_ s.ledger with
                    | none => simp [hw] at hst
                    | some r =>
                        simp only [hw, Option.bind_some] at hst
                        cases ha : Exec.assign s.env outs r.1 with
                        | none => simp [ha] at hst
                        | some env' => simp only [ha, Option.bind_some, Option.pure_def, Option.some.injEq] at hst; cases hst; rfl

private theorem witness_preserves_effects {ω : Type} (H : Hooks) (p : Prims)
    (w : WitnessOracle ω LedgerState) (hw : WitnessesOK w)
    (wg : Expr) (name : String) (args : List Expr) (outs : List (Var × Option Range)) (hint : Shape)
    {s s' : Exec.State ω LedgerState}
    (hst : Exec.step p (oracles H w) s (.witness wg name args outs hint) = some s') :
    s'.ledger.effects = s.ledger.effects := by
  simp only [Exec.step, Option.bind_eq_bind] at hst
  cases hg : wg.eval p s.env with
  | none => simp [hg] at hst
  | some gv =>
      simp only [hg, Option.bind_some] at hst
      by_cases hem : outs.isEmpty
      · simp only [hem, ite_true] at hst
        by_cases h1 : gv = 1
        · simp only [h1, ite_true] at hst
          cases hargs : Expr.evalList p s.env args with
          | none => simp [hargs] at hst
          | some av =>
              simp only [hargs, Option.bind_some] at hst
              cases hwi : w name av s.private_ s.ledger with
              | none => simp [oracles, hwi] at hst
              | some r =>
                  simp only [oracles, hwi, Option.bind_some, Option.pure_def] at hst
                  split at hst
                  · simp only [Option.some.injEq] at hst; cases hst
                    exact (WitnessesOK.effectsMap hw name av s.private_ s.ledger s.ledger.effects).2 _ _ _ hwi
                  · cases hst
        · simp only [h1, ite_false, Option.some.injEq] at hst; simp [h1] at hst; subst hst; rfl
      · simp only [hem, Bool.false_eq_true, ite_false] at hst
        cases hb : asBool gv with
        | none => simp [hb] at hst
        | some act =>
            cases act
            · simp only [hb, Bool.false_eq_true, ite_false] at hst
              cases ha : Exec.assign s.env outs (outs.map fun _ => 0) with
              | none => simp [ha] at hst
              | some env' => simp only [ha, Option.bind_some, Option.pure_def, Option.some.injEq] at hst; cases hst; rfl
            · simp only [hb, ite_true] at hst
              cases hargs : Expr.evalList p s.env args with
              | none => simp [hargs] at hst
              | some av =>
                  simp only [hargs, Option.bind_some] at hst
                  cases hwi : w name av s.private_ s.ledger with
                  | none => simp [oracles, hwi] at hst
                  | some r =>
                      simp only [oracles, hwi, Option.bind_some] at hst
                      cases ha : Exec.assign s.env outs r.1 with
                      | none => simp [ha] at hst
                      | some env' =>
                          simp only [ha, Option.bind_some, Option.pure_def, Option.some.injEq] at hst
                          cases hst
                          exact (WitnessesOK.effectsMap hw name av s.private_ s.ledger s.ledger.effects).2 _ _ _ hwi

private theorem witness_step_mod_effects {ω : Type} (H : Hooks) (p : Prims)
    (w : WitnessOracle ω LedgerState) (hw : WitnessesOK w)
    (wg : Expr) (name : String) (args : List Expr) (outs : List (Var × Option Range)) (hint : Shape)
    (s : Exec.State ω LedgerState) (eff' : SV) (pb : List Fr) (gs : List Group) :
    Exec.step p (oracles H w) { s with pub := s.pub ++ pb, groups := s.groups ++ gs, ledger := { s.ledger with effects := eff' } } (.witness wg name args outs hint) =
      (Exec.step p (oracles H w) s (.witness wg name args outs hint)).map
        fun t => { t with pub := t.pub ++ pb, groups := t.groups ++ gs, ledger := { t.ledger with effects := eff' } } := by
  simp only [Exec.step, oracles, Option.bind_eq_bind]
  cases wg.eval p s.env with
  | none => rfl
  | some gv =>
      simp only [Option.bind_some]
      split
      · split
        · cases Expr.evalList p s.env args with
          | none => rfl
          | some av =>
              simp only [Option.bind_some]
              rw [(WitnessesOK.effectsMap hw name av s.private_ s.ledger eff').1]
              cases w name av s.private_ s.ledger with
              | none => rfl
              | some r => simp only [Option.map_some, Option.bind_some]; split <;> rfl
        · rfl
      · cases asBool gv with
        | none => rfl
        | some act =>
            cases act
            · simp only [Option.bind_some, Bool.false_eq_true, ite_false]
              cases Exec.assign s.env outs (outs.map fun _ => 0) <;> rfl
            · simp only [Option.bind_some, ite_true]
              cases Expr.evalList p s.env args with
              | none => rfl
              | some av =>
                  simp only [Option.bind_some]
                  rw [(WitnessesOK.effectsMap hw name av s.private_ s.ledger eff').1]
                  cases w name av s.private_ s.ledger with
                  | none => rfl
                  | some r =>
                      simp only [Option.map_some, Option.bind_some]
                      cases Exec.assign s.env outs r.1 <;> rfl

private theorem step_ledger_witness_eff {ω : Type} (H : Hooks) (p : Prims)
    (w : WitnessOracle ω LedgerState) (hw : WitnessesOK w)
    (g : Expr) (ops : List (Op Expr)) (hne : ops ≠ [])
    {S : List Nat} (heff : effectsSlots ops = some S)
    (wg : Expr) (name : String) (args : List Expr) (outs : List (Var × Option Range)) (hint : Shape)
    (hg_outs : outs.all (fun q => !g.vars.contains q.1) = true)
    (hops_outs : outs.all (fun q => !(opsAllVars ops).contains q.1) = true)
    (s : Exec.State ω LedgerState) (hwf : s.ledger.WF) :
    Exec.steps p (oracles H w) [.ledger g [] ops, .witness wg name args outs hint] s =
      Exec.steps p (oracles H w) [.witness wg name args outs hint, .ledger g [] ops] s := by
  rcases s with ⟨s_env, s_priv, s_pub, s_grp, s_prv, ⟨s_ctx, s_eff, s_st, s_log⟩⟩
  have hemL : (([]: List Var).isEmpty && ops.isEmpty) = false := by cases ops <;> simp_all
  have hnoPop := (effectsSlots_noPopeq heff).1
  have hg_congr : ∀ {s₂ : Exec.State ω LedgerState},
      (∀ u, outs.all (fun q => q.1 != u) = true → s₂.env u = s_env u) →
      g.eval p s₂.env = g.eval p s_env := fun heq => by
    apply eval_congr_of
    intro u hu
    apply heq u
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hg_outs ⊢
    intro q hq hqu; subst hqu; exact absurd hu (by simpa using hg_outs q hq)
  have hreq_congr : ∀ {s₂ : Exec.State ω LedgerState},
      (∀ u, outs.all (fun q => q.1 != u) = true → s₂.env u = s_env u) →
      Exec.request p s₂.env ops = Exec.request p s_env ops := fun heq => by
    apply request_env_congr
    intro u hu
    apply heq u
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hops_outs ⊢
    intro q hq hqu; subst hqu; exact absurd hu (by simpa using hops_outs q hq)
  have hlg_congr : ∀ (act : Bool) {s₂ : Exec.State ω LedgerState},
      (∀ u, outs.all (fun q => q.1 != u) = true → s₂.env u = s_env u) →
      ledgerGroups p s₂.env act ops = ledgerGroups p s_env act ops := fun act s₂ heq => by
    apply ledgerGroups_env_congr p
    intro u hu
    apply heq u
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hops_outs ⊢
    intro q hq hqu; subst hqu; exact absurd hu (by simpa using hops_outs q hq)
  simp only [Exec.steps, Option.bind_eq_bind]
  cases hbw : Exec.step p (oracles H w) ⟨s_env, s_priv, s_pub, s_grp, s_prv, ⟨s_ctx, s_eff, s_st, s_log⟩⟩ (.witness wg name args outs hint) with
  | none =>
      simp only [Option.bind_none]
      cases hl : Exec.step p (oracles H w) ⟨s_env, s_priv, s_pub, s_grp, s_prv, ⟨s_ctx, s_eff, s_st, s_log⟩⟩ (.ledger g [] ops) with
      | none => rfl
      | some s₁ =>
          simp only [Exec.step, hemL, Bool.false_eq_true, ite_false, Option.bind_eq_bind] at hl
          cases hg : g.eval p s_env with
          | none => simp [hg] at hl
          | some gv =>
              simp only [hg, Option.bind_some] at hl
              cases hgb : asBool gv with
              | none => simp [hgb] at hl
              | some actL =>
                  simp only [hgb, Option.bind_some] at hl
                  cases actL
                  · simp only [Bool.false_eq_true, ite_false, List.map_nil, Exec.assign,
                      Option.bind_some, Option.pure_def] at hl
                    cases hgs : ledgerGroups p s_env false ops with
                    | none => simp [hgs] at hl
                    | some gs =>
                        simp only [hgs, Option.bind_some, Option.some.injEq] at hl
                        subst hl
                        simp only [Option.bind_some]
                        have hm := witness_step_mod_effects H p w hw wg name args outs hint
                          ⟨s_env, s_priv, s_pub, s_grp, s_prv, ⟨s_ctx, s_eff, s_st, s_log⟩⟩ s_eff [] gs
                        dsimp only at hm
                        rw [List.append_nil] at hm
                        rw [hm, hbw]; rfl
                  · simp only [ite_true] at hl
                    cases hreq : Exec.request p s_env ops with
                    | none => simp [hreq] at hl
                    | some req =>
                        simp only [hreq, Option.bind_some] at hl
                        rcases isEffectsOnly_ledgerOracle H p s_env heff
                            (exec_request_eq_mapM p s_env hnoPop ▸ hreq) hwf rfl with ⟨hn, _⟩ | ⟨eff', _, ho1, _⟩
                        · simp [oracles, hn] at hl
                        · simp only [oracles, ho1, List.map_nil, Exec.assign, Option.bind_some,
                            Option.pure_def] at hl
                          cases hgs : ledgerGroups p s_env true ops with
                          | none => simp [hgs] at hl
                          | some gs =>
                              simp only [hgs, Option.bind_some, Option.some.injEq] at hl
                              subst hl
                              simp only [Option.bind_some]
                              have hm := witness_step_mod_effects H p w hw wg name args outs hint
                                ⟨s_env, s_priv, s_pub, s_grp, s_prv, ⟨s_ctx, s_eff, s_st, s_log⟩⟩ eff' [] gs
                              dsimp only at hm
                              rw [hm, hbw]; rfl
  | some s₂ =>
      simp only [Option.bind_some]
      obtain ⟨heqv, hpub2, hgr2⟩ := witness_preserves_vars p (oracles H w) wg name args outs hint hbw
      have heff2 := witness_preserves_effects H p w hw wg name args outs hint hbw
      have hs1_step : Exec.step p (oracles H w) ⟨s_env, s_priv, s_pub, s_grp, s_prv, ⟨s_ctx, s_eff, s_st, s_log⟩⟩ (.ledger g [] ops) =
          (g.eval p s_env).bind fun gv => (asBool gv).bind fun active =>
            if active then
              (Exec.request p s_env ops).bind fun req =>
                ((oracles H w).ledger req ⟨s_ctx, s_eff, s_st, s_log⟩).bind fun res =>
                  (Exec.assign s_env [] res.1).bind fun env =>
                    (ledgerGroups p env true ops).bind fun groups =>
                      some { env := env, priv := s_priv, pub := s_pub ++ res.1, groups := s_grp ++ groups, private_ := s_prv, ledger := res.2 }
            else
              (ledgerGroups p s_env false ops).bind fun groups =>
                some { env := s_env, priv := s_priv, pub := s_pub, groups := s_grp ++ groups, private_ := s_prv, ledger := ⟨s_ctx, s_eff, s_st, s_log⟩ } := by
        simp only [Exec.step, hemL, Bool.false_eq_true, ite_false, Option.bind_eq_bind,
          List.map_nil, Exec.assign, Option.bind_some, Option.pure_def]
      have hs2_step : Exec.step p (oracles H w) s₂ (.ledger g [] ops) =
          (g.eval p s_env).bind fun gv => (asBool gv).bind fun active =>
            if active then
              (Exec.request p s₂.env ops).bind fun req =>
                ((oracles H w).ledger req s₂.ledger).bind fun res =>
                  (Exec.assign s₂.env [] res.1).bind fun env =>
                    (ledgerGroups p env true ops).bind fun groups =>
                      some { env := env, priv := s₂.priv, pub := s₂.pub ++ res.1, groups := s₂.groups ++ groups, private_ := s₂.private_, ledger := res.2 }
            else
              (ledgerGroups p s₂.env false ops).bind fun groups =>
                some { env := s₂.env, priv := s₂.priv, pub := s₂.pub, groups := s₂.groups ++ groups, private_ := s₂.private_, ledger := s₂.ledger } := by
        simp only [Exec.step, hemL, Bool.false_eq_true, ite_false, Option.bind_eq_bind, hg_congr heqv,
          List.map_nil, Exec.assign, Option.bind_some, Option.pure_def]
      rw [hs1_step, hs2_step]
      cases hg : g.eval p s_env with
      | none => rfl
      | some gv =>
          simp only [Option.bind_some]
          cases hgb : asBool gv with
          | none => rfl
          | some actL =>
              simp only [Option.bind_some]
              cases actL
              · simp only [Bool.false_eq_true, ite_false, hlg_congr false heqv]
                cases hgs : ledgerGroups p s_env false ops with
                | none => rfl
                | some gs =>
                    simp only [Option.bind_some]
                    have hm := witness_step_mod_effects H p w hw wg name args outs hint
                      ⟨s_env, s_priv, s_pub, s_grp, s_prv, ⟨s_ctx, s_eff, s_st, s_log⟩⟩ s_eff [] gs
                    dsimp only at hm
                    rw [List.append_nil] at hm
                    rw [hm, hbw]
                    simp only [Option.map_some, Option.bind_some, Option.some.injEq]
                    rcases s₂ with ⟨e₂, pv₂, pb₂, gr₂, pr₂, ⟨c₂, ef₂, st₂⟩⟩
                    simp_all
              · simp only [ite_true, hreq_congr heqv]
                cases hreq : Exec.request p s_env ops with
                | none => rfl
                | some req =>
                    simp only [Option.bind_some]
                    rcases isEffectsOnly_ledgerOracle H p s_env heff
                        (exec_request_eq_mapM p s_env hnoPop ▸ hreq) hwf heff2.symm with
                      ⟨hn1, hn2⟩ | ⟨eff', _, ho1, ho2⟩
                    · simp [oracles, hn1, hn2]
                    · simp only [oracles, ho1, ho2, List.append_nil, Exec.assign, Option.bind_some, hlg_congr true heqv]
                      cases hgs : ledgerGroups p s_env true ops with
                      | none => rfl
                      | some gs =>
                          simp only [Option.bind_some]
                          have hm := witness_step_mod_effects H p w hw wg name args outs hint
                            ⟨s_env, s_priv, s_pub, s_grp, s_prv, ⟨s_ctx, s_eff, s_st, s_log⟩⟩ eff' [] gs
                          dsimp only at hm
                          rw [List.append_nil] at hm
                          simp only [oracles] at hm hbw
                          rw [hm, hbw]
                          simp only [Option.map_some, Option.bind_some, Option.some.injEq]
                          rcases s₂ with ⟨e₂, pv₂, pb₂, gr₂, pr₂, ⟨c₂, ef₂, st₂⟩⟩
                          simp_all

private theorem lcommutes_of_canFloat {g : Expr} {rs : List Var} {ops : List (Op Expr)} {b : Stmt}
    (hbnot : b.isLedger = false)
    (hiso : ∀ wg name a o sh, b = .witness wg name a o sh → isolatedWitness name = true)
    (hcb : canFloatStmt (.ledger g rs ops) b = true) :
    lcommutes false (.ledger g rs ops) b = true := by
  simp only [lcommutes, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · cases b with
    | witness wg name args outs hint => exact Bool.or_eq_true _ _ |>.mpr (Or.inl (hiso wg name args outs hint rfl))
    | _ => first | rfl | simp [canFloatStmt] at hcb
  · intro v hv hvb
    rw [Stmt.mUses, ← opsAllVars_eq_opsVars] at hv
    cases b with
    | bind u _ e =>
        simp only [canFloatStmt, Bool.and_eq_true, Bool.not_eq_true'] at hcb
        simp only [Stmt.mBinds, List.contains_eq_mem, decide_eq_true_eq, List.mem_singleton] at hvb
        subst hvb
        rcases List.mem_append.mp hv with hv1 | hv2 <;> simp_all
    | assert _ _ | constrain _ _ => simp [Stmt.mBinds] at hvb
    | witness _ _ _ outs _ =>
        simp only [canFloatStmt, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcb
        simp only [Stmt.mBinds, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at hvb
        rcases hvb with ⟨q, hq, rfl⟩
        have hq' := hcb.1.2 q hq
        rcases List.mem_append.mp hv with hv1 | hv2 <;> simp_all
    | ledger _ _ _ => simp [Stmt.isLedger] at hbnot
    | _ => simp [canFloatStmt] at hcb
  · intro v hv
    simp only [Stmt.mBinds] at hv
    cases b with
    | bind u _ e =>
        simp only [canFloatStmt, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hcb
        simp only [Stmt.mUses, Stmt.mBinds, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq,
          not_or, List.mem_singleton]
        refine ⟨fun hve => by have := hcb.1.1.1 v hve; simp [hv] at this,
          fun heq => by subst heq; simp [hv] at hcb⟩
    | assert cond _ =>
        simp only [canFloatStmt, List.all_eq_true, Bool.not_eq_true'] at hcb
        simp only [Stmt.mUses, Stmt.mBinds, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq,
          not_or, List.not_mem_nil, not_false_eq_true, and_true]
        intro hvc; have := hcb v hvc; simp_all
    | constrain e _ =>
        simp only [canFloatStmt, List.all_eq_true, Bool.not_eq_true'] at hcb
        simp only [Stmt.mUses, Stmt.mBinds, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq,
          not_or, List.not_mem_nil, not_false_eq_true, and_true]
        intro hve; have := hcb v hve; simp_all
    | witness wg _ args outs _ =>
        simp only [canFloatStmt, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcb
        simp only [Stmt.mUses, Stmt.mBinds, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq,
          not_or, List.mem_append, List.mem_map]
        refine ⟨⟨fun hvw => by have := hcb.1.1.1 v hvw; simp [hv] at this,
          fun hva => by
            obtain ⟨a, ha, hv_a⟩ := by rw [varsList_eq_flatMap, List.mem_flatMap] at hva; exact hva
            have := hcb.1.1.2 a ha v hv_a; simp [hv] at this⟩,
          fun ⟨q, hq, heq⟩ => by subst heq; have hq' := hcb.1.2 q hq; simp [hv] at hq'⟩
    | ledger _ _ _ => simp [Stmt.isLedger] at hbnot
    | _ => simp [canFloatStmt] at hcb

private theorem step_ledger_empty_ops_comm {ω : Type} (H : Hooks) (p : Prims)
    (w : WitnessOracle ω LedgerState) (hw : WitnessesOK w)
    (g : Expr) (rs : List Var) {b : Stmt} (hcb : canFloatStmt (.ledger g rs []) b = true)
    (s : Exec.State ω LedgerState) (hwf : s.ledger.WF) :
    Exec.steps p (oracles H w) [.ledger g rs [], b] s =
      Exec.steps p (oracles H w) [b, .ledger g rs []] s := by
  cases rs with
  | nil =>
      have hgb : ∀ s', Exec.step p (oracles H w) s b = some s' → g.eval p s'.env = g.eval p s.env := by
        intro s' hs'
        apply eval_congr_of
        intro u hu
        apply Stmt.step_keeps b hs' u
        cases b with
        | bind v _ _ =>
            simp only [canFloatStmt, Bool.and_eq_true, Bool.not_eq_true'] at hcb
            simp only [Stmt.binds, List.mem_singleton]
            intro heq; subst heq; simp_all
        | assert _ _ | constrain _ _ => simp [Stmt.binds]
        | witness _ _ _ outs _ =>
            simp only [canFloatStmt, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hcb
            simp only [Stmt.binds, List.mem_map]
            rintro ⟨⟨v, r⟩, hmem, rfl⟩
            have hq := hcb.1.2 (v, r) hmem
            exact absurd hu (by simpa using hq.1.1)
        | ledger _ rs2 _ =>
            simp only [canFloatStmt, List.isEmpty_nil, Bool.true_and, Bool.and_eq_true,
              Bool.not_eq_true', List.all_eq_true] at hcb
            simp only [Stmt.binds]
            intro hmem
            have hq2 := hcb.1.1 u hmem
            exact absurd hu (by simpa using hq2.1)
        | _ => simp [canFloatStmt] at hcb
      have hL : ∀ t : Exec.State ω LedgerState,
          Exec.step p (oracles H w) t (.ledger g [] []) = (g.eval p t.env).map fun _ => t := by
        intro t; simp only [Exec.step, List.isEmpty_nil, Bool.and_self, ite_true, Option.bind_eq_bind]
        cases g.eval p t.env <;> rfl
      simp only [Exec.steps, Option.bind_eq_bind]
      cases hb : Exec.step p (oracles H w) s b with
      | none =>
          rw [hL s]
          cases g.eval p s.env with
          | none => rfl
          | some _ => simp [hb]
      | some s' =>
          rw [hL s]
          simp only [Option.map_some, Option.bind_some]
          rw [hL s', hgb s' hb]
          cases g.eval p s.env with
          | none => rfl
          | some _ => simp [hb]
  | cons r rs' =>
      have hbnot : b.isLedger = false := by cases b <;> first | rfl | simp [canFloatStmt] at hcb
      have hiso_b : ∀ wg name a o sh, b = .witness wg name a o sh → isolatedWitness name = true := by
        rintro wg name a o sh rfl
        simp only [canFloatStmt, Bool.and_eq_true, List.isEmpty_cons, Bool.false_and, Bool.or_false] at hcb
        exact hcb.2
      have hlc0 := lcommutes_of_canFloat hbnot hiso_b hcb
      have hlc := hlc0
      simp only [lcommutes, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hlc
      obtain ⟨⟨-, hc1⟩, hc2⟩ := hlc
      have hiso : ∀ wg name a o sh, b = .witness wg name a o sh → Isolated (oracles H w).witness name :=
        fun wg name a o sh h => hw.isolated (beq_iff_eq.mp (hiso_b wg name a o sh h))
      have hor_nil : ∀ l : LedgerState, l.WF → ledgerOracle H [] l = some ([], l) := by
        intro l hlwf
        have hdec : decodeEffects l.effects = some l.effects := hlwf
        cases l
        simp [ledgerOracle, query, runR, LedgerState.vm, VmState.init, hdec, popeqAligns, readBack]
      have stepL_nf : ∀ (t : Exec.State ω LedgerState), t.ledger.WF →
          Exec.step p (oracles H w) t (.ledger g (r :: rs') []) =
            (g.eval p t.env).bind fun gv => (asBool gv).bind fun act =>
              if act then none
              else (Exec.assign t.env ((r :: rs').map (·, none)) ((r :: rs').map fun _ => 0)).map fun env' =>
                { t with env := env' } := by
        intro t htwf
        simp only [Exec.step, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ite_false, Option.bind_eq_bind]
        cases g.eval p t.env with
        | none => rfl
        | some gv =>
            simp only [Option.bind_some]
            cases asBool gv with
            | none => rfl
            | some act =>
                simp only [Option.bind_some]
                cases act with
                | false =>
                    simp only [Bool.false_eq_true, ite_false, List.map_cons, Exec.assign,
                      Option.pure_def]
                    cases hassign : Exec.assign (t.env.set r 0) (List.map (fun v => (v, none)) rs')
                        (List.map (fun _ => 0) rs') with
                    | none => rfl
                    | some env' => simp [ledgerGroups]
                | true => simp [Exec.request, oracles, hor_nil t.ledger htwf, Exec.assign]
      obtain ⟨o, hW, ho⟩ := step_patch p (oracles H w) b hbnot hiso hlc0 s
      simp only [Exec.steps, Option.bind_eq_bind]
      rw [ho s (fun _ _ => rfl) rfl]
      have hafter : ∀ t, Exec.step p (oracles H w) s (.ledger g (r :: rs') []) = some t →
          Exec.step p (oracles H w) t b = o.map (·.apply t) := by
        intro t ht
        apply ho t
        · intro v hv
          apply step_env_frame p (oracles H w) ht v
          intro hvr
          have hb := hc2 v (by simpa [Stmt.mBinds, Stmt.lrBinds] using hvr)
          simp [hv] at hb
        · exact ledger_step_private p (oracles H w) ht
      cases o with
      | none =>
          simp only [Option.map_none, Option.bind_none]
          cases ht : Exec.step p (oracles H w) s (.ledger g (r :: rs') []) with
          | none => rfl
          | some t => simp [hafter t ht]
      | some P =>
          have hPwf : (P.apply s).ledger.WF := by
            have hstep_b : Exec.step p (oracles H w) s b = some (P.apply s) := by
              rw [ho s (fun _ _ => rfl) rfl]; rfl
            exact step_preserves_wf H p w hw hstep_b hwf
          simp only [Option.map_some, Option.bind_some]
          rw [stepL_nf (P.apply s) hPwf, stepL_nf s hwf]
          have hgP : g.eval p (P.apply s).env = g.eval p s.env :=
            eval_congr_of fun w0 hw0 => by
              simp only [Patch.apply, Patch.env]
              split
              · next hmem =>
                have := hc1 w0 (by simp [Stmt.mUses, hw0])
                exact absurd (hW P rfl w0 hmem) (by simpa using this)
              · rfl
          rw [hgP]
          cases hg : g.eval p s.env with
          | none => rfl
          | some gv =>
              simp only [Option.bind_some]
              cases hgb : asBool gv with
              | none => rfl
              | some act =>
                  simp only [Option.bind_some]
                  cases act with
                  | true => simp
                  | false =>
                    simp only [Bool.false_eq_true, ite_false]
                    have hrsP : ∀ v ∈ r :: rs', v ∉ P.W := fun v hv hvW => by
                      have h := hc2 v (by simpa [Stmt.mBinds] using hv)
                      simp only [Bool.or_eq_true, not_or] at h
                      exact h.2 (by simpa using hW P rfl v hvW)
                    have hpa := assign_patchenv P s.env (r :: rs') ((r :: rs').map fun _ => 0) hrsP
                    cases ha : Exec.assign s.env ((r :: rs').map (·, none)) ((r :: rs').map fun _ => 0) with
                    | none => simp only [Patch.apply] at hpa ⊢; rw [hpa, ha]; rfl
                    | some env' =>
                        simp only [Patch.apply] at hpa ⊢
                        simp only [hpa, ha, Option.map_some, Option.bind_some]
                        have hl : Exec.step p (oracles H w) s (.ledger g (r :: rs') []) =
                            some { s with env := env' } := by
                          rw [stepL_nf s hwf, hg]; simp only [hgb, Option.bind_some, Bool.false_eq_true, ite_false, ha, Option.map_some]
                        have hbt := hafter { s with env := env' } hl
                        rw [hbt]
                        simp only [Option.map_some, Patch.apply]
                        cases s; rfl

private def stateObs {ω : Type} (s : Exec.State ω LedgerState) :
    Env × List Fr × ω × LedgerState :=
  (s.env, s.priv, s.private_, s.ledger)

private theorem step_stateObs_congr {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {s₁ s₂ : Exec.State ω σ} (st : Stmt)
    (he : s₁.env = s₂.env) (hp : s₁.priv = s₂.priv)
    (hpr : s₁.private_ = s₂.private_) (hl : s₁.ledger = s₂.ledger) :
    (Exec.step p O s₁ st).map (fun s => (s.env, s.priv, s.private_, s.ledger)) =
      (Exec.step p O s₂ st).map (fun s => (s.env, s.priv, s.private_, s.ledger)) := by
  rcases s₁ with ⟨e1, pv1, pb1, gr1, pr1, l1⟩
  rcases s₂ with ⟨e2, pv2, pb2, gr2, pr2, l2⟩
  dsimp only at he hp hpr hl
  subst he; subst hp; subst hpr; subst hl
  cases st with
  | bind v h e =>
      simp only [Exec.step, Option.bind_eq_bind]
      cases Expr.eval p e1 e with | none => rfl | some val => rfl
  | assert cond msg =>
      simp only [Exec.step, Option.bind_eq_bind]
      cases Expr.eval p e1 cond with
      | none => rfl
      | some gv => simp only [Option.bind_some]; cases asBool gv with | none => rfl | some b => cases b <;> rfl
  | constrain e r =>
      simp only [Exec.step, Option.bind_eq_bind]
      cases Expr.eval p e1 e with
      | none => rfl
      | some val => simp only [Option.bind_some]; split <;> rfl
  | witness wg name args outs hint =>
      simp only [Exec.step, Option.bind_eq_bind]
      cases Expr.eval p e1 wg with
      | none => rfl
      | some gv =>
          simp only [Option.bind_some]
          by_cases hem : outs.isEmpty
          · simp only [hem, ite_true]
            by_cases h1 : gv = 1
            · simp only [h1, ite_true]
              cases Expr.evalList p e1 args with
              | none => rfl
              | some av =>
                  simp only [Option.bind_some]
                  cases O.witness name av pr1 l1 with
                  | none => rfl
                  | some r => simp only [Option.bind_some]; split <;> rfl
            · simp only [h1, ite_false]; rfl
          · simp only [hem, Bool.false_eq_true, ite_false]
            cases asBool gv with
            | none => rfl
            | some act =>
                cases act
                · simp only [Option.bind_some, Bool.false_eq_true, ite_false]
                  cases Exec.assign e1 outs (outs.map fun _ => 0) <;> rfl
                · simp only [Option.bind_some, ite_true]
                  cases Expr.evalList p e1 args with
                  | none => rfl
                  | some av =>
                      simp only [Option.bind_some]
                      cases O.witness name av pr1 l1 with
                      | none => rfl
                      | some r => simp only [Option.bind_some]; cases Exec.assign e1 outs r.1 <;> rfl
  | ledger g rs ops =>
      simp only [Exec.step, Option.bind_eq_bind]
      cases Expr.eval p e1 g with
      | none => rfl
      | some gv =>
          simp only [Option.bind_some]
          by_cases hem : rs.isEmpty && ops.isEmpty
          · simp only [hem, ite_true]; rfl
          · simp only [hem, Bool.false_eq_true, ite_false]
            cases asBool gv with
            | none => rfl
            | some act =>
                cases act
                · simp only [Option.bind_some, Bool.false_eq_true, ite_false]
                  cases Exec.assign e1 (rs.map (·, none)) (rs.map fun _ => 0) with
                  | none => rfl
                  | some env' => simp only [Option.bind_some]; cases ledgerGroups p env' false ops <;> rfl
                · simp only [Option.bind_some, ite_true]
                  cases Exec.request p e1 ops with
                  | none => rfl
                  | some req =>
                      simp only [Option.bind_some]
                      cases O.ledger req l1 with
                      | none => rfl
                      | some r =>
                          simp only [Option.bind_some]
                          cases Exec.assign e1 (rs.map (·, none)) r.1 with
                          | none => rfl
                          | some env' => simp only [Option.bind_some]; cases ledgerGroups p env' true ops <;> rfl
  | bindVal | constrainEq | unpack | witnessTyped | ledgerTyped =>
      simp only [Exec.step, Option.bind_eq_bind, Option.bind]
      repeat' (first | rfl | (split <;> try simp_all))

private theorem steps_stateObs_congr {ω : Type} (p : Prims) (O : Exec.Oracles ω LedgerState) :
    ∀ (l : List Stmt) {s₁ s₂ : Exec.State ω LedgerState},
      stateObs s₁ = stateObs s₂ →
      (Exec.steps p O l s₁).map stateObs = (Exec.steps p O l s₂).map stateObs
  | [], s₁, s₂, h => by simp [Exec.steps, h]
  | st :: rest, s₁, s₂, h => by
      simp only [stateObs, Prod.mk.injEq] at h
      have h1 := step_stateObs_congr p O st h.1 h.2.1 h.2.2.1 h.2.2.2
      simp only [Exec.steps, Option.bind_eq_bind]
      cases hs1 : Exec.step p O s₁ st with
      | none =>
          have hs2 : Exec.step p O s₂ st = none := by
            cases h2 : Exec.step p O s₂ st <;> simp [hs1, h2] at h1; rfl
          simp [hs2]
      | some s₁' =>
          cases hs2 : Exec.step p O s₂ st with
          | none => simp [hs1, hs2] at h1
          | some s₂' =>
              simp only [hs1, hs2, Option.map_some, Option.some.injEq] at h1
              simp only [Option.bind_some]
              exact steps_stateObs_congr p O rest h1

private theorem step_ledger_ledger_eff_nonEff {ω : Type} (H : Hooks) (p : Prims)
    (w : WitnessOracle ω LedgerState) (g1 : Expr) (op1 : Op Expr) (ops1' : List (Op Expr))
    (g2 : Expr) (rs2 : List Var) (ops2 : List (Op Expr)) {S : List Nat}
    (heff1 : effectsSlots (op1 :: ops1') = some S) (hne2 : isNonEffects ops2 = true)
    (hdisj : rs2.all (fun v => !g1.vars.contains v && !(opsAllVars (op1 :: ops1')).contains v) = true)
    (s : Exec.State ω LedgerState) (hwf : s.ledger.WF) :
    (Exec.steps p (oracles H w) [.ledger g1 [] (op1 :: ops1'), .ledger g2 rs2 ops2] s).map stateObs =
      (Exec.steps p (oracles H w) [.ledger g2 rs2 ops2, .ledger g1 [] (op1 :: ops1')] s).map stateObs := by
  rcases s with ⟨s_env, s_priv, s_pub, s_grp, s_prv, ⟨s_ctx, s_eff, s_st, s_log⟩⟩
  have hwf0 : (⟨s_ctx, s_eff, s_st, s_log⟩ : LedgerState).WF := hwf
  have hem1 : (([]: List Var).isEmpty && (op1 :: ops1').isEmpty) = false := rfl
  have hnoPop1 := (effectsSlots_noPopeq heff1).1
  have hdisj' : ∀ w ∈ rs2, !g1.vars.contains w = true ∧ !(opsAllVars (op1 :: ops1')).contains w = true := by
    intro w hw; simpa [Bool.and_eq_true] using List.all_eq_true.mp hdisj w hw
  have hvars_disj : ∀ (env' : Env), (∀ u, rs2.contains u = false → env' u = s_env u) →
      g1.eval p env' = g1.eval p s_env ∧
      Exec.request p env' (op1 :: ops1') = Exec.request p s_env (op1 :: ops1') ∧
      (∀ act, ledgerGroups p env' act (op1 :: ops1') = ledgerGroups p s_env act (op1 :: ops1')) := by
    intro env' heq
    have hg1 : g1.eval p env' = g1.eval p s_env := by
      apply eval_congr_of; intro u hu
      apply heq u
      rw [List.contains_eq_mem]; exact decide_eq_false (fun hmem => by
        have := (hdisj' u hmem).1; simp [hu] at this)
    have hreq1 : Exec.request p env' (op1 :: ops1') = Exec.request p s_env (op1 :: ops1') := by
      apply request_env_congr; intro u hu
      apply heq u
      rw [List.contains_eq_mem]; exact decide_eq_false (fun hmem => by
        have := (hdisj' u hmem).2; simp [hu] at this)
    have hlg1 : ∀ act, ledgerGroups p env' act (op1 :: ops1') = ledgerGroups p s_env act (op1 :: ops1') := by
      intro act; apply ledgerGroups_env_congr p act; intro u hu
      apply heq u
      rw [List.contains_eq_mem]; exact decide_eq_false (fun hmem => by
        have := (hdisj' u hmem).2; simp [hu] at this)
    exact ⟨hg1, hreq1, hlg1⟩
  have hL1_at : ∀ (t : Exec.State ω LedgerState) (eff_in : SV),
      t.ledger.WF → t.ledger.effects = eff_in →
      (∀ u, rs2.contains u = false → t.env u = s_env u) →
      (Exec.step p (oracles H w) t (.ledger g1 [] (op1 :: ops1'))).map stateObs =
        (g1.eval p s_env).bind fun gv => (asBool gv).bind fun act =>
          if act then
            (Exec.request p s_env (op1 :: ops1')).bind fun req =>
              ((oracles H w).ledger req t.ledger).bind fun (_, res_l) =>
                (ledgerGroups p s_env true (op1 :: ops1')).map fun _ =>
                  (t.env, t.priv, t.private_, { t.ledger with effects := res_l.effects })
          else
            (ledgerGroups p s_env false (op1 :: ops1')).map fun _ => stateObs t := by
    intro t eff_in htwf heff_eq henv
    obtain ⟨hg1c, hreq1c, hlg1c⟩ := hvars_disj t.env henv
    simp only [Exec.step, hem1, Bool.false_eq_true, ite_false, Option.bind_eq_bind,
      hg1c, hreq1c, List.map_nil, Exec.assign]
    cases hg1 : g1.eval p s_env with
    | none => rfl
    | some gv1 =>
      simp only [Option.bind_some]
      cases hgb1 : asBool gv1 with
      | none => rfl
      | some act1 =>
        simp only [Option.bind_some]
        cases act1
        · simp only [Bool.false_eq_true, ite_false, hlg1c false, Option.bind_some]
          cases ledgerGroups p s_env false (op1 :: ops1') <;> rfl
        · simp only [ite_true]
          cases hreq1 : Exec.request p s_env (op1 :: ops1') with
          | none => rfl
          | some req1 =>
            simp only [Option.bind_some]
            rcases @isEffectsOnly_ledgerOracle H p s_env (op1 :: ops1') _ _ heff1
                (exec_request_eq_mapM p s_env hnoPop1 ▸ hreq1) t.ledger ⟨s_ctx, eff_in, s_st, s_log⟩ htwf heff_eq with
              ⟨hn1, _⟩ | ⟨eff', _, ho1, _⟩
            · simp [oracles, hn1]
            · simp only [oracles, ho1, List.map_nil, Exec.assign, Option.bind_some, Option.pure_def, hlg1c true]
              cases ledgerGroups p s_env true (op1 :: ops1') <;> simp [stateObs]
  -- Evaluate both 2-step sequences explicitly by decomposing step 1 and step 2
  have h1_none : (Exec.steps p (oracles H w) [.ledger g1 [] (op1 :: ops1'), .ledger g2 rs2 ops2]
      ⟨s_env, s_priv, s_pub, s_grp, s_prv, ⟨s_ctx, s_eff, s_st, s_log⟩⟩).map stateObs =
      (g1.eval p s_env).bind fun gv1 => (asBool gv1).bind fun act1 =>
      (g2.eval p s_env).bind fun gv2 =>
      let l1_eff_opt : Option SV :=
        if act1 then
          (Exec.request p s_env (op1 :: ops1')).bind fun req1 =>
            (ledgerOracle H req1 ⟨s_ctx, s_eff, s_st, s_log⟩).bind fun (_, res1) =>
              (ledgerGroups p s_env true (op1 :: ops1')).map fun _ => res1.effects
        else (ledgerGroups p s_env false (op1 :: ops1')).map fun _ => s_eff
      l1_eff_opt.bind fun eff1 =>
      if rs2.isEmpty && ops2.isEmpty then some (s_env, s_priv, s_prv, ⟨s_ctx, eff1, s_st, s_log⟩)
      else (asBool gv2).bind fun act2 =>
        if act2 then
          (Exec.request p s_env ops2).bind fun req2 =>
            (ledgerOracle H req2 ⟨s_ctx, s_eff, s_st, s_log⟩).bind fun (vals2, l2') =>
              (Exec.assign s_env (rs2.map (·, none)) vals2).bind fun env2 =>
                (ledgerGroups p env2 true ops2).map fun _ => (env2, s_priv, s_prv, ⟨s_ctx, eff1, l2'.state, s_log⟩)
        else
          (Exec.assign s_env (rs2.map (·, none)) (rs2.map fun _ => 0)).bind fun env2 =>
            (ledgerGroups p env2 false ops2).map fun _ => (env2, s_priv, s_prv, ⟨s_ctx, eff1, s_st, s_log⟩) := by
    simp only [Exec.steps, Option.bind_eq_bind, Exec.step, hem1, Bool.false_eq_true, ite_false]
    cases hg1 : g1.eval p s_env with
    | none => simp
    | some gv1 =>
      simp only [Option.bind_some]
      cases hgb1 : asBool gv1 with
      | none => simp
      | some act1 =>
        simp only [Option.bind_some]
        cases act1
        · simp only [Bool.false_eq_true, ite_false, List.map_nil, Exec.assign, Option.bind_some, Option.pure_def]
          cases hlg1 : ledgerGroups p s_env false (op1 :: ops1') with
          | none => simp [Exec.step, hem1]
          | some gs1 =>
            simp only [Option.bind_some]
            cases hg2 : g2.eval p s_env with
            | none => simp [Exec.step, hg2]
            | some gv2 =>
              simp only [Exec.step, hg2, Option.bind_some]
              by_cases hem2 : (rs2.isEmpty && ops2.isEmpty) = true
              · simp [hem2, stateObs]
              · simp only [hem2, Bool.false_eq_true, ite_false]
                cases hgb2 : asBool gv2 with
                | none => simp
                | some act2 =>
                  simp only [Option.bind_some]
                  cases act2
                  · simp only [Bool.false_eq_true, ite_false]
                    cases has : Exec.assign s_env (rs2.map (·, none)) (rs2.map fun _ => 0) <;> simp
                    cases hlg2 : ledgerGroups p _ false ops2 <;> simp [stateObs]
                  · simp only [ite_true]
                    cases hreq2 : Exec.request p s_env ops2 with
                    | none => simp
                    | some req2 =>
                      simp only [Option.bind_some]
                      cases hled2 : ledgerOracle H req2 ⟨s_ctx, s_eff, s_st, s_log⟩ with
                      | none => simp [oracles, hled2]
                      | some res2 =>
                        rcases isNonEffects_ledgerOracle H p s_env hne2 hreq2 hwf0 hwf0 rfl rfl with
                          ⟨hn, _⟩ | ⟨vals2, st2', ho1, _⟩
                        · simp [hn] at hled2
                        · rw [ho1] at hled2; cases hled2
                          simp only [oracles, Option.bind_some]
                          cases has : Exec.assign s_env (rs2.map (·, none)) vals2 with
                          | none => simp [ho1, has]
                          | some env2 =>
                            cases hlg2 : ledgerGroups p env2 true ops2 with
                            | none => simp [ho1, has, hlg2]
                            | some gs2 => simp [ho1, has, hlg2, stateObs]
        · simp only [ite_true]
          cases hreq1 : Exec.request p s_env (op1 :: ops1') with
          | none => simp
          | some req1 =>
            simp only [Option.bind_some]
            rcases isEffectsOnly_ledgerOracle H p s_env heff1
                (exec_request_eq_mapM p s_env hnoPop1 ▸ hreq1) hwf0 rfl with
              ⟨hn1, _⟩ | ⟨eff', heff'_wf, ho1, _⟩
            · simp [oracles, hn1]
            · simp only [oracles, ho1, List.map_nil, Exec.assign, Option.bind_some, Option.pure_def]
              cases hlg1 : ledgerGroups p s_env true (op1 :: ops1') with
              | none => simp
              | some gs1 =>
                simp only [Option.bind_some]
                have hwf1 : ({ context := s_ctx, effects := eff', state := s_st, ckpts := s_log } : LedgerState).WF := heff'_wf
                cases hg2 : g2.eval p s_env with
                | none => simp [Exec.step, hg2]
                | some gv2 =>
                  simp only [Exec.step, hg2, Option.bind_some]
                  by_cases hem2 : (rs2.isEmpty && ops2.isEmpty) = true
                  · simp [hem2, stateObs]
                  · simp only [hem2, Bool.false_eq_true, ite_false]
                    cases hgb2 : asBool gv2 with
                    | none => simp
                    | some act2 =>
                      simp only [Option.bind_some]
                      cases act2
                      · simp only [Bool.false_eq_true, ite_false]
                        cases has : Exec.assign s_env (rs2.map (·, none)) (rs2.map fun _ => 0) <;> simp
                        cases hlg2 : ledgerGroups p _ false ops2 <;> simp [stateObs]
                      · simp only [ite_true]
                        cases hreq2 : Exec.request p s_env ops2 with
                        | none => simp
                        | some req2 =>
                          simp only [Option.bind_some]
                          rcases isNonEffects_ledgerOracle H p s_env hne2 hreq2 hwf1 hwf0 rfl rfl with
                            ⟨hn1', hn2'⟩ | ⟨vals2, st2', ho1', ho2'⟩
                          · simp [oracles, hn1', hn2']
                          · simp only [oracles, ho1', ho2', Option.bind_some]
                            cases has : Exec.assign s_env (rs2.map (·, none)) vals2 with
                            | none => simp [has]
                            | some env2 =>
                              cases hlg2 : ledgerGroups p env2 true ops2 with
                              | none => simp [has, hlg2]
                              | some gs2 => simp [has, hlg2, stateObs]
  have hzero_rhs : ∀ (f : SV → Option (Env × List Fr × ω × LedgerState)),
      (∀ x, f x = none) →
      ((g1.eval p s_env).bind fun gv1 => (asBool gv1).bind fun act1 =>
        (if act1 then
          (Exec.request p s_env (op1 :: ops1')).bind fun req1 =>
            (ledgerOracle H req1 ⟨s_ctx, s_eff, s_st, s_log⟩).bind fun (_, res1) =>
              (ledgerGroups p s_env true (op1 :: ops1')).map fun _ => res1.effects
         else (ledgerGroups p s_env false (op1 :: ops1')).map fun _ => s_eff).bind f) = none := by
    intro f hf
    cases hg1 : g1.eval p s_env with
    | none => rfl
    | some gv1 =>
      simp only [Option.bind_some]
      cases hgb1 : asBool gv1 with
      | none => rfl
      | some act1 =>
        simp only [Option.bind_some]
        cases act1 with
        | false =>
            simp only [Bool.false_eq_true, ite_false]
            cases ledgerGroups p s_env false (op1 :: ops1') <;> simp [hf]
        | true =>
            simp only [ite_true]
            cases Exec.request p s_env (op1 :: ops1') with
            | none => rfl
            | some req1 =>
              simp only [Option.bind_some]
              cases ledgerOracle H req1 ⟨s_ctx, s_eff, s_st, s_log⟩ with
              | none => rfl
              | some res1 =>
                simp only [Option.bind_some]
                cases ledgerGroups p s_env true (op1 :: ops1') <;> simp [hf]
  have hsteps2 : ∀ (O : Exec.Oracles ω LedgerState) (a b : Stmt) (t : Exec.State ω LedgerState),
      (Exec.steps p O [a, b] t).map stateObs =
        (Exec.step p O t a).bind fun t' => (Exec.step p O t' b).map stateObs := by
    intro O a b t; simp only [Exec.steps, Option.bind_eq_bind]
    cases Exec.step p O t a with
    | none => rfl
    | some t' =>
        simp only [Option.bind_some]
        cases Exec.step p O t' b <;> rfl
  have h2_none : (Exec.steps p (oracles H w) [.ledger g2 rs2 ops2, .ledger g1 [] (op1 :: ops1')]
      ⟨s_env, s_priv, s_pub, s_grp, s_prv, ⟨s_ctx, s_eff, s_st, s_log⟩⟩).map stateObs =
      (Exec.steps p (oracles H w) [.ledger g1 [] (op1 :: ops1'), .ledger g2 rs2 ops2]
      ⟨s_env, s_priv, s_pub, s_grp, s_prv, ⟨s_ctx, s_eff, s_st, s_log⟩⟩).map stateObs := by
    rw [h1_none, hsteps2]
    cases hg2 : g2.eval p s_env with
    | none =>
        simp only [Exec.step, hg2, Option.bind_eq_bind, Option.bind_none]
        cases g1.eval p s_env with
        | none => rfl
        | some gv1 => simp only [Option.bind_some]; cases asBool gv1 <;> rfl
    | some gv2 =>
      by_cases hem2 : (rs2.isEmpty && ops2.isEmpty) = true
      · simp only [Exec.step, hg2, hem2, ite_true, Option.bind_eq_bind, Option.bind_some]
        exact hL1_at ⟨s_env, s_priv, s_pub, s_grp, s_prv, ⟨s_ctx, s_eff, s_st, s_log⟩⟩ s_eff hwf0 rfl
          (fun _ _ => rfl) |>.trans (by
            cases hg1 : g1.eval p s_env with
            | none => rfl
            | some gv1 =>
              simp only [Option.bind_some]
              cases hgb1 : asBool gv1 with
              | none => rfl
              | some act1 =>
                simp only [Option.bind_some]
                cases act1 with
                | false =>
                    simp only [Bool.false_eq_true, ite_false]
                    cases ledgerGroups p s_env false (op1 :: ops1') with | none => rfl | some _ => simp [stateObs]
                | true =>
                    simp only [ite_true]
                    cases Exec.request p s_env (op1 :: ops1') with
                    | none => rfl
                    | some req1 =>
                      simp only [oracles, Option.bind_some]
                      cases ledgerOracle H req1 ⟨s_ctx, s_eff, s_st, s_log⟩ with
                      | none => rfl
                      | some res1 =>
                        simp only [Option.bind_some]
                        cases ledgerGroups p s_env true (op1 :: ops1') with
                        | none => rfl
                        | some _ => simp [stateObs])
      · simp only [Exec.step, hg2, hem2, Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.bind_some]
        cases hgb2 : asBool gv2 with
        | none =>
            simp only [Option.bind_none]
            exact (hzero_rhs _ fun _ => rfl).symm
        | some act2 =>
          simp only [Option.bind_some]
          have finish_step2 : ∀ (env2 : Env) (st2 : LedgerState) (pub2 : List Fr) (grp2 : List Group),
              st2.WF → st2.effects = s_eff →
              (∀ u, rs2.contains u = false → env2 u = s_env u) →
              (Exec.step p (oracles H w) ⟨env2, s_priv, pub2, grp2, s_prv, st2⟩ (.ledger g1 [] (op1 :: ops1'))).map stateObs =
                (g1.eval p s_env).bind fun gv1 => (asBool gv1).bind fun act1 =>
                  (if act1 then
                    (Exec.request p s_env (op1 :: ops1')).bind fun req1 =>
                      (ledgerOracle H req1 ⟨s_ctx, s_eff, s_st, s_log⟩).bind fun (_, res1) =>
                        (ledgerGroups p s_env true (op1 :: ops1')).map fun _ => res1.effects
                   else (ledgerGroups p s_env false (op1 :: ops1')).map fun _ => s_eff).map fun eff1 =>
                    (env2, s_priv, s_prv, ⟨st2.context, eff1, st2.state, st2.ckpts⟩) := by
            intro env2 st2 pub2 grp2 hst2wf hst2eff henv2
            rcases st2 with ⟨sc2, se2, ss2, sl2⟩
            dsimp only at hst2eff
            have he2' : ({ context := sc2, effects := se2, state := ss2, ckpts := sl2 } : LedgerState) =
                ⟨sc2, s_eff, ss2, sl2⟩ := by
              rw [hst2eff]
            rw [he2'] at hst2wf ⊢
            rw [hL1_at _ s_eff hst2wf rfl henv2]
            cases hg1 : g1.eval p s_env with
            | none => rfl
            | some gv1 =>
              simp only [Option.bind_some]
              cases hgb1 : asBool gv1 with
              | none => rfl
              | some act1 =>
                simp only [Option.bind_some]
                cases act1 with
                | false =>
                    simp only [Bool.false_eq_true, ite_false]
                    cases ledgerGroups p s_env false (op1 :: ops1') with
                    | none => rfl
                    | some _ => simp [stateObs]
                | true =>
                    simp only [ite_true]
                    cases hreq1 : Exec.request p s_env (op1 :: ops1') with
                    | none => rfl
                    | some req1 =>
                      simp only [Option.bind_some]
                      rcases @isEffectsOnly_ledgerOracle H p s_env (op1 :: ops1') _ _ heff1
                          (exec_request_eq_mapM p s_env hnoPop1 ▸ hreq1) ⟨sc2, s_eff, ss2, sl2⟩ ⟨s_ctx, s_eff, s_st, s_log⟩ hst2wf rfl with
                        ⟨hn1, hn2⟩ | ⟨eff', _, ho1, ho2⟩
                      · simp [oracles, hn1, hn2]
                      · simp only [oracles, ho1, ho2, Option.bind_some]
                        cases ledgerGroups p s_env true (op1 :: ops1') with
                        | none => rfl
                        | some _ => simp [stateObs]
          cases act2
          · simp only [Bool.false_eq_true, ite_false]
            cases has : Exec.assign s_env (rs2.map (·, none)) (rs2.map fun _ => 0) with
            | none =>
                simp only [Option.bind_none]
                exact (hzero_rhs _ fun _ => by simp [has]).symm
            | some env2 =>
                simp only [Option.bind_some]
                cases hlg2 : ledgerGroups p env2 false ops2 with
                | none =>
                    simp only [Option.bind_none]
                    exact (hzero_rhs _ fun _ => by simp [has, hlg2]).symm
                | some gs2 =>
                    simp only [Option.bind_some]
                    exact (finish_step2 env2 ⟨s_ctx, s_eff, s_st, s_log⟩ s_pub (s_grp ++ gs2) hwf0 rfl
                      (fun u hu => assign_preserves_unused has u hu)).trans
                      (by simp [has, hlg2, Option.map_eq_bind, Function.comp_def])
          · simp only [ite_true]
            cases hreq2 : Exec.request p s_env ops2 with
            | none =>
                simp only [Option.bind_none]
                exact (hzero_rhs _ fun _ => by simp [hreq2]).symm
            | some req2 =>
                simp only [Option.bind_some]
                cases hled2 : ledgerOracle H req2 ⟨s_ctx, s_eff, s_st, s_log⟩ with
                | none =>
                    simp only [oracles, hled2, Option.bind_none]
                    exact (hzero_rhs _ fun _ => by simp [hreq2, hled2]).symm
                | some res2 =>
                    simp only [oracles, hled2, Option.bind_some]
                    rcases isNonEffects_ledgerOracle H p s_env hne2 hreq2 hwf0 hwf0 rfl rfl with
                      ⟨hn, _⟩ | ⟨vals2, st2', ho1, _⟩
                    · simp [hn] at hled2
                    · rw [ho1] at hled2; cases hled2
                      cases has : Exec.assign s_env (rs2.map (·, none)) vals2 with
                      | none =>
                          simp only [Option.bind_none]
                          exact (hzero_rhs _ fun _ => by simp [hreq2, ho1, has]).symm
                      | some env2 =>
                          simp only [Option.bind_some]
                          cases hlg2 : ledgerGroups p env2 true ops2 with
                          | none =>
                              simp only [Option.bind_none]
                              exact (hzero_rhs _ fun _ => by simp [hreq2, ho1, has, hlg2]).symm
                          | some gs2 =>
                              simp only [Option.bind_some]
                              have hwf2 : ({ context := s_ctx, effects := s_eff, state := st2', ckpts := s_log } : LedgerState).WF :=
                                ledgerOracle_wf ho1
                              exact (finish_step2 env2 ⟨s_ctx, s_eff, st2', s_log⟩ (s_pub ++ vals2) (s_grp ++ gs2) hwf2 rfl
                                (fun u hu => assign_preserves_unused has u hu)).trans
                                (by simp [hreq2, ho1, has, hlg2, Option.map_eq_bind, Function.comp_def])
  exact h2_none.symm

private theorem swap_step_ledger {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    (hw : WitnessesOK w) {l b : Stmt} (hcb : canFloatStmt l b = true) (s : Exec.State ω LedgerState)
    (hwf : s.ledger.WF) :
    (Exec.steps p (oracles H w) [l, b] s).map stateObs =
      (Exec.steps p (oracles H w) [b, l] s).map stateObs := by
  cases l with
  | ledger g rs ops =>
      cases ops with
      | nil => exact congrArg (Option.map stateObs) (step_ledger_empty_ops_comm H p w hw g rs hcb s hwf)
      | cons op ops' =>
          have hne : op :: ops' ≠ [] := by simp
          cases b with
          | bind v hint e =>
              have hlc := lcommutes_of_canFloat rfl (fun _ _ _ _ _ h => by cases h) hcb
              exact congrArg (Option.map stateObs) (by
                simpa [Exec.steps] using (step_commute p (oracles H w) (.bind v hint e) rfl
                  (fun _ _ _ _ _ h => by cases h) g rs (op :: ops') hne false hlc s).symm)
          | assert cond msg =>
              have hlc := lcommutes_of_canFloat rfl (fun _ _ _ _ _ h => by cases h) hcb
              exact congrArg (Option.map stateObs) (by
                simpa [Exec.steps] using (step_commute p (oracles H w) (.assert cond msg) rfl
                  (fun _ _ _ _ _ h => by cases h) g rs (op :: ops') hne false hlc s).symm)
          | constrain e rg =>
              have hlc := lcommutes_of_canFloat rfl (fun _ _ _ _ _ h => by cases h) hcb
              exact congrArg (Option.map stateObs) (by
                simpa [Exec.steps] using (step_commute p (oracles H w) (.constrain e rg) rfl
                  (fun _ _ _ _ _ h => by cases h) g rs (op :: ops') hne false hlc s).symm)
          | witness wg name args outs hint =>
              by_cases hiso : isolatedWitness name = true
              · have hlc := lcommutes_of_canFloat rfl (fun _ n _ _ _ h => by cases h; exact hiso) hcb
                exact congrArg (Option.map stateObs) (by
                  simpa [Exec.steps] using (step_commute p (oracles H w) (.witness wg name args outs hint) rfl
                    (fun _ n _ _ _ h => by cases h; exact hw.isolated (beq_iff_eq.mp hiso)) g rs (op :: ops') hne false hlc s).symm)
              · have hcb' := hcb
                simp only [canFloatStmt, Bool.and_eq_true, hiso, Bool.false_or] at hcb'
                obtain ⟨⟨⟨_, _⟩, houts⟩, hrs, heff_bool⟩ := hcb'
                have hrs_nil : rs = [] := List.isEmpty_iff.mp hrs
                subst hrs_nil
                cases heff : effectsSlots (op :: ops') with
                | none => simp [isEffectsOnly, heff] at heff_bool
                | some S =>
                    have hg_outs : outs.all (fun q => !g.vars.contains q.1) = true := by
                      simp only [List.all_eq_true, Bool.and_eq_true] at houts ⊢
                      exact fun q hq => (houts q hq).1.1
                    have hops_outs : outs.all (fun q => !(opsAllVars (op :: ops')).contains q.1) = true := by
                      simp only [List.all_eq_true, Bool.and_eq_true] at houts ⊢
                      exact fun q hq => (houts q hq).1.2
                    exact congrArg (Option.map stateObs) (step_ledger_witness_eff H p w hw g (op :: ops') hne heff
                      wg name args outs hint hg_outs hops_outs s hwf)
          | ledger g2 rs2 ops2 =>
              have hcb' := hcb
              simp only [canFloatStmt, Bool.and_eq_true] at hcb'
              obtain ⟨⟨⟨hrs, hdisj⟩, heff_bool⟩, hne2⟩ := hcb'
              have hrs_nil : rs = [] := List.isEmpty_iff.mp hrs
              subst hrs_nil
              cases heff : effectsSlots (op :: ops') with
              | none => simp [isEffectsOnly, heff] at heff_bool
              | some S =>
                  exact step_ledger_ledger_eff_nonEff H p w g op ops' g2 rs2 ops2 heff hne2 hdisj s hwf
          | _ => simp [canFloatStmt] at hcb
  | _ => simp [canFloatStmt] at hcb

private theorem bubbleLedger_steps {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    (hw : WitnessesOK w) (l : Stmt) :
    ∀ (rest : List Stmt) (s : Exec.State ω LedgerState), s.ledger.WF →
      (Exec.steps p (oracles H w) (bubbleLedger l rest) s).map stateObs =
        (Exec.steps p (oracles H w) (l :: rest) s).map stateObs
  | [], _, _ => rfl
  | b :: rest, s, hwf => by
      unfold bubbleLedger
      by_cases hcs : canSink l b = true
      · simp only [hcs, ite_true]
        have hcb : canFloatStmt l b = true := by
          simp only [canSink, Bool.and_eq_true] at hcs; exact hcs.1
        have h1 : (Exec.steps p (oracles H w) (b :: bubbleLedger l rest) s).map stateObs =
            (Exec.steps p (oracles H w) (b :: l :: rest) s).map stateObs := by
          simp only [Exec.steps, Option.bind_eq_bind]
          cases hs' : Exec.step p (oracles H w) s b with
          | none => rfl
          | some s' => exact bubbleLedger_steps H p w hw l rest s' (step_preserves_wf H p w hw hs' hwf)
        have h2 : (Exec.steps p (oracles H w) ([b, l] ++ rest) s).map stateObs =
            (Exec.steps p (oracles H w) ([l, b] ++ rest) s).map stateObs := by
          simp only [steps_append, Option.bind_eq_bind]
          have hswap := swap_step_ledger H p w hw hcb s hwf
          cases hbl : Exec.steps p (oracles H w) [b, l] s with
          | none =>
              cases hlb : Exec.steps p (oracles H w) [l, b] s <;> simp [hbl, hlb] at hswap
              rfl
          | some s₁ =>
              cases hlb : Exec.steps p (oracles H w) [l, b] s with
              | none => simp [hbl, hlb] at hswap
              | some s₂ =>
                  simp only [hbl, hlb, Option.map_some, Option.some.injEq] at hswap
                  exact steps_stateObs_congr p (oracles H w) rest hswap.symm
        simpa [Exec.steps] using h1.trans h2
      · simp only [hcs, Bool.false_eq_true, ite_false]

private theorem steps_cons_obs {ω : Type} {p : Prims} {O : Exec.Oracles ω LedgerState} (st : Stmt)
    {rest rest' : List Stmt} {s : Exec.State ω LedgerState}
    (h : ∀ s', Exec.step p O s st = some s' →
      (Exec.steps p O rest' s').map stateObs = (Exec.steps p O rest s').map stateObs) :
    (Exec.steps p O (st :: rest') s).map stateObs = (Exec.steps p O (st :: rest) s).map stateObs := by
  simp only [Exec.steps, Option.bind_eq_bind]
  cases hs : Exec.step p O s st with
  | none => rfl
  | some s' => exact h s' hs

private theorem sinkGo_steps {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    (hw : WitnessesOK w) :
    ∀ (l : List Stmt) (s : Exec.State ω LedgerState), s.ledger.WF →
      (Exec.steps p (oracles H w) (sinkGo l) s).map stateObs =
        (Exec.steps p (oracles H w) l s).map stateObs
  | [], _, _ => rfl
  | st :: rest, s, hwf => by
      cases st with
      | ledger g rs ops =>
          simp only [sinkGo]
          rw [bubbleLedger_steps H p w hw (.ledger g rs ops) (sinkGo rest) s hwf]
          simp only [Exec.steps, Option.bind_eq_bind]
          cases hs' : Exec.step p (oracles H w) s (.ledger g rs ops) with
          | none => rfl
          | some s' => exact sinkGo_steps H p w hw rest s' (step_preserves_wf H p w hw hs' hwf)
      | bind v h e =>
          simp only [sinkGo, Exec.steps, Option.bind_eq_bind]
          cases hs' : Exec.step p (oracles H w) s (.bind v h e) with
          | none => rfl
          | some s' => exact sinkGo_steps H p w hw rest s' (step_preserves_wf H p w hw hs' hwf)
      | assert c m =>
          simp only [sinkGo, Exec.steps, Option.bind_eq_bind]
          cases hs' : Exec.step p (oracles H w) s (.assert c m) with
          | none => rfl
          | some s' => exact sinkGo_steps H p w hw rest s' (step_preserves_wf H p w hw hs' hwf)
      | constrain e r =>
          simp only [sinkGo, Exec.steps, Option.bind_eq_bind]
          cases hs' : Exec.step p (oracles H w) s (.constrain e r) with
          | none => rfl
          | some s' => exact sinkGo_steps H p w hw rest s' (step_preserves_wf H p w hw hs' hwf)
      | witness g n a o sh =>
          simp only [sinkGo, Exec.steps, Option.bind_eq_bind]
          cases hs' : Exec.step p (oracles H w) s (.witness g n a o sh) with
          | none => rfl
          | some s' => exact sinkGo_steps H p w hw rest s' (step_preserves_wf H p w hw hs' hwf)
      | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
          simp only [sinkGo]
          exact steps_cons_obs _ fun s' hs' =>
            sinkGo_steps H p w hw rest s' (step_preserves_wf H p w hw hs' hwf)

private theorem asks_obs_congr {ω : Type} (p : Prims) (O : Exec.Oracles ω LedgerState) :
    ∀ (xs : List Stmt) {s₁ s₂ : Exec.State ω LedgerState}, stateObs s₁ = stateObs s₂ →
      Exec.asks p O xs s₁ = Exec.asks p O xs s₂
  | [], _, _, _ => rfl
  | st :: rest, s₁, s₂, h => by
      simp only [stateObs, Prod.mk.injEq] at h
      obtain ⟨he, hp, hpr, hl⟩ := h
      have hs := step_stateObs_congr p O st he hp hpr hl
      simp only [Exec.asks, Exec.Stmt.ask_env_congr p st he]
      congr 1
      cases h1 : Exec.step p O s₁ st <;> cases h2 : Exec.step p O s₂ st <;> simp [h1, h2] at hs ⊢
      exact asks_obs_congr p O rest (by simpa [stateObs] using hs)

/-- Sinking a ledger statement asks the same questions: it only moves past
    statements that ask nothing (`canSink`), and the two orders fail together
    and otherwise leave the same state (`swap_step_ledger`). -/
private theorem bubbleLedger_asks {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    (hw : WitnessesOK w) (l : Stmt) (hl : l.asksWitness = false) :
    ∀ (rest : List Stmt) (s : Exec.State ω LedgerState), s.ledger.WF →
      Exec.asks p (oracles H w) (bubbleLedger l rest) s = Exec.asks p (oracles H w) (l :: rest) s
  | [], _, _ => rfl
  | b :: rest, s, hwf => by
      unfold bubbleLedger
      by_cases hcs : canSink l b = true
      · simp only [hcs, ite_true]
        have hcb : canFloatStmt l b = true := by
          simp only [canSink, Bool.and_eq_true] at hcs; exact hcs.1
        have hb : b.asksWitness = false := by
          simp only [canSink, Bool.and_eq_true, Bool.not_eq_true'] at hcs; exact hcs.2
        rw [Exec.asks_cons_congr (xs := bubbleLedger l rest) (ys := l :: rest) b
          (fun s' hs' => bubbleLedger_asks H p w hw l hl rest s' (step_preserves_wf H p w hw hs' hwf))]
        rw [Exec.asks_two_of_noAsk hb hl, Exec.asks_two_of_noAsk hl hb]
        have hswap := swap_step_ledger H p w hw hcb s hwf
        cases hbl : Exec.steps p (oracles H w) [b, l] s with
        | none =>
            cases hlb : Exec.steps p (oracles H w) [l, b] s <;> simp [hbl, hlb] at hswap ⊢
        | some s₁ =>
            cases hlb : Exec.steps p (oracles H w) [l, b] s with
            | none => simp [hbl, hlb] at hswap
            | some s₂ =>
                simp only [hbl, hlb, Option.map_some, Option.some.injEq] at hswap
                exact asks_obs_congr p (oracles H w) rest hswap.symm
      · simp only [hcs, Bool.false_eq_true, ite_false]

private theorem sinkGo_asks {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    (hw : WitnessesOK w) :
    ∀ (l : List Stmt) (s : Exec.State ω LedgerState), s.ledger.WF →
      Exec.asks p (oracles H w) (sinkGo l) s = Exec.asks p (oracles H w) l s
  | [], _, _ => rfl
  | st :: rest, s, hwf => by
      have ih : ∀ s', Exec.step p (oracles H w) s st = some s' →
          Exec.asks p (oracles H w) (sinkGo rest) s' = Exec.asks p (oracles H w) rest s' :=
        fun s' hs' => sinkGo_asks H p w hw rest s' (step_preserves_wf H p w hw hs' hwf)
      cases st with
      | ledger g rs ops =>
          simp only [sinkGo]
          rw [bubbleLedger_asks H p w hw (.ledger g rs ops) rfl (sinkGo rest) s hwf]
          exact Exec.asks_cons_congr _ ih
      | _ => simp only [sinkGo]; exact Exec.asks_cons_congr _ ih

private theorem bubbleLedger_mem (l : Stmt) :
    ∀ (rest : List Stmt) {s : Stmt}, s ∈ bubbleLedger l rest → s = l ∨ s ∈ rest
  | [], s, hs => by simpa [bubbleLedger] using hs
  | b :: rest, s, hs => by
      unfold bubbleLedger at hs
      split at hs
      · simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact Or.inr (List.mem_cons_self ..)
        · rcases bubbleLedger_mem l rest hs with rfl | hs
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hs)
      · exact List.mem_cons.mp hs

private theorem sinkGo_mem :
    ∀ (l : List Stmt) {s : Stmt}, s ∈ sinkGo l → s ∈ l
  | [], _, hs => by simp [sinkGo] at hs
  | st :: rest, s, hs => by
      cases st with
      | ledger g rs ops =>
          simp only [sinkGo] at hs
          rcases bubbleLedger_mem (.ledger g rs ops) (sinkGo rest) hs with rfl | hs
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (sinkGo_mem rest hs)
      | bind _ _ _ | assert _ _ | constrain _ _ | witness _ _ _ _ _
      | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
          simp only [sinkGo, List.mem_cons] at hs
          rcases hs with rfl | hs
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (sinkGo_mem rest hs)

theorem checkLedgerFrom_ok_iff (name : String) :
    ∀ (i : Nat) (ss : List Stmt),
      checkLedgerFrom name i ss = .ok () ↔ ∀ s ∈ ss, s.ledgerProblem = none
  | _, [] => by simp [checkLedgerFrom]
  | i, s :: ss => by
      simp only [checkLedgerFrom, List.mem_cons]
      cases hs : s.ledgerProblem with
      | some why =>
          constructor
          · intro h; simp at h
          · intro h; have := h s (Or.inl rfl); simp [hs] at this
      | none =>
          rw [checkLedgerFrom_ok_iff name (i + 1) ss]
          constructor
          · intro h t ht; rcases ht with rfl | ht; exact hs; exact h t ht
          · intro h t ht; exact h t (Or.inr ht)

end LedgerSink

/-- `Circuit.ledgerSink` is sound against the modelled ledger (`Pass.SoundLedger`). -/
theorem Circuit.ledgerSink_soundLedger : Pass.SoundLedger Circuit.ledgerSink := by
  refine ⟨fun H p w hw c inputs private_ σ hσ => ?_⟩
  simp only [Exec.run, Circuit.ledgerSink, List.toList_toArray, Option.bind_eq_bind]
  cases bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      have hs := LedgerSink.sinkGo_steps H p w hw c.body.toList { env := env0, private_, ledger := σ } hσ
      cases h1 : Exec.steps p (oracles H w) (LedgerSink.sinkGo c.body.toList) { env := env0, private_, ledger := σ } <;>
      cases h2 : Exec.steps p (oracles H w) c.body.toList { env := env0, private_, ledger := σ } <;>
        simp [h1, h2] at hs
      · rfl
      · rename_i s1 s2
        simp only [LedgerSink.stateObs, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨he, hp, hpr, hl⟩ := hs
        simp only [Option.bind_some, Option.pure_def]
        rw [he]
        cases evalOutputs p s2.env c.outputs <;> simp [Result.ledgerObservable, hp, hpr, hl]

/-- `Circuit.ledgerSink` asks the user's witnesses and other contracts the
    same questions, in a call that completes or fails: a ledger statement,
    which the ledger may refuse, never sinks past a statement that asks one. -/
theorem Circuit.ledgerSink_asksSameLedger : Pass.AsksSameLedger Circuit.ledgerSink := by
  intro ω H p w hw c inputs private_ σ hσ
  simp only [Exec.runAsks, Circuit.ledgerSink, List.toList_toArray]
  cases bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 => exact LedgerSink.sinkGo_asks H p w hw c.body.toList _ hσ

/-- `Circuit.ledgerSink` keeps ledger statements well formed (`Pass.KeepsLedger`). -/
theorem Circuit.ledgerSink_checkLedger : Pass.KeepsLedger Circuit.ledgerSink := fun c h => by
  simp only [Circuit.checkLedger, Circuit.ledgerSink] at h ⊢
  rw [LedgerSink.checkLedgerFrom_ok_iff, List.toList_toArray]
  rw [LedgerSink.checkLedgerFrom_ok_iff] at h
  intro s hs
  exact h s (LedgerSink.sinkGo_mem c.body.toList hs)

end Damp.IR





