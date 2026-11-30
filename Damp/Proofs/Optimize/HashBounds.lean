/-
Soundness of `Circuit.hashBounds` (`Damp/Optimize/HashBounds.lean`) for
`Damp.Crypto.prims` (`Pass.SoundFor Crypto.prims`) and ledger well-formedness
(`Circuit.hashBounds_checkLedger`).
-/
import Damp.Optimize.HashBounds
import Damp.Proofs.Optimize.HashRanges
import Damp.Proofs.Optimize.Bounds
import Damp.Proofs.Optimize.ShareBranchPhash
import Damp.Proofs.Optimize.MergeChecks

set_option linter.unusedSimpArgs false

namespace Damp.IR
namespace HashBounds
open Damp.Zkir (Prims)
open Bounds ShareBranchPhash

section
variable {p : Prims}

theorem decideLt_spec {env : Env} {f : UB} (hf : Holds env f) {bits : Nat} {a b : Expr} {r : Bool}
    (h : decideLt f bits a b = some r) :
    (Expr.lt bits a b).eval p env = some (Fr.ofBool r) := by
  unfold decideLt at h
  split at h
  · next hc =>
    by_cases heq : a == b
    · have hab : a = b := eq_of_beq heq
      subst hab
      simp only [heq, ite_true, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨hbits, hfa⟩, _⟩, hta⟩, _⟩ := hc
      obtain ⟨xa, ha⟩ := totalB_eval p hf a hta
      have h1 := fits_spec p hf hfa ha
      simp [Option.bind_eq_bind, Option.pure_def, ha, Zkir.fitsBits, Zkir.frBits, hbits, h1]
    · simp only [heq, Bool.false_eq_true, ite_false] at h
      exact Bounds.decideLt_spec p hf h
  · cases h

theorem tighten_eval {env : Env} {f : UB} (hf : Holds env f) :
    ∀ e : Expr, (tighten f e).eval p env = e.eval p env
  | .add a b => by simp only [tighten, Expr.eval_add, tighten_eval hf a, tighten_eval hf b]
  | .mul a b => by simp only [tighten, Expr.eval_mul, tighten_eval hf a, tighten_eval hf b]
  | .eq a b => by simp only [tighten, Expr.eval_eq, tighten_eval hf a, tighten_eval hf b]
  | .neg a => by simp only [tighten, Expr.eval_neg, tighten_eval hf a]
  | .disclose a => by simp only [tighten, Expr.eval_disclose, tighten_eval hf a]
  | .select c a b => by simp only [tighten, Expr.eval_select, tighten_eval hf c, tighten_eval hf a, tighten_eval hf b]
  | .lt bits a b => by
      simp only [tighten]
      split
      · next h => rw [decideLt_spec hf h]; rfl
      · next h => rw [decideLt_spec hf h]; rfl
      · simp only [Expr.eval_lt, tighten_eval hf a, tighten_eval hf b]
  | .divmod quot bits a => by
      simp only [tighten]
      split
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        cases quot
        · simp only [Bool.false_eq_true, ite_false]
          rw [tighten_eval hf a]
          simp only [Expr.eval_divmod, Option.bind_eq_bind, Option.pure_def]
          cases ha : a.eval p env with
          | none => rfl
          | some xa =>
            have := fits_spec p hf hc.2 ha
            simp [hc.1, Nat.mod_eq_of_lt this, Fr.ofNat_val]
        · simp only [ite_true]
          split
          · next ht =>
            obtain ⟨xa, ha⟩ := totalB_eval p hf a ht
            have := fits_spec p hf hc.2 ha
            simp [ha, hc.1, Nat.div_eq_of_lt this]
            rfl
          · simp only [Expr.eval_divmod, tighten_eval hf a]
      · simp only [Expr.eval_divmod, tighten_eval hf a]
  | .var _ | .const _ | .hash _ | .phash .. | .invalid _ | .zop .. => by simp only [tighten]

theorem tighten_evalList {env : Env} {f : UB} (hf : Holds env f) :
    ∀ xs : List Expr, Expr.evalList p env (xs.map (tighten f)) = Expr.evalList p env xs
  | [] => rfl
  | x :: xs => by simp only [List.map, Expr.evalList, tighten_eval hf x, tighten_evalList hf xs]

end

private theorem asBool_zero_hb : ∀ {x : Fr}, asBool x = some false → x = 0 := by
  intro x hx; unfold asBool at hx
  by_cases h0 : x = 0; · exact h0
  by_cases h1 : x = 1
  · subst h1; exfalso; revert hx; decide
  · simp [h0, h1] at hx

private theorem asBool_one_hb : ∀ {x : Fr}, asBool x = some true → x = 1 := by
  intro x hx; unfold asBool at hx
  by_cases h0 : x = 0; · exfalso; subst h0; revert hx; decide
  by_cases h1 : x = 1; · exact h1
  simp [h0, h1] at hx

theorem hashFacts_mem {D : Defs} {GZ : GuardZero} {s : Stmt} {v B : Nat}
    (h : (v, B) ∈ hashFacts D GZ s) :
    v ∉ s.binds ∧ ∃ e w, (e, w) ∈ s.hashSlots ∧ B = 2 ^ w - 1 ∧
      (e = .var v ∨
       ∃ c a b, e = .select c a b ∧
         ((a = .var v ∧ isGuardZero D GZ c true (.var v) = true) ∨
          (b = .var v ∧ isGuardZero D GZ c false (.var v) = true))) := by
  simp only [hashFacts, List.mem_flatMap] at h
  obtain ⟨⟨e, w⟩, hm, hmem⟩ := h
  cases e with
  | var u =>
      simp only at hmem
      split at hmem
      · next hb =>
        simp only [List.mem_singleton, Prod.mk.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        exact ⟨by simpa using hb, .var v, w, hm, rfl, Or.inl rfl⟩
      · cases hmem
  | select c a b =>
      simp only [List.mem_append] at hmem
      rcases hmem with hl | hr
      · cases a with
        | var u =>
            simp only at hl
            split at hl
            · next hc =>
              simp only [List.mem_singleton, Prod.mk.injEq] at hl
              obtain ⟨rfl, rfl⟩ := hl
              simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
                decide_eq_false_iff_not] at hc
              exact ⟨hc.1, .select c (.var v) b, w, hm, rfl, Or.inr ⟨c, .var v, b, rfl, Or.inl ⟨rfl, hc.2⟩⟩⟩
            · cases hl
        | _ => cases hl
      · cases b with
        | var u =>
            simp only at hr
            split at hr
            · next hc =>
              simp only [List.mem_singleton, Prod.mk.injEq] at hr
              obtain ⟨rfl, rfl⟩ := hr
              simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
                decide_eq_false_iff_not] at hc
              exact ⟨hc.1, .select c a (.var v), w, hm, rfl, Or.inr ⟨c, a, .var v, rfl, Or.inr ⟨rfl, hc.2⟩⟩⟩
            · cases hr
        | _ => cases hr
  | _ => simp at hmem

section Align
variable {p : Prims} (hp : AlignChecked p)
include hp

omit hp in
private theorem hashFacts_holds_of_no_bad {D : Defs} {GZ : GuardZero} {s : Stmt} {env env' : Env}
    (hD : D.Valid p env) (hGZ : GuardZero.Valid p env GZ)
    (hno : ∀ e w, (e, w) ∈ s.hashSlots → ¬SlotBad p env (e, w))
    (hkeep : ∀ u, u ∉ s.binds → env' u = env u) :
    Holds env' (hashFacts D GZ s) := by
  intro v B hm
  obtain ⟨hnot, e, w, hslot, rfl, hkind⟩ := hashFacts_mem hm
  have hgood : ∃ x, env v = .native x ∧ x.val < 2 ^ w := by
    refine Classical.byContradiction fun hbad => hno e w hslot ?_
    have hvar : ∀ x, (Expr.var v).eval p env = some x → ¬ x.val < 2 ^ w := fun x hx hlt =>
      hbad ⟨x, by cases hv : env v <;> simp_all, hlt⟩
    have hzero : (Expr.var v).eval p env ≠ some 0 := fun h0 =>
      hbad ⟨0, by cases hv : env v <;> simp_all, by simp [Fr.val_zero, Nat.two_pow_pos w]⟩
    rcases hkind with rfl | ⟨c, a, b, rfl, hbranch⟩
    · exact hvar
    · intro x hx
      simp only [Expr.eval_select, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hx
      obtain ⟨cv, hc, av, ha, bv, hb, cb, hcb, rfl⟩ := hx
      rcases hbranch with ⟨rfl, hgz⟩ | ⟨rfl, hgz⟩
      · cases cb with
        | true => exact hvar av ha
        | false =>
            have hcv : cv = 0 := asBool_zero_hb hcb
            subst hcv
            exact absurd (isGuardZero_eval hD hGZ hgz hc) hzero
      · cases cb with
        | false => exact hvar bv hb
        | true =>
            have hcv : cv = 1 := asBool_one_hb hcb
            subst hcv
            exact absurd (isGuardZero_eval hD hGZ hgz hc) hzero
  obtain ⟨x, hx, hlt⟩ := hgood
  exact ⟨x, by rw [hkeep v hnot]; exact hx, by omega⟩

theorem hashFacts_holds_exec {D : Defs} {GZ : GuardZero} {st st' : RunState}
    (hD : D.Valid p st.env) (hGZ : GuardZero.Valid p st.env GZ)
    (s : Stmt) (h : s.exec p st = some st') :
    Holds st'.env (hashFacts D GZ s) :=
  hashFacts_holds_of_no_bad hD hGZ
    (fun e w hslot hbad => absurd h (by rw [Stmt.exec_none_of_slot hp s (e, w) hslot hbad]; simp))
    (fun u hu => Stmt.exec_keeps s h u hu)

theorem hashFacts_holds_step {ω σ : Type} {O : Exec.Oracles ω σ} {D : Defs} {GZ : GuardZero}
    {st st' : Exec.State ω σ}
    (hD : D.Valid p st.env) (hGZ : GuardZero.Valid p st.env GZ)
    (s : Stmt) (h : Exec.step p O st s = some st') :
    Holds st'.env (hashFacts D GZ s) :=
  hashFacts_holds_of_no_bad hD hGZ
    (fun e w hslot hbad => absurd h (by rw [Stmt.step_none_of_slot hp s (e, w) hslot hbad]; simp))
    (fun u hu => Stmt.step_keeps s h u hu)

omit hp in
private theorem exec_stepOK (p : Prims) :
    StepOK p RunState.env (fun s t => t.exec p s) where
  keeps _ _ t h u hu := Stmt.exec_keeps t h u hu
  check st t ht := exec_check p st t ht
  bind st st' v _ e h := by
    simp only [Stmt.exec] at h
    cases he : e.eval p st.env with
    | none => simp [he] at h
    | some x => simp [he] at h; subst h; simp [Env.set]

omit hp in
private theorem step_stepOK {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    StepOK p Exec.State.env (Exec.step p O) where
  keeps _ _ t h u hu := Stmt.step_keeps t h u hu
  check st t ht := step_check p O st t ht
  bind st st' v _ e h := by
    simp only [Exec.step] at h
    cases he : e.eval p st.env with
    | none => simp [he] at h
    | some x => simp [he] at h; subst h; simp [Env.set]

theorem stmt_exec {D : Defs} {GZ : GuardZero} {f : UB} {st : RunState}
    (hD : D.Valid p st.env) (hGZ : GuardZero.Valid p st.env GZ) (hf : Holds st.env f) (s : Stmt) :
    execAll p (stmt D GZ f s).1 st = s.exec p st ∧
      ∀ st', s.exec p st = some st' →
        (stmt D GZ f s).2.1.Valid p st'.env ∧
        GuardZero.Valid p st'.env (stmt D GZ f s).2.2.1 ∧
        Holds st'.env (stmt D GZ f s).2.2.2 := by
  have hb := Bounds.stmt_exec p hf s
  refine ⟨?_, fun st' hs => ⟨Defs.valid_after (exec_stepOK p) hD hs,
    (GuardZero.valid_after_exec p hGZ s hs).afterSelects s,
    holds_append (hashFacts_holds_exec hp hD hGZ s hs) (hb.2 st' hs)⟩⟩
  cases s with
  | bind v hint e =>
      simp only [stmt, execAll_single, Stmt.exec, tighten_eval hf]
  | assert c msg =>
      simp only [stmt, execAll_single, Stmt.exec, tighten_eval hf]
  | constrain e r =>
      simp only [stmt]
      split
      · next himp =>
        have h1 := hb.1
        simp only [Bounds.stmt, himp, ite_true, execAll] at h1
        exact h1
      · simp only [execAll_single, Stmt.exec, tighten_eval hf]
  | witness _ _ _ _ _ | ledger _ _ _ | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _
  | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ => simp only [stmt, execAll_single]

theorem stmts_exec : ∀ (D : Defs) (GZ : GuardZero) (f : UB) (l : List Stmt) (st : RunState),
    D.Valid p st.env → GuardZero.Valid p st.env GZ → Holds st.env f →
    execAll p (stmts D GZ f l).1 st = execAll p l st ∧
      ∀ st', execAll p l st = some st' → Holds st'.env (stmts D GZ f l).2.2.2
  | _, _, _, [], st, _, _, hf => ⟨rfl, fun st' h => by simp [execAll] at h; subst h; exact hf⟩
  | D, GZ, f, s :: rest, st, hD, hGZ, hf => by
      obtain ⟨h1, h2⟩ := stmt_exec hp hD hGZ hf s
      simp only [stmts, execAll_append, h1, execAll, Option.bind_eq_bind]
      cases hs : s.exec p st with
      | none => exact ⟨rfl, fun _ h => by simp at h⟩
      | some st₁ =>
          obtain ⟨hD₁, hGZ₁, hf₁⟩ := h2 st₁ hs
          obtain ⟨ih1, ih2⟩ := stmts_exec (stmt D GZ f s).2.1 (stmt D GZ f s).2.2.1 (stmt D GZ f s).2.2.2
            rest st₁ hD₁ hGZ₁ hf₁
          exact ⟨ih1, fun st' hr => ih2 st' hr⟩

omit hp in
theorem stmt_local {D : Defs} {GZ : GuardZero} {f : UB} {s : Stmt} (hl : Exec.Stmt.isLocal s = true) :
    ∀ x ∈ (stmt D GZ f s).1, Exec.Stmt.isLocal x = true := by
  cases s with
  | bind | assert => simp [stmt, Exec.Stmt.isLocal]
  | constrain e r =>
      simp only [stmt]
      split <;> simp [Exec.Stmt.isLocal]
  | witness | ledger | witnessTyped | ledgerTyped => simp [Exec.Stmt.isLocal] at hl
  | bindVal | constrainEq | unpack => simpa [stmt] using hl

theorem stmt_step {ω σ : Type} (O : Exec.Oracles ω σ) {D : Defs} {GZ : GuardZero} {f : UB}
    {st : Exec.State ω σ} (hD : D.Valid p st.env) (hGZ : GuardZero.Valid p st.env GZ)
    (hf : Holds st.env f) (s : Stmt) :
    Exec.steps p O (stmt D GZ f s).1 st = Exec.step p O st s ∧
      ∀ st', Exec.step p O st s = some st' →
        (stmt D GZ f s).2.1.Valid p st'.env ∧
        GuardZero.Valid p st'.env (stmt D GZ f s).2.2.1 ∧
        Holds st'.env (stmt D GZ f s).2.2.2 := by
  have hb := Bounds.stmt_step p O hf s
  refine ⟨?_, fun st' hs => ⟨Defs.valid_after (step_stepOK p O) hD hs,
    (GuardZero.valid_after_step p O hGZ s hs).afterSelects s,
    holds_append (hashFacts_holds_step hp hD hGZ s hs) (hb.2 st' hs)⟩⟩
  by_cases hl : Exec.Stmt.isLocal s = true
  · have hr := (stmt_exec hp (st := st.toRun) hD hGZ hf s).1
    rw [Exec.steps_local p O _ (stmt_local hl), Exec.step_local p O hl, hr]
  · cases s with
    | bind | assert | constrain => simp [Exec.Stmt.isLocal] at hl
    | witness _ _ _ _ _ | ledger _ _ _ | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _
    | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ => simp only [stmt, Exec.steps_single]

theorem stmts_steps {ω σ : Type} (O : Exec.Oracles ω σ) :
    ∀ (D : Defs) (GZ : GuardZero) (f : UB) (l : List Stmt) (st : Exec.State ω σ),
      D.Valid p st.env → GuardZero.Valid p st.env GZ → Holds st.env f →
      Exec.steps p O (stmts D GZ f l).1 st = Exec.steps p O l st ∧
        ∀ st', Exec.steps p O l st = some st' → Holds st'.env (stmts D GZ f l).2.2.2
  | _, _, _, [], st, _, _, hf => ⟨rfl, fun st' h => by simp [Exec.steps] at h; subst h; exact hf⟩
  | D, GZ, f, s :: rest, st, hD, hGZ, hf => by
      obtain ⟨h1, h2⟩ := stmt_step hp O hD hGZ hf s
      simp only [stmts, Exec.steps_append, h1, Exec.steps, Option.bind_eq_bind]
      cases hs : Exec.step p O st s with
      | none => exact ⟨rfl, fun _ h => by simp at h⟩
      | some st₁ =>
          obtain ⟨hD₁, hGZ₁, hf₁⟩ := h2 st₁ hs
          obtain ⟨ih1, ih2⟩ := stmts_steps O (stmt D GZ f s).2.1 (stmt D GZ f s).2.2.1 (stmt D GZ f s).2.2.2
            rest st₁ hD₁ hGZ₁ hf₁
          exact ⟨ih1, fun st' hr => ih2 st' hr⟩

end Align

/-! ## Ledger well-formedness -/

theorem stmt_ledgerProblem {D : Defs} {GZ : GuardZero} {f : UB} (s : Stmt) :
    ∀ x ∈ (stmt D GZ f s).1, x.ledgerProblem = s.ledgerProblem := by
  cases s with
  | bind | assert | witness | ledger | bindVal | constrainEq | unpack | witnessTyped | ledgerTyped =>
      simp [stmt, Stmt.ledgerProblem]
  | constrain e r =>
      simp only [stmt]
      split <;> simp [Stmt.ledgerProblem]

theorem stmts_ledgerProblem : ∀ (D : Defs) (GZ : GuardZero) (f : UB) (l : List Stmt),
    (∀ s ∈ l, s.ledgerProblem = none) →
    ∀ x ∈ (stmts D GZ f l).1, x.ledgerProblem = none
  | _, _, _, [], _ => by simp [stmts]
  | D, GZ, f, s :: rest, h => by
      intro x hx
      simp only [stmts, List.mem_append] at hx
      rcases hx with hx | hx
      · rw [stmt_ledgerProblem s x hx]; exact h s (by simp)
      · exact stmts_ledgerProblem _ _ _ rest (fun t ht => h t (by simp [ht])) x hx

end HashBounds

open Damp.Zkir (Prims)

theorem Circuit.hashBounds_run {p : Prims} (hp : AlignChecked p) (c : Circuit) (inputs priv pub : List Fr) :
    c.hashBounds.run p inputs priv pub = c.run p inputs priv pub := by
  simp only [Circuit.run, Circuit.hashBounds, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      have hs := HashBounds.stmts_exec hp [] [] _ c.body.toList { env := env0, priv, pub }
        (Defs.valid_nil p _) (ShareBranchPhash.GuardZero.valid_nil p _)
        (Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb)
      rw [hs.1]
      cases h : execAll p c.body.toList { env := env0, priv, pub } with
      | none => rfl
      | some s' =>
          simp only [Option.bind_some]
          rw [Circuit.mapNativeOutputs,
            evalOutputs_mapNativeOutputs p _ _ (HashBounds.tighten_eval (hs.2 s' h))]

theorem Circuit.hashBounds_runExec {ω σ : Type} {p : Prims} (hp : AlignChecked p) (O : Exec.Oracles ω σ)
    (c : Circuit) (inputs : List Fr) (private_ : ω) (ledger : σ) :
    Exec.run p O c.hashBounds inputs private_ ledger = Exec.run p O c inputs private_ ledger := by
  simp only [Exec.run, Circuit.hashBounds, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      have hs := HashBounds.stmts_steps hp O [] [] _ c.body.toList { env := env0, private_, ledger }
        (Defs.valid_nil p _) (ShareBranchPhash.GuardZero.valid_nil p _)
        (Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb)
      rw [hs.1]
      cases h : Exec.steps p O c.body.toList { env := env0, private_, ledger } with
      | none => rfl
      | some s' =>
          simp only [Option.bind_some]
          rw [Circuit.mapNativeOutputs,
            evalOutputs_mapNativeOutputs p _ _ (HashBounds.tighten_eval (hs.2 s' h))]

/-- `Circuit.hashBounds` is sound for `Damp.Crypto.prims`. -/
theorem Circuit.hashBounds_soundFor : Pass.SoundFor Crypto.prims Circuit.hashBounds :=
  ⟨fun c i pr pu => by rw [Circuit.hashBounds_run Crypto.prims_alignChecked],
   fun O c i w l => by rw [Circuit.hashBounds_runExec Crypto.prims_alignChecked]⟩

/-- `Circuit.hashBounds` keeps ledger statements well formed. -/
theorem Circuit.hashBounds_checkLedger (c : Circuit) (h : c.checkLedger = .ok ()) :
    c.hashBounds.checkLedger = .ok () := by
  simp only [Circuit.checkLedger, Circuit.hashBounds, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  exact HashBounds.stmts_ledgerProblem [] [] _ _ h

end Damp.IR
