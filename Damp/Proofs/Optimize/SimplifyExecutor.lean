/-
The optimizer does not change what the executor does.

`Circuit.simplify_correct` (`Damp/Proofs/Optimize/Simplify.lean`) is about what the
circuit accepts. The executor (`Damp/Executor/Spec.lean`) runs the optimized
circuit, and does things the circuit semantics does not see: it asks the
witnesses, with evaluated arguments, and sends instructions to the ledger,
with operands evaluated before the reads are bound. This file proves that the
executor running the optimized circuit completes exactly when it would on the
original, asks its oracles the same questions, and leaves the same observable
result (`Exec.simplify_correct`, `Exec.simplify_asks_same`).

The expression-level facts of `Damp/Proofs/Optimize/Simplify.lean` (rewriting under
`Facts`, `Facts.Holds` and its maintenance) are reused as they are. Statements
that do not talk to an oracle (`bind`, `assert`, `constrain`) run in the
executor exactly as in the semantics, so their soundness is taken from
`Stmt.optimize_sound`; witness calls and ledger statements are redone here.
-/
import Damp.Executor.Spec
import Damp.Proofs.Optimize.Simplify

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Damp.Exec
open Damp.IR
open Damp.Zkir (Prims Group IrType Value)

variable {ω σ : Type}

/-- What a completed call leaves that anyone can observe: the outputs, both
    transcripts, the public inputs of the instructions that ran, and the
    private and ledger states afterwards. -/
def Result.observable (r : Exec.Result ω σ) : List Fr × List Fr × List Fr × List Fr × ω × σ :=
  (r.outputs, r.priv, r.pub, (r.groups.filter (·.active)).flatMap (·.vals), r.private_, r.ledger)

/-! ## Rewriting the instructions sent to the ledger -/

section MapM
variable {α β γ : Type} (g : α → β) (h : β → Option γ) (k : α → Option γ) (hk : ∀ a, h (g a) = k a)
include hk

/-- Evaluating a mapped list is evaluating the original with the map folded in. -/
theorem list_mapM_map (xs : List α) : (xs.map g).mapM h = xs.mapM k := by
  rw [List.mapM_map]; congr 1; funext a; exact hk a

/-- `list_mapM_map` for an aligned value. -/
theorem Aligned.mapM_map (v : Impact.Aligned α) :
    (Id.run (v.mapM (m := Id) fun a => pure (g a))).mapM h = v.mapM k := by
  simp [Impact.Aligned.mapM, List.mapM_pure, list_mapM_map g h k hk]

mutual
/-- `list_mapM_map` for a state value. -/
theorem StateLit.mapM_map : ∀ v : Impact.StateLit α,
    (Id.run (v.mapM (m := Id) fun a => pure (g a))).mapM h = v.mapM k
  | .null => by simp [Impact.StateLit.mapM]
  | .cell v => by
      have := Aligned.mapM_map g h k hk v
      simp [Impact.StateLit.mapM] at this ⊢
      rw [this]
  | .emptyMap => by simp [Impact.StateLit.mapM]
  | .array es => by
      have := StateLit.mapMList_map es
      simp [Impact.StateLit.mapM] at this ⊢
      rw [this]
  | .emptyMerkleTree d => by simp [Impact.StateLit.mapM]
/-- `list_mapM_map` for a list of state values. -/
theorem StateLit.mapMList_map : ∀ es : List (Impact.StateLit α),
    Impact.StateLit.mapMList h (Id.run (Impact.StateLit.mapMList (m := Id) (fun a => pure (g a)) es)) =
      Impact.StateLit.mapMList k es
  | [] => by simp [Impact.StateLit.mapMList]
  | e :: es => by
      have h1 := StateLit.mapM_map e
      have h2 := StateLit.mapMList_map es
      simp [Impact.StateLit.mapMList] at h1 h2 ⊢
      rw [h1, h2]
end

/-- `list_mapM_map` for an instruction. -/
theorem Op.mapM_map (op : Impact.Op α) : (op.map g).mapM h = op.mapM k := by
  cases op <;> simp [Impact.Op.map, Impact.Op.mapM, List.mapM_pure, hk, list_mapM_map g h k hk]
  case push v => rw [Aligned.mapM_map g h k hk v]
  case idx path =>
    have : ((fun x => Impact.Aligned.mapM h x) ∘
        fun x => Id.run (Impact.Aligned.mapM (m := Id) (fun a => pure (g a)) x))
        = fun x => Impact.Aligned.mapM k x := funext (Aligned.mapM_map g h k hk)
    rw [this]
  case idxStack pre =>
    have : ((fun x => Impact.Aligned.mapM h x) ∘
        fun x => Id.run (Impact.Aligned.mapM (m := Id) (fun a => pure (g a)) x))
        = fun x => Impact.Aligned.mapM k x := funext (Aligned.mapM_map g h k hk)
    rw [this]
  case pushState v => rw [StateLit.mapM_map g h k hk v]

end MapM

/-- The instructions sent to the ledger, rewritten under facts that hold, are
    the ones the original sends, and fail to evaluate together. -/
theorem request_rw (p : Prims) {f : Facts} {env env' : Env} (h : f.Holds p env env') :
    ∀ ops : List (Impact.Op Expr), request p env' (ops.map (·.map f.rw)) = request p env ops
  | [] => rfl
  | op :: ops => by
      simp only [List.map_cons, request]
      rw [Op.mapM_map f.rw (Expr.eval p env') (Expr.eval p env) (Facts.rw_eval p h) op,
        request_rw p h ops]

/-! ## Assigning values -/

/-- Assigning the same values in two environments: both fail, or afterwards
    they agree on the variables assigned and are unchanged elsewhere. -/
theorem assign_pair : ∀ (outs : List (Var × Option Range)) (env env' : Env) (vals : List Fr),
    OptRel (fun a b => (∀ w ∈ outs.map (·.1), a w = b w) ∧
        (∀ w, w ∉ outs.map (·.1) → a w = env w ∧ b w = env' w))
      (assign env outs vals) (assign env' outs vals)
  | [], env, env', [] => by simp [assign, OptRel]
  | [], _, _, _ :: _ => by simp [assign, OptRel]
  | _ :: _, _, _, [] => by simp [assign, OptRel]
  | (v, rg) :: outs, env, env', x :: xs => by
      have step : OptRel (fun a b => (∀ w ∈ ((v, rg) :: outs).map (·.1), a w = b w) ∧
          (∀ w, w ∉ ((v, rg) :: outs).map (·.1) → a w = env w ∧ b w = env' w))
          (assign (env.set v x) outs xs) (assign (env'.set v x) outs xs) := by
        refine (assign_pair outs (env.set v x) (env'.set v x) xs).mono ?_
        intro a b ⟨hin, hout⟩
        refine ⟨?_, ?_⟩
        · intro w hw
          by_cases hwo : w ∈ outs.map (·.1)
          · exact hin w hwo
          · have := hout w hwo
            simp only [Env.set] at this
            have hwv : w = v := by
              simp at hw hwo
              rcases hw with h | ⟨y, hy⟩
              · exact h
              · exact absurd hy (hwo y)
            subst hwv; simp at this; rw [this.1, this.2]
        · intro w hw
          simp only [List.map_cons, List.mem_cons, not_or] at hw
          have := hout w hw.2
          simp only [Env.set, Env.setVal, hw.1, ite_false] at this
          exact this
      cases rg with
      | none => simpa only [assign] using step
      | some r =>
          simp only [assign]
          split
          · exact step
          · simp [OptRel]

/-- Values the executor assigned are what the semantics reads from a stream
    that holds them. -/
theorem assign_readAll' :
    ∀ (outs : List (Var × Option Range)) (env : Env) (vals : List Fr) (r : Env),
      assign env outs vals = some r → readAll true env outs vals = some (r, [])
  | [], env, [], r, h => by
      simp only [assign, Option.some.injEq] at h
      simp [readAll, h]
  | [], _, _ :: _, _, h => by simp [assign] at h
  | _ :: _, _, [], _, h => by simp [assign] at h
  | (v, rg) :: rest, env, x :: xs, r, h => by
      simp only [assign] at h
      simp only [readAll, Zkir.readOne, ite_true, Option.bind_eq_bind, Option.bind_some]
      cases rg with
      | none =>
          simp only at h
          simp only [Option.pure_def, Option.bind_some]
          exact assign_readAll' rest _ xs r h
      | some rg =>
          simp only at h
          by_cases hh : rg.holds x
          · simp only [hh, ite_true] at h
            simp only [hh, ite_true, Option.pure_def, Option.bind_some]
            exact assign_readAll' rest _ xs r h
          · simp [hh] at h

/-- Assigning zeros succeeds when zero passes every range check, and sets the
    variables to `.native 0`. -/
theorem assign_zeros : ∀ (outs : List (Var × Option Range)) (env : Env),
    (outs.all fun (_, r) => r.all (Range.holds 0)) = true →
    ∃ r, assign env outs (outs.map fun _ => 0) = some r ∧ (∀ w ∈ outs.map (·.1), r w = .native 0) ∧
      (∀ w, w ∉ outs.map (·.1) → r w = env w)
  | [], env, _ => ⟨env, rfl, by simp, fun _ _ => rfl⟩
  | (v, rg) :: outs, env, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨r, hr, hin, hout⟩ := assign_zeros outs (env.set v 0) h.2
      refine ⟨r, ?_, ?_, ?_⟩
      · cases rg with
        | none => simpa [assign] using hr
        | some rg =>
            simp only [Option.all_some] at h
            simp [assign, h.1, hr]
      · intro w hw
        by_cases hwo : w ∈ outs.map (·.1)
        · exact hin w hwo
        · have hwv : w = v := by
            simp at hw hwo
            rcases hw with h | ⟨y, hy⟩
            · exact h
            · exact absurd hy (hwo y)
          rw [hout w hwo, hwv]; simp [Env.set]
      · intro w hw
        simp only [List.map_cons, List.mem_cons, not_or] at hw
        rw [hout w hw.2]; simp [Env.set, hw.1]

/-- `encodeArgList` commutes with `Expr.subst f.known` when `KnownHolds` holds. -/
theorem encodeArgList_subst (p : Prims) {env env' : Env} {known : List (Var × Expr)}
    (hk : KnownHolds p env env' known) :
    ∀ args : List Expr, encodeArgList p env' (args.map (Expr.subst known)) = encodeArgList p env args
  | [] => rfl
  | a :: rest => by
      simp only [List.map_cons, encodeArgList, Expr.subst_evalVal p env env' known hk a,
        encodeArgList_subst p hk rest]

theorem assignTyped_ne_native (p : Prims) (env : Env) {v : Var} {ty : IrType}
    (hne : ty ≠ .wire .native) (rg : Option Range) (outs : List (Var × IrType × Option Range))
    (xs : List Fr) :
    assignTyped p env ((v, ty, rg) :: outs) xs =
      if xs.length < ty.encodedWidth then none
      else
        (Zkir.decodeVal p ty (xs.take ty.encodedWidth)).bind fun val =>
          (match rg with
          | some r => match val with | .native x => if r.holds x then some () else none | _ => none
          | none => some ()).bind fun _ =>
            assignTyped p (env.setVal v val) outs (xs.drop ty.encodedWidth) := by
  have fin : ∀ (val : Value) (k : Option Env),
      (match rg with
        | some r =>
          match val with
          | .native x => if r.holds x then k else (none : Option Unit).bind fun _ => k
          | _ => (none : Option Unit).bind fun _ => k
        | none => k) =
      (match rg with
        | some r => match val with | .native x => if r.holds x then some () else none | _ => none
        | none => some ()).bind fun _ => k := by
    intro val k
    cases rg with
    | none => rfl
    | some r => cases val <;> first | rfl | (simp only; split <;> rfl)
  cases ty with
  | wire wt =>
    cases wt <;> first
      | exact absurd rfl hne
      | (simp only [assignTyped, Option.bind_eq_bind, Option.pure_def]
         split
         · rfl
         · exact congrArg _ (funext fun val => fin val _))
  | bytes _ =>
    simp only [assignTyped, Option.bind_eq_bind, Option.pure_def]
    split
    · rfl
    · exact congrArg _ (funext fun val => fin val _)

/-- `assignTyped` into two environments agrees on all assigned variables and preserves others. -/
theorem assignTyped_pair (p : Prims) :
    ∀ (outs : List (Var × IrType × Option Range)) (env env' : Env) (vals : List Fr),
    OptRel (fun a b => (∀ w ∈ outs.map (·.1), a w = b w) ∧
        (∀ w, w ∉ outs.map (·.1) → a w = env w ∧ b w = env' w))
      (assignTyped p env outs vals) (assignTyped p env' outs vals)
  | [], env, env', [] => by simp [assignTyped, OptRel]
  | [], _, _, _ :: _ => by simp [assignTyped, OptRel]
  | (v, ty, rg) :: outs, env, env', xs => by
      by_cases hnat : ty = .wire .native
      · subst hnat
        cases xs with
        | nil => simp [assignTyped, OptRel]
        | cons x xs =>
            have step : OptRel (fun a b => (∀ w ∈ ((v, .wire .native, rg) :: outs).map (·.1), a w = b w) ∧
                (∀ w, w ∉ ((v, .wire .native, rg) :: outs).map (·.1) → a w = env w ∧ b w = env' w))
                (assignTyped p (env.set v x) outs xs) (assignTyped p (env'.set v x) outs xs) := by
              refine (assignTyped_pair p outs (env.set v x) (env'.set v x) xs).mono ?_
              intro a b ⟨hin, hout⟩
              refine ⟨?_, ?_⟩
              · intro w hw
                by_cases hwo : w ∈ outs.map (·.1)
                · exact hin w hwo
                · have hwv : w = v := by
                    simp only [List.map_cons, List.mem_cons] at hw
                    rcases hw with rfl | h
                    · rfl
                    · exact absurd h hwo
                  subst hwv; have := hout w hwo; rw [this.1, this.2, Env.set_self, Env.set_self]
              · intro w hw
                simp only [List.map_cons, List.mem_cons, not_or] at hw
                have := hout w hw.2
                rw [this.1, this.2, Env.set_ne _ hw.1, Env.set_ne _ hw.1]; exact ⟨rfl, rfl⟩
            cases rg with
            | none => simpa only [assignTyped] using step
            | some r => simp only [assignTyped]; split; exact step; simp [OptRel]
      · rw [assignTyped_ne_native p env hnat, assignTyped_ne_native p env' hnat]
        split
        · simp [OptRel]
        · cases Zkir.decodeVal p ty (xs.take ty.encodedWidth) with
          | none => simp [OptRel]
          | some val =>
            simp only [Option.bind_some]
            have wrap : OptRel (fun a b => (∀ w ∈ ((v, ty, rg) :: outs).map (·.1), a w = b w) ∧
                (∀ w, w ∉ ((v, ty, rg) :: outs).map (·.1) → a w = env w ∧ b w = env' w))
                (assignTyped p (env.setVal v val) outs (xs.drop ty.encodedWidth))
                (assignTyped p (env'.setVal v val) outs (xs.drop ty.encodedWidth)) := by
              refine (assignTyped_pair p outs (env.setVal v val) (env'.setVal v val) _).mono ?_
              intro a b ⟨hin, hout⟩
              refine ⟨?_, ?_⟩
              · intro w hw
                by_cases hwo : w ∈ outs.map (·.1)
                · exact hin w hwo
                · have hwv : w = v := by
                    simp only [List.map_cons, List.mem_cons] at hw
                    rcases hw with rfl | h
                    · rfl
                    · exact absurd h hwo
                  subst hwv; have := hout w hwo; rw [this.1, this.2, Env.setVal_self, Env.setVal_self]
              · intro w hw
                simp only [List.map_cons, List.mem_cons, not_or] at hw
                have := hout w hw.2
                rw [this.1, this.2, Env.setVal_ne _ hw.1, Env.setVal_ne _ hw.1]; exact ⟨rfl, rfl⟩
            cases rg with
            | none => simpa using wrap
            | some r =>
                cases val with
                | native x => simp only; split; exact wrap; simp [OptRel]
                | _ => simp [OptRel]

theorem assignLedgerTyped_ne_native (p : Prims) (env : Env) {v : Var} {ty : IrType}
    (hne : ty ≠ .wire .native) (ev : List Var) (reads : List (Var × IrType × List Var))
    (xs : List Fr) :
    assignLedgerTyped p env ((v, ty, ev) :: reads) xs =
      if xs.length < ty.encodedWidth then none
      else
        (Zkir.decodeVal p ty (xs.take ty.encodedWidth)).bind fun val =>
          (Zkir.encodeVal p val).bind fun fs =>
            if (fs == xs.take ty.encodedWidth && ev.length == fs.length) = true then
              assignLedgerTyped p ((ev.zip fs).foldl (fun e (w, f) => e.set w f) (env.setVal v val))
                reads (xs.drop ty.encodedWidth)
            else none := by
  cases ty with
  | wire wt => cases wt <;> first | exact absurd rfl hne | rfl
  | bytes _ => rfl

/-- `assignLedgerTyped` into two environments agrees on `ledgerTypedBoundVars` and preserves others. -/
theorem assignLedgerTyped_pair (p : Prims) :
    ∀ (reads : List (Var × IrType × List Var)) (env env' : Env) (vals : List Fr),
    OptRel (fun a b => (∀ w ∈ ledgerTypedBoundVars reads, a w = b w) ∧
        (∀ w, w ∉ ledgerTypedBoundVars reads → a w = env w ∧ b w = env' w))
      (assignLedgerTyped p env reads vals) (assignLedgerTyped p env' reads vals)
  | [], env, env', [] => by simp [assignLedgerTyped, ledgerTypedBoundVars, OptRel]
  | [], _, _, _ :: _ => by simp [assignLedgerTyped, OptRel]
  | (v, ty, ev) :: reads, env, env', xs => by
      by_cases hnat : ty = .wire .native
      · subst hnat
        cases xs with
        | nil => simp [assignLedgerTyped, OptRel]
        | cons x xs =>
            simp only [assignLedgerTyped]
            by_cases hev : ev == [v]
            · simp only [hev, ite_true]
              refine (assignLedgerTyped_pair p reads (env.setVal v (.native x)) (env'.setVal v (.native x)) xs).mono ?_
              intro a b ⟨hin, hout⟩
              have hev' : ev = [v] := by simpa using hev
              have hbv : ledgerTypedBoundVars ((v, .wire .native, ev) :: reads) = v :: ledgerTypedBoundVars reads := by
                simp [ledgerTypedBoundVars, hev']; rfl
              rw [hbv]
              refine ⟨?_, ?_⟩
              · intro w hw
                by_cases hwo : w ∈ ledgerTypedBoundVars reads
                · exact hin w hwo
                · have hwv : w = v := by simp at hw; rcases hw with rfl | h; rfl; exact absurd h hwo
                  subst hwv; have := hout w hwo; rw [this.1, this.2, Env.setVal_self, Env.setVal_self]
              · intro w hw
                simp only [List.mem_cons, not_or] at hw
                have := hout w hw.2; rw [this.1, this.2, Env.setVal_ne _ hw.1, Env.setVal_ne _ hw.1]; exact ⟨rfl, rfl⟩
            · simp only [hev, Bool.false_eq_true, ite_false]
              split
              · next hlen =>
                have hev' : ev.length = 1 := by simpa using hlen
                have hfp := foldl_setVal_pair (ev.zip ([x].map Value.native)) (env.setVal v (.native x)) (env'.setVal v (.native x))
                have hmap : (ev.zip ([x].map Value.native)).map (·.1) = ev := zip_map_fst ev _ (by simp [hev'])
                rw [hmap] at hfp
                refine (assignLedgerTyped_pair p reads _ _ xs).mono ?_
                intro a b ⟨hin, hout⟩
                have hbv : ledgerTypedBoundVars ((v, .wire .native, ev) :: reads) = v :: (ev ++ ledgerTypedBoundVars reads) := by
                  have hne : ¬((IrType.wire .native == .native) = true ∧ ev = [v]) := fun ⟨_, h⟩ => hev (by simp [h])
                  simp [ledgerTypedBoundVars, hne]
                rw [hbv]
                refine ⟨?_, ?_⟩
                · intro w hw
                  by_cases hwo : w ∈ ledgerTypedBoundVars reads
                  · exact hin w hwo
                  · have := hout w hwo
                    rw [this.1, this.2, foldl_set_eq_setVal, foldl_set_eq_setVal]
                    by_cases hwv_ev : w ∈ ev
                    · exact hfp.1 w hwv_ev
                    · have hwv : w = v := by simp at hw; rcases hw with rfl | h1 | h2; rfl; exact absurd h1 hwv_ev; exact absurd h2 hwo
                      subst hwv; have hnot := hfp.2 w hwv_ev; rw [hnot.1, hnot.2, Env.setVal_self, Env.setVal_self]
                · intro w hw
                  simp only [List.mem_cons, List.mem_append, not_or] at hw
                  have := hout w hw.2.2
                  rw [this.1, this.2, foldl_set_eq_setVal, foldl_set_eq_setVal]
                  have hnot := hfp.2 w hw.2.1
                  rw [hnot.1, hnot.2, Env.setVal_ne _ hw.1, Env.setVal_ne _ hw.1]; exact ⟨rfl, rfl⟩
              · simp [OptRel]
      · rw [assignLedgerTyped_ne_native p env hnat, assignLedgerTyped_ne_native p env' hnat]
        split
        · simp [OptRel]
        · cases Zkir.decodeVal p ty (xs.take ty.encodedWidth) with
          | none => simp [OptRel]
          | some val =>
            simp only [Option.bind_some]
            cases Zkir.encodeVal p val with
            | none => simp [OptRel]
            | some fs =>
              simp only [Option.bind_some]
              split
              · next hok =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hok
                have hfp := foldl_setVal_pair (ev.zip (fs.map Value.native)) (env.setVal v val) (env'.setVal v val)
                have hmap : (ev.zip (fs.map Value.native)).map (·.1) = ev :=
                  zip_map_fst ev (fs.map Value.native) (by simpa using hok.2)
                rw [hmap] at hfp
                refine (assignLedgerTyped_pair p reads _ _ _).mono ?_
                intro a b ⟨hin, hout⟩
                have hne : ¬((ty == .native) = true ∧ ev = [v]) := fun ⟨h1, _⟩ =>
                  hnat (by cases ty with | wire wt => (cases wt <;> first | rfl | cases h1) | bytes _ => cases h1)
                have hbv : ledgerTypedBoundVars ((v, ty, ev) :: reads) = v :: (ev ++ ledgerTypedBoundVars reads) := by
                  simp [ledgerTypedBoundVars, hne]
                rw [hbv]
                refine ⟨?_, ?_⟩
                · intro w hw
                  by_cases hwo : w ∈ ledgerTypedBoundVars reads
                  · exact hin w hwo
                  · have := hout w hwo
                    rw [this.1, this.2, foldl_set_eq_setVal, foldl_set_eq_setVal]
                    by_cases hev : w ∈ ev
                    · exact hfp.1 w hev
                    · have hwv : w = v := by simp at hw; rcases hw with rfl | h1 | h2; rfl; exact absurd h1 hev; exact absurd h2 hwo
                      subst hwv; have hnot := hfp.2 w hev; rw [hnot.1, hnot.2, Env.setVal_self, Env.setVal_self]
                · intro w hw
                  simp only [List.mem_cons, List.mem_append, not_or] at hw
                  have := hout w hw.2.2
                  rw [this.1, this.2, foldl_set_eq_setVal, foldl_set_eq_setVal]
                  have hnot := hfp.2 w hw.2.1
                  rw [hnot.1, hnot.2, Env.setVal_ne _ hw.1, Env.setVal_ne _ hw.1]; exact ⟨rfl, rfl⟩
              · simp [OptRel]

/-- A successful typed assignment leaves the variables it does not assign unchanged. -/
theorem assignTyped_unchanged (p : Prims) {outs : List (Var × IrType × Option Range)} {env r : Env}
    {vals : List Fr} (h : assignTyped p env outs vals = some r) :
    ∀ w, w ∉ outs.map (·.1) → r w = env w := by
  have := assignTyped_pair p outs env env vals
  rw [h] at this
  simp only [OptRel] at this
  exact fun w hw => (this.2 w hw).1

/-- A successful typed ledger assignment leaves the variables it does not bind unchanged. -/
theorem assignLedgerTyped_unchanged (p : Prims) {reads : List (Var × IrType × List Var)} {env r : Env}
    {vals : List Fr} (h : assignLedgerTyped p env reads vals = some r) :
    ∀ w, w ∉ ledgerTypedBoundVars reads → r w = env w := by
  have := assignLedgerTyped_pair p reads env env vals
  rw [h] at this
  simp only [OptRel] at this
  exact fun w hw => (this.2 w hw).1

/-! ## Executor states -/

section Stmts
variable (p : Prims) (O : Oracles ω σ)

/-- The original executor state `s` and the optimized one `s'` correspond under
    the facts `f`: the facts hold of their environments, they have recorded the
    same transcripts and the same public inputs of instructions that ran, and
    the private and ledger states are the same. -/
structure ExecRel (f : Facts) (s s' : State ω σ) : Prop where
  facts : f.Holds p s.env s'.env
  priv : s'.priv = s.priv
  pub : s'.pub = s.pub
  groups : s'.groups.filter (·.active) = s.groups.filter (·.active)
  private_ : s'.private_ = s.private_
  ledger : s'.ledger = s.ledger

/-- Running one statement as a list. -/
theorem steps_single (st : Stmt) (s : State ω σ) : steps p O [st] s = step p O s st := by
  simp only [steps, Option.bind_eq_bind]
  cases step p O s st <;> rfl

/-- Running two lists of statements is running one after the other. -/
theorem steps_append : ∀ (a b : List Stmt) (s : State ω σ),
    steps p O (a ++ b) s = (steps p O a s).bind (steps p O b)
  | [], _, _ => rfl
  | st :: a, b, s => by
      simp only [List.cons_append, steps, Option.bind_eq_bind]
      cases step p O s st with
      | none => rfl
      | some s' => simp only [Option.bind_some]; exact steps_append a b s'

/-! ### Statements that ask no oracle -/

/-- A statement that asks no oracle: `bind`, `assert`, `constrain`, `bindVal`, `constrainEq`, or `unpack`. -/
def Stmt.isLocal : Stmt → Bool
  | .bind .. | .assert .. | .constrain .. | .bindVal .. | .constrainEq .. | .unpack .. => true
  | _ => false

/-- The environment of an executor state, as a run state with nothing recorded. -/
def State.toRun (s : State ω σ) : RunState := { env := s.env, priv := [], pub := [] }

/-- The executor runs a statement that asks no oracle as the semantics does. -/
theorem step_local {st : Stmt} (hl : Stmt.isLocal st = true) (s : State ω σ) :
    step p O s st = (st.exec p s.toRun).map fun r => { s with env := r.env } := by
  cases st with
  | bind v _ e =>
      simp only [step, Stmt.exec, State.toRun, Option.bind_eq_bind, Option.pure_def]
      cases e.eval p s.env <;> rfl
  | assert c _ =>
      simp only [step, Stmt.exec, State.toRun, Option.bind_eq_bind, Option.pure_def]
      cases c.eval p s.env with
      | none => rfl
      | some x =>
          simp only [Option.bind_some]
          cases asBool x with
          | none => rfl
          | some b => cases b <;> rfl
  | constrain e r =>
      simp only [step, Stmt.exec, State.toRun, Option.bind_eq_bind, Option.pure_def]
      cases e.eval p s.env with
      | none => rfl
      | some x =>
          simp only [Option.bind_some]
          split <;> rfl
  | bindVal v _ e =>
      simp only [step, Stmt.exec, State.toRun, Option.bind_eq_bind, Option.pure_def]
      cases e.evalVal p s.env <;> rfl
  | constrainEq a b =>
      simp only [step, Stmt.exec, State.toRun, Option.bind_eq_bind, Option.pure_def]
      cases a.evalVal p s.env with
      | none => rfl
      | some va => cases b.evalVal p s.env <;> simp <;> split <;> rfl
  | unpack op inp outs =>
      simp only [step, Stmt.exec, State.toRun, Option.bind_eq_bind, Option.pure_def]
      cases inp.evalVal p s.env with
      | none => rfl
      | some v =>
          simp only [Option.bind_some]
          cases op.eval p v with
          | none => rfl
          | some vs => simp only [Option.bind_some]; split <;> rfl
  | witness => cases hl
  | ledger => cases hl
  | witnessTyped => cases hl
  | ledgerTyped => cases hl

/-- A statement that asks no oracle records nothing in a run state. -/
theorem exec_local {st : Stmt} (hl : Stmt.isLocal st = true) {r0 r : RunState}
    (h : st.exec p r0 = some r) : r = { r0 with env := r.env } := by
  cases st with
  | bind v _ e =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨x, _, rfl⟩ := h; rfl
  | assert c _ =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, _, b, _, hb⟩ := h
      cases b <;> simp_all
  | constrain e rg =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, _, hb⟩ := h
      split at hb <;> simp_all
  | bindVal v _ e =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨val, _, rfl⟩ := h; rfl
  | constrainEq a b =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
      obtain ⟨va, _, vb, _, hres⟩ := h
      split at hres <;> simp_all
  | unpack op inp outs =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
      obtain ⟨v, _, vs, _, hres⟩ := h
      split at hres
      · cases hres; rfl
      · cases hres
  | witness => cases hl
  | ledger => cases hl
  | witnessTyped => cases hl
  | ledgerTyped => cases hl

/-- The executor runs statements that ask no oracle as the semantics does. -/
theorem steps_local : ∀ (out : List Stmt), (∀ st ∈ out, Stmt.isLocal st = true) → ∀ (s : State ω σ),
    steps p O out s = (execAll p out s.toRun).map fun r => { s with env := r.env }
  | [], _, s => rfl
  | st :: rest, hl, s => by
      simp only [steps, execAll, Option.bind_eq_bind]
      rw [step_local p O (hl st (by simp)) s]
      cases h : st.exec p s.toRun with
      | none => rfl
      | some r =>
          simp only [Option.map_some, Option.bind_some]
          rw [steps_local rest (fun x hx => hl x (by simp [hx])) _]
          have hr := exec_local p (hl st (by simp)) h
          have : ({ s with env := r.env } : State ω σ).toRun = r := by
            rw [hr]; rfl
          rw [this]

/-- A statement that asks no oracle is optimized into such statements. -/
theorem optimize_local {f f' : Facts} {st : Stmt} {out : List Stmt} (hl : Stmt.isLocal st = true)
    (ho : st.optimize f = some (out, f')) : ∀ x ∈ out, Stmt.isLocal x = true := by
  cases st with
  | bind v hint e =>
      simp only [Stmt.optimize] at ho
      split at ho
      · simp only [Option.some.injEq, Prod.mk.injEq] at ho; obtain ⟨rfl, -⟩ := ho; simp
      · split at ho
        · simp only [Option.some.injEq, Prod.mk.injEq] at ho; obtain ⟨rfl, -⟩ := ho; simp
        · split at ho
          · cases ho
          · simp only [Option.some.injEq, Prod.mk.injEq] at ho; obtain ⟨rfl, -⟩ := ho
            simp [Stmt.isLocal]
      · split at ho
        · cases ho
        · simp only [Option.some.injEq, Prod.mk.injEq] at ho; obtain ⟨rfl, -⟩ := ho
          simp [Stmt.isLocal]
  | assert c msg =>
      simp only [Stmt.optimize] at ho
      split at ho
      · simp only [Option.some.injEq, Prod.mk.injEq] at ho; obtain ⟨rfl, -⟩ := ho; simp
      · simp only [Option.some.injEq, Prod.mk.injEq] at ho; obtain ⟨rfl, -⟩ := ho
        simp [Stmt.isLocal]
  | constrain e r =>
      simp only [Stmt.optimize] at ho
      split at ho
      · simp only [Option.some.injEq, Prod.mk.injEq] at ho; obtain ⟨rfl, -⟩ := ho; simp
      · simp only [Option.some.injEq, Prod.mk.injEq] at ho; obtain ⟨rfl, -⟩ := ho
        simp [Stmt.isLocal]
  | bindVal v hint e =>
      simp only [Stmt.optimize] at ho
      split at ho
      · cases ho
      · simp only [Option.some.injEq, Prod.mk.injEq] at ho; obtain ⟨rfl, -⟩ := ho
        simp [Stmt.isLocal]
  | constrainEq a b =>
      simp only [Stmt.optimize, Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, -⟩ := ho; simp [Stmt.isLocal]
  | unpack op inp outs =>
      simp only [Stmt.optimize] at ho
      split at ho
      · cases ho
      · simp only [Option.some.injEq, Prod.mk.injEq] at ho; obtain ⟨rfl, -⟩ := ho
        simp [Stmt.isLocal]
  | witness => cases hl
  | ledger => cases hl
  | witnessTyped => cases hl
  | ledgerTyped => cases hl

/-- A statement that asks no oracle is optimized soundly for the executor: this
    is `Stmt.optimize_sound`, since the executor runs it as the semantics does. -/
theorem optimize_local_exec {f f' : Facts} {st : Stmt} {out : List Stmt} (hl : Stmt.isLocal st = true)
    (ho : st.optimize f = some (out, f')) {s s' : State ω σ} (hr : ExecRel p f s s')
    (ht : ∀ v ∈ st.typedDefs, v ∈ f.nonNatives) :
    OptRel (ExecRel p f') (step p O s st) (steps p O out s') := by
  have hs := Stmt.optimize_sound p ho (s := s.toRun) (s' := s'.toRun) ⟨hr.facts, rfl, rfl, rfl⟩ ht
  rw [step_local p O hl, steps_local p O out (optimize_local hl ho)]
  revert hs
  cases st.exec p s.toRun <;> cases execAll p out s'.toRun <;> simp only [OptRel, Option.map_none,
    Option.map_some, imp_self, false_implies]
  intro hs
  exact ⟨hs.facts, hr.priv, hr.pub, hr.groups, hr.private_, hr.ledger⟩

/-! ### Witness calls -/

/-- `witness` is optimized soundly for the executor: it is asked the same
    question with the same arguments, or, when its guard is the constant 0 and
    it was dropped, not asked on either side. -/
theorem optimize_witness_exec {f f' : Facts} {guard : Expr} {name : String} {args : List Expr}
    {outs : List (Var × Option Range)} {shape : Shape} {out : List Stmt}
    (ho : (Stmt.witness guard name args outs shape).optimize f = some (out, f')) {s s' : State ω σ}
    (hr : ExecRel p f s s') :
    OptRel (ExecRel p f') (step p O s (.witness guard name args outs shape)) (steps p O out s') := by
  have hrw := Facts.rw_eval p hr.facts guard
  simp only [Stmt.optimize] at ho
  split at ho
  · next hskip =>
    simp only [Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    unfold witnessSkipped at hskip
    split at hskip
    · next c hc =>
      rw [hc] at hrw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hskip
      obtain ⟨h0, hall⟩ := hskip
      simp only [step, ← hrw, Expr.eval_const, h0, Option.bind_eq_bind, Option.bind_some, steps]
      by_cases he : outs.isEmpty
      · have : outs = [] := List.isEmpty_iff.mp he
        subst this
        simp only [List.isEmpty_nil, ite_true, Fr.zero_ne_one, ite_false, OptRel, List.map_nil,
          List.nil_append]
        exact hr
      · obtain ⟨r, hrd, hin, hout⟩ := assign_zeros outs s.env hall
        simp only [he, Bool.false_eq_true, ite_false, asBool_zero, Option.bind_some, hrd,
          Option.pure_def, OptRel]
        exact ⟨⟨hr.facts.known.zeros p _ hin hout, hr.facts.bools, hr.facts.checked, hr.facts.natives⟩,
          hr.priv, hr.pub, hr.groups, hr.private_, hr.ledger⟩
    · cases hskip
  · split at ho
    · cases ho
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl⟩ := ho
      rw [steps_single]
      have hargs := Facts.rw_evalList p hr.facts args
      simp only [step, Option.bind_eq_bind, hrw, hargs, hr.private_, hr.ledger]
      cases guard.eval p s.env with
      | none => simp [OptRel]
      | some gx =>
        simp only [Option.bind_some]
        by_cases he : outs.isEmpty
        · have : outs = [] := List.isEmpty_iff.mp he
          subst this
          have hf := Facts.forget_holds p hr.facts (Bool.eq_false_iff.mpr hc) (r := s.env)
              (r' := s'.env) (by simp) (fun w _ => ⟨rfl, rfl⟩) hr.facts.natives
          simp only [List.isEmpty_nil, ite_true]
          split
          · cases Expr.evalList p s.env args with
            | none => simp [OptRel]
            | some av =>
              simp only [Option.bind_some]
              cases O.witness name av s.private_ s.ledger with
              | none => simp [OptRel]
              | some res =>
                obtain ⟨vals, pv, lv⟩ := res
                simp only [Option.bind_some]
                split
                · simp only [Option.pure_def, OptRel]
                  exact ⟨by simpa [witnessChecks, witnessBools] using hf, hr.priv, hr.pub, hr.groups,
                    rfl, rfl⟩
                · simp [OptRel]
          · simp only [Option.pure_def, OptRel]
            exact ⟨by simpa [witnessChecks, witnessBools] using hf, hr.priv, hr.pub, hr.groups,
              hr.private_, hr.ledger⟩
        · simp only [he, Bool.false_eq_true, ite_false]
          cases asBool gx with
          | none => simp [OptRel]
          | some act =>
            simp only [Option.bind_some]
            -- Both sides assign the same values: the oracle's answer, or zeros.
            have key : ∀ (vals : List Fr) (pv : ω) (pv' : ω) (lv : σ), pv' = pv →
                OptRel (ExecRel p { f.forget (outs.map (·.1)) with
                    checked := witnessChecks outs ++ (f.forget (outs.map (·.1))).checked,
                    bools := witnessBools outs ++ (f.forget (outs.map (·.1))).bools })
                  ((assign s.env outs vals).bind fun env => pure
                    ({ s with env, private_ := pv, ledger := (if act then lv else s.ledger), priv := (if act then s.priv ++ vals else s.priv) }))
                  ((assign s'.env outs vals).bind fun env => pure
                    ({ s' with env, private_ := pv', ledger := (if act then lv else s'.ledger), priv := (if act then s'.priv ++ vals else s'.priv) })) := by
              intro vals pv pv' lv hpv
              have hp := assign_pair outs s.env s'.env vals
              cases h1 : assign s.env outs vals with
              | none =>
                rw [h1] at hp
                cases h2 : assign s'.env outs vals with
                | none => simp [OptRel]
                | some b => rw [h2] at hp; simp [OptRel] at hp
              | some r =>
                rw [h1] at hp
                cases h2 : assign s'.env outs vals with
                | none => rw [h2] at hp; simp [OptRel] at hp
                | some r' =>
                  rw [h2] at hp
                  simp only [OptRel] at hp
                  obtain ⟨hin, hout⟩ := hp
                  have hrd := assign_readAll' outs s.env vals r h1
                  have hn' := assign_nativesExcept outs s'.env vals hr.facts.natives h2
                  simp only [Option.bind_some, Option.pure_def, OptRel]
                  refine ⟨?_, by rw [hr.priv], hr.pub, hr.groups, hpv, by cases act <;> simp [hr.ledger]⟩
                  exact (Facts.forget_holds p hr.facts (Bool.eq_false_iff.mpr hc) hin hout hn').extend p
                    (witnessChecks_holds p hrd hin) (witnessBools_holds hrd hin)
            cases act
            · simpa [hr.ledger] using key (outs.map fun _ => 0) s.private_ s.private_ s.ledger rfl
            · simp only [ite_true]
              cases Expr.evalList p s.env args with
              | none => simp [OptRel]
              | some av =>
                simp only [Option.bind_some]
                cases O.witness name av s.private_ s.ledger with
                | none => simp [OptRel]
                | some res =>
                  obtain ⟨vals, pv, lv⟩ := res
                  simpa using key vals pv pv lv rfl

/-- `witnessTyped` is optimized soundly for the executor. -/
theorem optimize_witnessTyped_exec {f f' : Facts} {guard : Expr} {name : String} {args : List Expr}
    {outs : List (Var × IrType × Option Range)} {shape : Shape} {out : List Stmt}
    (ho : (Stmt.witnessTyped guard name args outs shape).optimize f = some (out, f')) {s s' : State ω σ}
    (hr : ExecRel p f s s')
    (ht : ∀ v ∈ outs.filterMap (fun (v, ty, _) => match ty with | .wire .native => none | _ => some v),
        v ∈ f.nonNatives) :
    OptRel (ExecRel p f') (step p O s (.witnessTyped guard name args outs shape)) (steps p O out s') := by
  have hrw := Facts.rw_eval p hr.facts guard
  simp only [Stmt.optimize] at ho
  split at ho
  · cases ho
  · next hc =>
    simp only [Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    rw [steps_single]
    have hargs := encodeArgList_subst p hr.facts.known args
    simp only [step, Option.bind_eq_bind, hrw, hargs, hr.private_, hr.ledger]
    cases guard.eval p s.env with
    | none => simp [OptRel]
    | some gx =>
      simp only [Option.bind_some]
      by_cases he : outs.isEmpty
      · have : outs = [] := List.isEmpty_iff.mp he
        subst this
        have hf := Facts.forget_holds p hr.facts (Bool.eq_false_iff.mpr hc) (r := s.env)
            (r' := s'.env) (by simp) (fun _ _ => ⟨rfl, rfl⟩) hr.facts.natives
        simp only [List.isEmpty_nil, ite_true]
        split
        · cases encodeArgList p s.env args with
          | none => simp [OptRel]
          | some av =>
            simp only [Option.bind_some]
            cases O.witness name av s.private_ s.ledger with
            | none => simp [OptRel]
            | some res =>
              obtain ⟨vals, pv, lv⟩ := res
              simp only [Option.bind_some]
              split
              · simp only [Option.pure_def, OptRel]
                exact ⟨hf, hr.priv, hr.pub, hr.groups, rfl, rfl⟩
              · simp [OptRel]
        · simp only [Option.pure_def, OptRel]
          exact ⟨hf, hr.priv, hr.pub, hr.groups, hr.private_, hr.ledger⟩
      · simp only [he, Bool.false_eq_true, ite_false]
        cases asBool gx with
        | none => simp [OptRel]
        | some act =>
          simp only [Option.bind_some]
          have hsub' : ∀ v ty r, (v, ty, r) ∈ outs → (match ty with | .wire .native => none | _ => some v) = none ∨ v ∈ f.nonNatives := by
            intro v ty r hm
            cases ty with
            | wire wt => cases wt with | native => exact Or.inl rfl | _ => exact Or.inr (ht v (List.mem_filterMap.mpr ⟨_, hm, rfl⟩))
            | bytes _ => exact Or.inr (ht v (List.mem_filterMap.mpr ⟨_, hm, rfl⟩))
          cases act
          · simp only [Bool.false_eq_true, ite_false]
            have hp := readAllTyped_pair p false outs s.env s'.env []
            cases h1 : readAllTyped p false s.env outs [] with
            | none =>
              rw [h1] at hp
              cases h2 : readAllTyped p false s'.env outs [] with
              | none => simp [OptRel]
              | some b => rw [h2] at hp; simp [OptRel] at hp
            | some a =>
              rw [h1] at hp
              cases h2 : readAllTyped p false s'.env outs [] with
              | none => rw [h2] at hp; simp [OptRel] at hp
              | some b =>
                rw [h2] at hp
                obtain ⟨r, st⟩ := a
                obtain ⟨r', st'⟩ := b
                simp only [OptRel] at hp
                obtain ⟨_, hin, hout⟩ := hp
                have hn' := readAllTyped_nativesExcept outs s'.env [] hr.facts.natives hsub' h2
                simp only [Option.bind_some, Option.pure_def, OptRel]
                exact ⟨Facts.forget_holds p hr.facts (Bool.eq_false_iff.mpr hc) hin hout hn',
                  hr.priv, hr.pub, hr.groups, rfl, rfl⟩
          · simp only [ite_true]
            cases encodeArgList p s.env args with
            | none => simp [OptRel]
            | some av =>
              simp only [Option.bind_some]
              cases O.witness name av s.private_ s.ledger with
              | none => simp [OptRel]
              | some res =>
                obtain ⟨vals, pv, lv⟩ := res
                have hp := assignTyped_pair p outs s.env s'.env vals
                cases h1 : assignTyped p s.env outs vals with
                | none =>
                  rw [h1] at hp
                  cases h2 : assignTyped p s'.env outs vals with
                  | none => simp [h1, h2, OptRel]
                  | some b => rw [h2] at hp; simp [OptRel] at hp
                | some r =>
                  rw [h1] at hp
                  cases h2 : assignTyped p s'.env outs vals with
                  | none => rw [h2] at hp; simp [OptRel] at hp
                  | some r' =>
                    rw [h2] at hp
                    simp only [OptRel] at hp
                    obtain ⟨hin, hout⟩ := hp
                    have hn' := assignTyped_nativesExcept outs s'.env vals hr.facts.natives hsub' h2
                    simp only [h1, h2, Option.bind_some, Option.pure_def, OptRel]
                    exact ⟨Facts.forget_holds p hr.facts (Bool.eq_false_iff.mpr hc) hin hout hn',
                      by rw [hr.priv], hr.pub, hr.groups, rfl, rfl⟩

/-! ### Ledger statements -/

/-- The variables a ledger statement reads, set to zero, as the executor sets them. -/
theorem reads_zeros (reads : List Var) :
    (reads.map fun v => ((v, (none : Option Range)))).map (fun _ => (0 : Fr)) = reads.map fun _ => 0 := by
  simp [List.map_map, Function.comp_def]

/-- Facts that hold before a ledger statement still hold, there, once the
    reads are forgotten, provided the pass knows no value for a read variable:
    then the read variables have the same value on both sides. -/
theorem Facts.forget_holds_before {f : Facts} {env env' : Env} {reads : List Var}
    (h : f.Holds p env env') (hc : f.clash reads = false) (hk : f.knows reads = false) :
    (f.forget reads).Holds p env env' := by
  refine Facts.forget_holds p h hc ?_ (fun _ _ => ⟨rfl, rfl⟩) h.natives
  intro w hw
  have hl : f.known.lookup w = none := by
    simp only [Facts.knows, List.any_eq_false] at hk
    have := hk w hw
    cases hl : f.known.lookup w
    · rfl
    · simp [hl] at this
  have := h.known w
  rw [subst_var_of_lookup_none hl] at this
  simpa [Expr.evalVal] using this.symm

/-- `ledger` is optimized soundly for the executor: the same instructions are
    sent to the ledger, or, when its guard is the constant 0 and it was dropped,
    nothing is sent on either side. -/
theorem optimize_ledger_exec {f f' : Facts} {guard : Expr} {reads : List Var}
    {ops : List (Impact.Op Expr)} {out : List Stmt}
    (ho : (Stmt.ledger guard reads ops).optimize f = some (out, f')) {s s' : State ω σ}
    (hr : ExecRel p f s s') :
    OptRel (ExecRel p f') (step p O s (.ledger guard reads ops)) (steps p O out s') := by
  have hrw := Facts.rw_eval p hr.facts guard
  simp only [Stmt.optimize] at ho
  split at ho
  · next hskip =>
    simp only [Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    unfold ledgerSkipped at hskip
    split at hskip
    · next c hc =>
      rw [hc] at hrw
      simp only [step, ← hrw, Expr.eval_const, Option.bind_eq_bind, Option.bind_some, steps]
      by_cases he : (reads.isEmpty && ops.isEmpty) = true
      · simp only [Bool.and_eq_true] at he
        have : reads = [] := List.isEmpty_iff.mp he.1
        subst this
        simp only [List.isEmpty_nil, he.2, Bool.and_self, ite_true, OptRel, List.map_nil,
          List.nil_append]
        exact hr
      · have he' : (reads.isEmpty && ops.isEmpty) = false := by simpa using he
        simp only [List.isEmpty_map, he', Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true] at hskip
        obtain ⟨h0, htot⟩ := hskip
        obtain ⟨r, hrd, hin, hout⟩ := assign_zeros (reads.map fun v => (v, none)) s.env (by simp)
        rw [reads_vars] at hin hout
        rw [reads_zeros] at hrd
        have hf0 : Facts.Holds p { f with known := reads.map (fun v => (v, Expr.const 0)) ++ f.known }
            r s'.env := ⟨hr.facts.known.zeros p reads hin hout, hr.facts.bools, hr.facts.checked, hr.facts.natives⟩
        obtain ⟨gs, hgs, hgf⟩ := ledgerGroups_inactive p r ops (by
          intro op hop
          have := htot (op.map _) (List.mem_map_of_mem hop)
          obtain ⟨ys, hys⟩ := Expr.totalList_eval p s'.env _ _ hr.facts.bools hr.facts.natives _ this
          refine ⟨ys, ?_⟩
          simp only [opOperands] at hys
          rw [Op.encode_map _ (Facts.rw_const _), Facts.rw_evalList p hf0] at hys
          exact hys)
        simp only [he', Bool.false_eq_true, ite_false, h0, asBool_zero, Option.bind_some, hrd,
          hgs, Option.pure_def, OptRel]
        refine ⟨hf0, hr.priv, hr.pub, ?_, hr.private_, hr.ledger⟩
        simp [List.filter_append, hgf, hr.groups]
    · cases hskip
  · split at ho
    · cases ho
    · next hc =>
      split at ho
      · cases ho
      · next hk =>
        simp only [Option.some.injEq, Prod.mk.injEq] at ho
        obtain ⟨rfl, rfl⟩ := ho
        rw [steps_single]
        have hc' := Bool.eq_false_iff.mpr hc
        have hk' := Bool.eq_false_iff.mpr hk
        have hreq := request_rw p (Facts.forget_holds_before p hr.facts hc' hk') ops
        simp only [step, Option.bind_eq_bind, hrw, List.isEmpty_map, hreq, hr.ledger]
        cases guard.eval p s.env with
        | none => simp [OptRel]
        | some gx =>
          simp only [Option.bind_some]
          split
          · next he =>
            simp only [Bool.and_eq_true] at he
            have : reads = [] := List.isEmpty_iff.mp he.1
            subst this
            simp only [OptRel]
            exact ⟨Facts.forget_holds p hr.facts hc' (r := s.env) (r' := s'.env)
              (by simp) (fun w _ => ⟨rfl, rfl⟩) hr.facts.natives, hr.priv, hr.pub, hr.groups,
              hr.private_, hr.ledger⟩
          · cases asBool gx with
            | none => simp [OptRel]
            | some act =>
              simp only [Option.bind_some]
              -- Both sides assign the same values to the reads: the ledger's answer, or zeros.
              have key : ∀ (vals : List Fr) (l : σ),
                  OptRel (ExecRel p (f.forget reads))
                    ((assign s.env (reads.map fun v => (v, none)) vals).bind fun env =>
                      (ledgerGroups p env act ops).bind fun groups => pure
                        ({ s with env, ledger := l, pub := (if act then s.pub ++ vals else s.pub), groups := s.groups ++ groups }))
                    ((assign s'.env (reads.map fun v => (v, none)) vals).bind fun env =>
                      (ledgerGroups p env act (ops.map (·.map (f.forget reads).rw))).bind fun groups =>
                        pure ({ s' with env, ledger := l, pub := (if act then s'.pub ++ vals else s'.pub), groups := s'.groups ++ groups })) := by
                intro vals l
                have hp := assign_pair (reads.map fun v => (v, none)) s.env s'.env vals
                cases h1 : assign s.env (reads.map fun v => (v, none)) vals with
                | none =>
                  rw [h1] at hp
                  cases h2 : assign s'.env (reads.map fun v => (v, none)) vals with
                  | none => simp [OptRel]
                  | some b => rw [h2] at hp; simp [OptRel] at hp
                | some r =>
                  rw [h1] at hp
                  cases h2 : assign s'.env (reads.map fun v => (v, none)) vals with
                  | none => rw [h2] at hp; simp [OptRel] at hp
                  | some r' =>
                    rw [h2] at hp
                    simp only [OptRel] at hp
                    obtain ⟨hin, hout⟩ := hp
                    rw [reads_vars] at hin hout
                    have hn' := assign_nativesExcept (reads.map fun v => (v, none)) s'.env vals hr.facts.natives h2
                    have hf := Facts.forget_holds p hr.facts hc' hin hout hn'
                    simp only [Option.bind_some, ledgerGroups_rw p hf]
                    cases ledgerGroups p r act ops with
                    | none => simp [OptRel]
                    | some gs =>
                      simp only [Option.bind_some, Option.pure_def, OptRel]
                      refine ⟨hf, hr.priv, by rw [hr.pub], ?_, hr.private_, rfl⟩
                      simp [List.filter_append, hr.groups]
              cases act
              · simpa [reads_zeros] using key (reads.map fun _ => 0) s.ledger
              · simp only [ite_true]
                cases request p s.env ops with
                | none => simp [OptRel]
                | some req =>
                  simp only [Option.bind_some]
                  cases O.ledger req s.ledger with
                  | none => simp [OptRel]
                  | some res =>
                    obtain ⟨vals, l⟩ := res
                    simpa using key vals l

/-- `ledgerTyped` is optimized soundly for the executor. -/
theorem optimize_ledgerTyped_exec {f f' : Facts} {guard : Expr}
    {reads : List (Var × IrType × List Var)} {ops : List (Impact.Op Expr)} {out : List Stmt}
    (ho : (Stmt.ledgerTyped guard reads ops).optimize f = some (out, f')) {s s' : State ω σ}
    (hr : ExecRel p f s s')
    (ht : ∀ v ∈ reads.filterMap (fun (v, ty, _) => match ty with | .wire .native => none | _ => some v),
        v ∈ f.nonNatives) :
    OptRel (ExecRel p f') (step p O s (.ledgerTyped guard reads ops)) (steps p O out s') := by
  have hrw := Facts.rw_eval p hr.facts guard
  simp only [Stmt.optimize] at ho
  split at ho
  · cases ho
  · next hc =>
    have hc1 : f.clash (ledgerTypedBoundVars reads) = false :=
      Bool.eq_false_iff.mpr fun h => hc (by simp [h])
    have hk1 : f.knows (ledgerTypedBoundVars reads) = false :=
      Bool.eq_false_iff.mpr fun h => hc (by simp [h])
    simp only [Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    rw [steps_single]
    have hreq := request_rw p (Facts.forget_holds_before p hr.facts hc1 hk1) ops
    simp only [step, Option.bind_eq_bind, hrw, List.isEmpty_map, hreq, hr.ledger]
    cases guard.eval p s.env with
    | none => simp [OptRel]
    | some gx =>
      simp only [Option.bind_some]
      split
      · next he =>
        simp only [Bool.and_eq_true] at he
        have : reads = [] := List.isEmpty_iff.mp he.1
        subst this
        simp only [ledgerTypedBoundVars, OptRel]
        exact ⟨Facts.forget_holds p hr.facts hc1 (r := s.env) (r' := s'.env)
          (by simp) (fun _ _ => ⟨rfl, rfl⟩) hr.facts.natives, hr.priv, hr.pub, hr.groups,
          hr.private_, hr.ledger⟩
      · cases asBool gx with
        | none => simp [OptRel]
        | some act =>
          simp only [Option.bind_some]
          have hsub' : ∀ v ty ev, (v, ty, ev) ∈ reads → (match ty with | .wire .native => none | _ => some v) = none ∨ v ∈ f.nonNatives := by
            intro v ty ev hm
            cases ty with
            | wire wt => cases wt with | native => exact Or.inl rfl | _ => exact Or.inr (ht v (List.mem_filterMap.mpr ⟨_, hm, rfl⟩))
            | bytes _ => exact Or.inr (ht v (List.mem_filterMap.mpr ⟨_, hm, rfl⟩))
          cases act
          · simp only [Bool.false_eq_true, ite_false]
            have hp := readLedgerTyped_pair p false reads s.env s'.env []
            cases h1 : readLedgerTyped p false s.env reads [] with
            | none =>
              rw [h1] at hp
              cases h2 : readLedgerTyped p false s'.env reads [] with
              | none => simp [OptRel]
              | some b => rw [h2] at hp; simp [OptRel] at hp
            | some a =>
              rw [h1] at hp
              cases h2 : readLedgerTyped p false s'.env reads [] with
              | none => rw [h2] at hp; simp [OptRel] at hp
              | some b =>
                rw [h2] at hp
                obtain ⟨r, st⟩ := a
                obtain ⟨r', st'⟩ := b
                simp only [OptRel] at hp
                obtain ⟨_, hin, hout⟩ := hp
                have hn' := readLedgerTyped_nativesExcept reads s'.env [] hr.facts.natives hsub' h2
                have hf := Facts.forget_holds p hr.facts hc1 hin hout hn'
                simp only [Option.bind_some, ledgerGroups_rw p hf]
                cases ledgerGroups p r false ops with
                | none => simp [OptRel]
                | some gs =>
                  simp only [Option.bind_some, Option.pure_def, OptRel]
                  exact ⟨hf, hr.priv, hr.pub, by simp [List.filter_append, hr.groups], hr.private_, rfl⟩
          · simp only [ite_true]
            cases request p s.env ops with
            | none => simp [OptRel]
            | some req =>
              simp only [Option.bind_some]
              cases O.ledger req s.ledger with
              | none => simp [OptRel]
              | some res =>
                obtain ⟨vals, l⟩ := res
                have hp := assignLedgerTyped_pair p reads s.env s'.env vals
                cases h1 : assignLedgerTyped p s.env reads vals with
                | none =>
                  rw [h1] at hp
                  cases h2 : assignLedgerTyped p s'.env reads vals with
                  | none => simp [h1, h2, OptRel]
                  | some b => rw [h2] at hp; simp [OptRel] at hp
                | some r =>
                  rw [h1] at hp
                  cases h2 : assignLedgerTyped p s'.env reads vals with
                  | none => rw [h2] at hp; simp [OptRel] at hp
                  | some r' =>
                    rw [h2] at hp
                    simp only [OptRel] at hp
                    obtain ⟨hin, hout⟩ := hp
                    have hn' := assignLedgerTyped_nativesExcept reads s'.env vals hr.facts.natives hsub' h2
                    have hf := Facts.forget_holds p hr.facts hc1 hin hout hn'
                    simp only [h1, h2, Option.bind_some, ledgerGroups_rw p hf]
                    cases ledgerGroups p r true ops with
                    | none => simp [OptRel]
                    | some gs =>
                      simp only [Option.bind_some, Option.pure_def, OptRel]
                      exact ⟨hf, hr.priv, by rw [hr.pub], by simp [List.filter_append, hr.groups], hr.private_, rfl⟩

/-! ### Statement lists -/

/-- Every statement is optimized soundly for the executor. -/
theorem Stmt.optimize_exec {f f' : Facts} {stmt : Stmt} {out : List Stmt}
    (ho : stmt.optimize f = some (out, f')) {s s' : State ω σ} (hr : ExecRel p f s s')
    (ht : ∀ v ∈ stmt.typedDefs, v ∈ f.nonNatives) :
    OptRel (ExecRel p f') (step p O s stmt) (steps p O out s') := by
  cases stmt with
  | bind => exact optimize_local_exec p O rfl ho hr ht
  | assert => exact optimize_local_exec p O rfl ho hr ht
  | constrain => exact optimize_local_exec p O rfl ho hr ht
  | bindVal => exact optimize_local_exec p O rfl ho hr ht
  | constrainEq => exact optimize_local_exec p O rfl ho hr ht
  | unpack => exact optimize_local_exec p O rfl ho hr ht
  | witness => exact optimize_witness_exec p O ho hr
  | ledger => exact optimize_ledger_exec p O ho hr
  | witnessTyped => exact optimize_witnessTyped_exec p O ho hr ht
  | ledgerTyped => exact optimize_ledgerTyped_exec p O ho hr ht

/-- A list of statements is optimized soundly for the executor. -/
theorem Stmt.optimizeAll_exec : ∀ {f f' : Facts} {stmts out : List Stmt},
    Stmt.optimizeAll f stmts = some (out, f') → ∀ {s s' : State ω σ}, ExecRel p f s s' →
    (∀ st ∈ stmts, ∀ v ∈ st.typedDefs, v ∈ f.nonNatives) →
    OptRel (ExecRel p f') (steps p O stmts s) (steps p O out s')
  | f, f', [], out, ho, s, s', hr, _ => by
      simp only [Stmt.optimizeAll, Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl⟩ := ho
      exact hr
  | f, f', st :: rest, out, ho, s, s', hr, ht => by
      simp only [Stmt.optimizeAll, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at ho
      obtain ⟨⟨a, f1⟩, h1, ⟨b, f2⟩, h2, hab⟩ := ho
      simp only [Prod.mk.injEq] at hab
      obtain ⟨rfl, rfl⟩ := hab
      have hs := Stmt.optimize_exec p O h1 hr (ht st (by simp))
      simp only [steps, steps_append, Option.bind_eq_bind]
      revert hs
      cases step p O s st <;> cases steps p O a s' <;> simp only [OptRel, Option.bind_none,
        Option.bind_some, imp_self, false_implies]
      intro hs
      have hn1 := Stmt.optimize_nonNatives h1
      exact Stmt.optimizeAll_exec h2 hs fun st' hm v hv =>
        hn1 ▸ ht st' (List.mem_cons_of_mem _ hm) v hv

end Stmts

/-! ## Circuits -/

/-- Optimizing a circuit does not change what the executor does with it: run
    on the optimized circuit, it completes exactly when it would on the
    original, and leaves the same outputs, transcripts, public inputs of the
    instructions that ran, private state and ledger state. This holds for
    every witness and ledger oracle, so the oracles are asked the same
    questions (see `simplify_asks_same`). -/
theorem simplify_correct (p : Prims) (O : Oracles ω σ) (c : Circuit)
    (inputs : List Fr) (private_ : ω) (ledger : σ) :
    (run p O c.simplify inputs private_ ledger).map Result.observable
      = (run p O c inputs private_ ledger).map Result.observable := by
  unfold Circuit.simplify
  split
  · next body f ho =>
    simp only [run, Option.bind_eq_bind]
    cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
    | none => rfl
    | some env0 =>
      simp only [Option.bind_some]
      have hn0 : Env.NativesExcept env0 c.typedVars := c.bindInputs_typedVars hb
      have hr0 : ExecRel p { nonNatives := c.typedVars } ({ env := env0, private_, ledger } : State ω σ)
          { env := env0, private_, ledger } :=
        ⟨⟨fun v => by simp [Expr.subst, List.lookup, Expr.evalVal], (fun _ h => nomatch h),
          (fun _ _ h => nomatch h), hn0⟩, rfl, rfl, rfl, rfl, rfl⟩
      have hs := Stmt.optimizeAll_exec p O ho hr0 c.typedDefs_typedVars
      rw [List.toList_toArray]
      revert hs
      cases steps p O c.body.toList { env := env0, private_, ledger } <;>
        cases steps p O body { env := env0, private_, ledger } <;> simp only [OptRel, false_implies]
      · intro _; rfl
      · next t t' =>
        intro hrel
        simp only [Option.bind_some]
        rw [evalOutputs_rwOutputs p hrel.facts]
        cases evalOutputs p t.env c.outputs with
        | none => rfl
        | some outs =>
          simp [Result.observable, hrel.priv, hrel.pub, hrel.groups, hrel.private_, hrel.ledger]
  · rfl

/-! ## The questions the oracles are asked -/

/-- The oracles `O`, each also writing down, in order, every question it
    answers: the witness its name and arguments, the ledger the instructions
    it is sent. -/
def Oracles.logged (O : Oracles ω σ) :
    Oracles (ω × List (String × List Fr)) (σ × List (List (Impact.Op Fr))) where
  witness name args st l :=
    (O.witness name args st.1 l.1).map fun (vals, w, l') => (vals, (w, st.2 ++ [(name, args)]), (l', l.2))
  ledger req st :=
    (O.ledger req st.1).map fun (vals, l) => (vals, (l, st.2 ++ [req]))

/-- On the optimized circuit the executor asks the witnesses exactly the same
    questions (names and arguments), in the same order, and sends the ledger
    exactly the same instructions, in the same order, as on the original; and
    the calls complete together. -/
theorem simplify_asks_same (p : Prims) (O : Oracles ω σ) (c : Circuit)
    (inputs : List Fr) (private_ : ω) (ledger : σ) :
    (run p O.logged c.simplify inputs (private_, []) (ledger, [])).map (fun r => (r.private_.2, r.ledger.2))
      = (run p O.logged c inputs (private_, []) (ledger, [])).map (fun r => (r.private_.2, r.ledger.2)) := by
  have h := simplify_correct p O.logged c inputs (private_, []) (ledger, [])
  have h' := congrArg (Option.map fun (o : List Fr × List Fr × List Fr × List Fr × _ × _) =>
    (o.2.2.2.2.1.2, o.2.2.2.2.2.2)) h
  simpa [Option.map_map, Function.comp_def, Result.observable] using h'

end Damp.Exec
