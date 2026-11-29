/-
Soundness and ledger well-formedness of `Circuit.ledgerCompMerge`
(`Damp/Optimize/LedgerCompMerge.lean`, `Pass.SoundLedger`).
-/
import Damp.Optimize.LedgerCompMerge
import Damp.Proofs.Optimize.LedgerReuse
import Damp.Proofs.Optimize.LedgerSound
import Damp.Proofs.Optimize.Bounds

namespace Damp.IR
open Damp.Zkir (Prims Group)
open Damp.Impact Damp.Exec Damp.Ledger

namespace LedgerCompMerge

private theorem defs_after_ledger_nil (D : Defs) (g : Expr) (ops : List (Op Expr)) :
    D.after (.ledger g [] ops) = D := by
  simp [Defs.after, Stmt.binds]

private theorem bounds_stmt_ledger_nil (f : Bounds.UB) (g : Expr) (ops : List (Op Expr)) :
    (Bounds.stmt f (.ledger g [] ops)).2 = f := by
  simp [Bounds.stmt, Bounds.forget, Bounds.natives]

private theorem alignedSame_eq {a b : Aligned Expr} (h : alignedSame a b = true) : a = b := by
  rcases a with ⟨aa, av⟩; rcases b with ⟨ba, bv⟩
  simp only [alignedSame, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

private theorem samePath_eq : ∀ {a b : List (Aligned Expr)}, samePath a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [samePath, Bool.and_eq_true] at h
      rw [alignedSame_eq h.1, samePath_eq h.2]

private theorem sameExprList_eq : ∀ {a b : List Expr}, (a == b) = true → a = b := by
  intro a b h; exact eq_of_beq h

private theorem sameOp_eq : ∀ {a b : Op Expr}, sameOp a b = true → a = b
  | .lt, .lt, _ | .eq, .eq, _ | .type, .type, _ | .size, .size, _ | .and, .and, _ | .or, .or, _
  | .neg, .neg, _ | .log, .log, _ | .root, .root, _ | .pop, .pop, _ | .add, .add, _ | .sub, .sub, _
  | .member, .member, _ | .ckpt, .ckpt, _ => rfl
  | .popeq c a r, .popeq c' a' r', h => by
      simp only [sameOp, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      rfl
  | .addi e, .addi e', h | .subi e, .subi e', h => by
      simp only [sameOp, beq_iff_eq] at h; subst h; rfl
  | .push s v, .push s' v', h => by
      simp only [sameOp, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hv⟩ := h; rw [alignedSame_eq hv]
  | .pushNull s, .pushNull s', h => by simp only [sameOp, beq_iff_eq] at h; subst h; rfl
  | .rem c, .rem c', h => by simp only [sameOp, beq_iff_eq] at h; subst h; rfl
  | .dup n, .dup n', h | .swap n, .swap n', h | .branch n, .branch n', h | .jmp n, .jmp n', h
  | .concat n, .concat n', h | .concatCached n, .concatCached n', h => by
      simp only [sameOp, beq_iff_eq] at h; subst h; rfl
  | .idx c pp p, .idx c' pp' p', h => by
      simp only [sameOp, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hp⟩ := h; rw [samePath_eq hp]
  | .ins c n, .ins c' n', h => by
      simp only [sameOp, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
  | .idxStack p, .idxStack p', h => by rw [samePath_eq h]

private theorem sameOps_eq : ∀ {a b : List (Op Expr)}, sameOps a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [sameOps, Bool.and_eq_true] at h
      rw [sameOp_eq h.1, sameOps_eq h.2]

private theorem bind_pure_isSome {α β : Type} (m : Option α) (f : α → β) :
    (m.bind fun x => some (f x)).isSome = m.isSome := by
  cases m <;> rfl

private theorem evalList_append_isSome (p : Prims) (env : Env) :
    ∀ a b : List Expr,
      (Expr.evalList p env (a ++ b)).isSome =
        ((Expr.evalList p env a).isSome && (Expr.evalList p env b).isSome)
  | [], b => by simp [Expr.evalList]
  | x :: a, b => by
      simp only [List.cons_append, Expr.evalList, Option.bind_eq_bind, Option.pure_def]
      cases x.eval p env with
      | none => simp
      | some _ =>
          simp only [Option.bind_some, bind_pure_isSome, evalList_append_isSome p env a b]

private theorem evalList_cons_const_isSome (p : Prims) (env : Env) (k : Int) (es : List Expr) :
    (Expr.evalList p env (Expr.const k :: es)).isSome = (Expr.evalList p env es).isSome := by
  simp only [Expr.evalList, Expr.eval_const, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  rw [bind_pure_isSome]

private theorem evalList_consts_append_isSome (p : Prims) (env : Env) :
    ∀ (ks : List Expr) (es : List Expr),
      (∀ x ∈ ks, ∃ c, x = Expr.const c) →
      (Expr.evalList p env (ks ++ es)).isSome = (Expr.evalList p env es).isSome
  | [], es, _ => rfl
  | k :: ks, es, hk => by
      obtain ⟨c, rfl⟩ := hk k (List.mem_cons_self ..)
      simp only [List.cons_append]
      rw [evalList_cons_const_isSome, evalList_consts_append_isSome p env ks es
        (fun x hx => hk x (List.mem_cons_of_mem _ hx))]

private theorem aligned_mapM_isSome_iff_encode (p : Prims) (env : Env) (v : Aligned Expr) :
    (v.mapM (Expr.eval p env)).isSome = (Expr.evalList p env (v.encode Expr.const)).isSome := by
  rcases v with ⟨al, xs⟩
  simp only [Aligned.mapM, Aligned.encode, Option.bind_eq_bind, Option.pure_def]
  rw [bind_pure_isSome, ← evalList_eq_mapM, List.cons_append,
      evalList_cons_const_isSome, evalList_consts_append_isSome p env _ xs
        (fun x hx => by
          simp only [List.mem_map] at hx
          obtain ⟨a, _, rfl⟩ := hx; exact ⟨_, rfl⟩)]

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

private theorem op_mapM_isSome_iff_encode (p : Prims) (env : Env) (op : Op Expr) :
    (op.mapM (Expr.eval p env)).isSome = (Expr.evalList p env (op.encode Expr.const)).isSome := by
  cases op with
  | lt | eq | type | size | and | or | neg | log | root | pop | add | sub | member | ckpt
  | pushNull _ | rem _ | dup _ | swap _ | ins _ _ | branch _ | jmp _ | concat _ | concatCached _ =>
      simp [Op.mapM, Op.encode, Expr.evalList, Expr.eval_const]
  | addi e | subi e =>
      simp only [Op.mapM, Op.encode, Option.bind_eq_bind, Option.pure_def]
      rw [bind_pure_isSome, evalList_cons_const_isSome]
      simp only [Expr.evalList, Option.bind_eq_bind, Option.pure_def]
      cases e.eval p env <;> rfl
  | popeq c a rs =>
      simp only [Op.mapM, Op.encode, Option.bind_eq_bind, Option.pure_def]
      rw [bind_pure_isSome, ← evalList_eq_mapM, List.cons_append, evalList_cons_const_isSome,
          List.cons_append, evalList_cons_const_isSome,
          evalList_consts_append_isSome p env _ rs (fun x hx => by
            simp only [List.mem_map] at hx; obtain ⟨at', _, rfl⟩ := hx; exact ⟨_, rfl⟩)]
  | push s v =>
      simp only [Op.mapM, Op.encode, Option.bind_eq_bind, Option.pure_def]
      rw [bind_pure_isSome, evalList_cons_const_isSome, evalList_cons_const_isSome,
          aligned_mapM_isSome_iff_encode]
  | pushState s v =>
      simp only [Op.mapM, Op.encode, Option.bind_eq_bind, Option.pure_def]
      rw [bind_pure_isSome, evalList_cons_const_isSome, stateLit_mapM_isSome_iff]
  | idx c pp path =>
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
  | idxStack path =>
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
        cases hr : Exec.request p env ops <;> cases hg : ledgerGroups p env act ops
        · rfl
        · rw [hr, hg] at ih; cases ih
        · rw [hr, hg] at ih; cases ih
        · rfl

private theorem compMerge_step {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {D : Defs} {f : Bounds.UB} {g₁ g₂ : Expr} {ops : List (Op Expr)} {s : Exec.State ω σ}
    (hD : D.Valid p s.env) (hf : Bounds.Holds s.env f)
    (hbit : Bounds.isBit f g₁ = true) (htot : Bounds.totalB f g₁ = true)
    (hnot : D.isNot g₂ g₁ = true ∨ D.isNot g₁ g₂ = true) (hne : !ops.isEmpty = true) :
    (Exec.steps p O [.ledger (.const 1) [] ops] s).map Exec.State.obs =
      (Exec.steps p O [.ledger g₁ [] ops, .ledger g₂ [] ops] s).map Exec.State.obs := by
  have hne' : ((([] : List Var).isEmpty && ops.isEmpty) : Bool) = false := by
    cases ops <;> simp at hne ⊢
  obtain ⟨x₁, hx₁⟩ := Bounds.totalB_eval p hf g₁ htot
  have h01 := Bounds.isBit_spec p hf hbit hx₁
  have hinv : (g₁.eval p s.env = some 1 ∧ g₂.eval p s.env = some 0) ∨
      (g₁.eval p s.env = some 0 ∧ g₂.eval p s.env = some 1) := by
    rcases hnot with hn | hn
    · have he := isNot_eval hD hn
      rcases h01 with rfl | rfl
      · exact Or.inr ⟨hx₁, by simp [he, Expr.eval_select, Expr.eval_const, hx₁, asBool_zero, Fr.ofInt_one]⟩
      · exact Or.inl ⟨hx₁, by simp [he, Expr.eval_select, Expr.eval_const, hx₁, asBool_one, Fr.ofInt_zero]⟩
    · have he := isNot_eval hD hn
      simp only [Expr.eval_select, Expr.eval_const, Option.bind_eq_bind, Option.pure_def, Fr.ofInt_zero,
        Fr.ofInt_one] at he
      cases hg2 : g₂.eval p s.env with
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
  have hreq_gr : ∀ act, (Exec.request p s.env ops).isSome = (ledgerGroups p s.env act ops).isSome :=
    fun act => request_isSome_iff_ledgerGroups p s.env act ops
  have hconst1 : (Expr.const 1).eval p s.env = some 1 := by simp [Expr.eval_const, Fr.ofInt_one]
  have hb0 : asBool (0 : Fr) = some false := rfl
  have hb1 : asBool (1 : Fr) = some true := by decide
  rcases hinv with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
  · simp only [Exec.steps, Exec.step, hconst1, hg1, hne', Bool.false_eq_true, ite_false, ite_true,
      hb1, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.map_nil]
    cases hreq : Exec.request p s.env ops with
    | none => simp
    | some req =>
        simp only [Option.bind_some]
        cases ho : O.ledger req s.ledger with
        | none => simp
        | some pair =>
            try rw [ho]
            rcases pair with ⟨vals, σ'⟩
            simp only [Option.bind_some]
            cases ha : Exec.assign s.env [] vals with
            | none => simp
            | some env' =>
                have henv : env' = s.env := by
                  cases vals <;> simp [Exec.assign] at ha; subst ha; rfl
                subst henv
                simp only [Option.bind_some]
                cases hgt : ledgerGroups p s.env true ops with
                | none => simp
                | some gs1 =>
                    have hgf_some : (ledgerGroups p s.env false ops).isSome = true := by
                      rw [← hreq_gr false, hreq]; rfl
                    obtain ⟨gs2, hgf⟩ := Option.isSome_iff_exists.mp hgf_some
                    simp [hg2, hb0, Exec.assign, hgf, Exec.State.obs]
  · simp only [Exec.steps, Exec.step, hconst1, hg1, hne', Bool.false_eq_true, ite_false, ite_true,
      hb0, hb1, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.map_nil, Exec.assign]
    cases hgf : ledgerGroups p s.env false ops with
    | none =>
        have hreq_none : Exec.request p s.env ops = none := by
          rw [← Option.not_isSome_iff_eq_none, hreq_gr false, hgf]; decide
        simp [hreq_none]
    | some gs1 =>
        simp only [Option.bind_some, hg2, ite_true, hb1]
        cases hreq : Exec.request p s.env ops with
        | none => simp
        | some req =>
            simp only [Option.bind_some]
            cases ho : O.ledger req s.ledger with
            | none => simp
            | some pair =>
                try rw [ho]
                rcases pair with ⟨vals, σ'⟩
                simp only [Option.bind_some]
                cases ha : Exec.assign s.env [] vals with
                | none => simp
                | some env' =>
                    have henv : env' = s.env := by
                      cases vals <;> simp [Exec.assign] at ha; subst ha; rfl
                    subst henv
                    simp only [Option.bind_some]
                    cases hgt : ledgerGroups p s.env true ops <;> simp [Exec.State.obs]

private theorem step_stepOK {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    StepOK p Exec.State.env (Exec.step p O) where
  keeps _ _ t h u hu := Stmt.step_keeps t h u hu
  check st t ht := step_check p O st t ht
  bind st st' v _ e h := by
    simp only [Exec.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp [Env.set, Env.setVal, hx, Zkir.Value.asNative]

private theorem mergeGo_step_cases (D : Defs) (f : Bounds.UB) (s₁ s₂ : Stmt) (rest : List Stmt) :
    mergeGo D f (s₁ :: s₂ :: rest) = s₁ :: mergeGo (D.after s₁) (Bounds.stmt f s₁).2 (s₂ :: rest) ∨
      ∃ g₁ g₂ ops, s₁ = .ledger g₁ [] ops ∧ s₂ = .ledger g₂ [] ops ∧
        !ops.isEmpty = true ∧ Bounds.isBit f g₁ = true ∧ Bounds.totalB f g₁ = true ∧
        (D.isNot g₂ g₁ = true ∨ D.isNot g₁ g₂ = true) ∧
        mergeGo D f (s₁ :: s₂ :: rest) =
          .ledger (.const 1) [] ops ::
            mergeGo (D.after (.ledger (.const 1) [] ops)) (Bounds.stmt f (.ledger (.const 1) [] ops)).2 rest := by
  cases s₁ with
  | ledger g₁ rs₁ ops₁ =>
      cases rs₁ with
      | cons _ _ => exact Or.inl rfl
      | nil =>
          cases s₂ with
          | ledger g₂ rs₂ ops₂ =>
              cases rs₂ with
              | cons _ _ => exact Or.inl rfl
              | nil =>
                  have hdef : mergeGo D f (.ledger g₁ [] ops₁ :: .ledger g₂ [] ops₂ :: rest) =
                      if (sameOps ops₁ ops₂ && !ops₁.isEmpty && Bounds.isBit f g₁ &&
                          Bounds.totalB f g₁ && (D.isNot g₂ g₁ || D.isNot g₁ g₂)) = true then
                        .ledger (.const 1) [] ops₁ ::
                          mergeGo (D.after (.ledger (.const 1) [] ops₁))
                            (Bounds.stmt f (.ledger (.const 1) [] ops₁)).2 rest
                      else
                        .ledger g₁ [] ops₁ ::
                          mergeGo (D.after (.ledger g₁ [] ops₁))
                            (Bounds.stmt f (.ledger g₁ [] ops₁)).2 (.ledger g₂ [] ops₂ :: rest) := rfl
                  rw [hdef]
                  by_cases hc : (sameOps ops₁ ops₂ && !ops₁.isEmpty && Bounds.isBit f g₁ &&
                      Bounds.totalB f g₁ && (D.isNot g₂ g₁ || D.isNot g₁ g₂)) = true
                  · simp only [hc, ite_true]
                    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
                    obtain ⟨⟨⟨⟨hsame, hne⟩, hbit⟩, htot⟩, hnot⟩ := hc
                    have hops : ops₁ = ops₂ := sameOps_eq hsame
                    subst hops
                    exact Or.inr ⟨g₁, g₂, ops₁, rfl, rfl, hne, hbit, htot, hnot, rfl⟩
                  · simp only [hc, Bool.false_eq_true, ite_false]; exact Or.inl trivial
          | _ => exact Or.inl rfl
  | _ => exact Or.inl rfl

private theorem mergeGo_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (D : Defs) (f : Bounds.UB) (ss : List Stmt) (s t : Exec.State ω σ),
      s.obs = t.obs → D.Valid p s.env → Bounds.Holds s.env f →
      (Exec.steps p O (mergeGo D f ss) t).map Exec.State.obs =
        (Exec.steps p O ss s).map Exec.State.obs
  | _, _, [], s, t, hobs, _, _ => by simp [mergeGo, Exec.steps, hobs]
  | _, _, [st], s, t, hobs, _, _ => by simp [mergeGo, Exec.steps, step_obs p O hobs st]
  | D, f, s₁ :: s₂ :: rest, s, t, hobs, hD, hf => by
      rcases mergeGo_step_cases D f s₁ s₂ rest with
        hkeep | ⟨g₁, g₂, ops, rfl, rfl, hne, hbit, htot, hnot, hmerge⟩
      · rw [hkeep]
        have e := step_obs p O hobs.symm s₁
        have hstep1 : ∀ st, Exec.steps p O [s₁] st = Exec.step p O st s₁ := fun st => by
          simp [Exec.steps]
        rw [show (s₁ :: mergeGo (D.after s₁) (Bounds.stmt f s₁).2 (s₂ :: rest)) =
            [s₁] ++ mergeGo (D.after s₁) (Bounds.stmt f s₁).2 (s₂ :: rest) from rfl,
          show (s₁ :: s₂ :: rest) = [s₁] ++ (s₂ :: rest) from rfl,
          Exec.steps_append, Exec.steps_append, hstep1 t, hstep1 s]
        cases h1 : Exec.step p O t s₁ <;> cases h2 : Exec.step p O s s₁ <;>
          rw [h1, h2] at e <;> simp at e ⊢
        rename_i r1 r2
        exact mergeGo_steps p O (D.after s₁) (Bounds.stmt f s₁).2 (s₂ :: rest) r2 r1 e.symm
          (Defs.valid_after (step_stepOK p O) hD h2)
          ((Bounds.stmt_step p O hf s₁).2 r2 h2)
      · rw [hmerge]
        have hstep := compMerge_step p O hD hf hbit htot hnot hne
        have hpair : (Exec.steps p O [.ledger (.const 1) [] ops] t).map Exec.State.obs =
            (Exec.steps p O [.ledger g₁ [] ops, .ledger g₂ [] ops] s).map Exec.State.obs := by
          rw [← hstep, steps_obs p O [.ledger (.const 1) [] ops] hobs]
        rw [show (.ledger (.const 1) [] ops :: mergeGo _ _ rest) =
            [.ledger (.const 1) [] ops] ++ mergeGo _ _ rest from rfl,
          show (.ledger g₁ [] ops :: .ledger g₂ [] ops :: rest) =
            [.ledger g₁ [] ops, .ledger g₂ [] ops] ++ rest from rfl,
          Exec.steps_append, Exec.steps_append]
        cases hm : Exec.steps p O [.ledger (.const 1) [] ops] t <;>
          cases hp : Exec.steps p O [.ledger g₁ [] ops, .ledger g₂ [] ops] s <;>
          rw [hm, hp] at hpair <;> simp at hpair ⊢
        rename_i rm rp
        have henv : rp.env = s.env := by
          simp only [Exec.steps, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq] at hp
          obtain ⟨mid, h1, _, h2, rfl⟩ := hp
          funext u
          exact (Stmt.step_keeps (.ledger g₂ [] ops) h2 u (by simp [Stmt.binds])).trans
            (Stmt.step_keeps (.ledger g₁ [] ops) h1 u (by simp [Stmt.binds]))
        have hDm : Defs.Valid p (D.after (.ledger (.const 1) [] ops)) rp.env := by
          rw [defs_after_ledger_nil, henv]; exact hD
        have hfm : Bounds.Holds rp.env (Bounds.stmt f (.ledger (.const 1) [] ops)).2 := by
          rw [bounds_stmt_ledger_nil, henv]; exact hf
        exact mergeGo_steps p O _ _ rest rp rm hpair.symm hDm hfm
termination_by _ _ ss => ss.length

private theorem mergeGo_ledgerProblem : ∀ (D : Defs) (f : Bounds.UB) (ss : List Stmt),
    (∀ s ∈ ss, s.ledgerProblem = none) → ∀ s ∈ mergeGo D f ss, s.ledgerProblem = none
  | _, _, [], _ => by simp [mergeGo]
  | _, _, [st], h => by simpa [mergeGo] using h st (List.mem_cons_self ..)
  | D, f, s₁ :: s₂ :: rest, h => by
      intro t ht
      have h1 := h s₁ (List.mem_cons_self ..)
      have hrest := fun u hu => h u (List.mem_cons_of_mem _ hu)
      rcases mergeGo_step_cases D f s₁ s₂ rest with
        hkeep | ⟨g₁, g₂, ops, rfl, rfl, _, _, _, _, hmerge⟩
      · rw [hkeep] at ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact h1
        · exact mergeGo_ledgerProblem _ _ (s₂ :: rest) hrest t ht
      · rw [hmerge] at ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact h1
        · exact mergeGo_ledgerProblem _ _ rest (fun u hu => hrest u (List.mem_cons_of_mem _ hu)) t ht
termination_by _ _ ss => ss.length

end LedgerCompMerge

/-- `Circuit.ledgerCompMerge` is sound against the modelled ledger. -/
theorem Circuit.ledgerCompMerge_soundLedger : Pass.SoundLedger Circuit.ledgerCompMerge := by
  refine ⟨fun {ω} H p w _ c inputs pr σ _ => ?_⟩
  simp only [Exec.run, Circuit.ledgerCompMerge, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      have e := LedgerCompMerge.mergeGo_steps p (oracles H w) [] (Bounds.init c.inputs []) c.body.toList
        ⟨env0, [], [], [], pr, σ⟩ ⟨env0, [], [], [], pr, σ⟩ rfl (Defs.valid_nil p _)
        (Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb)
      cases h1 : Exec.steps p (oracles H w) (LedgerCompMerge.mergeGo [] (Bounds.init c.inputs []) c.body.toList)
          ⟨env0, [], [], [], pr, σ⟩ <;>
        cases h2 : Exec.steps p (oracles H w) c.body.toList ⟨env0, [], [], [], pr, σ⟩ <;>
        rw [h1, h2] at e <;> simp at e ⊢
      rename_i r1 r2
      simp only [Exec.State.obs, Prod.mk.injEq] at e
      obtain ⟨he, hp, hw, hl⟩ := e
      rw [he]
      cases evalOutputs p r2.env c.outputs <;> simp [Exec.Result.ledgerObservable, hp, hw, hl]

/-- `Circuit.ledgerCompMerge` keeps ledger statements well formed. -/
theorem Circuit.ledgerCompMerge_checkLedger (c : Circuit) (h : c.checkLedger = .ok ()) :
    c.ledgerCompMerge.checkLedger = .ok () := by
  simp only [Circuit.checkLedger, Circuit.ledgerCompMerge, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  exact LedgerCompMerge.mergeGo_ledgerProblem [] _ c.body.toList h

end Damp.IR
