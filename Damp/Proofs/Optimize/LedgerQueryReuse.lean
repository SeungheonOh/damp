/-
Soundness and ledger well-formedness of `Circuit.ledgerNormPushCell` and
`Circuit.ledgerQueryReuse` (`Damp/Optimize/LedgerQueryReuse.lean`, `Pass.SoundLedger`
and `Pass.KeepsLedger`).
-/
import Damp.Optimize.LedgerQueryReuse
import Damp.Proofs.Optimize.LedgerReuseBase
import Damp.Proofs.Optimize.LedgerCompMerge
import Damp.Proofs.Optimize.LedgerMerge
import Damp.Proofs.Ledger.OptEffects

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000

namespace Damp.IR
open Damp.Zkir (Prims Group AlignAtom)
open Damp.Impact Damp.Exec Damp.Ledger

namespace LedgerQueryReuse

/-! ## Local expression / encoding helpers -/

private theorem varsList_append : ∀ xs ys : List Expr,
    Expr.varsList (xs ++ ys) = Expr.varsList xs ++ Expr.varsList ys
  | [], _ => rfl
  | x :: xs, ys => by simp [Expr.varsList, varsList_append xs ys, List.append_assoc]

private theorem bind_pure_isSome {α β : Type} (m : Option α) (f : α → β) :
    (m.bind fun x => some (f x)).isSome = m.isSome := by
  cases m <;> rfl

private theorem evalList_append_isSome (p : Prims) (env : Env) :
    ∀ a b : List Expr,
      (Expr.evalList p env (a ++ b)).isSome =
        ((Expr.evalList p env a).isSome && (Expr.evalList p env b).isSome)
  | [], _ => by simp [Expr.evalList]
  | x :: a, b => by
      simp only [List.cons_append, Expr.evalList, Option.bind_eq_bind, Option.pure_def]
      cases x.eval p env with
      | none => simp
      | some _ => simp only [Option.bind_some, bind_pure_isSome, evalList_append_isSome p env a b]

private theorem evalList_cons_const_isSome (p : Prims) (env : Env) (k : Int) (es : List Expr) :
    (Expr.evalList p env (Expr.const k :: es)).isSome = (Expr.evalList p env es).isSome := by
  simp only [Expr.evalList, Expr.eval_const, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  rw [bind_pure_isSome]

private theorem evalList_consts_append_isSome (p : Prims) (env : Env) :
    ∀ (ks es : List Expr),
      (∀ x ∈ ks, ∃ c, x = Expr.const c) →
      (Expr.evalList p env (ks ++ es)).isSome = (Expr.evalList p env es).isSome
  | [], _, _ => rfl
  | k :: ks, es, hk => by
      obtain ⟨c, rfl⟩ := hk k (List.mem_cons_self ..)
      simp only [List.cons_append]
      rw [evalList_cons_const_isSome, evalList_consts_append_isSome p env ks es
        (fun x hx => hk x (List.mem_cons_of_mem _ hx))]

private theorem aligned_vars_encode (v : Aligned Expr) :
    Expr.varsList (v.encode Expr.const) = Expr.varsList v.vals := by
  rcases v with ⟨al, vs⟩
  simp only [Aligned.encode]
  have h2 : Expr.varsList (al.map fun a => Expr.const (atomCode a)) = [] := by
    induction al with
    | nil => rfl
    | cons _ _ ih => simp [Expr.varsList, Expr.vars, ih]
  rw [varsList_append]
  simp [Expr.varsList, Expr.vars, h2]

private theorem aligned_mapM_isSome_iff_encode (p : Prims) (env : Env) (v : Aligned Expr) :
    (Aligned.mapM (Expr.eval p env) v).isSome = (Expr.evalList p env (v.encode Expr.const)).isSome := by
  rcases v with ⟨al, xs⟩
  simp only [Aligned.mapM, Aligned.encode, Option.bind_eq_bind, Option.pure_def]
  rw [bind_pure_isSome, ← Ledger.evalList_eq_mapM, List.cons_append,
      evalList_cons_const_isSome, evalList_consts_append_isSome p env _ xs
        (fun x hx => by simp only [List.mem_map] at hx; obtain ⟨a, _, rfl⟩ := hx; exact ⟨_, rfl⟩)]

mutual
private theorem stateLit_mapM_isSome_iff (p : Prims) (env : Env) : ∀ (v : StateLit Expr),
    (StateLit.mapM (Expr.eval p env) v).isSome = (Expr.evalList p env (v.encode Expr.const)).isSome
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

private theorem path_mapM_isSome_iff (p : Prims) (env : Env) : ∀ path : List (Aligned Expr),
    (List.mapM (Aligned.mapM (Expr.eval p env)) path).isSome =
      (Expr.evalList p env (path.flatMap (·.encode Expr.const))).isSome
  | [] => rfl
  | k :: ks => by
      simp only [List.mapM_cons, List.flatMap_cons, Option.bind_eq_bind, Option.pure_def]
      rw [evalList_append_isSome, ← aligned_mapM_isSome_iff_encode p env k]
      cases Aligned.mapM (Expr.eval p env) k with
      | none => simp
      | some _ =>
          simp only [Option.bind_some, Option.isSome_some, Bool.true_and, bind_pure_isSome]
          exact path_mapM_isSome_iff p env ks

private theorem op_mapM_isSome_iff_encode (p : Prims) (env : Env) (op : Op Expr) :
    (Op.mapM (Expr.eval p env) op).isSome = (Expr.evalList p env (op.encode Expr.const)).isSome := by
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
      rw [bind_pure_isSome, ← Ledger.evalList_eq_mapM, List.cons_append, evalList_cons_const_isSome,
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
      exact path_mapM_isSome_iff p env path
  | idxStack path =>
      simp only [Op.mapM, Op.encode, Option.bind_eq_bind, Option.pure_def]
      rw [bind_pure_isSome, List.cons_append, evalList_cons_const_isSome, evalList_append_isSome,
          show (Expr.evalList p env [Expr.const (-1)]).isSome = true by simp [Expr.evalList, Expr.eval_const],
          Bool.and_true]
      exact path_mapM_isSome_iff p env path

/-! ## Part 1: `Circuit.ledgerNormPushCell` soundness & ledger preservation -/

private theorem normPushCellOp_results (op : Op Expr) :
    (normPushCellOp op).results = op.results := by
  cases op with
  | pushState s v => cases v <;> rfl
  | _ => rfl

private theorem normPushCellOp_vars (op : Op Expr) :
    Expr.varsList ((normPushCellOp op).blank.encode Expr.const) =
      Expr.varsList (op.blank.encode Expr.const) := by
  cases op with
  | pushState s v =>
      cases v with
      | cell av =>
          simp [normPushCellOp, Op.blank, Op.encode, StateLit.encode,
            Expr.varsList, Expr.vars, aligned_vars_encode]
      | _ => rfl
  | _ => rfl

private theorem normPushCellOps_allResults (ops : List (Op Expr)) :
    allResults (ops.map normPushCellOp) = allResults ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
      simp only [List.map_cons, allResults, List.flatMap_cons, normPushCellOp_results]
      exact congrArg (_ ++ ·) ih

private theorem normPushCellOps_vars (ops : List (Op Expr)) :
    (ops.map normPushCellOp).flatMap (fun op => Expr.varsList (op.blank.encode Expr.const)) =
      ops.flatMap (fun op => Expr.varsList (op.blank.encode Expr.const)) := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
      simp only [List.map_cons, List.flatMap_cons, normPushCellOp_vars]
      exact congrArg (_ ++ ·) ih

private theorem normPushCellStmt_ledgerProblem {s : Stmt} (h : s.ledgerProblem = none) :
    (normPushCellStmt s).ledgerProblem = none := by
  cases s with
  | ledger g rs ops =>
      simpa only [Stmt.ledgerProblem, normPushCellStmt, ledgerProblem,
        normPushCellOps_allResults, normPushCellOps_vars] using h
  | _ => simpa [normPushCellStmt] using h

private theorem normPushCellOp_encode_isSome (p : Prims) (env : Env) (op : Op Expr) :
    (Expr.evalList p env ((normPushCellOp op).encode Expr.const)).isSome =
      (Expr.evalList p env (op.encode Expr.const)).isSome := by
  cases op with
  | pushState s v =>
      cases v with
      | cell _ => rfl
      | _ => rfl
  | _ => rfl

private theorem ledgerGroups_normPushCell_isSome (p : Prims) (env : Env) (b : Bool) :
    ∀ ops : List (Op Expr),
      (ledgerGroups p env b (ops.map normPushCellOp)).isSome = (ledgerGroups p env b ops).isSome
  | [] => rfl
  | op :: ops => by
      simp only [List.map_cons, ledgerGroups, Option.bind_eq_bind, Option.pure_def]
      have h1 := normPushCellOp_encode_isSome p env op
      have h2 := ledgerGroups_normPushCell_isSome p env b ops
      cases hL1 : Expr.evalList p env ((normPushCellOp op).encode Expr.const) with
      | none =>
          cases hR1 : Expr.evalList p env (op.encode Expr.const) with
          | none => rfl
          | some _ => rw [hL1, hR1] at h1; simp at h1
      | some _ =>
          cases hR1 : Expr.evalList p env (op.encode Expr.const) with
          | none => rw [hL1, hR1] at h1; simp at h1
          | some _ =>
              simp only [Option.bind_some]
              cases hL2 : ledgerGroups p env b (ops.map normPushCellOp) with
              | none =>
                  cases hR2 : ledgerGroups p env b ops with
                  | none => rfl
                  | some _ => rw [hL2, hR2] at h2; simp at h2
              | some _ =>
                  cases hR2 : ledgerGroups p env b ops with
                  | none => rw [hL2, hR2] at h2; simp at h2
                  | some _ => rfl

private theorem normPushCellOp_mapM_toR (p : Prims) (env : Env) (op : Op Expr) :
    ((normPushCellOp op).mapM (Expr.eval p env)).isSome = (op.mapM (Expr.eval p env)).isSome ∧
    ((normPushCellOp op).mapM (Expr.eval p env) |>.bind fun op' => Op.toR (Exec.blank op')) =
      ((op.mapM (Expr.eval p env)).bind fun op' => Op.toR (Exec.blank op')) ∧
    ((normPushCellOp op).mapM (Expr.eval p env) |>.map fun op' => popeqAligns [Exec.blank op']) =
      ((op.mapM (Expr.eval p env)).map fun op' => popeqAligns [Exec.blank op']) := by
  cases op with
  | pushState s v =>
      cases v with
      | cell av =>
          simp only [normPushCellOp, Op.mapM, StateLit.mapM, Option.bind_eq_bind, Option.pure_def]
          cases Aligned.mapM (Expr.eval p env) av with
          | none => simp
          | some av' =>
              simp only [Option.bind_some, Option.map_some, Option.isSome_some, Exec.blank, Op.toR,
                SV.ofLit, popeqAligns, true_and, and_true]
              cases AV.ofAligned av' <;> rfl
      | _ => exact ⟨rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl⟩

private theorem popeqAligns_cons (op : Op Fr) (req : List (Op Fr)) :
    popeqAligns (op :: req) = popeqAligns [op] ++ popeqAligns req := by
  cases op <;> rfl

private theorem normPushCellOps_request_toR (p : Prims) (env : Env) :
    ∀ ops : List (Op Expr),
      ((Exec.request p env (ops.map normPushCellOp)).bind (List.mapM Op.toR)) =
        ((Exec.request p env ops).bind (List.mapM Op.toR)) ∧
      (Exec.request p env (ops.map normPushCellOp)).map popeqAligns =
        (Exec.request p env ops).map popeqAligns
  | [] => ⟨rfl, rfl⟩
  | op :: ops => by
      have ih := normPushCellOps_request_toR p env ops
      obtain ⟨h1, h2, h3⟩ := normPushCellOp_mapM_toR p env op
      simp only [List.map_cons, Exec.request, Option.bind_eq_bind, Option.pure_def]
      cases hm1 : (normPushCellOp op).mapM (Expr.eval p env) with
      | none =>
          cases hm2 : op.mapM (Expr.eval p env) with
          | none => simp
          | some _ => rw [hm1, hm2] at h1; simp at h1
      | some op1 =>
          cases hm2 : op.mapM (Expr.eval p env) with
          | none => rw [hm1, hm2] at h1; simp at h1
          | some op2 =>
              have h2' : Op.toR (Exec.blank op1) = Op.toR (Exec.blank op2) := by
                simpa [hm1, hm2] using h2
              have h3' : popeqAligns [Exec.blank op1] = popeqAligns [Exec.blank op2] := by
                simpa [hm1, hm2] using h3
              simp only [Option.bind_some]
              cases hr1 : Exec.request p env (ops.map normPushCellOp) with
              | none =>
                  cases hr2 : Exec.request p env ops with
                  | none => simp
                  | some _ => exfalso; have := ih.2; rw [hr1, hr2] at this; simp at this
              | some req1 =>
                  cases hr2 : Exec.request p env ops with
                  | none => exfalso; have := ih.2; rw [hr1, hr2] at this; simp at this
                  | some req2 =>
                      simp only [Option.bind_some, Option.map_some, List.mapM_cons,
                        Option.bind_eq_bind, Option.pure_def]
                      have hr2' : popeqAligns req1 = popeqAligns req2 := by
                        have := ih.2; rw [hr1, hr2] at this; simpa using this
                      have hpa' : popeqAligns (Exec.blank op1 :: req1) = popeqAligns (Exec.blank op2 :: req2) := by
                        rw [popeqAligns_cons (Exec.blank op1) req1, h3', hr2']
                        exact (popeqAligns_cons (Exec.blank op2) req2).symm
                      refine ⟨?_, congrArg some hpa'⟩
                      have ih1 : List.mapM Op.toR req1 = List.mapM Op.toR req2 := by
                        have := ih.1; rw [hr1, hr2] at this; exact this
                      rw [h2']
                      cases Op.toR (Exec.blank op2) with
                      | none => simp
                      | some _ => simp [ih1]

private theorem normPushCellStmt_step (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    (s : Exec.State ω LedgerState) (st : Stmt) :
    (Exec.step p (oracles H w) s (normPushCellStmt st)).map Exec.State.obs =
      (Exec.step p (oracles H w) s st).map Exec.State.obs := by
  cases st with
  | bind | assert | constrain | witness | bindVal | constrainEq | unpack | witnessTyped
  | ledgerTyped => rfl
  | ledger g rs ops =>
      simp only [normPushCellStmt]
      by_cases he : ops = []
      · subst he; simp [Exec.step]
      · have hne : (ops.map normPushCellOp).isEmpty = false := by
          cases ops with
          | nil => exact absurd rfl he
          | cons _ _ => rfl
        have hne0 : ops.isEmpty = false := by
          cases ops with
          | nil => exact absurd rfl he
          | cons _ _ => rfl
        simp only [Exec.step, Option.bind_eq_bind, Option.pure_def]
        cases g.eval p s.env with
        | none => simp
        | some gv =>
            simp only [hne, hne0, Bool.and_false, ite_false, Option.bind_some]
            cases asBool gv with
            | none => simp
            | some b =>
                cases b
                · simp only [Option.bind_some]
                  cases Exec.assign s.env (rs.map fun v => (v, none)) (rs.map fun _ => 0) with
                  | none => simp
                  | some env' =>
                      have hlg := ledgerGroups_normPushCell_isSome p env' false ops
                      cases h1 : ledgerGroups p env' false (ops.map normPushCellOp) with
                      | none =>
                          cases h2 : ledgerGroups p env' false ops with
                          | none => simp [h1, h2]
                          | some _ => rw [h1, h2] at hlg; simp at hlg
                      | some _ =>
                          cases h2 : ledgerGroups p env' false ops with
                          | none => rw [h1, h2] at hlg; simp at hlg
                          | some _ => simp [h1, h2, Exec.State.obs]
                · have hreq := normPushCellOps_request_toR p s.env ops
                  simp only [oracles]
                  cases hR1 : Exec.request p s.env (ops.map normPushCellOp) with
                  | none =>
                      cases hR2 : Exec.request p s.env ops with
                      | none => simp
                      | some _ => exfalso; have := hreq.2; rw [hR1, hR2] at this; simp at this
                  | some req1 =>
                      cases hR2 : Exec.request p s.env ops with
                      | none => exfalso; have := hreq.2; rw [hR1, hR2] at this; simp at this
                      | some req2 =>
                          have htor : List.mapM Op.toR req1 = List.mapM Op.toR req2 := by
                            have := hreq.1; rw [hR1, hR2] at this; exact this
                          have hpa : popeqAligns req1 = popeqAligns req2 := by
                            have := hreq.2; rw [hR1, hR2] at this; simpa using this
                          have hor_eq : ledgerOracle H req1 s.ledger = ledgerOracle H req2 s.ledger := by
                            simp only [ledgerOracle, htor, hpa]
                          simp only [Option.bind_some, hor_eq]
                          cases hres : ledgerOracle H req2 s.ledger with
                          | none => simp [hres]
                          | some res =>
                              simp only [Option.bind_some]
                              cases hass : Exec.assign s.env (rs.map fun v => (v, none)) res.1 with
                              | none => simp [hass]
                              | some env' =>
                                  have hlg := ledgerGroups_normPushCell_isSome p env' true ops
                                  cases h1 : ledgerGroups p env' true (ops.map normPushCellOp) with
                                  | none =>
                                      cases h2 : ledgerGroups p env' true ops with
                                      | none => simp [h1, h2]
                                      | some _ => rw [h1, h2] at hlg; simp at hlg
                                  | some _ =>
                                      cases h2 : ledgerGroups p env' true ops with
                                      | none => rw [h1, h2] at hlg; simp at hlg
                                      | some _ => simp [h1, h2, Exec.State.obs]

private theorem normPushCell_steps (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState) :
    ∀ (stmts : List Stmt) (s : Exec.State ω LedgerState),
      (Exec.steps p (oracles H w) (stmts.map normPushCellStmt) s).map Exec.State.obs =
        (Exec.steps p (oracles H w) stmts s).map Exec.State.obs
  | [], _ => rfl
  | st :: stmts, s => by
      simp only [List.map_cons, Exec.steps, Option.bind_eq_bind]
      have h1 := normPushCellStmt_step H p w s st
      cases hL : Exec.step p (oracles H w) s (normPushCellStmt st) with
      | none =>
          cases hR : Exec.step p (oracles H w) s st with
          | none => simp
          | some _ => rw [hL, hR] at h1; simp at h1
      | some s1 =>
          cases hR : Exec.step p (oracles H w) s st with
          | none => rw [hL, hR] at h1; simp at h1
          | some s2 =>
              rw [hL, hR] at h1
              simp only [Option.map_some, Option.some.injEq] at h1
              simp only [Option.bind_some]
              rw [normPushCell_steps H p w stmts s1]
              exact steps_obs p (oracles H w) stmts h1

end LedgerQueryReuse

/-- `Circuit.ledgerNormPushCell` is sound against the modelled ledger (`Pass.SoundLedger`). -/
theorem Circuit.ledgerNormPushCell_soundLedger : Pass.SoundLedger Circuit.ledgerNormPushCell := by
  refine ⟨fun {ω} H p w _ c inputs pr σ _ => ?_⟩
  simp only [Exec.run, Circuit.ledgerNormPushCell, Array.toList_map, Option.bind_eq_bind]
  cases bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      have hs := LedgerQueryReuse.normPushCell_steps H p w c.body.toList ⟨env0, [], [], [], pr, σ⟩
      cases h1 : Exec.steps p (oracles H w) (c.body.toList.map LedgerQueryReuse.normPushCellStmt)
          ⟨env0, [], [], [], pr, σ⟩ with
      | none =>
          cases h2 : Exec.steps p (oracles H w) c.body.toList ⟨env0, [], [], [], pr, σ⟩ with
          | none => simp
          | some _ => rw [h1, h2] at hs; simp at hs
      | some r1 =>
          cases h2 : Exec.steps p (oracles H w) c.body.toList ⟨env0, [], [], [], pr, σ⟩ with
          | none => rw [h1, h2] at hs; simp at hs
          | some r2 =>
              rw [h1, h2] at hs
              simp only [Option.map_some, Option.some.injEq, Exec.State.obs, Prod.mk.injEq] at hs
              obtain ⟨henv, hpriv, hprv, hled⟩ := hs
              simp only [Option.bind_some, henv]
              cases evalOutputs p r2.env c.outputs with
              | none => simp
              | some outs => simp [Exec.Result.ledgerObservable, hpriv, hprv, hled]

/-- `Circuit.ledgerNormPushCell` preserves ledger well-formedness (`Pass.KeepsLedger`). -/
theorem Circuit.ledgerNormPushCell_checkLedger : Pass.KeepsLedger Circuit.ledgerNormPushCell := fun c h => by
  rw [LedgerWF.Circuit.checkLedger_ok_iff] at h ⊢
  intro s' hs
  simp only [Circuit.ledgerNormPushCell, Array.toList_map, List.mem_map] at hs
  obtain ⟨s0, hs0, rfl⟩ := hs
  exact LedgerQueryReuse.normPushCellStmt_ledgerProblem (h s0 hs0)

namespace LedgerQueryReuse

/-! ## Part 2: `Circuit.ledgerQueryReuse` soundness & ledger preservation -/

private theorem alignedSame_eq {a b : Aligned Expr} (h : alignedSame a b = true) : a = b := by
  rcases a with ⟨aa, av⟩; rcases b with ⟨ba, bv⟩
  simp only [alignedSame, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

private theorem samePath_eq : ∀ {a b : List (Aligned Expr)}, LedgerCompMerge.samePath a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [LedgerCompMerge.samePath, Bool.and_eq_true] at h
      rw [alignedSame_eq h.1, samePath_eq h.2]
  | [], _ :: _, h => by simp [LedgerCompMerge.samePath] at h
  | _ :: _, [], h => by simp [LedgerCompMerge.samePath] at h

private theorem sameOp_eq : ∀ {a b : Op Expr}, LedgerCompMerge.sameOp a b = true → a = b
  | .lt, .lt, _ | .eq, .eq, _ | .type, .type, _ | .size, .size, _ | .and, .and, _ | .or, .or, _
  | .neg, .neg, _ | .log, .log, _ | .root, .root, _ | .pop, .pop, _ | .add, .add, _ | .sub, .sub, _
  | .member, .member, _ | .ckpt, .ckpt, _ => rfl
  | .popeq c a r, .popeq c' a' r', h => by
      simp only [LedgerCompMerge.sameOp, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl
  | .addi e, .addi e', h | .subi e, .subi e', h => by
      simp only [LedgerCompMerge.sameOp, beq_iff_eq] at h; subst h; rfl
  | .push s v, .push s' v', h => by
      simp only [LedgerCompMerge.sameOp, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hv⟩ := h; rw [alignedSame_eq hv]
  | .pushNull s, .pushNull s', h => by simp only [LedgerCompMerge.sameOp, beq_iff_eq] at h; subst h; rfl
  | .rem c, .rem c', h => by simp only [LedgerCompMerge.sameOp, beq_iff_eq] at h; subst h; rfl
  | .dup n, .dup n', h | .swap n, .swap n', h | .branch n, .branch n', h | .jmp n, .jmp n', h
  | .concat n, .concat n', h | .concatCached n, .concatCached n', h => by
      simp only [LedgerCompMerge.sameOp, beq_iff_eq] at h; subst h; rfl
  | .idx c pp p, .idx c' pp' p', h => by
      simp only [LedgerCompMerge.sameOp, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hp⟩ := h; rw [samePath_eq hp]
  | .ins c n, .ins c' n', h => by
      simp only [LedgerCompMerge.sameOp, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
  | .idxStack p, .idxStack p', h => by rw [samePath_eq h]

private theorem sameQueryOp_popeq_left {c : Bool} {al : List AlignAtom} {es : List Expr} {b : Op Expr}
    (h : sameQueryOp (.popeq c al es) b = true) :
    ∃ c' al' es', b = .popeq c' al' es' ∧ al = al' ∧ es.length = es'.length := by
  cases b with
  | popeq c' al' es' =>
      simp only [sameQueryOp, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨c', al', es', rfl, h.1, h.2⟩
  | _ => simp [sameQueryOp, LedgerCompMerge.sameOp] at h

private theorem sameQueryOp_eq_sameOp : ∀ {a b : Op Expr},
    (∀ c al es, a ≠ .popeq c al es) →
    sameQueryOp a b = LedgerCompMerge.sameOp a b := by
  intro a b ha
  cases a with
  | popeq _ _ _ => exact absurd rfl (ha _ _ _)
  | _ => cases b <;> first | exact absurd rfl (by simp) | rfl

private theorem sameQueryOp_blank : ∀ {a b : Op Expr},
    sameQueryOp a b = true →
    (∃ c₁ c₂ al es₁ es₂, a = .popeq c₁ al es₁ ∧ b = .popeq c₂ al es₂ ∧ es₁.length = es₂.length) ∨
    a = b := by
  intro a b h
  cases a with
  | popeq c1 al1 es1 =>
      obtain ⟨c2, al2, es2, rfl, rfl, hl⟩ := sameQueryOp_popeq_left h
      exact Or.inl ⟨c1, c2, al1, es1, es2, rfl, rfl, hl⟩
  | _ =>
      rw [sameQueryOp_eq_sameOp (fun _ _ _ hd => by cases hd)] at h
      exact Or.inr (sameOp_eq h)

private theorem sameQueryOp_results {a b : Op Expr} (h : sameQueryOp a b = true) :
    a.results.length = b.results.length := by
  rcases sameQueryOp_blank h with ⟨_, _, _, _, _, rfl, rfl, hl⟩ | rfl
  · exact hl
  · rfl

private theorem sameQueryOps_allResults : ∀ {a b : List (Op Expr)},
    sameQueryOps a b = true → (allResults a).length = (allResults b).length
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [sameQueryOps, Bool.and_eq_true] at h
      have ih := sameQueryOps_allResults h.2
      simp only [allResults] at ih ⊢
      simp only [List.flatMap_cons, List.length_append]
      rw [sameQueryOp_results h.1, ih]
  | [], _ :: _, h => by simp [sameQueryOps] at h
  | _ :: _, [], h => by simp [sameQueryOps] at h

private theorem sameQueryOp_blank_encode_isSome (p : Prims) (env : Env) {a b : Op Expr}
    (h : sameQueryOp a b = true) :
    (Expr.evalList p env (a.blank.encode Expr.const)).isSome =
      (Expr.evalList p env (b.blank.encode Expr.const)).isSome := by
  rcases sameQueryOp_blank h with ⟨c1, c2, al, es1, es2, rfl, rfl, _⟩ | rfl
  · simp only [Op.blank, Op.encode]
    rw [List.cons_append, evalList_cons_const_isSome, List.cons_append, evalList_cons_const_isSome,
        evalList_consts_append_isSome p env _ [] (fun x hx => by
          simp only [List.mem_map] at hx; obtain ⟨a, _, rfl⟩ := hx; exact ⟨_, rfl⟩)]
    rw [List.cons_append, evalList_cons_const_isSome, List.cons_append, evalList_cons_const_isSome,
        evalList_consts_append_isSome p env _ [] (fun x hx => by
          simp only [List.mem_map] at hx; obtain ⟨a, _, rfl⟩ := hx; exact ⟨_, rfl⟩)]
  · rfl

private theorem sameQueryOp_mem_blank_isSome (p : Prims) (env : Env) :
    ∀ {ops₁ ops₂ : List (Op Expr)},
      sameQueryOps ops₁ ops₂ = true →
      (∀ op ∈ ops₁, (Expr.evalList p env (op.blank.encode Expr.const)).isSome = true) →
      ∀ op ∈ ops₂, (Expr.evalList p env (op.blank.encode Expr.const)).isSome = true
  | [], [], _, _, op, hmem => by simp at hmem
  | a :: xs, b :: ys, hs, hall, op, hmem => by
      simp only [sameQueryOps, Bool.and_eq_true] at hs
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · rw [← sameQueryOp_blank_encode_isSome p env hs.1]
        exact hall a (List.mem_cons_self ..)
      · exact sameQueryOp_mem_blank_isSome p env hs.2
          (fun x hx => hall x (List.mem_cons_of_mem _ hx)) op hmem'
  | [], _ :: _, hs, _, _, _ => by simp [sameQueryOps] at hs
  | _ :: _, [], hs, _, _, _ => by simp [sameQueryOps] at hs

/-! ### VM read-only property (`runR_roQuery`) -/

private def KeyGe2 (e : Entry) : Prop :=
  e.key = none ∨ ∃ n p, e.key = some (n, p) ∧ 2 ≤ n

private theorem keyGe2_push (e : Entry) (k : AV) (h : KeyGe2 e) :
    KeyGe2 { val := SV.null, strong := false, key := e.key.push k } := by
  rcases h with he | ⟨n, p, he, hn⟩
  · left; simp [he, CKey.push]
  · right; exact ⟨n, p ++ [k], by simp [he, CKey.push], hn⟩

private theorem idxOne_step {cache : Cache} {curr : Entry} {k : AV} {cached : Bool}
    {cache' : Cache} {curr' : Entry}
    (hkey : KeyGe2 curr) (h : idxOne cache curr k cached = some (cache', curr')) :
    KeyGe2 curr' := by
  simp only [idxOne, Option.bind_eq_bind] at h
  split at h
  · simp at h
  · cases hcv : curr.val with
    | array es =>
        simp only [hcv, Option.bind_eq_bind, Option.pure_def] at h
        cases hk : k.toU8 with
        | none => simp [hk] at h
        | some i =>
            simp only [hk, Option.bind_some] at h
            cases he : es[i]? with
            | none => simp [he] at h
            | some _ => simp only [he, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; exact keyGe2_push curr k hkey
    | map m =>
        simp only [hcv, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h; exact keyGe2_push curr k hkey
    | bmt hh leaves =>
        simp only [hcv, Option.bind_eq_bind, Option.pure_def] at h
        cases hk : k.toU64 with
        | none => simp [hk] at h
        | some i =>
            simp only [hk, Option.bind_some] at h
            split at h
            · simp at h
            · simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h; exact keyGe2_push curr k hkey
    | _ => simp [hcv] at h

private def idxRun (cached : Bool) : List Entry → Cache → Entry → Option (Cache × Entry)
  | [], c, curr => some (c, curr)
  | k :: ks, c, curr => do
      let av ← k.val.asCell
      let (c', curr') ← idxOne c curr av cached
      idxRun cached ks c' curr'

private theorem idxWalk_false_eq_idxRun (cached : Bool) :
    ∀ (keys : List Entry) (s : VmState) (curr : Entry),
      idxWalk cached false keys s curr =
        (idxRun cached keys s.cache curr).map fun (c', e) =>
          { s with stack := e :: s.stack, cache := c' }
  | [], _, _ => rfl
  | k :: ks, s, curr => by
      simp only [idxWalk, idxRun, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind]
      cases hk : k.val.asCell with
      | none => simp [hk]
      | some av =>
          simp only [hk, Option.bind_some]
          cases hi : idxOne s.cache curr av cached with
          | none => simp [hi]
          | some pr =>
              simp only [hi, Option.bind_some]
              exact idxWalk_false_eq_idxRun cached ks { s with cache := pr.1 } pr.2

private theorem idxRun_key (cached : Bool) :
    ∀ (keys : List Entry) (c : Cache) (curr : Entry) (c' : Cache) (e : Entry),
      idxRun cached keys c curr = some (c', e) → KeyGe2 curr → KeyGe2 e
  | [], _, curr, _, _, h, hk => by
      simp only [idxRun, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h; exact hk
  | k :: ks, c, curr, c', e, h, hk => by
      simp only [idxRun, Option.bind_eq_bind] at h
      cases hk1 : k.val.asCell with
      | none => simp [hk1] at h
      | some av =>
          simp only [hk1, Option.bind_some] at h
          cases hi : idxOne c curr av cached with
          | none => simp [hi] at h
          | some pr =>
              simp only [hi, Option.bind_some] at h
              exact idxRun_key cached ks pr.1 pr.2 c' e h (idxOne_step hk hi)

private def ropSame : ROp → ROp → Prop
  | .popeq _, .popeq _ => True
  | a, b => a = b

private theorem ropSame_refl (r : ROp) : ropSame r r := by
  cases r <;> simp [ropSame]

private inductive RopListEq : List ROp → List ROp → Prop
  | nil : RopListEq [] []
  | cons {a b : ROp} {xs ys : List ROp} : ropSame a b → RopListEq xs ys → RopListEq (a :: xs) (b :: ys)

private theorem ropListEq_refl : ∀ xs : List ROp, RopListEq xs xs
  | [] => .nil
  | x :: xs => .cons (ropSame_refl x) (ropListEq_refl xs)

private theorem ropListEq_len : ∀ {xs ys : List ROp}, RopListEq xs ys → xs.length = ys.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg Nat.succ (ropListEq_len h)

private theorem ropListEq_get : ∀ {xs ys : List ROp}, RopListEq xs ys →
    ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), ropSame xs[i] ys[i]
  | _, _, .cons hp _, 0, _, _ => hp
  | _, _, .cons _ h, i + 1, h1, h2 => ropListEq_get h i (by simpa using h1) (by simpa using h2)

private theorem roOpEffect_match :
    ∀ {op : Op Expr} {req : Nat} {delta : Int},
      roOpEffect op = some (req, delta) →
      ∀ (p : Prims) (env : Env) (opF : Op Fr) (rop : ROp),
        op.mapM (Expr.eval p env) = some opF →
        Op.toR opF = some rop →
        match op, rop with
        | .dup n, .dup m => n = m ∧ req = n ∧ delta = 1
        | .swap n, .swap m => n = m ∧ req = n + 2 ∧ delta = 0
        | .idx c false _path, .idx c' false ks =>
            c = c' ∧ req = 1 ∧ delta = 0 ∧ (ks.filter fun | .stack => true | _ => false).length = 0
        | .push _ _, .push _ _ | .pushNull _, .push _ .null => req = 0 ∧ delta = 1
        | .pop, .pop | .popeq _ _ _, .popeq _ => req = 1 ∧ delta = -1
        | .type, .type | .size, .size | .neg, .neg | .root, .root
        | .addi _, .addi _ | .subi _, .subi _ => req = 1 ∧ delta = 0
        | .lt, .lt | .eq, .eq | .and, .and | .or, .or | .add, .add | .sub, .sub
        | .member, .member | .concat _, .concat false _ | .concatCached _, .concat true _ =>
            req = 2 ∧ delta = -1
        | _, _ => False := by
  intro op req delta h p env opF rop hm hr
  cases op with
  | dup n =>
      simp [roOpEffect] at h; obtain ⟨rfl, rfl⟩ := h
      cases hm; cases hr; simp
  | swap n =>
      simp [roOpEffect] at h; obtain ⟨rfl, rfl⟩ := h
      cases hm; cases hr; simp
  | idx c pp path =>
      cases pp
      · simp [roOpEffect] at h; obtain ⟨rfl, rfl⟩ := h
        simp only [Op.mapM, Option.bind_eq_bind, Option.pure_def] at hm
        cases hpm : List.mapM (Aligned.mapM (Expr.eval p env)) path with
        | none => simp [hpm] at hm
        | some path' =>
            simp only [hpm, Option.bind_some, Option.some.injEq] at hm
            subst hm
            simp only [Op.toR, Option.bind_eq_bind, Option.pure_def] at hr
            cases hav : List.mapM AV.ofAligned path' with
            | none => simp [hav] at hr
            | some avs =>
                simp only [hav, Option.bind_some, Option.some.injEq] at hr
                subst hr
                refine ⟨rfl, rfl, rfl, ?_⟩
                simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_map]
                rintro _ ⟨_, _, rfl⟩; simp
      · simp [roOpEffect] at h
  | push s v =>
      simp [roOpEffect] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [Op.mapM, Option.bind_eq_bind, Option.pure_def] at hm
      cases hvm : Aligned.mapM (Expr.eval p env) v with
      | none => simp [hvm] at hm
      | some v' =>
          simp only [hvm, Option.bind_some, Option.some.injEq] at hm
          subst hm
          simp only [Op.toR, Option.bind_eq_bind, Option.pure_def] at hr
          cases hav : AV.ofAligned v' with
          | none => simp [hav] at hr
          | some av => simp only [hav, Option.bind_some, Option.some.injEq] at hr; subst hr; exact ⟨rfl, rfl⟩
  | pushNull s =>
      simp [roOpEffect] at h; obtain ⟨rfl, rfl⟩ := h
      cases hm; cases hr; exact ⟨rfl, rfl⟩
  | pop =>
      simp [roOpEffect] at h; obtain ⟨rfl, rfl⟩ := h
      cases hm; cases hr; exact ⟨rfl, rfl⟩
  | popeq c al rs =>
      simp [roOpEffect] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [Op.mapM, Option.bind_eq_bind, Option.pure_def] at hm
      cases hrs : List.mapM (Expr.eval p env) rs with
      | none => simp [hrs] at hm
      | some _ => simp only [hrs, Option.bind_some, Option.some.injEq] at hm; subst hm; cases hr; exact ⟨rfl, rfl⟩
  | type | size | neg | root =>
      simp [roOpEffect] at h; obtain ⟨rfl, rfl⟩ := h
      cases hm; cases hr; exact ⟨rfl, rfl⟩
  | addi e | subi e =>
      simp [roOpEffect] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [Op.mapM, Option.bind_eq_bind, Option.pure_def] at hm
      cases he : e.eval p env with
      | none => simp [he] at hm
      | some x =>
          simp only [he, Option.bind_some, Option.some.injEq] at hm; subst hm
          simp only [Op.toR, Option.bind_eq_bind, Option.pure_def] at hr
          cases hi : immOf x with
          | none => simp [hi] at hr
          | some _ => simp only [hi, Option.bind_some, Option.some.injEq] at hr; subst hr; exact ⟨rfl, rfl⟩
  | lt | eq | and | or | add | sub | member | concat _ | concatCached _ =>
      simp [roOpEffect] at h; obtain ⟨rfl, rfl⟩ := h
      cases hm; cases hr; exact ⟨rfl, rfl⟩
  | ins | rem | log | ckpt | pushState | branch | jmp | idxStack =>
      simp [roOpEffect] at h

private theorem exec_roOp_unary {H : Hooks} (rop₁ rop₂ : ROp)
    (hreq_eq : rop₁.stackReq = 1) (heq : rop₁ = rop₂) {d req : Nat} {delta : Int}
    (hreq1 : req = 1) (hdel0 : delta = 0) (hle : req ≤ d)
    (stepFn : Entry → Option AV)
    (hdef : ∀ s : VmState, rop₁.stackReq ≤ s.stack.length →
      ROp.exec H s rop₁ = (do let (e, s') ← s.pop; let v ← stepFn e; pure (s'.pushNew (.cell v), 0)))
    {q₁ q₂ : LedgerState} {top : List Entry} (htop_len : top.length = d) (htop_key : ∀ e ∈ top, KeyGe2 e)
    {c : Cache} {reads : List AV} :
    let s₁ : VmState := ⟨top ++ initStack q₁, c, reads, []⟩
    let s₂ : VmState := ⟨top ++ initStack q₂, c, reads, []⟩
    (∃ s₁', ROp.exec H s₁ rop₁ = some (s₁', 0) ∧
      ∃ top' c' reads', top'.length = ((d : Int) + delta).toNat ∧ (∀ e ∈ top', KeyGe2 e) ∧
        s₁' = ⟨top' ++ initStack q₁, c', reads', []⟩ ∧
        ROp.exec H s₂ rop₂ = some (⟨top' ++ initStack q₂, c', reads', []⟩, 0)) ∨
    (ROp.exec H s₁ rop₁ = none ∧ ROp.exec H s₂ rop₂ = none) := by
  subst heq hreq1 hdel0
  cases top with
  | nil => simp at htop_len; omega
  | cons e top' =>
      have hr1 : rop₁.stackReq ≤ (e :: top' ++ initStack q₁).length := by simp [hreq_eq, initStack]
      have hr2 : rop₁.stackReq ≤ (e :: top' ++ initStack q₂).length := by simp [hreq_eq, initStack]
      dsimp only
      rw [hdef _ hr1, hdef _ hr2]
      simp only [List.cons_append, VmState.pop, Option.bind_some, Option.pure_def]
      cases hv : stepFn e with
      | none => right; simp [hv]
      | some v =>
          left
          refine ⟨⟨{ val := .cell v, strong := true, key := none } :: top' ++ initStack q₁, c, reads, []⟩,
            by simp [hv, VmState.pushNew, VmState.push],
            { val := .cell v, strong := true, key := none } :: top', c, reads,
            by simpa using htop_len, ?_, rfl, by simp [hv, VmState.pushNew, VmState.push]⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl rfl
          · exact htop_key x (List.mem_cons_of_mem _ hx)

private theorem exec_roOp_binary {H : Hooks} (rop₁ rop₂ : ROp)
    (hreq_eq : rop₁.stackReq = 2) (heq : rop₁ = rop₂) {d req : Nat} {delta : Int}
    (hreq2 : req = 2) (hdel1 : delta = -1) (hle : req ≤ d)
    (stepFn : Entry → Entry → Option AV)
    (hdef : ∀ s : VmState, rop₁.stackReq ≤ s.stack.length →
      ROp.exec H s rop₁ = (do let (a, s1) ← s.pop; let (b, s2) ← s1.pop; let v ← stepFn a b; pure (s2.pushNew (.cell v), 0)))
    {q₁ q₂ : LedgerState} {top : List Entry} (htop_len : top.length = d) (htop_key : ∀ e ∈ top, KeyGe2 e)
    {c : Cache} {reads : List AV} :
    let s₁ : VmState := ⟨top ++ initStack q₁, c, reads, []⟩
    let s₂ : VmState := ⟨top ++ initStack q₂, c, reads, []⟩
    (∃ s₁', ROp.exec H s₁ rop₁ = some (s₁', 0) ∧
      ∃ top' c' reads', top'.length = ((d : Int) + delta).toNat ∧ (∀ e ∈ top', KeyGe2 e) ∧
        s₁' = ⟨top' ++ initStack q₁, c', reads', []⟩ ∧
        ROp.exec H s₂ rop₂ = some (⟨top' ++ initStack q₂, c', reads', []⟩, 0)) ∨
    (ROp.exec H s₁ rop₁ = none ∧ ROp.exec H s₂ rop₂ = none) := by
  subst heq hreq2 hdel1
  cases top with
  | nil => simp at htop_len; omega
  | cons a top1 =>
      cases top1 with
      | nil => simp at htop_len; omega
      | cons b top' =>
          have hr1 : rop₁.stackReq ≤ (a :: b :: top' ++ initStack q₁).length := by simp [hreq_eq, initStack]
          have hr2 : rop₁.stackReq ≤ (a :: b :: top' ++ initStack q₂).length := by simp [hreq_eq, initStack]
          dsimp only
          rw [hdef _ hr1, hdef _ hr2]
          simp only [List.cons_append, VmState.pop, Option.bind_some, Option.pure_def]
          cases hv : stepFn a b with
          | none => right; simp [hv]
          | some v =>
              left
              have hd_len : d = top'.length + 2 := by simpa using htop_len.symm
              refine ⟨⟨{ val := .cell v, strong := true, key := none } :: top' ++ initStack q₁, c, reads, []⟩,
                by simp [hv, VmState.pushNew, VmState.push],
                { val := .cell v, strong := true, key := none } :: top', c, reads,
                ?_, ?_, rfl, by simp [hv, VmState.pushNew, VmState.push]⟩
              · subst hd_len
                rw [show ((top'.length + 2 : Nat) : Int) + -1 = ((top'.length + 1 : Nat) : Int) by omega]
                rfl
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact Or.inl rfl
                · exact htop_key x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

private theorem ropSame_eq_of_not_popeq {r₁ r₂ : ROp} (hs : ropSame r₁ r₂)
    (hn : ∀ c, r₁ ≠ .popeq c) : r₁ = r₂ := by
  cases r₁ with
  | popeq c => exact absurd rfl (hn c)
  | _ => cases r₂ <;> simp [ropSame] at hs <;> simp [hs]

private theorem set_append_left' {α : Type} :
    ∀ (xs ys : List α) (i : Nat) (v : α), i < xs.length →
      (xs ++ ys).set i v = xs.set i v ++ ys
  | _ :: xs, ys, 0, _, _ => rfl
  | x :: xs, ys, i + 1, v, h => by
      simp only [List.cons_append, List.set_cons_succ, List.cons.injEq, true_and]
      exact set_append_left' xs ys i v (by simpa using h)

private theorem mem_of_mem_set' {α : Type} :
    ∀ {xs : List α} {i : Nat} {v x : α}, x ∈ xs.set i v → x = v ∨ x ∈ xs
  | [], _, _, _, h => by simp at h
  | _ :: xs, 0, _, x, h => by
      simp only [List.set_cons_zero, List.mem_cons] at h
      rcases h with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ h')
  | y :: xs, i + 1, v, x, h => by
      simp only [List.set_cons_succ, List.mem_cons] at h
      rcases h with rfl | h'
      · exact Or.inr (List.mem_cons_self ..)
      · rcases mem_of_mem_set' h' with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hx)

private theorem foldl_refine_values (ks : List AV) (pre : List Entry) :
    ((ks.map Key.value).foldl (fun (acc : List Entry × List Entry) k =>
      match k with
      | .stack => match acc.2 with | e :: rest => (acc.1 ++ [e], rest) | [] => (acc.1, [])
      | .value v => (acc.1 ++ [{ val := .cell v, strong := false, key := none }], acc.2)) (pre, [])).1 =
    pre ++ ks.map (fun v => { val := .cell v, strong := false, key := none }) := by
  induction ks generalizing pre with
  | nil => simp
  | cons k ks ih => simp [ih]

private theorem exec_roOp_step {H : Hooks} {op : Op Expr} {p : Prims} {env : Env}
    {opF₁ : Op Fr} {rop₁ rop₂ : ROp} {d req : Nat} {delta : Int}
    (heff : roOpEffect op = some (req, delta))
    (hm1 : op.mapM (Expr.eval p env) = some opF₁)
    (hr1 : Op.toR opF₁ = some rop₁)
    (hsame : ropSame rop₁ rop₂)
    (hreq : req ≤ d) (hnonneg : 0 ≤ (d : Int) + delta)
    {q₁ q₂ : LedgerState} (hq : q₁.state = q₂.state)
    {top : List Entry} (htop_len : top.length = d) (htop_key : ∀ e ∈ top, KeyGe2 e)
    {c : Cache} {reads : List AV} :
    let s₁ : VmState := ⟨top ++ initStack q₁, c, reads, []⟩
    let s₂ : VmState := ⟨top ++ initStack q₂, c, reads, []⟩
    (∃ s₁', ROp.exec H s₁ rop₁ = some (s₁', 0) ∧
      ∃ top' c' reads', top'.length = ((d : Int) + delta).toNat ∧ (∀ e ∈ top', KeyGe2 e) ∧
        s₁' = ⟨top' ++ initStack q₁, c', reads', []⟩ ∧
        ROp.exec H s₂ rop₂ = some (⟨top' ++ initStack q₂, c', reads', []⟩, 0)) ∨
    (ROp.exec H s₁ rop₁ = none ∧ ROp.exec H s₂ rop₂ = none) := by
  intro s₁ s₂
  have hns := roOpEffect_match heff p env opF₁ rop₁ hm1 hr1
  cases op with
  | dup k =>
      cases rop₁ with
      | dup m =>
          simp at hns
          obtain ⟨hkm, hreq_eq, hdel_eq⟩ := hns
          subst hkm
          rw [hreq_eq] at hreq
          subst hdel_eq
          obtain rfl := ropSame_eq_of_not_popeq hsame (fun c h => by cases h)
          have hget : (top ++ initStack q₁)[k]? = (top ++ initStack q₂)[k]? ∧
              ∃ e, (top ++ initStack q₁)[k]? = some e ∧ KeyGe2 e := by
            by_cases hlt : k < top.length
            · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
              cases hg : top[k]? with
              | none => exact absurd (List.getElem?_eq_none_iff.mp hg) (Nat.not_le_of_lt hlt)
              | some e => exact ⟨rfl, e, rfl, htop_key e (List.mem_of_getElem? hg)⟩
            · have hnd : k = top.length := by omega
              subst hnd
              simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, initStack, hq]
              exact ⟨rfl, ⟨q₂.state, true, some (2, [])⟩, rfl, Or.inr ⟨2, [], rfl, Nat.le_refl 2⟩⟩
          obtain ⟨hgeq, e, he, hke⟩ := hget
          have hex1 : k + 1 ≤ top.length + (initStack q₁).length := by simp [initStack, htop_len]; omega
          have hex2 : k + 1 ≤ top.length + (initStack q₂).length := by simp [initStack, htop_len]; omega
          left
          refine ⟨⟨e :: top ++ initStack q₁, c, reads, []⟩, ?_, e :: top, c, reads,
            by rw [List.length_cons, htop_len]; omega, ?_, rfl, ?_⟩
          · simp [ROp.exec, ROp.stackReq, hex1, he, VmState.push, s₁]
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hke
            · exact htop_key x hx
          · simp [ROp.exec, ROp.stackReq, hex2, ← hgeq, he, VmState.push, s₂]
      | _ => simp at hns
  | swap k =>
      cases rop₁ with
      | swap m =>
          simp at hns
          obtain ⟨hkm, rfl, rfl⟩ := hns
          subst hkm
          obtain rfl := ropSame_eq_of_not_popeq hsame (fun c h => by cases h)
          cases top with
          | nil => simp at htop_len; omega
          | cons e0 rest =>
              have hn1 : k + 1 < (e0 :: rest).length := by omega
              have hrest : k < rest.length := by simpa using hn1
              cases hen : rest[k]? with
              | none => exact absurd (List.getElem?_eq_none_iff.mp hen) (Nat.not_le_of_lt hrest)
              | some en =>
                  have hnq1 : (e0 :: rest ++ initStack q₁)[k + 1]? = some en := by
                    rw [List.getElem?_append_left (by simp; omega)]; simpa using hen
                  have hnq2 : (e0 :: rest ++ initStack q₂)[k + 1]? = some en := by
                    rw [List.getElem?_append_left (by simp; omega)]; simpa using hen
                  let top' := ((e0 :: rest).set 0 en).set (k + 1) e0
                  have hset1 : ((e0 :: rest ++ initStack q₁).set 0 en).set (k + 1) e0 = top' ++ initStack q₁ := by
                    simp only [top', List.set_cons_zero, List.set_cons_succ, List.cons_append]
                    rw [set_append_left' rest (initStack q₁) k e0 hrest]
                  have hset2 : ((e0 :: rest ++ initStack q₂).set 0 en).set (k + 1) e0 = top' ++ initStack q₂ := by
                    simp only [top', List.set_cons_zero, List.set_cons_succ, List.cons_append]
                    rw [set_append_left' rest (initStack q₂) k e0 hrest]
                  left
                  refine ⟨⟨top' ++ initStack q₁, c, reads, []⟩, ?_, top', c, reads, by simp [top', ← htop_len], ?_, rfl, ?_⟩
                  · have h0q1 : (e0 :: rest ++ initStack q₁)[0]? = some e0 := by simp
                    simp only [ROp.exec, ROp.stackReq,
                      show ¬ (e0 :: rest ++ initStack q₁).length < k + 2 by simp [initStack]; omega,
                      ite_false, Option.bind_eq_bind, Option.pure_def, Option.bind_some, s₁]
                    rw [h0q1, hnq1]
                    simp only [Option.bind_some, hset1]
                  · intro x hx
                    simp only [top', List.set_cons_zero, List.set_cons_succ, List.mem_cons] at hx
                    rcases hx with hxe | hx
                    · rw [hxe]; exact htop_key en (List.mem_cons_of_mem e0 (List.mem_of_getElem? hen))
                    · rcases mem_of_mem_set' hx with hxe | hxr
                      · rw [hxe]; exact htop_key e0 (List.mem_cons_self ..)
                      · exact htop_key x (List.mem_cons_of_mem e0 hxr)
                  · have h0q2 : (e0 :: rest ++ initStack q₂)[0]? = some e0 := by simp
                    simp only [ROp.exec, ROp.stackReq,
                      show ¬ (e0 :: rest ++ initStack q₂).length < k + 2 by simp [initStack]; omega,
                      ite_false, Option.bind_eq_bind, Option.pure_def, Option.bind_some, s₂]
                    rw [h0q2, hnq2]
                    simp only [Option.bind_some, hset2]
      | _ => simp at hns
  | idx c0 pp path =>
      cases pp
      · cases rop₁ with
        | idx c' pp' ks' =>
            cases pp'
            · simp at hns
              rcases hns with ⟨rfl, rfl, rfl, _⟩
              obtain rfl := ropSame_eq_of_not_popeq hsame (fun c h => by cases h)
              simp only [Op.mapM, Option.bind_eq_bind, Option.pure_def] at hm1
              cases hpm : List.mapM (Aligned.mapM (Expr.eval p env)) path with
              | none => simp [hpm] at hm1
              | some path' =>
                  simp only [hpm, Option.bind_some, Option.some.injEq] at hm1; subst hm1
                  simp only [Op.toR, Option.bind_eq_bind, Option.pure_def] at hr1
                  cases hav : List.mapM AV.ofAligned path' with
                  | none => simp [hav] at hr1
                  | some avs =>
                      simp only [hav, Option.bind_some, Option.some.injEq] at hr1
                      cases hr1
                      cases top with
                      | nil => simp at htop_len; omega
                      | cons curr top' =>
                          have hnstack : (List.filter (fun | Key.stack => true | _ => false)
                              (avs.map Key.value)).length = 0 := by
                            simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_map]
                            rintro _ ⟨_, _, rfl⟩; simp
                          have hsr : (ROp.idx c0 false (avs.map Key.value)).stackReq = 1 := by
                            simp [ROp.stackReq, hnstack]
                          have hexec (q : LedgerState) :
                              ROp.exec H ⟨curr :: top' ++ initStack q, c, reads, []⟩ (ROp.idx c0 false (avs.map Key.value)) =
                                (idxRun c0 (avs.map fun v => { val := .cell v, strong := false, key := none }) c curr).map
                                  (fun (c', e) => (⟨e :: top' ++ initStack q, c', reads, []⟩, 0)) := by
                            have hflt (f : Key → Bool) (hf : ∀ v, f (.value v) = false) :
                                (avs.map Key.value).filter f = [] := by
                              rw [List.filter_eq_nil_iff]
                              intro k hk; simp only [List.mem_map] at hk; obtain ⟨v, _, rfl⟩ := hk; simp [hf v]
                            have hfld (g : List Entry × List Entry → Key → List Entry × List Entry)
                                (hg : ∀ acc v, g acc (.value v) = (acc.1 ++ [{ val := .cell v, strong := false, key := none }], acc.2)) :
                                ∀ (ks : List AV) (pre : List Entry), (List.foldl g (pre, []) (ks.map Key.value)).1 =
                                  pre ++ ks.map (fun v => { val := .cell v, strong := false, key := none }) := by
                              intro ks; induction ks with
                              | nil => intro pre; simp
                              | cons k ks ih => intro pre; simp [hg, ih]
                            have hex : ¬ (curr :: top' ++ initStack q).length < 1 := by simp [initStack]
                            dsimp only [ROp.exec]
                            rw [hsr]
                            simp only [hex, ite_false]
                            rw [hflt _ (fun _ => rfl)]
                            simp only [List.length_nil, List.take_zero, List.drop_zero,
                              Option.bind_eq_bind, Option.pure_def, Option.bind_some, List.cons_append,
                              VmState.pop]
                            rw [hfld _ (fun _ _ => rfl) avs [], idxWalk_false_eq_idxRun]
                            simp only [List.nil_append]
                            cases idxRun c0 (avs.map fun v => { val := .cell v, strong := false, key := none }) c curr <;> rfl
                          have hexec1 := hexec q₁
                          have hexec2 := hexec q₂
                          dsimp only [s₁, s₂]
                          rw [hexec1, hexec2]
                          cases hir : idxRun c0 (avs.map fun v => { val := .cell v, strong := false, key := none }) c curr with
                          | none => right; simp
                          | some pr =>
                              left
                              have hke := idxRun_key c0 _ c curr pr.1 pr.2 hir (htop_key curr (List.mem_cons_self ..))
                              refine ⟨⟨pr.2 :: top' ++ initStack q₁, pr.1, reads, []⟩, by simp,
                                pr.2 :: top', pr.1, reads, ?_, ?_, rfl, by simp⟩
                              · simp [← htop_len]
                              · intro x hx
                                rcases List.mem_cons.mp hx with rfl | hx
                                · exact hke
                                · exact htop_key x (List.mem_cons_of_mem _ hx)
            · simp at hns
        | _ => simp at hns
      · cases rop₁ <;> simp at hns
  | push s v =>
      cases rop₁ <;> simp at hns
      rcases hns with ⟨rfl, rfl⟩
      obtain rfl := ropSame_eq_of_not_popeq hsame (fun c h => by cases h)
      rename_i storage sv
      left
      refine ⟨⟨{ val := sv, strong := storage, key := none } :: top ++ initStack q₁, c, reads, []⟩,
        by simp [ROp.exec, ROp.stackReq, VmState.push, s₁],
        { val := sv, strong := storage, key := none } :: top, c, reads,
        by simp [htop_len], ?_, rfl,
        by simp [ROp.exec, ROp.stackReq, VmState.push, s₂]⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl rfl
      · exact htop_key x hx
  | pushNull s =>
      cases rop₁ <;> simp at hns
      rename_i storage sv
      cases sv <;> simp at hns
      rcases hns with ⟨rfl, rfl⟩
      obtain rfl := ropSame_eq_of_not_popeq hsame (fun c h => by cases h)
      left
      refine ⟨⟨{ val := .null, strong := storage, key := none } :: top ++ initStack q₁, c, reads, []⟩,
        by simp [ROp.exec, ROp.stackReq, VmState.push, s₁],
        { val := .null, strong := storage, key := none } :: top, c, reads,
        by simp [htop_len], ?_, rfl,
        by simp [ROp.exec, ROp.stackReq, VmState.push, s₂]⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl rfl
      · exact htop_key x hx
  | pop =>
      cases rop₁ <;> simp at hns
      rcases hns with ⟨rfl, rfl⟩
      obtain rfl := ropSame_eq_of_not_popeq hsame (fun c h => by cases h)
      cases top with
      | nil => simp at htop_len; omega
      | cons e top' =>
          left
          refine ⟨_, ?_, top', c, reads, by simp at htop_len; omega,
            fun x hx => htop_key x (List.mem_cons_of_mem _ hx), rfl, ?_⟩
          · simp [ROp.exec, ROp.stackReq, VmState.pop, show ¬ (e :: top' ++ initStack q₁).length < 1 by simp [initStack], s₁]
          · simp [ROp.exec, ROp.stackReq, VmState.pop, show ¬ (e :: top' ++ initStack q₂).length < 1 by simp [initStack], s₂]
  | popeq cp al es =>
      cases rop₁ <;> simp at hns
      rcases hns with ⟨rfl, rfl⟩
      cases rop₂ with
      | popeq cp2 =>
          cases top with
          | nil => simp at htop_len; omega
          | cons e top' =>
              simp only [ROp.exec, ROp.stackReq, Option.bind_eq_bind, Option.pure_def, s₁, s₂,
                List.cons_append, show ¬ (e :: top' ++ initStack q₁).length < 1 by simp [initStack],
                show ¬ (e :: top' ++ initStack q₂).length < 1 by simp [initStack], ite_false,
                VmState.popCell, VmState.pop, Option.bind_some]
              cases e.val.asCell with
              | none => right; simp
              | some v =>
                  left
                  exact ⟨_, rfl, top', c, reads ++ [v], by simp at htop_len; omega,
                    fun x hx => htop_key x (List.mem_cons_of_mem _ hx), rfl, rfl⟩
      | _ => simp [ropSame] at hsame
  | type =>
      cases rop₁ <;> simp at hns
      exact exec_roOp_unary .type rop₂ rfl
        (ropSame_eq_of_not_popeq hsame (fun c h => by cases h)) hns.1 hns.2 hreq
        (fun e => (typeTag e.val).map AV.ofU8) (fun s hs => by
          simp only [ROp.exec, ROp.stackReq, show ¬ s.stack.length < 1 from Nat.not_lt.mpr hs, ite_false, Option.bind_eq_bind, Option.pure_def]
          cases hs' : s.pop with | none => simp | some p0 => simp only [Option.bind_some]; cases typeTag p0.1.val <;> simp)
        htop_len htop_key
  | size =>
      cases rop₁ <;> simp at hns
      exact exec_roOp_unary .size rop₂ rfl
        (ropSame_eq_of_not_popeq hsame (fun c h => by cases h)) hns.1 hns.2 hreq
        (fun e => (match e.val with | .map m => some m.length | .bmt h _ => some h | .array es => some es.length | _ => none).map AV.ofU64)
        (fun s hs => by
          simp only [ROp.exec, ROp.stackReq, show ¬ s.stack.length < 1 from Nat.not_lt.mpr hs, ite_false, Option.bind_eq_bind, Option.pure_def]
          cases hs' : s.pop with | none => simp | some p0 => simp only [Option.bind_some]; cases p0.1.val <;> simp)
        htop_len htop_key
  | neg =>
      cases rop₁ <;> simp at hns
      exact exec_roOp_unary .neg rop₂ rfl
        (ropSame_eq_of_not_popeq hsame (fun c h => by cases h)) hns.1 hns.2 hreq
        (fun e => do let a ← e.val.asCell >>= AV.toBool; pure (AV.ofBool !a))
        (fun s hs => by
          simp only [ROp.exec, ROp.stackReq, show ¬ s.stack.length < 1 from Nat.not_lt.mpr hs, ite_false, VmState.popBool, VmState.popCell,
            Option.bind_eq_bind, Option.pure_def]
          cases hs' : s.pop with | none => simp [hs'] | some p0 =>
          simp only [hs', Option.bind_some]; cases hc0 : p0.1.val.asCell with | none => simp [hc0] | some c0 =>
          simp only [hc0, Option.bind_some]; cases hb0 : c0.toBool <;> simp [hb0])
        htop_len htop_key
  | root =>
      cases rop₁ <;> simp at hns
      exact exec_roOp_unary .root rop₂ rfl
        (ropSame_eq_of_not_popeq hsame (fun c h => by cases h)) hns.1 hns.2 hreq
        (fun e => match e.val with | .bmt h leaves => H.root h leaves | _ => none)
        (fun s hs => by
          simp only [ROp.exec, ROp.stackReq, show ¬ s.stack.length < 1 from Nat.not_lt.mpr hs, ite_false, Option.bind_eq_bind, Option.pure_def]
          cases hs' : s.pop with | none => simp [hs'] | some p0 =>
          simp only [hs', Option.bind_some]; cases p0.1.val with | bmt hh lvs => cases H.root hh lvs <;> simp | _ => simp)
        htop_len htop_key
  | addi _ =>
      cases rop₁ <;> simp at hns
      rename_i imm
      exact exec_roOp_unary (.addi imm) rop₂ rfl
        (ropSame_eq_of_not_popeq hsame (fun c h => by cases h)) hns.1 hns.2 hreq
        (fun e => do let a ← e.val.asCell >>= AV.toU64; if a + imm < 2 ^ 64 then some (AV.ofU64 (a + imm)) else none)
        (fun s hs => by
          simp only [ROp.exec, ROp.stackReq, show ¬ s.stack.length < 1 from Nat.not_lt.mpr hs, ite_false, VmState.popU64, VmState.popCell,
            Option.bind_eq_bind, Option.pure_def]
          cases hs' : s.pop with | none => simp [hs'] | some p0 =>
          simp only [hs', Option.bind_some]; cases hc0 : p0.1.val.asCell with | none => simp [hc0] | some c0 =>
          simp only [hc0, Option.bind_some]; cases ha0 : c0.toU64 with | none => simp [ha0] | some a =>
          simp only [ha0, Option.bind_some]; split <;> simp)
        htop_len htop_key
  | subi _ =>
      cases rop₁ <;> simp at hns
      rename_i imm
      exact exec_roOp_unary (.subi imm) rop₂ rfl
        (ropSame_eq_of_not_popeq hsame (fun c h => by cases h)) hns.1 hns.2 hreq
        (fun e => do let a ← e.val.asCell >>= AV.toU64; if imm ≤ a then some (AV.ofU64 (a - imm)) else none)
        (fun s hs => by
          simp only [ROp.exec, ROp.stackReq, show ¬ s.stack.length < 1 from Nat.not_lt.mpr hs, ite_false, VmState.popU64, VmState.popCell,
            Option.bind_eq_bind, Option.pure_def]
          cases hs' : s.pop with | none => simp [hs'] | some p0 =>
          simp only [hs', Option.bind_some]; cases hc0 : p0.1.val.asCell with | none => simp [hc0] | some c0 =>
          simp only [hc0, Option.bind_some]; cases ha0 : c0.toU64 with | none => simp [ha0] | some a =>
          simp only [ha0, Option.bind_some]; split <;> simp)
        htop_len htop_key
  | lt =>
      cases rop₁ <;> simp at hns
      exact exec_roOp_binary .lt rop₂ rfl
        (ropSame_eq_of_not_popeq hsame (fun c h => by cases h)) hns.1 hns.2 hreq
        (fun ea eb => do let b ← ea.val.asCell >>= AV.toU64; let a ← eb.val.asCell >>= AV.toU64; pure (AV.ofBool (decide (a < b))))
        (fun s hs => by
          simp only [ROp.exec, ROp.stackReq, show ¬ s.stack.length < 2 from Nat.not_lt.mpr hs, ite_false, VmState.popU64, VmState.popCell,
            Option.bind_eq_bind, Option.pure_def, Option.bind_some]
          cases hp1 : s.pop with
          | none => simp [hp1]
          | some p1 =>
              simp only [hp1, Option.bind_some]
              cases hc1 : p1.1.val.asCell with
              | none => simp [hc1]
              | some c1 =>
                  simp only [hc1, Option.bind_some]
                  cases hu1 : c1.toU64 with
                  | none => simp [hu1]
                  | some _ =>
                      simp only [hu1, Option.bind_some]
                      cases hp2 : p1.2.pop with
                      | none => simp [hp2]
                      | some p2 =>
                          simp only [hp2, Option.bind_some]
                          cases hc2 : p2.1.val.asCell with
                          | none => simp [hc2]
                          | some c2 =>
                              simp only [hc2, Option.bind_some]
                              cases hu2 : c2.toU64 <;> simp [hu2])
        htop_len htop_key
  | eq =>
      cases rop₁ <;> simp at hns
      exact exec_roOp_binary .eq rop₂ rfl
        (ropSame_eq_of_not_popeq hsame (fun c h => by cases h)) hns.1 hns.2 hreq
        (fun ea eb => do
          let a ← ea.val.asCell; let b ← eb.val.asCell
          let r ← match decide (a.size ≤ 64), decide (b.size ≤ 64) with
            | false, false => none | true, true => some (decide (a = b)) | _, _ => some false
          pure (AV.ofBool r))
        (fun s hs => by
          simp only [ROp.exec, ROp.stackReq, show ¬ s.stack.length < 2 from Nat.not_lt.mpr hs, ite_false, VmState.popCell,
            Option.bind_eq_bind, Option.pure_def, Option.bind_some]
          cases hp1 : s.pop with
          | none => simp [hp1]
          | some p1 =>
              simp only [hp1, Option.bind_some]
              cases hc1 : p1.1.val.asCell with
              | none => simp [hc1]
              | some a =>
                  simp only [hc1, Option.bind_some]
                  cases hp2 : p1.2.pop with
                  | none => simp [hp2]
                  | some p2 =>
                      simp only [hp2, Option.bind_some]
                      cases hc2 : p2.1.val.asCell with
                      | none => simp [hc2]
                      | some b =>
                          simp only [hc2, Option.bind_some]
                          by_cases ha : a.size ≤ 64 <;> by_cases hb : b.size ≤ 64 <;> simp [ha, hb])
        htop_len htop_key
  | and =>
      cases rop₁ <;> simp at hns
      exact exec_roOp_binary .and rop₂ rfl
        (ropSame_eq_of_not_popeq hsame (fun c h => by cases h)) hns.1 hns.2 hreq
        (fun ea eb => do let a ← ea.val.asCell >>= AV.toBool; let b ← eb.val.asCell >>= AV.toBool; pure (AV.ofBool (a && b)))
        (fun s hs => by
          simp only [ROp.exec, ROp.stackReq, show ¬ s.stack.length < 2 from Nat.not_lt.mpr hs, ite_false, VmState.popBool, VmState.popCell,
            Option.bind_eq_bind, Option.pure_def, Option.bind_some]
          cases hp1 : s.pop with
          | none => simp [hp1]
          | some p1 =>
              simp only [hp1, Option.bind_some]
              cases hc1 : p1.1.val.asCell with
              | none => simp [hc1]
              | some c1 =>
                  simp only [hc1, Option.bind_some]
                  cases hu1 : c1.toBool with
                  | none => simp [hu1]
                  | some _ =>
                      simp only [hu1, Option.bind_some]
                      cases hp2 : p1.2.pop with
                      | none => simp [hp2]
                      | some p2 =>
                          simp only [hp2, Option.bind_some]
                          cases hc2 : p2.1.val.asCell with
                          | none => simp [hc2]
                          | some c2 =>
                              simp only [hc2, Option.bind_some]
                              cases hu2 : c2.toBool <;> simp [hu2])
        htop_len htop_key
  | or =>
      cases rop₁ <;> simp at hns
      exact exec_roOp_binary .or rop₂ rfl
        (ropSame_eq_of_not_popeq hsame (fun c h => by cases h)) hns.1 hns.2 hreq
        (fun ea eb => do let a ← ea.val.asCell >>= AV.toBool; let b ← eb.val.asCell >>= AV.toBool; pure (AV.ofBool (a || b)))
        (fun s hs => by
          simp only [ROp.exec, ROp.stackReq, show ¬ s.stack.length < 2 from Nat.not_lt.mpr hs, ite_false, VmState.popBool, VmState.popCell,
            Option.bind_eq_bind, Option.pure_def, Option.bind_some]
          cases hp1 : s.pop with
          | none => simp [hp1]
          | some p1 =>
              simp only [hp1, Option.bind_some]
              cases hc1 : p1.1.val.asCell with
              | none => simp [hc1]
              | some c1 =>
                  simp only [hc1, Option.bind_some]
                  cases hu1 : c1.toBool with
                  | none => simp [hu1]
                  | some _ =>
                      simp only [hu1, Option.bind_some]
                      cases hp2 : p1.2.pop with
                      | none => simp [hp2]
                      | some p2 =>
                          simp only [hp2, Option.bind_some]
                          cases hc2 : p2.1.val.asCell with
                          | none => simp [hc2]
                          | some c2 =>
                              simp only [hc2, Option.bind_some]
                              cases hu2 : c2.toBool <;> simp [hu2])
        htop_len htop_key
  | add =>
      cases rop₁ <;> simp at hns
      exact exec_roOp_binary .add rop₂ rfl
        (ropSame_eq_of_not_popeq hsame (fun c h => by cases h)) hns.1 hns.2 hreq
        (fun ea eb => do let a ← ea.val.asCell >>= AV.toU64; let b ← eb.val.asCell >>= AV.toU64; if a + b < 2 ^ 64 then some (AV.ofU64 (a + b)) else none)
        (fun s hs => by
          simp only [ROp.exec, ROp.stackReq, show ¬ s.stack.length < 2 from Nat.not_lt.mpr hs, ite_false, VmState.popU64, VmState.popCell,
            Option.bind_eq_bind, Option.pure_def, Option.bind_some]
          cases hp1 : s.pop with
          | none => simp [hp1]
          | some p1 =>
              simp only [hp1, Option.bind_some]
              cases hc1 : p1.1.val.asCell with
              | none => simp [hc1]
              | some c1 =>
                  simp only [hc1, Option.bind_some]
                  cases hu1 : c1.toU64 with
                  | none => simp [hu1]
                  | some _ =>
                      simp only [hu1, Option.bind_some]
                      cases hp2 : p1.2.pop with
                      | none => simp [hp2]
                      | some p2 =>
                          simp only [hp2, Option.bind_some]
                          cases hc2 : p2.1.val.asCell with
                          | none => simp [hc2]
                          | some c2 =>
                              simp only [hc2, Option.bind_some]
                              cases hu2 : c2.toU64 with
                              | none => simp [hu2]
                              | some _ => simp only [hu2, Option.bind_some]; split <;> simp)
        htop_len htop_key
  | sub =>
      cases rop₁ <;> simp at hns
      exact exec_roOp_binary .sub rop₂ rfl
        (ropSame_eq_of_not_popeq hsame (fun c h => by cases h)) hns.1 hns.2 hreq
        (fun ea eb => do let a ← ea.val.asCell >>= AV.toU64; let b ← eb.val.asCell >>= AV.toU64; if a ≤ b then some (AV.ofU64 (b - a)) else none)
        (fun s hs => by
          simp only [ROp.exec, ROp.stackReq, show ¬ s.stack.length < 2 from Nat.not_lt.mpr hs, ite_false, VmState.popU64, VmState.popCell,
            Option.bind_eq_bind, Option.pure_def, Option.bind_some]
          cases hp1 : s.pop with
          | none => simp [hp1]
          | some p1 =>
              simp only [hp1, Option.bind_some]
              cases hc1 : p1.1.val.asCell with
              | none => simp [hc1]
              | some c1 =>
                  simp only [hc1, Option.bind_some]
                  cases hu1 : c1.toU64 with
                  | none => simp [hu1]
                  | some _ =>
                      simp only [hu1, Option.bind_some]
                      cases hp2 : p1.2.pop with
                      | none => simp [hp2]
                      | some p2 =>
                          simp only [hp2, Option.bind_some]
                          cases hc2 : p2.1.val.asCell with
                          | none => simp [hc2]
                          | some c2 =>
                              simp only [hc2, Option.bind_some]
                              cases hu2 : c2.toU64 with
                              | none => simp [hu2]
                              | some _ => simp only [hu2, Option.bind_some]; split <;> simp)
        htop_len htop_key
  | member =>
      cases rop₁ <;> simp at hns
      exact exec_roOp_binary .member rop₂ rfl
        (ropSame_eq_of_not_popeq hsame (fun c h => by cases h)) hns.1 hns.2 hreq
        (fun ek ee => do
          let k ← ek.val.asCell
          let r ← (match ee.val with | .map m => some (assocGet k m).isSome | _ => none)
          pure (AV.ofBool r))
        (fun s hs => by
          simp only [ROp.exec, ROp.stackReq, show ¬ s.stack.length < 2 from Nat.not_lt.mpr hs, ite_false, VmState.popCell,
            Option.bind_eq_bind, Option.pure_def, Option.bind_some]
          cases hp1 : s.pop with
          | none => simp [hp1]
          | some p1 =>
              simp only [hp1, Option.bind_some]
              cases hc1 : p1.1.val.asCell with
              | none => simp [hc1]
              | some _ =>
                  simp only [hc1, Option.bind_some]
                  cases hp2 : p1.2.pop with
                  | none => simp [hp2]
                  | some p2 => simp only [hp2, Option.bind_some]; cases p2.1.val <;> simp)
        htop_len htop_key
  | concat n =>
      cases rop₁ <;> simp at hns
      rename_i cc nn
      cases cc
      · exact exec_roOp_binary (.concat false nn) rop₂ rfl
          (ropSame_eq_of_not_popeq hsame (fun c h => by cases h)) hns.1 hns.2 hreq
          (fun ea eb => do
            if nn > cellBound then none
            let a ← ea.val.asCell; let b ← eb.val.asCell
            if a.size + b.size ≤ nn then some ⟨b.align ++ a.align, b.atoms ++ a.atoms⟩ else none)
          (fun s hs => by
            simp only [ROp.exec, ROp.stackReq, show ¬ s.stack.length < 2 from Nat.not_lt.mpr hs, ite_false, VmState.popCell,
              Option.bind_eq_bind, Option.pure_def, Option.bind_some]
            by_cases hn : nn > cellBound
            · simp [hn]
            · simp only [hn, ite_false]
              cases hp1 : s.pop with
              | none => simp [hp1]
              | some p1 =>
                  simp only [hp1, Option.bind_some]
                  cases hc1 : p1.1.val.asCell with
                  | none => simp [hc1]
                  | some a =>
                      simp only [hc1, Option.bind_some]
                      cases hp2 : p1.2.pop with
                      | none => simp [hp2]
                      | some p2 =>
                          simp only [hp2, Option.bind_some]
                          cases hc2 : p2.1.val.asCell with
                          | none => simp [hc2]
                          | some b =>
                              simp only [hc2, Option.bind_some]; by_cases hsz : a.size + b.size ≤ nn <;> simp [hsz])
          htop_len htop_key
      · simp at hns
  | concatCached n =>
      cases rop₁ <;> simp at hns
      rename_i cc nn
      cases cc
      · simp at hns
      · exact exec_roOp_binary (.concat true nn) rop₂ rfl
          (ropSame_eq_of_not_popeq hsame (fun c h => by cases h)) hns.1 hns.2 hreq
          (fun ea eb => do
            if nn > cellBound then none
            let a ← ea.val.asCell; let b ← eb.val.asCell
            if a.size + b.size ≤ nn then some ⟨b.align ++ a.align, b.atoms ++ a.atoms⟩ else none)
          (fun s hs => by
            simp only [ROp.exec, ROp.stackReq, show ¬ s.stack.length < 2 from Nat.not_lt.mpr hs, ite_false, VmState.popCell,
              Option.bind_eq_bind, Option.pure_def, Option.bind_some]
            by_cases hn : nn > cellBound
            · simp [hn]
            · simp only [hn, ite_false]
              cases hp1 : s.pop with
              | none => simp [hp1]
              | some p1 =>
                  simp only [hp1, Option.bind_some]
                  cases hc1 : p1.1.val.asCell with
                  | none => simp [hc1]
                  | some a =>
                      simp only [hc1, Option.bind_some]
                      cases hp2 : p1.2.pop with
                      | none => simp [hp2]
                      | some p2 =>
                          simp only [hp2, Option.bind_some]
                          cases hc2 : p2.1.val.asCell with
                          | none => simp [hc2]
                          | some b =>
                              simp only [hc2, Option.bind_some]; by_cases hsz : a.size + b.size ≤ nn <;> simp [hsz])
          htop_len htop_key
  | ins | rem | log | ckpt | pushState | branch | jmp | idxStack =>
      simp [roOpEffect] at heff

private theorem validOpsFrom_get {len : Nat} {ds : List (Option Nat)} :
    ∀ (base : Nat) (ops : List (Op Expr)),
      validOpsFrom len ds base ops = true →
      ∀ i, (hi : i < ops.length) → validOpAt len ds (base + i) ops[i] = true
  | base, op :: ops, hv, 0, _ => by
      simp only [validOpsFrom, Bool.and_eq_true] at hv; simpa using hv.1
  | base, op :: ops, hv, i + 1, hi => by
      simp only [validOpsFrom, Bool.and_eq_true] at hv
      have := validOpsFrom_get (base + 1) ops hv.2 i (by simpa using hi)
      rwa [show base + 1 + i = base + (i + 1) by omega] at this

private theorem request_eval_for_toR (p : Prims) (env : Env) :
    ∀ {ops : List (Op Expr)} {req : List (Op Fr)} {rops : List ROp},
      Exec.request p env ops = some req →
      List.mapM Op.toR req = some rops →
      ops.length = req.length ∧
      req.length = rops.length ∧
      ∀ (i : Nat) (hi : i < ops.length),
        ∃ opF, ops[i].mapM (Expr.eval p env) = some opF ∧
          ∀ hr : i < rops.length, Op.toR (Exec.blank opF) = some rops[i]
  | [], [], [], _, _ => ⟨rfl, rfl, fun i hi => by simp at hi⟩
  | op :: ops, r :: req, rop :: rops, hreq, htor => by
      simp only [Exec.request, Option.bind_eq_bind, Option.pure_def] at hreq
      cases hm : op.mapM (Expr.eval p env) with
      | none => simp [hm] at hreq
      | some opF =>
          simp only [hm, Option.bind_some] at hreq
          cases hr : Exec.request p env ops with
          | none => simp [hr] at hreq
          | some req' =>
              simp only [hr, Option.bind_some, Option.some.injEq, List.cons.injEq] at hreq
              obtain ⟨rfl, rfl⟩ := hreq
              simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at htor
              cases h1 : Op.toR (Exec.blank opF) with
              | none => simp [h1] at htor
              | some rop0 =>
                  simp only [h1, Option.bind_some] at htor
                  cases h2 : List.mapM Op.toR req' with
                  | none => simp [h2] at htor
                  | some rops' =>
                      simp only [h2, Option.bind_some, Option.some.injEq, List.cons.injEq] at htor
                      obtain ⟨rfl, rfl⟩ := htor
                      obtain ⟨hl1, hl2, hget⟩ := request_eval_for_toR p env hr h2
                      refine ⟨by simp [hl1], by simp [hl2], fun i hi => ?_⟩
                      cases i with
                      | zero => exact ⟨opF, hm, fun _ => h1⟩
                      | succ j =>
                          obtain ⟨opFj, hmj, hrj⟩ := hget j (by simpa using hi)
                          exact ⟨opFj, hmj, fun hrb => hrj (by simpa using hrb)⟩
  | a :: xs, [], _, hreq, _ => by
      simp only [Exec.request, Option.bind_eq_bind, Option.pure_def] at hreq
      cases hm : a.mapM (Expr.eval p env) with
      | none => simp [hm] at hreq
      | some _ =>
          simp only [hm, Option.bind_some] at hreq
          cases hr : Exec.request p env xs <;> simp [hr] at hreq
  | [], _ :: _, _, hreq, _ => by simp [Exec.request] at hreq
  | _, [], _ :: _, _, htor => by simp at htor
  | _, r :: rq, [], _, htor => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at htor
      cases ht : Op.toR r with
      | none => simp [ht] at htor
      | some _ =>
          simp only [ht, Option.bind_some] at htor
          cases hr : List.mapM Op.toR rq <;> simp [hr] at htor

private theorem ropSame_of_sameQueryOps (p : Prims) (env : Env) :
    ∀ {ops₁ ops₂ : List (Op Expr)} {req₁ req₂ : List (Op Fr)} {rops₁ rops₂ : List ROp},
      sameQueryOps ops₁ ops₂ = true →
      Exec.request p env ops₁ = some req₁ →
      Exec.request p env ops₂ = some req₂ →
      List.mapM Op.toR req₁ = some rops₁ →
      List.mapM Op.toR req₂ = some rops₂ →
      RopListEq rops₁ rops₂
  | [], [], [], [], [], [], _, _, _, _, _ => .nil
  | a :: xs, b :: ys, r₁ :: rq₁, r₂ :: rq₂, rp₁ :: rs₁, rp₂ :: rs₂, hs, hq1, hq2, ht1, ht2 => by
      simp only [sameQueryOps, Bool.and_eq_true] at hs
      simp only [Exec.request, Option.bind_eq_bind, Option.pure_def] at hq1 hq2
      cases hm1 : a.mapM (Expr.eval p env) with
      | none => simp [hm1] at hq1
      | some aF =>
          simp only [hm1, Option.bind_some] at hq1
          cases hqq1 : Exec.request p env xs with
          | none => simp [hqq1] at hq1
          | some req1' =>
              simp only [hqq1, Option.bind_some, Option.some.injEq, List.cons.injEq] at hq1
              obtain ⟨rfl, rfl⟩ := hq1
              cases hm2 : b.mapM (Expr.eval p env) with
              | none => simp [hm2] at hq2
              | some bF =>
                  simp only [hm2, Option.bind_some] at hq2
                  cases hqq2 : Exec.request p env ys with
                  | none => simp [hqq2] at hq2
                  | some req2' =>
                      simp only [hqq2, Option.bind_some, Option.some.injEq, List.cons.injEq] at hq2
                      obtain ⟨rfl, rfl⟩ := hq2
                      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at ht1 ht2
                      cases htt1 : Op.toR (Exec.blank aF) with
                      | none => simp [htt1] at ht1
                      | some _ =>
                          simp only [htt1, Option.bind_some] at ht1
                          cases hrr1 : List.mapM Op.toR req1' with
                          | none => simp [hrr1] at ht1
                          | some _ =>
                              simp only [hrr1, Option.bind_some, Option.some.injEq, List.cons.injEq] at ht1
                              obtain ⟨rfl, rfl⟩ := ht1
                              cases htt2 : Op.toR (Exec.blank bF) with
                              | none => simp [htt2] at ht2
                              | some _ =>
                                  simp only [htt2, Option.bind_some] at ht2
                                  cases hrr2 : List.mapM Op.toR req2' with
                                  | none => simp [hrr2] at ht2
                                  | some _ =>
                                      simp only [hrr2, Option.bind_some, Option.some.injEq, List.cons.injEq] at ht2
                                      obtain ⟨rfl, rfl⟩ := ht2
                                      refine .cons ?_ (ropSame_of_sameQueryOps p env hs.2 hqq1 hqq2 hrr1 hrr2)
                                      rcases sameQueryOp_blank hs.1 with ⟨c1, c2, al, es1, es2, rfl, rfl, _⟩ | rfl
                                      · simp only [Op.mapM, Option.bind_eq_bind, Option.pure_def] at hm1 hm2
                                        cases hes1 : List.mapM (Expr.eval p env) es1 with
                                        | none => simp [hes1] at hm1
                                        | some _ =>
                                            cases hes2 : List.mapM (Expr.eval p env) es2 with
                                            | none => simp [hes2] at hm2
                                            | some _ =>
                                                simp [hes1] at hm1; simp [hes2] at hm2
                                                subst hm1; subst hm2
                                                simp [Exec.blank, Op.toR] at htt1 htt2
                                                subst htt1; subst htt2; trivial
                                      · rw [hm1] at hm2; simp at hm2; subst hm2
                                        rw [htt1] at htt2; simp at htt2; subst htt2; exact ropSame_refl _
  | [], _ :: _, _, _, _, _, hs, _, _, _, _ => by simp [sameQueryOps] at hs
  | _ :: _, [], _, _, _, _, hs, _, _, _, _ => by simp [sameQueryOps] at hs
  | a :: xs, _, [], _, _, _, _, hq1, _, _, _ => by
      simp only [Exec.request, Option.bind_eq_bind, Option.pure_def] at hq1
      cases hm : a.mapM (Expr.eval p env) with
      | none => simp [hm] at hq1
      | some _ =>
          simp only [hm, Option.bind_some] at hq1
          cases hr : Exec.request p env xs <;> simp [hr] at hq1
  | _, b :: ys, _, [], _, _, _, _, hq2, _, _ => by
      simp only [Exec.request, Option.bind_eq_bind, Option.pure_def] at hq2
      cases hm : b.mapM (Expr.eval p env) with
      | none => simp [hm] at hq2
      | some _ =>
          simp only [hm, Option.bind_some] at hq2
          cases hr : Exec.request p env ys <;> simp [hr] at hq2
  | _, _, r₁ :: rq₁, _, [], _, _, _, _, ht1, _ => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at ht1
      cases ht : Op.toR r₁ with
      | none => simp [ht] at ht1
      | some _ =>
          simp only [ht, Option.bind_some] at ht1
          cases hr : List.mapM Op.toR rq₁ <;> simp [hr] at ht1
  | _, _, _, r₂ :: rq₂, _, [], _, _, _, _, ht2 => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at ht2
      cases ht : Op.toR r₂ with
      | none => simp [ht] at ht2
      | some _ =>
          simp only [ht, Option.bind_some] at ht2
          cases hr : List.mapM Op.toR rq₂ <;> simp [hr] at ht2

private theorem popeqAligns_sameQueryOps (p : Prims) (env : Env) :
    ∀ {ops₁ ops₂ : List (Op Expr)} {req₁ req₂ : List (Op Fr)},
      sameQueryOps ops₁ ops₂ = true →
      Exec.request p env ops₁ = some req₁ →
      Exec.request p env ops₂ = some req₂ →
      popeqAligns req₁ = popeqAligns req₂
  | [], [], [], [], _, _, _ => rfl
  | a :: xs, b :: ys, r₁ :: rq₁, r₂ :: rq₂, hs, hq1, hq2 => by
      simp only [sameQueryOps, Bool.and_eq_true] at hs
      simp only [Exec.request, Option.bind_eq_bind, Option.pure_def] at hq1 hq2
      cases hm1 : a.mapM (Expr.eval p env) with
      | none => simp [hm1] at hq1
      | some aF =>
          simp only [hm1, Option.bind_some] at hq1
          cases hqq1 : Exec.request p env xs with
          | none => simp [hqq1] at hq1
          | some _ =>
              simp only [hqq1, Option.bind_some, Option.some.injEq, List.cons.injEq] at hq1
              obtain ⟨rfl, rfl⟩ := hq1
              cases hm2 : b.mapM (Expr.eval p env) with
              | none => simp [hm2] at hq2
              | some bF =>
                  simp only [hm2, Option.bind_some] at hq2
                  cases hqq2 : Exec.request p env ys with
                  | none => simp [hqq2] at hq2
                  | some _ =>
                      simp only [hqq2, Option.bind_some, Option.some.injEq, List.cons.injEq] at hq2
                      obtain ⟨rfl, rfl⟩ := hq2
                      have ih := popeqAligns_sameQueryOps p env hs.2 hqq1 hqq2
                      rcases sameQueryOp_blank hs.1 with ⟨c1, c2, al, es1, es2, rfl, rfl, _⟩ | rfl
                      · simp only [Op.mapM, Option.bind_eq_bind, Option.pure_def] at hm1 hm2
                        cases hes1 : List.mapM (Expr.eval p env) es1 with
                        | none => simp [hes1] at hm1
                        | some _ =>
                            cases hes2 : List.mapM (Expr.eval p env) es2 with
                            | none => simp [hes2] at hm2
                            | some _ =>
                                simp [hes1] at hm1; simp [hes2] at hm2
                                subst hm1; subst hm2
                                simp [Exec.blank, popeqAligns, ih]
                      · rw [hm1] at hm2; cases hm2; cases aF <;> simp [Exec.blank, popeqAligns, ih]
  | [], _ :: _, _, _, hs, _, _ => by simp [sameQueryOps] at hs
  | _ :: _, [], _, _, hs, _, _ => by simp [sameQueryOps] at hs
  | a :: xs, _, [], _, _, hq1, _ => by
      simp only [Exec.request, Option.bind_eq_bind, Option.pure_def] at hq1
      cases hm : a.mapM (Expr.eval p env) with
      | none => simp [hm] at hq1
      | some _ =>
          simp only [hm, Option.bind_some] at hq1
          cases hr : Exec.request p env xs <;> simp [hr] at hq1
  | _, b :: ys, _, [], _, _, hq2 => by
      simp only [Exec.request, Option.bind_eq_bind, Option.pure_def] at hq2
      cases hm : b.mapM (Expr.eval p env) with
      | none => simp [hm] at hq2
      | some _ =>
          simp only [hm, Option.bind_some] at hq2
          cases hr : Exec.request p env ys <;> simp [hr] at hq2

private theorem blank_toR_eq (opF : Op Fr) : Op.toR (Exec.blank opF) = Op.toR opF := by
  cases opF <;> rfl

private theorem runR_roQuery_aux (H : Hooks) (p : Prims) (env : Env)
    (ops : List (Op Expr)) (ds : List (Option Nat))
    (hval : validQueryDepths ops ds = true)
    (req₁ : List (Op Fr)) (rops₁ rops₂ : List ROp)
    (hreq₁ : Exec.request p env ops = some req₁)
    (htor₁ : List.mapM Op.toR req₁ = some rops₁)
    (hsame : RopListEq rops₁ rops₂) :
    ∀ (m pc : Nat),
      ops.length - pc ≤ m → pc ≤ ops.length →
      ∀ (q₁ q₂ : LedgerState) (top : List Entry) (c : Cache) (reads : List AV),
        q₁.state = q₂.state →
        ds[pc]? = some (some top.length) →
        (∀ e ∈ top, KeyGe2 e) →
        (∃ s₁', runR H (rops₁.drop pc) ⟨top ++ initStack q₁, c, reads, []⟩ = some s₁') →
        ∃ s₁' s₂',
          runR H (rops₁.drop pc) ⟨top ++ initStack q₁, c, reads, []⟩ = some s₁' ∧
          runR H (rops₂.drop pc) ⟨top ++ initStack q₂, c, reads, []⟩ = some s₂' ∧
          s₁'.stack = initStack q₁ ∧ s₂'.stack = initStack q₂ ∧
          s₁'.reads = s₂'.reads ∧ s₁'.cache = s₂'.cache ∧ s₁'.ckpts = [] ∧ s₂'.ckpts = [] := by
  intro m
  induction m with
  | zero =>
      intro pc hm hpc q₁ q₂ top c reads hq hdp hkey ⟨s₁', hs₁⟩
      have hpc_eq : pc = ops.length := by omega
      subst hpc_eq
      obtain ⟨hl1, hl2, _⟩ := request_eval_for_toR p env hreq₁ htor₁
      have hlen2 : rops₂.length = ops.length := by rw [← ropListEq_len hsame, ← hl2, ← hl1]
      have hd1 : rops₁.drop ops.length = [] := List.drop_of_length_le (by omega)
      have hd2 : rops₂.drop ops.length = [] := List.drop_of_length_le (by omega)
      rw [hd1] at hs₁ ⊢; rw [hd2]
      simp [runR] at hs₁; subst hs₁
      have hds_end : ds[ops.length]? = some (some 0) := by
        simp only [validQueryDepths, Bool.and_eq_true, beq_iff_eq] at hval; exact hval.1.2
      rw [hds_end] at hdp; simp only [Option.some.injEq] at hdp
      have hnil : top = [] := List.eq_nil_of_length_eq_zero hdp.symm
      subst hnil
      exact ⟨⟨initStack q₁, c, reads, []⟩, ⟨initStack q₂, c, reads, []⟩, by simp [runR], by simp [runR], rfl, rfl, rfl, rfl,
        rfl, rfl⟩
  | succ m ih =>
      intro pc hm hpc q₁ q₂ top c reads hq hdp hkey ⟨s₁', hs₁⟩
      by_cases hpc_end : pc = ops.length
      · subst hpc_end
        obtain ⟨hl1, hl2, _⟩ := request_eval_for_toR p env hreq₁ htor₁
        have hlen2 : rops₂.length = ops.length := by rw [← ropListEq_len hsame, ← hl2, ← hl1]
        have hd1 : rops₁.drop ops.length = [] := List.drop_of_length_le (by omega)
        have hd2 : rops₂.drop ops.length = [] := List.drop_of_length_le (by omega)
        rw [hd1] at hs₁ ⊢; rw [hd2]
        simp [runR] at hs₁; subst hs₁
        have hds_end : ds[ops.length]? = some (some 0) := by
          simp only [validQueryDepths, Bool.and_eq_true, beq_iff_eq] at hval; exact hval.1.2
        rw [hds_end] at hdp; simp at hdp
        have hnil : top = [] := List.eq_nil_of_length_eq_zero hdp.symm
        subst hnil
        exact ⟨⟨initStack q₁, c, reads, []⟩, ⟨initStack q₂, c, reads, []⟩, by simp [runR], by simp [runR], rfl, rfl, rfl, rfl,
        rfl, rfl⟩
      · have hlt : pc < ops.length := Nat.lt_of_le_of_ne hpc hpc_end
        obtain ⟨hl1, hl2, heval⟩ := request_eval_for_toR p env hreq₁ htor₁
        have hlen2 : rops₂.length = ops.length := by rw [← ropListEq_len hsame, ← hl2, ← hl1]
        have hdrops1 : rops₁.drop pc = rops₁[pc] :: rops₁.drop (pc + 1) := List.drop_eq_getElem_cons (by omega)
        have hdrops2 : rops₂.drop pc = rops₂[pc] :: rops₂.drop (pc + 1) := List.drop_eq_getElem_cons (by omega)
        obtain ⟨opF₁, hm1, hr1'⟩ := heval pc hlt
        have hr1 := hr1' (by omega)
        rw [blank_toR_eq] at hr1
        have hrsame := ropListEq_get hsame pc (by omega) (by omega)
        have hvo : validOpAt ops.length ds pc ops[pc] = true := by
          simp only [validQueryDepths, Bool.and_eq_true] at hval
          simpa using validOpsFrom_get 0 ops hval.2 pc hlt
        simp only [validOpAt, hdp] at hvo
        rw [hdrops1] at hs₁ ⊢; rw [hdrops2]
        generalize h_op : ops[pc] = op at hvo hm1
        cases op with
        | branch skip =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvo
            obtain ⟨⟨⟨hd1, hsk⟩, hds1⟩, hds2⟩ := hvo
            simp [Op.mapM] at hm1
            rw [← hm1] at hr1
            simp [Op.toR] at hr1
            have hrop1 : rops₁[pc] = .branch skip := hr1.symm
            have hrop2 : rops₂[pc] = .branch skip := by
              have hs0 := hrsame
              rw [hrop1] at hs0
              exact (ropSame_eq_of_not_popeq hs0 (fun c h => by cases h)).symm
            rw [hrop1] at hs₁ ⊢
            rw [hrop2]
            cases top with
            | nil => simp at hd1
            | cons ev top' =>
                rw [runR] at hs₁ ⊢
                rw [runR]
                have hpop (q : LedgerState) :
                    ROp.exec H ⟨ev :: top' ++ initStack q, c, reads, []⟩ (.branch skip) =
                      (ev.val.asCell).map fun av =>
                        (⟨top' ++ initStack q, c, reads, []⟩, if av.atoms = [0] then 0 else skip) := by
                  have hex : ¬ (ev :: top' ++ initStack q).length < 1 := by simp [initStack]
                  simp [ROp.exec, ROp.stackReq, hex, VmState.popCell, VmState.pop, List.cons_append]
                  cases ev.val.asCell <;> rfl
                rw [hpop q₁] at hs₁ ⊢
                rw [hpop q₂]
                cases hev : ev.val.asCell with
                | none => simp [hev] at hs₁
                | some av =>
                    simp only [hev, Option.map_some, Option.bind_eq_bind, Option.bind_some] at hs₁ ⊢
                    generalize hk : (if av.atoms = [0] then 0 else skip) = k at hs₁ ⊢
                    have hlen1 : rops₁.length = ops.length := by rw [← hl2, ← hl1]
                    have hkr1 : ¬ k > (rops₁.drop (pc + 1)).length := by
                      simp only [List.length_drop, hlen1]; rw [← hk]; split <;> omega
                    have hkr2 : ¬ k > (rops₂.drop (pc + 1)).length := by
                      simp only [List.length_drop, hlen2]; rw [← hk]; split <;> omega
                    have hsm1 : ¬ (top' ++ initStack q₁).length > maxStackHeight := by
                      intro hm
                      simp only [hkr1, hm, ite_false, ite_true] at hs₁
                      simp at hs₁
                    have hsm2 : ¬ (top' ++ initStack q₂).length > maxStackHeight := by
                      have hlq : (top' ++ initStack q₂).length = (top' ++ initStack q₁).length := by simp [initStack]
                      rw [hlq]; exact hsm1
                    simp only [hkr1, hkr2, hsm1, hsm2, ite_false, List.drop_drop,
                      show k + (pc + 1) = pc + 1 + k by omega] at hs₁ ⊢
                    have hnext_d : ds[pc + 1 + k]? = some (some top'.length) := by
                      rw [← hk]; split
                      · simp only [Nat.add_zero]; simpa using hds1
                      · simpa using hds2
                    have hnext_pc : pc + 1 + k ≤ ops.length := by
                      rw [← hk]; split <;> omega
                    exact ih (pc + 1 + k) (by omega) hnext_pc q₁ q₂ top' c reads hq hnext_d
                      (fun x hx => hkey x (List.mem_cons_of_mem _ hx)) ⟨s₁', hs₁⟩
        | jmp skip =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvo
            obtain ⟨hsk, hds⟩ := hvo
            simp [Op.mapM] at hm1
            rw [← hm1] at hr1
            simp [Op.toR] at hr1
            have hrop1 : rops₁[pc] = .jmp skip := hr1.symm
            have hrop2 : rops₂[pc] = .jmp skip := by
              have hs0 := hrsame
              rw [hrop1] at hs0
              exact (ropSame_eq_of_not_popeq hs0 (fun c h => by cases h)).symm
            rw [hrop1] at hs₁ ⊢
            rw [hrop2]
            rw [runR] at hs₁ ⊢
            rw [runR]
            have hex1 : ROp.exec H ⟨top ++ initStack q₁, c, reads, []⟩ (.jmp skip) = some (⟨top ++ initStack q₁, c, reads, []⟩, skip) := by
              simp [ROp.exec, ROp.stackReq]
            have hex2 : ROp.exec H ⟨top ++ initStack q₂, c, reads, []⟩ (.jmp skip) = some (⟨top ++ initStack q₂, c, reads, []⟩, skip) := by
              simp [ROp.exec, ROp.stackReq]
            rw [hex1] at hs₁ ⊢
            rw [hex2]
            simp only [Option.bind_eq_bind, Option.bind_some] at hs₁ ⊢
            have hlen1 : rops₁.length = ops.length := by rw [← hl2, ← hl1]
            have hkr1 : ¬ skip > (rops₁.drop (pc + 1)).length := by simp [List.length_drop, hlen1]; omega
            have hkr2 : ¬ skip > (rops₂.drop (pc + 1)).length := by simp [List.length_drop, hlen2]; omega
            have hsm1 : ¬ (top ++ initStack q₁).length > maxStackHeight := by
              intro hm
              simp only [hkr1, hm, ite_false, ite_true] at hs₁
              simp at hs₁
            have hsm2 : ¬ (top ++ initStack q₂).length > maxStackHeight := by
              have hlq : (top ++ initStack q₂).length = (top ++ initStack q₁).length := by simp [initStack]
              rw [hlq]; exact hsm1
            simp only [hkr1, hkr2, hsm1, hsm2, ite_false, List.drop_drop,
              show skip + (pc + 1) = pc + 1 + skip by omega] at hs₁ ⊢
            exact ih (pc + 1 + skip) (by omega) (by omega) q₁ q₂ top c reads hq
              (by simpa using hds) hkey ⟨s₁', hs₁⟩
        | _ =>
            cases heff0 : roOpEffect ops[pc] with
            | none => rw [h_op] at heff0; simp [heff0] at hvo
            | some p0 =>
                rcases p0 with ⟨rq, dl⟩
                have heff_c := heff0
                rw [h_op] at heff0
                rw [heff0] at hvo
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvo
                obtain ⟨⟨hrq, hnn⟩, hds_next⟩ := hvo
                rw [← h_op] at hm1
                rcases exec_roOp_step heff_c hm1 hr1 hrsame hrq hnn hq rfl hkey
                    (c := c) (reads := reads) (H := H) with
                  ⟨s_mid, hex1, top', c', reads', hlen', hkey', rfl, hex2⟩ | ⟨hnone1, _⟩
                · rw [runR, hex1] at hs₁ ⊢
                  rw [runR, hex2]
                  simp only [Option.bind_eq_bind, Option.bind_some, Nat.not_lt_zero, ite_false, List.drop_zero] at hs₁ ⊢
                  have hsm1 : ¬ (top' ++ initStack q₁).length > maxStackHeight := by
                    intro hm; simp only [hm, ite_true] at hs₁; cases hs₁
                  have hsm2 : ¬ (top' ++ initStack q₂).length > maxStackHeight := by
                    have hlq : (top' ++ initStack q₂).length = (top' ++ initStack q₁).length := by simp [initStack]
                    rw [hlq]; exact hsm1
                  simp only [hsm1, hsm2, ite_false] at hs₁ ⊢
                  have hds' : ds[pc + 1]? = some (some top'.length) := by rw [hlen']; exact hds_next
                  exact ih (pc + 1) (by omega) (by omega) q₁ q₂ top' c' reads' hq hds' hkey' ⟨s₁', hs₁⟩
                · exfalso; rw [runR, hnone1] at hs₁; simp at hs₁

private theorem roQuery_preserves_state {H : Hooks} {p : Prims} {env : Env}
    {ops : List (Op Expr)} {req : List (Op Fr)} {vals : List Fr} {q q' : LedgerState}
    (hro : isReadOnlyQuery ops = true) (hqwf : q.WF)
    (hreq : Exec.request p env ops = some req)
    (hor : ledgerOracle H req q = some (vals, q')) :
    q' = q := by
  simp only [isReadOnlyQuery, Bool.and_eq_true] at hro
  replace hro := hro.1
  simp only [checkQueryDepths] at hro
  cases hcd : computeQueryDepths ops with
  | none => simp [hcd] at hro
  | some ds =>
      simp only [hcd] at hro
      cases hv : validQueryDepths ops ds with
      | false => simp [hv] at hro
      | true =>
          simp only [ledgerOracle, Option.bind_eq_bind, Option.pure_def] at hor
          cases htor : List.mapM Op.toR req with
          | none => simp [htor] at hor
          | some rops =>
              simp only [htor, Option.bind_some] at hor
              cases hq : query H rops q with
              | none => simp [hq] at hor
              | some qr =>
                  simp only [hq, Option.bind_some] at hor
                  cases hrb : readBack (popeqAligns req) qr.1 with
                  | none => simp [hrb] at hor
                  | some _ =>
                      simp only [hrb, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hor
                      obtain ⟨_, rfl⟩ := hor
                      simp only [query, vm_eq, Option.bind_eq_bind, Option.pure_def] at hq
                      cases hrr : runR H rops ⟨initStack q, [.full, .full, .part []], [], []⟩ with
                      | none => simp [hrr] at hq
                      | some s1 =>
                          have hds0 : ds[0]? = some (some ([] : List Entry).length) := by
                            simp only [validQueryDepths, Bool.and_eq_true, beq_iff_eq] at hv
                            simpa using hv.1.1.2
                          obtain ⟨s1', _, hs1', _, hst1, _, _, _, hk1, _⟩ :=
                            runR_roQuery_aux H p env ops ds hv req rops rops hreq htor (ropListEq_refl rops)
                              ops.length 0 (by omega) (Nat.zero_le _) q q [] [.full, .full, .part []] []
                              rfl hds0 (fun _ hx => by simp at hx) ⟨s1, by simpa using hrr⟩
                          simp only [List.drop_zero, List.nil_append] at hs1'
                          rw [hs1', Option.bind_some] at hq
                          rw [hst1] at hq
                          simp only [initStack, ite_true, Option.bind_some] at hq
                          rw [hqwf] at hq
                          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hq
                          obtain ⟨_, rfl⟩ := hq
                          simp [hk1]

private theorem mapM_toR_isSome_of_sameQueryOps (p : Prims) (env : Env) :
    ∀ {ops₁ ops₂ : List (Op Expr)} {req₁ req₂ : List (Op Fr)},
      sameQueryOps ops₁ ops₂ = true →
      Exec.request p env ops₁ = some req₁ →
      Exec.request p env ops₂ = some req₂ →
      (List.mapM Op.toR req₁).isSome = true →
      ∃ rops₂, List.mapM Op.toR req₂ = some rops₂ := by
  intro ops₁
  induction ops₁ with
  | nil =>
      intro ops₂ req₁ req₂ hsame hreq1 hreq2 _
      cases ops₂ <;> simp [sameQueryOps] at hsame
      simp [Exec.request] at hreq2; subst hreq2; exact ⟨[], rfl⟩
  | cons a xs ih =>
      intro ops₂ req₁ req₂ hsame hreq1 hreq2 htor
      cases ops₂ with
      | nil => simp [sameQueryOps] at hsame
      | cons b ys =>
          simp only [sameQueryOps, Bool.and_eq_true] at hsame
          simp only [Exec.request, Option.bind_eq_bind, Option.pure_def] at hreq1 hreq2
          cases hm1 : a.mapM (Expr.eval p env) with
          | none => simp [hm1] at hreq1
          | some aF =>
              simp only [hm1, Option.bind_some] at hreq1
              cases hqq1 : Exec.request p env xs with
              | none => simp [hqq1] at hreq1
              | some rq1' =>
                  simp only [hqq1, Option.bind_some, Option.some.injEq] at hreq1
                  subst hreq1
                  cases hm2 : b.mapM (Expr.eval p env) with
                  | none => simp [hm2] at hreq2
                  | some bF =>
                      simp only [hm2, Option.bind_some] at hreq2
                      cases hqq2 : Exec.request p env ys with
                      | none => simp [hqq2] at hreq2
                      | some rq2' =>
                          simp only [hqq2, Option.bind_some, Option.some.injEq] at hreq2
                          subst hreq2
                          simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at htor
                          cases htt1 : Op.toR (Exec.blank aF) with
                          | none => simp [htt1] at htor
                          | some _ =>
                              simp only [htt1, Option.bind_some] at htor
                              cases hrr1 : List.mapM Op.toR rq1' with
                              | none => simp [hrr1] at htor
                              | some _ =>
                                  obtain ⟨rops₂', htor2'⟩ := ih hsame.2 hqq1 hqq2 (by simp [hrr1])
                                  have hhead : (Op.toR (Exec.blank bF)).isSome = true := by
                                    rcases sameQueryOp_blank hsame.1 with ⟨c1, c2, al, es1, es2, rfl, rfl, _⟩ | rfl
                                    · simp only [Op.mapM, Option.bind_eq_bind, Option.pure_def] at hm2
                                      cases hes2 : List.mapM (Expr.eval p env) es2 with
                                      | none => simp [hes2] at hm2
                                      | some _ => simp [hes2] at hm2; subst hm2; simp [Exec.blank, Op.toR]
                                    · rw [hm1] at hm2; cases hm2; simp [htt1]
                                  obtain ⟨r2, hr2⟩ := Option.isSome_iff_exists.mp hhead
                                  exact ⟨r2 :: rops₂', by simp [hr2, htor2']⟩

private theorem roQuery_same_oracle {H : Hooks} {p : Prims} {env : Env}
    {ops₁ ops₂ : List (Op Expr)} {req₁ req₂ : List (Op Fr)} {vals : List Fr}
    {q₁ q₂ : LedgerState}
    (hro : isReadOnlyQuery ops₁ = true) (hsame : sameQueryOps ops₁ ops₂ = true)
    (hq1 : q₁.WF) (hq2 : q₂.WF) (hst : q₁.state = q₂.state)
    (hreq1 : Exec.request p env ops₁ = some req₁)
    (hreq2 : Exec.request p env ops₂ = some req₂)
    (hor1 : ledgerOracle H req₁ q₁ = some (vals, q₁)) :
    ledgerOracle H req₂ q₂ = some (vals, q₂) := by
  simp only [isReadOnlyQuery, Bool.and_eq_true] at hro
  replace hro := hro.1
  simp only [checkQueryDepths] at hro
  cases hcd : computeQueryDepths ops₁ with
  | none => simp [hcd] at hro
  | some ds =>
      simp only [hcd] at hro
      cases hv : validQueryDepths ops₁ ds with
      | false => simp [hv] at hro
      | true =>
          simp only [ledgerOracle, Option.bind_eq_bind, Option.pure_def] at hor1 ⊢
          cases htor1 : List.mapM Op.toR req₁ with
          | none => simp [htor1] at hor1
          | some rops₁ =>
              simp only [htor1, Option.bind_some] at hor1
              cases hq : query H rops₁ q₁ with
              | none => simp [hq] at hor1
              | some qr1 =>
                  rcases qr1 with ⟨qreads, qq⟩
                  simp only [hq, Option.bind_some] at hor1
                  cases hrb1 : readBack (popeqAligns req₁) qreads with
                  | none => simp [hrb1] at hor1
                  | some xs =>
                      simp only [hrb1, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hor1
                      obtain ⟨rfl, _⟩ := hor1
                      have hsame_tor : ∃ rops₂, List.mapM Op.toR req₂ = some rops₂ :=
                        mapM_toR_isSome_of_sameQueryOps p env hsame hreq1 hreq2 (by simp [htor1])
                      obtain ⟨rops₂, htor2⟩ := hsame_tor
                      simp only [htor2, Option.bind_some]
                      have hfa := ropSame_of_sameQueryOps p env hsame hreq1 hreq2 htor1 htor2
                      simp only [query, vm_eq, Option.bind_eq_bind, Option.pure_def] at hq ⊢
                      cases hrr1 : runR H rops₁ ⟨initStack q₁, [.full, .full, .part []], [], []⟩ with
                      | none => simp [hrr1] at hq
                      | some s1 =>
                          have hds0 : ds[0]? = some (some ([] : List Entry).length) := by
                            simp only [validQueryDepths, Bool.and_eq_true, beq_iff_eq] at hv
                            simpa using hv.1.1.2
                          obtain ⟨s1', s2', hs1', hs2', hst1, hst2, hreads, _, _, hk2⟩ :=
                            runR_roQuery_aux H p env ops₁ ds hv req₁ rops₁ rops₂ hreq1 htor1 hfa
                              ops₁.length 0 (by omega) (Nat.zero_le _) q₁ q₂ [] [.full, .full, .part []] []
                              hst hds0 (fun _ hx => by simp at hx) ⟨s1, by simpa using hrr1⟩
                          simp only [List.drop_zero, List.nil_append] at hs1' hs2'
                          rw [hs1', Option.bind_some] at hq
                          rw [hst1] at hq
                          simp only [initStack, ite_true, Option.bind_some] at hq
                          rw [hq1] at hq
                          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hq
                          obtain ⟨hqr, _⟩ := hq
                          rw [hs2', Option.bind_some, hst2]
                          simp only [initStack, ite_true, Option.bind_some]
                          rw [hq2]
                          simp only [Option.bind_some]
                          rw [← popeqAligns_sameQueryOps p env hsame hreq1 hreq2, ← hreads, hqr, hrb1]
                          simp [hk2]

/-! ### Request / `ledgerGroups` helpers for read-only cache hits -/

private theorem ledgerProblem_parts {rs : List Var} {ops : List (Op Expr)}
    (h : (IR.ledgerProblem rs ops).isNone = true) :
    allResults ops = rs.map Expr.var ∧
    rs.Nodup ∧
    ∀ op ∈ ops, ∀ w ∈ opBlankVars op, w ∉ rs := by
  simp only [ledgerProblem] at h
  split at h
  · simp at h
  · rename_i har
    simp at har
    split at h
    · simp at h
    · rename_i hnd
      simp at hnd
      split at h
      · simp at h
      · rename_i hfind
        refine ⟨har, hnd, fun op hop w hw hmem => ?_⟩
        have hnil := List.find?_eq_none.mp hfind
        have hmem_flat : w ∈ ops.flatMap (fun op => Expr.varsList (op.blank.encode Expr.const)) :=
          List.mem_flatMap.mpr ⟨op, hop, hw⟩
        exact absurd (hnil w hmem_flat) (by simp [hmem])

private theorem evalList_var_isSome (p : Prims) (env : Env) :
    ∀ es : List Expr, (∀ e ∈ es, ∃ v x, e = Expr.var v ∧ env v = .native x) →
      (Expr.evalList p env es).isSome = true
  | [], _ => rfl
  | e :: es, h => by
      obtain ⟨v, x, rfl, hx⟩ := h e (List.mem_cons_self ..)
      have ih := evalList_var_isSome p env es (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [Expr.evalList, Expr.eval_var, hx, Zkir.Value.asNative, Option.bind_eq_bind,
        Option.pure_def, Option.bind_some]
      cases hxs : Expr.evalList p env es <;> simp [hxs] at ih ⊢

/-- The results of `ops` are the variables `rs`, all holding native values in `env`. -/
private theorem allResults_native {ops : List (Op Expr)} {rs : List Var} {env : Env}
    (h : allResults ops = rs.map Expr.var) (hn : ∀ v ∈ rs, ∃ x, env v = .native x) :
    ∀ op ∈ ops, ∀ e ∈ op.results, ∃ v x, e = Expr.var v ∧ env v = .native x := by
  intro op hop e he
  have hmem : e ∈ allResults ops := List.mem_flatMap.mpr ⟨op, hop, he⟩
  rw [h] at hmem
  simp only [List.mem_map] at hmem
  obtain ⟨v, hv, rfl⟩ := hmem
  obtain ⟨x, hx⟩ := hn v hv
  exact ⟨v, x, rfl, hx⟩

private theorem natives_of_map {env : Env} {rs : List Var} {xs : List Fr}
    (h : rs.map env = xs.map .native) : ∀ v ∈ rs, ∃ x, env v = .native x := by
  intro v hv
  have hm : env v ∈ xs.map Zkir.Value.native := h ▸ List.mem_map_of_mem hv
  obtain ⟨x, _, hx⟩ := List.mem_map.mp hm
  exact ⟨x, hx.symm⟩

private theorem op_encode_isSome_of_blank (p : Prims) (env : Env) {op : Op Expr}
    (hres : ∀ e ∈ op.results, ∃ v x, e = Expr.var v ∧ env v = .native x)
    (hbl : (Expr.evalList p env (op.blank.encode Expr.const)).isSome = true) :
    (Expr.evalList p env (op.encode Expr.const)).isSome = true := by
  cases op with
  | popeq c al es =>
      simp only [Op.encode]
      rw [List.cons_append, evalList_cons_const_isSome, List.cons_append, evalList_cons_const_isSome,
          evalList_consts_append_isSome p env _ es (fun x hx => by
            simp only [List.mem_map] at hx; obtain ⟨a, _, rfl⟩ := hx; exact ⟨_, rfl⟩)]
      exact evalList_var_isSome p env es hres
  | _ => exact hbl

private theorem op_mapM_isSome_of_blank (p : Prims) (env : Env) {op : Op Expr}
    (hres : ∀ e ∈ op.results, ∃ v x, e = Expr.var v ∧ env v = .native x)
    (hbl : (Expr.evalList p env (op.blank.encode Expr.const)).isSome = true) :
    (op.mapM (Expr.eval p env)).isSome = true := by
  rw [op_mapM_isSome_iff_encode]
  exact op_encode_isSome_of_blank p env hres hbl

private theorem op_encode_blank_isSome_of_encode {p : Prims} {env : Env} {op : Op Expr}
    (h : (Expr.evalList p env (op.encode Expr.const)).isSome = true) :
    (Expr.evalList p env (op.blank.encode Expr.const)).isSome = true := by
  cases op with
  | popeq _ al _ =>
      simp only [Op.blank, Op.encode]
      rw [List.cons_append, evalList_cons_const_isSome, List.cons_append, evalList_cons_const_isSome,
          evalList_consts_append_isSome p env _ [] (fun x hx => by
            simp only [List.mem_map] at hx; obtain ⟨a, _, rfl⟩ := hx; exact ⟨_, rfl⟩)]
      rfl
  | _ => exact h

private theorem request_sameQueryOps (p : Prims) (env : Env) :
    ∀ {ops₁ ops₂ : List (Op Expr)} {req₁ : List (Op Fr)},
      sameQueryOps ops₁ ops₂ = true →
      (∀ op ∈ ops₂, ∀ e ∈ op.results, ∃ v x, e = Expr.var v ∧ env v = .native x) →
      Exec.request p env ops₁ = some req₁ →
      ∃ req₂, Exec.request p env ops₂ = some req₂
  | [], [], [], _, _, _ => ⟨[], rfl⟩
  | a :: xs, b :: ys, r₁ :: rq₁, hs, hres, hq1 => by
      simp only [sameQueryOps, Bool.and_eq_true] at hs
      simp only [Exec.request, Option.bind_eq_bind, Option.pure_def] at hq1
      cases hm1 : a.mapM (Expr.eval p env) <;> simp [hm1] at hq1
      cases hqq1 : Exec.request p env xs <;> simp [hqq1] at hq1
      obtain ⟨req₂', hq2'⟩ := request_sameQueryOps p env hs.2
        (fun op hop => hres op (List.mem_cons_of_mem _ hop)) hqq1
      have hbl1 : (Expr.evalList p env (a.blank.encode Expr.const)).isSome = true := by
        apply op_encode_blank_isSome_of_encode
        rw [← op_mapM_isSome_iff_encode]; simp [hm1]
      rw [sameQueryOp_blank_encode_isSome p env hs.1] at hbl1
      have hm2 := op_mapM_isSome_of_blank p env (hres b (List.mem_cons_self ..)) hbl1
      obtain ⟨bF, hm2'⟩ := Option.isSome_iff_exists.mp hm2
      exact ⟨Exec.blank bF :: req₂', by simp [Exec.request, hm2', hq2']⟩
  | [], _ :: _, _, hs, _, _ => by simp [sameQueryOps] at hs
  | _ :: _, [], _, hs, _, _ => by simp [sameQueryOps] at hs
  | a :: xs, _, [], _, _, hq1 => by
      simp only [Exec.request, Option.bind_eq_bind, Option.pure_def] at hq1
      cases hm : a.mapM (Expr.eval p env) with
      | none => simp [hm] at hq1
      | some _ =>
          simp only [hm, Option.bind_some] at hq1
          cases hr : Exec.request p env xs <;> simp [hr] at hq1

private theorem ledgerGroups_isSome_of_blank (p : Prims) (env : Env) (b : Bool) :
    ∀ ops : List (Op Expr),
      (∀ op ∈ ops, ∀ e ∈ op.results, ∃ v x, e = Expr.var v ∧ env v = .native x) →
      (∀ op ∈ ops, (Expr.evalList p env (op.blank.encode Expr.const)).isSome = true) →
      (ledgerGroups p env b ops).isSome = true
  | [], _, _ => rfl
  | op :: ops, hres, hbl => by
      have h1 := op_encode_isSome_of_blank p env (hres op (List.mem_cons_self ..)) (hbl op (List.mem_cons_self ..))
      have h2 := ledgerGroups_isSome_of_blank p env b ops
        (fun x hx => hres x (List.mem_cons_of_mem _ hx))
        (fun x hx => hbl x (List.mem_cons_of_mem _ hx))
      simp only [ledgerGroups, Option.bind_eq_bind, Option.pure_def]
      cases ho : Expr.evalList p env (op.encode Expr.const) <;> simp [ho] at h1
      cases hg : ledgerGroups p env b ops <;> simp [hg] at h2 ⊢

private theorem evalList_congr_blank (p : Prims) {e₁ e₂ : Env} (op : Op Expr)
    (h : ∀ w ∈ opBlankVars op, e₁ w = e₂ w) :
    Expr.evalList p e₁ (op.blank.encode Expr.const) =
      Expr.evalList p e₂ (op.blank.encode Expr.const) :=
  evalList_congr_of h

private theorem ledgerGroups_mem_evalList (p : Prims) (env : Env) (b : Bool) :
    ∀ {ops : List (Op Expr)} {op : Op Expr},
      op ∈ ops → (ledgerGroups p env b ops).isSome = true →
      (Expr.evalList p env (op.encode Expr.const)).isSome = true
  | [], _, hop, _ => by simp at hop
  | x :: xs, op, hop, hlg => by
      simp only [ledgerGroups, Option.bind_eq_bind, Option.pure_def] at hlg
      cases hx : Expr.evalList p env (x.encode Expr.const) with
      | none => simp [hx] at hlg
      | some _ =>
          simp only [hx, Option.bind_some] at hlg
          cases hxs : ledgerGroups p env b xs with
          | none => simp [hxs] at hlg
          | some _ =>
              rcases List.mem_cons.mp hop with rfl | hop'
              · simp [hx]
              · exact ledgerGroups_mem_evalList p env b hop' (by simp [hxs])

private theorem ledgerGroups_implies_blank (p : Prims) (env env' : Env) (b : Bool)
    {rs : List Var} {ops : List (Op Expr)}
    (hlp : (IR.ledgerProblem rs ops).isNone = true)
    (henv : ∀ w, w ∉ rs → env' w = env w)
    (hlg : (ledgerGroups p env' b ops).isSome = true) :
    ∀ op ∈ ops, (Expr.evalList p env (op.blank.encode Expr.const)).isSome = true := by
  obtain ⟨_, _, hvars⟩ := ledgerProblem_parts hlp
  intro op hop
  have hmem_lg : (Expr.evalList p env' (op.encode Expr.const)).isSome = true :=
    ledgerGroups_mem_evalList p env' b hop hlg
  have hbl' : (Expr.evalList p env' (op.blank.encode Expr.const)).isSome = true :=
    op_encode_blank_isSome_of_encode hmem_lg
  have hcg := evalList_congr_blank p op (fun w hw => henv w (hvars op hop w hw)) (e₁ := env') (e₂ := env)
  rw [← hcg]; exact hbl'

private theorem stateLit_encodeList_mem : ∀ (es : List (StateLit Expr)) {x : StateLit Expr},
    x ∈ es → ∀ w ∈ Expr.varsList (x.encode Expr.const),
      w ∈ Expr.varsList (StateLit.encodeList Expr.const es)
  | [], _, hx => by simp at hx
  | y :: ys, x, hx => fun w hw => by
      simp only [StateLit.encodeList, varsList_append, List.mem_append]
      rcases List.mem_cons.mp hx with rfl | hy
      · exact Or.inl hw
      · exact Or.inr (stateLit_encodeList_mem ys hy w hw)

private theorem stateLit_mapM_congr (p : Prims) {e₁ e₂ : Env} :
    ∀ (v : StateLit Expr),
      (∀ w ∈ Expr.varsList (v.encode Expr.const), e₁ w = e₂ w) →
      StateLit.mapM (Expr.eval p e₁) v = StateLit.mapM (Expr.eval p e₂) v
  | .null, _ => rfl
  | .emptyMap, _ => rfl
  | .emptyMerkleTree _, _ => rfl
  | .cell av, h => by
      rcases av with ⟨al, vs⟩
      simp only [StateLit.mapM, Aligned.mapM]
      congr 2; rw [← Ledger.evalList_eq_mapM, ← Ledger.evalList_eq_mapM]
      exact evalList_congr_of (fun w hw => h w (by
        simpa [StateLit.encode, Expr.varsList, Expr.vars, aligned_vars_encode] using hw))
  | .array es, h => by
      simp only [StateLit.mapM]
      have hl : StateLit.mapMList (Expr.eval p e₁) es = StateLit.mapMList (Expr.eval p e₂) es := by
        have h' : ∀ w ∈ Expr.varsList (StateLit.encodeList Expr.const es), e₁ w = e₂ w := fun w hw =>
          h w (by simpa [StateLit.encode, Expr.varsList, Expr.vars] using hw)
        have hmem : ∀ x ∈ es, StateLit.mapM (Expr.eval p e₁) x = StateLit.mapM (Expr.eval p e₂) x := by
          intro x hx
          have := List.sizeOf_lt_of_mem hx
          exact stateLit_mapM_congr p x (fun w hw => h' w (stateLit_encodeList_mem es hx w hw))
        clear h h'
        induction es with
        | nil => rfl
        | cons x xs ih =>
            simp only [StateLit.mapMList]
            have h1 := hmem x (List.mem_cons_self ..)
            have h2 := ih (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
            rw [h1, h2]
      rw [hl]
termination_by v => sizeOf v
decreasing_by simp_wf; omega

private theorem path_mapM_congr (p : Prims) {e₁ e₂ : Env} :
    ∀ (pre : List Expr) (path : List (Aligned Expr)),
      (∀ w ∈ Expr.varsList (pre ++ path.flatMap (·.encode Expr.const)), e₁ w = e₂ w) →
      List.mapM (Aligned.mapM (Expr.eval p e₁)) path =
        List.mapM (Aligned.mapM (Expr.eval p e₂)) path
  | _, [], _ => rfl
  | pre, k :: ks, h => by
      have hk : Aligned.mapM (Expr.eval p e₁) k = Aligned.mapM (Expr.eval p e₂) k := by
        rcases k with ⟨al, vs⟩
        simp only [Aligned.mapM]; congr 1
        rw [← Ledger.evalList_eq_mapM, ← Ledger.evalList_eq_mapM]
        exact evalList_congr_of (fun w hw => h w (by
          rw [varsList_append, List.mem_append]; right
          simp [List.flatMap_cons, varsList_append, aligned_vars_encode, hw]))
      have hks : List.mapM (Aligned.mapM (Expr.eval p e₁)) ks =
          List.mapM (Aligned.mapM (Expr.eval p e₂)) ks :=
        path_mapM_congr p pre ks (fun w hw => h w (by
          rw [varsList_append, List.mem_append] at hw ⊢
          rcases hw with hw | hw
          · exact Or.inl hw
          · exact Or.inr (by simp [List.flatMap_cons, varsList_append, hw])))
      simp [List.mapM_cons, hk, hks]

private theorem request_congr_blank (p : Prims) {e₁ e₂ : Env} :
    ∀ (ops : List (Op Expr)) {req : List (Op Fr)},
      (∀ op ∈ ops, ∀ e ∈ op.results, ∃ v x, e = Expr.var v ∧ e₂ v = .native x) →
      (∀ op ∈ ops, ∀ w ∈ opBlankVars op, e₁ w = e₂ w) →
      Exec.request p e₁ ops = some req →
      Exec.request p e₂ ops = some req
  | [], _, _, _, h => h
  | op :: ops, req, hres, hag, hq => by
      simp only [Exec.request, Option.bind_eq_bind, Option.pure_def] at hq ⊢
      cases hm1 : op.mapM (Expr.eval p e₁) with
      | none => simp [hm1] at hq
      | some opF =>
          simp only [hm1, Option.bind_some] at hq
          cases hr1 : Exec.request p e₁ ops with
          | none => simp [hr1] at hq
          | some req' =>
              simp only [hr1, Option.bind_some, Option.some.injEq] at hq
              subst hq
              have h1 := hag op (List.mem_cons_self ..)
              have hrv := hres op (List.mem_cons_self ..)
              have hm2_blank : (op.mapM (Expr.eval p e₂)).map Exec.blank = some (Exec.blank opF) := by
                cases op with
                | popeq c al es =>
                    simp only [Op.mapM, Option.bind_eq_bind, Option.pure_def] at hm1 ⊢
                    cases hes1 : List.mapM (Expr.eval p e₁) es <;> simp [hes1] at hm1; subst hm1
                    have hes2 : (List.mapM (Expr.eval p e₂) es).isSome = true := by
                      rw [← Ledger.evalList_eq_mapM]; exact evalList_var_isSome p e₂ es hrv
                    obtain ⟨ys2, hy2⟩ := Option.isSome_iff_exists.mp hes2
                    simp [hy2, Exec.blank]
                | addi e | subi e =>
                    have heq : e.eval p e₂ = e.eval p e₁ := (eval_congr_of fun w hw => h1 w (by
                      simpa [opBlankVars, Op.blank, Op.encode, Expr.varsList, Expr.vars] using hw)).symm
                    simp only [Op.mapM, Option.bind_eq_bind, Option.pure_def] at hm1 ⊢
                    rw [heq, hm1]; rfl
                | push s v =>
                    rcases v with ⟨al, vs⟩
                    have hvs : List.mapM (Expr.eval p e₂) vs = List.mapM (Expr.eval p e₁) vs := by
                      rw [← Ledger.evalList_eq_mapM, ← Ledger.evalList_eq_mapM]
                      exact (evalList_congr_of fun w hw => h1 w (by
                        simpa [opBlankVars, Op.blank, Op.encode, Expr.varsList, Expr.vars, aligned_vars_encode] using hw)).symm
                    have hmp : (Op.push s ⟨al, vs⟩).mapM (Expr.eval p e₂) =
                        (Op.push s ⟨al, vs⟩).mapM (Expr.eval p e₁) := by
                      simp [Op.mapM, Aligned.mapM, hvs]
                    rw [hmp, hm1]; rfl
                | idx c pp path =>
                    have hp : List.mapM (Aligned.mapM (Expr.eval p e₂)) path =
                        List.mapM (Aligned.mapM (Expr.eval p e₁)) path :=
                      path_mapM_congr p [_] path (fun w hw => (h1 w (by
                        simpa [opBlankVars, Op.blank, Op.encode] using hw)).symm)
                    have hmp : (Op.idx c pp path).mapM (Expr.eval p e₂) =
                        (Op.idx c pp path).mapM (Expr.eval p e₁) := by
                      simp [Op.mapM, hp]
                    rw [hmp, hm1]; rfl
                | pushState s v =>
                    have hsv : StateLit.mapM (Expr.eval p e₂) v = StateLit.mapM (Expr.eval p e₁) v :=
                      stateLit_mapM_congr p v (fun w hw => (h1 w (by
                        simpa [opBlankVars, Op.blank, Op.encode, Expr.varsList, Expr.vars] using hw)).symm)
                    have hmp : (Op.pushState s v).mapM (Expr.eval p e₂) =
                        (Op.pushState s v).mapM (Expr.eval p e₁) := by
                      simp [Op.mapM, hsv]
                    rw [hmp, hm1]; rfl
                | idxStack path =>
                    have h_ag : ∀ w ∈ Expr.varsList ([Expr.const (-1)] ++ path.flatMap (·.encode Expr.const)),
                        e₂ w = e₁ w := by
                      intro w hw
                      apply (h1 w _).symm
                      simp only [opBlankVars, Op.blank, Op.encode]
                      change w ∈ Expr.varsList ((Expr.const (96 + path.length) :: path.flatMap (·.encode Expr.const)) ++ [Expr.const (-1)])
                      rw [varsList_append, List.mem_append]
                      left
                      simpa [Expr.varsList, Expr.vars] using hw
                    have hp : List.mapM (Aligned.mapM (Expr.eval p e₂)) path =
                        List.mapM (Aligned.mapM (Expr.eval p e₁)) path :=
                      path_mapM_congr p [Expr.const (-1)] path h_ag
                    have hmp : (Op.idxStack path).mapM (Expr.eval p e₂) =
                        (Op.idxStack path).mapM (Expr.eval p e₁) := by
                      simp [Op.mapM, hp]
                    rw [hmp, hm1]; rfl
                | lt | eq | type | size | and | or | neg | log | root | pop | add | sub | member | ckpt
                | pushNull _ | rem _ | dup _ | swap _ | ins _ _ | branch _ | jmp _ | concat _ | concatCached _ =>
                    simp only [Op.mapM, Option.pure_def] at hm1 ⊢
                    rw [hm1]; rfl
              cases hm2 : op.mapM (Expr.eval p e₂) with
              | none => simp [hm2] at hm2_blank
              | some opF2 =>
                  simp only [hm2, Option.map_some, Option.some.injEq] at hm2_blank
                  simp only [Option.bind_some]
                  rw [hm2_blank]
                  rw [request_congr_blank p ops (fun x hx => hres x (List.mem_cons_of_mem _ hx))
                    (fun x hx => hag x (List.mem_cons_of_mem _ hx)) hr1]
                  rfl

/-! ### Cache invariant and preservation -/

private structure EntryInv (H : Hooks) (p : Prims) (env : Env) (q : LedgerState) (e : QEntry) : Prop where
  lp : (IR.ledgerProblem e.rs e.ops).isNone = true
  ne : e.ops.isEmpty = false
  ro : isReadOnlyQuery e.ops = true
  vars_eq : e.vars = e.guard.vars ++ e.rs ++ opsBlankVars e.ops
  guard_ok : ∃ gv b, e.guard.eval p env = some gv ∧ asBool gv = some b ∧
    (∀ op ∈ e.ops, (Expr.evalList p env (op.blank.encode Expr.const)).isSome = true) ∧
    (b = true → ∃ req vals, Exec.request p env e.ops = some req ∧
      ledgerOracle H req q = some (vals, q) ∧ e.rs.map env = vals.map .native) ∧
    (b = false → e.rs.map env = e.rs.map fun _ => .native 0)

private def CacheInv (H : Hooks) (p : Prims) (env : Env) (q : LedgerState) (cache : List QEntry) : Prop :=
  ∀ e ∈ cache, EntryInv H p env q e

private theorem varDisjoint_iff (vs bs : List Var) :
    varDisjoint vs bs = true ↔ ∀ v ∈ vs, v ∉ bs := by
  simp [varDisjoint, List.any_eq_false]

private theorem roQuery_same_state {H : Hooks} {p : Prims} {env : Env}
    {ops : List (Op Expr)} {req : List (Op Fr)} {vals : List Fr} {q₁ q₂ : LedgerState}
    (hro : isReadOnlyQuery ops = true) (hq1 : q₁.WF) (hq2 : q₂.WF) (hst : q₁.state = q₂.state)
    (hreq : Exec.request p env ops = some req)
    (hor1 : ledgerOracle H req q₁ = some (vals, q₁)) :
    ledgerOracle H req q₂ = some (vals, q₂) := by
  simp only [isReadOnlyQuery, Bool.and_eq_true] at hro
  replace hro := hro.1
  simp only [checkQueryDepths] at hro
  cases hcd : computeQueryDepths ops with
  | none => simp [hcd] at hro
  | some ds =>
      simp only [hcd] at hro
      cases hv : validQueryDepths ops ds with
      | false => simp [hv] at hro
      | true =>
          simp only [ledgerOracle, Option.bind_eq_bind, Option.pure_def] at hor1 ⊢
          cases htor : List.mapM Op.toR req with
          | none => simp [htor] at hor1
          | some rops =>
              simp only [htor, Option.bind_some] at hor1 ⊢
              cases hq : query H rops q₁ with
              | none => simp [hq] at hor1
              | some qr1 =>
                  rcases qr1 with ⟨qreads, qq⟩
                  simp only [hq, Option.bind_some] at hor1
                  cases hrb : readBack (popeqAligns req) qreads with
                  | none => simp [hrb] at hor1
                  | some xs =>
                      simp only [hrb, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hor1
                      obtain ⟨rfl, _⟩ := hor1
                      simp only [query, vm_eq, Option.bind_eq_bind, Option.pure_def] at hq ⊢
                      cases hrr : runR H rops ⟨initStack q₁, [.full, .full, .part []], [], []⟩ with
                      | none => simp [hrr] at hq
                      | some s1 =>
                          have hds0 : ds[0]? = some (some ([] : List Entry).length) := by
                            simp only [validQueryDepths, Bool.and_eq_true, beq_iff_eq] at hv
                            simpa using hv.1.1.2
                          obtain ⟨s1', s2', hs1', hs2', hst1, hst2, hreads, _, _, hk2⟩ :=
                            runR_roQuery_aux H p env ops ds hv req rops rops hreq htor (ropListEq_refl rops)
                              ops.length 0 (by omega) (Nat.zero_le _) q₁ q₂ [] [.full, .full, .part []] []
                              hst hds0 (fun _ hx => by simp at hx) ⟨s1, by simpa using hrr⟩
                          simp only [List.drop_zero, List.nil_append] at hs1' hs2'
                          rw [hs1', Option.bind_some] at hq
                          rw [hst1] at hq
                          simp only [initStack, ite_true, Option.bind_some] at hq
                          rw [hq1] at hq
                          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hq
                          obtain ⟨hqr, _⟩ := hq
                          rw [hs2', Option.bind_some, hst2]
                          simp only [initStack, ite_true, Option.bind_some]
                          rw [hq2]
                          simp only [Option.bind_some]
                          rw [← hreads, hqr, hrb]
                          simp [hk2]

private theorem keepDisjoint_inv {H : Hooks} {p : Prims} {env₁ env₂ : Env}
    {q₁ q₂ : LedgerState} {cache : List QEntry} (binds : List Var)
    (hinv : CacheInv H p env₁ q₁ cache)
    (hq2 : q₂.WF) (hqst : q₂.state = q₁.state)
    (henv : ∀ w, w ∉ binds → env₂ w = env₁ w) :
    CacheInv H p env₂ q₂ (keepDisjoint cache binds) := by
  intro e he
  simp only [keepDisjoint, List.mem_filter] at he
  obtain ⟨hmem, hvd⟩ := he
  have hei := hinv e hmem
  have hdisj : ∀ v ∈ e.vars, v ∉ binds := (varDisjoint_iff e.vars binds).mp hvd
  have hagree : ∀ v ∈ e.vars, env₂ v = env₁ v := fun v hv => henv v (hdisj v hv)
  have hg_ag : ∀ v ∈ e.guard.vars, env₂ v = env₁ v := fun v hv =>
    hagree v (by rw [hei.vars_eq]; simp [hv])
  have hrs_ag : ∀ v ∈ e.rs, env₂ v = env₁ v := fun v hv =>
    hagree v (by rw [hei.vars_eq]; simp [hv])
  have hops_ag : ∀ v ∈ opsBlankVars e.ops, env₂ v = env₁ v := fun v hv =>
    hagree v (by rw [hei.vars_eq]; simp [hv])
  obtain ⟨gv, b, hgv, hbv, hbl, htrue, hfalse⟩ := hei.guard_ok
  refine ⟨hei.lp, hei.ne, hei.ro, hei.vars_eq, gv, b, ?_, hbv, ?_, ?_, ?_⟩
  · rw [eval_congr_of hg_ag]; exact hgv
  · intro op hop
    have hop_ag : ∀ w ∈ opBlankVars op, env₂ w = env₁ w := fun w hw =>
      hops_ag w (List.mem_flatMap.mpr ⟨op, hop, hw⟩)
    rw [evalList_congr_blank p op hop_ag]; exact hbl op hop
  · intro hb
    obtain ⟨req, vals, hreq, hor, hrs⟩ := htrue hb
    obtain ⟨hres_vars, _, _⟩ := ledgerProblem_parts hei.lp
    have hrs2 : e.rs.map env₂ = vals.map .native := by rw [List.map_congr_left hrs_ag]; exact hrs
    have hreq2 : Exec.request p env₂ e.ops = some req :=
      request_congr_blank p e.ops (allResults_native hres_vars (natives_of_map hrs2))
        (fun op hop w hw => (hops_ag w (List.mem_flatMap.mpr ⟨op, hop, hw⟩)).symm) hreq
    have hq1wf : q₁.WF := ledgerOracle_wf hor
    have hor2 : ledgerOracle H req q₂ = some (vals, q₂) :=
      roQuery_same_state hei.ro hq1wf hq2 hqst.symm hreq hor
    exact ⟨req, vals, hreq2, hor2, hrs2⟩
  · intro hb
    rw [List.map_congr_left hrs_ag]
    exact hfalse hb

/-! ### Hit execution and equivalence -/

private theorem eval_select_bool (p : Prims) (env : Env) (g a bExpr : Expr)
    {gv xa xb : Fr} {b : Bool}
    (hg : g.eval p env = some gv) (hb : asBool gv = some b)
    (ha : a.eval p env = some xa) (hbx : bExpr.eval p env = some xb) :
    (Expr.select g a bExpr).eval p env = some (if b then xa else xb) := by
  simp [Expr.eval_select, hg, ha, hbx, hb]

private theorem bindPairs_steps (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState) :
    ∀ (rs₁ rs₂ : List Var) (xs : List Fr) (s : Exec.State ω LedgerState),
      rs₁.map s.env = xs.map .native →
      rs₁.length = rs₂.length →
      rs₂.Nodup →
      (∀ v ∈ rs₂, v ∉ rs₁) →
      ∃ env',
        Exec.assign s.env (rs₂.map fun v => (v, none)) xs = some env' ∧
        Exec.steps p (oracles H w) ((rs₁.zip rs₂).map fun (v₁, v₂) => .bind v₂ "" (.var v₁)) s =
          some { s with env := env' }
  | [], [], [], s, _, _, _, _ => ⟨s.env, rfl, rfl⟩
  | v₁ :: rs₁, v₂ :: rs₂, x :: xs, s, hxs, hlen, hnd, hdisj => by
      simp only [List.map_cons, List.cons.injEq] at hxs
      have hnd' := List.nodup_cons.mp hnd
      have hv2_notin_rs1 : v₂ ∉ rs₁ := fun hm =>
        hdisj v₂ (List.mem_cons_self ..) (List.mem_cons_of_mem _ hm)
      have hdisj' : ∀ v ∈ rs₂, v ∉ rs₁ := fun v hv hm =>
        hdisj v (List.mem_cons_of_mem _ hv) (List.mem_cons_of_mem _ hm)
      have hmap : rs₁.map (s.env.set v₂ x) = rs₁.map s.env := by
        apply List.map_congr_left
        intro u hu
        have hne : u ≠ v₂ := fun heq => hv2_notin_rs1 (heq ▸ hu)
        simp [Env.set, Env.setVal, hne]
      obtain ⟨env', ha', hst'⟩ :=
        bindPairs_steps H p w rs₁ rs₂ xs { s with env := s.env.set v₂ x }
          (by rw [← hxs.2]; exact hmap) (by simpa using hlen) hnd'.2 hdisj'
      refine ⟨env', ha', ?_⟩
      simpa [Exec.steps, Exec.step, Expr.eval_var, hxs.1, Zkir.Value.asNative, List.zip_cons_cons]
        using hst'
  | [], [], _ :: _, _, hxs, _, _, _ => by simp at hxs
  | _ :: _, _, [], _, hxs, _, _, _ => by simp at hxs
  | [], _ :: _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _ :: _, _, _, hlen, _, _ => by simp at hlen

private theorem bindSelectPairs_steps (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    (g : Expr) (gv : Fr) (b : Bool) :
    ∀ (rs₁ rs₂ : List Var) (s : Exec.State ω LedgerState),
      g.eval p s.env = some gv → asBool gv = some b →
      rs₁.length = rs₂.length →
      rs₂.Nodup →
      (∀ v ∈ rs₂, v ∉ rs₁ ∧ v ∉ g.vars) →
      ∀ xs : List Fr, rs₁.map s.env = xs.map .native →
      ∃ env',
        Exec.assign s.env (rs₂.map fun v => (v, none))
          (if b then xs else rs₂.map fun _ => 0) = some env' ∧
        Exec.steps p (oracles H w)
          ((rs₁.zip rs₂).map fun (v₁, v₂) => .bind v₂ "" (.select g (.var v₁) (.const 0))) s =
            some { s with env := env' }
  | [], [], s, _, _, _, _, _, [], _ => ⟨s.env, by cases b <;> rfl, rfl⟩
  | [], [], _, _, _, _, _, _, _ :: _, hxs => by simp at hxs
  | _ :: _, _, _, _, _, _, _, _, [], hxs => by simp at hxs
  | [], _ :: _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _, _, _ => by simp at hlen
  | v₁ :: rs₁, v₂ :: rs₂, s, hg, hb, hlen, hnd, hdisj, y :: ys, hxs => by
      simp only [List.map_cons, List.cons.injEq] at hxs
      have hnd' := List.nodup_cons.mp hnd
      have hv2 := hdisj v₂ (List.mem_cons_self ..)
      have hv2_notin_rs1 : v₂ ∉ rs₁ := fun hm => hv2.1 (List.mem_cons_of_mem _ hm)
      have hv2_notin_g : v₂ ∉ g.vars := hv2.2
      have hdisj' : ∀ v ∈ rs₂, v ∉ rs₁ ∧ v ∉ g.vars := fun v hv =>
        have h := hdisj v (List.mem_cons_of_mem _ hv)
        ⟨fun hm => h.1 (List.mem_cons_of_mem _ hm), h.2⟩
      let x : Fr := if b then y else 0
      let s1 : Exec.State ω LedgerState := { s with env := s.env.set v₂ x }
      have hg1 : g.eval p s1.env = some gv := by
        rw [eval_congr_of (e₁ := s1.env) (e₂ := s.env) fun u hu => by
          have : u ≠ v₂ := fun heq => hv2_notin_g (heq ▸ hu)
          simp [s1, Env.set, Env.setVal, this]]
        exact hg
      have hsel : (Expr.select g (.var v₁) (.const 0)).eval p s.env = some x :=
        eval_select_bool p s.env g (.var v₁) (.const 0) hg hb
          (by simp [hxs.1, Zkir.Value.asNative]) rfl
      have hmap : rs₁.map s1.env = rs₁.map s.env := by
        apply List.map_congr_left
        intro u hu
        have hne : u ≠ v₂ := fun heq => hv2_notin_rs1 (heq ▸ hu)
        simp [s1, Env.set, Env.setVal, hne]
      obtain ⟨env', ha', hst'⟩ :=
        bindSelectPairs_steps H p w g gv b rs₁ rs₂ s1 hg1 hb (by simpa using hlen) hnd'.2 hdisj'
          ys (by rw [hmap]; exact hxs.2)
      refine ⟨env', ?_, ?_⟩
      · cases b <;> simpa [x, Exec.assign, s1] using ha'
      · simpa [Exec.steps, Exec.step, hsel, x, List.zip_cons_cons, s1] using hst'

private theorem findEntry_some {ops : List (Op Expr)} {g : Expr} {rs : List Var}
    {cache : List QEntry} {e : QEntry} (hf : findEntry ops g rs cache = some e) :
    e ∈ cache ∧ sameQueryOps e.ops ops = true ∧ (e.guard = g ∨ e.guard = .const 1) ∧
      safePairs g e.rs rs = true := by
  simp only [findEntry] at hf
  cases h1 : cache.find? (fun e => sameQueryOps e.ops ops && (e.guard == g) && safePairs g e.rs rs) with
  | some e1 =>
      rw [h1] at hf; simp only [Option.some.injEq] at hf; subst hf
      have hp := List.find?_some h1
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact ⟨List.mem_of_find?_eq_some h1, hp.1.1, Or.inl hp.1.2, hp.2⟩
  | none =>
      rw [h1] at hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact ⟨List.mem_of_find?_eq_some hf, hp.1.1, Or.inr hp.1.2, hp.2⟩

private theorem safePairs_parts {g : Expr} {rs₁ rs₂ : List Var} (h : safePairs g rs₁ rs₂ = true) :
    rs₁.length = rs₂.length ∧ ∀ v ∈ rs₂, v ∉ rs₁ ∧ v ∉ g.vars := by
  simp [safePairs, List.any_eq_false] at h
  exact ⟨h.1, h.2⟩

private theorem hitStmts_sound {H : Hooks} {p : Prims} {w : WitnessOracle ω LedgerState}
    {cache : List QEntry} {s : Exec.State ω LedgerState} {g : Expr} {rs : List Var} {ops : List (Op Expr)}
    {e : QEntry}
    (hqwf : s.ledger.WF)
    (hinv : CacheInv H p s.env s.ledger cache)
    (hlp : (IR.ledgerProblem rs ops).isNone = true)
    (hne : ops.isEmpty = false)
    (hrn : ∀ v ∈ rs, ∃ x, s.env v = .native x)
    (hf : findEntry ops g rs cache = some e) :
    (Exec.steps p (oracles H w) (hitStmts e g rs) s).map Exec.State.obs =
      (Exec.step p (oracles H w) s (.ledger g rs ops)).map Exec.State.obs := by
  obtain ⟨hmem, hsame, hgd, hsp⟩ := findEntry_some hf
  obtain ⟨hlen_rs, hdisj_rs⟩ := safePairs_parts hsp
  have hei := hinv e hmem
  obtain ⟨hres_vars, hrs_nd, _⟩ := ledgerProblem_parts hlp
  obtain ⟨gv1, b1, hgv1, hbv1, hbl1, htrue1, hfalse1⟩ := hei.guard_ok
  have hdisj_plain : ∀ v ∈ rs, v ∉ e.rs := fun v hv => (hdisj_rs v hv).1
  have hblank2 : ∀ op ∈ ops, (Expr.evalList p s.env (op.blank.encode Expr.const)).isSome = true :=
    sameQueryOp_mem_blank_isSome p s.env hsame hbl1
  have hnotempty : (rs.isEmpty && ops.isEmpty) = false := by simp [hne]
  by_cases heqg : e.guard = g
  · subst heqg
    simp only [hitStmts, beq_self_eq_true, ↓reduceIte]
    cases b1
    · have hrs_z : e.rs.map s.env = (rs.map fun _ => (0 : Fr)).map .native := by
        rw [hfalse1 rfl, List.map_map]
        simp only [Function.comp_def, List.map_const', hlen_rs]
      obtain ⟨env', ha', hsteps⟩ := bindPairs_steps H p w e.rs rs _ s hrs_z hlen_rs hrs_nd hdisj_plain
      rw [hsteps]
      have hlg : (ledgerGroups p env' false ops).isSome = true :=
        ledgerGroups_isSome_of_blank p env' false ops
          (allResults_native hres_vars (natives_of_map (assign_reads hrs_nd ha'))) (fun op hop => by
          rw [evalList_congr_blank p op (fun v hv => assign_frame ha' v (by
            simpa using (ledgerProblem_parts hlp).2.2 op hop v hv))]
          exact hblank2 op hop)
      obtain ⟨lg, hlg'⟩ := Option.isSome_iff_exists.mp hlg
      simp [Exec.step, hgv1, hnotempty, hbv1, ha', hlg', Exec.State.obs]
    · obtain ⟨req1, vals, hreq1, hor1, hrs_vals⟩ := htrue1 rfl
      obtain ⟨env', ha', hsteps⟩ := bindPairs_steps H p w e.rs rs _ s hrs_vals hlen_rs hrs_nd hdisj_plain
      rw [hsteps]
      obtain ⟨req2, hreq2⟩ := request_sameQueryOps p s.env hsame (allResults_native hres_vars hrn) hreq1
      have hor2 : ledgerOracle H req2 s.ledger = some (vals, s.ledger) :=
        roQuery_same_oracle hei.ro hsame hqwf hqwf rfl hreq1 hreq2 hor1
      have hlg : (ledgerGroups p env' true ops).isSome = true :=
        ledgerGroups_isSome_of_blank p env' true ops
          (allResults_native hres_vars (natives_of_map (assign_reads hrs_nd ha'))) (fun op hop => by
          rw [evalList_congr_blank p op (fun v hv => assign_frame ha' v (by
            simpa using (ledgerProblem_parts hlp).2.2 op hop v hv))]
          exact hblank2 op hop)
      obtain ⟨lg, hlg'⟩ := Option.isSome_iff_exists.mp hlg
      simp [Exec.step, hgv1, hnotempty, hbv1, hreq2, oracles, hor2, ha', hlg', Exec.State.obs]
  · have he_one : e.guard = .const 1 := by
      rcases hgd with h | h
      · exact absurd h heqg
      · exact h
    have hbeq : (e.guard == g) = false := beq_false_of_ne heqg
    simp only [hitStmts, hbeq, Bool.false_eq_true, ↓reduceIte, Exec.steps, Option.bind_eq_bind]
    have h1 : e.guard.eval p s.env = some (1 : Fr) := by rw [he_one]; rfl
    rw [hgv1] at h1; cases h1
    have hb1t : b1 = true := by
      have : asBool (1 : Fr) = some true := rfl
      rw [this] at hbv1; cases hbv1; rfl
    subst hb1t
    obtain ⟨req1, vals, hreq1, hor1, hrs_vals⟩ := htrue1 rfl
    cases hg2 : g.eval p s.env with
    | none => simp [Exec.step, hg2]
    | some gv2 =>
        cases hbg2 : asBool gv2 with
        | none =>
            have hnr : ¬ Range.holds gv2 .bool := by
              by_cases h0 : gv2 = 0
              · rw [h0] at hbg2; cases hbg2
              · by_cases h1 : gv2 = 1
                · rw [h1] at hbg2; cases hbg2
                · simp [Range.holds, h0, h1]
            simp [Exec.step, hg2, hnr, hnotempty, hbg2]
        | some b2 =>
            have hr : Range.holds gv2 .bool := by
              by_cases h0 : gv2 = 0
              · simp [Range.holds, h0]
              · by_cases h1 : gv2 = 1
                · simp [Range.holds, h1]
                · simp [asBool, h0, h1] at hbg2
            have hcon : Exec.step p (oracles H w) s (.constrain g .bool) = some s := by
              simp [Exec.step, hg2, hr]
            simp only [hcon, Option.bind_some]
            obtain ⟨env', ha', hsteps⟩ :=
              bindSelectPairs_steps H p w g gv2 b2 e.rs rs s hg2 hbg2 hlen_rs hrs_nd hdisj_rs _ hrs_vals
            rw [hsteps]
            cases b2
            · simp only [Bool.false_eq_true, ↓reduceIte] at ha'
              have hlg : (ledgerGroups p env' false ops).isSome = true :=
                ledgerGroups_isSome_of_blank p env' false ops
                  (allResults_native hres_vars (natives_of_map (assign_reads hrs_nd ha'))) (fun op hop => by
                  rw [evalList_congr_blank p op (fun v hv => assign_frame ha' v (by
                    simpa using (ledgerProblem_parts hlp).2.2 op hop v hv))]
                  exact hblank2 op hop)
              obtain ⟨lg, hlg'⟩ := Option.isSome_iff_exists.mp hlg
              simp [Exec.step, hg2, hnotempty, hbg2, ha', hlg', Exec.State.obs]
            · simp only [↓reduceIte] at ha'
              obtain ⟨req2, hreq2⟩ := request_sameQueryOps p s.env hsame (allResults_native hres_vars hrn) hreq1
              have hor2 : ledgerOracle H req2 s.ledger = some (vals, s.ledger) :=
                roQuery_same_oracle hei.ro hsame hqwf hqwf rfl hreq1 hreq2 hor1
              have hlg : (ledgerGroups p env' true ops).isSome = true :=
                ledgerGroups_isSome_of_blank p env' true ops
                  (allResults_native hres_vars (natives_of_map (assign_reads hrs_nd ha'))) (fun op hop => by
                  rw [evalList_congr_blank p op (fun v hv => assign_frame ha' v (by
                    simpa using (ledgerProblem_parts hlp).2.2 op hop v hv))]
                  exact hblank2 op hop)
              obtain ⟨lg, hlg'⟩ := Option.isSome_iff_exists.mp hlg
              simp [Exec.step, hg2, hnotempty, hbg2, hreq2, oracles, hor2, ha', hlg', Exec.State.obs]

/-! ### Top-level pass correctness (`go_steps`, `soundLedger`, `checkLedger`) -/

/-- A statement asking the witness `name`, plain or typed, keeps the ledger well formed and its
    state unchanged. -/
private theorem witness_keeps_state_wf {ω : Type} {H : Hooks} {w : WitnessOracle ω LedgerState}
    (hw : WitnessesOK w) (s r : Exec.State ω LedgerState)
    (p : Prims) {st : Stmt} {name : String} (hn : st.witnessName? = some name)
    (hs : Exec.step p (oracles H w) s st = some r) (hq : s.ledger.WF) :
    r.ledger.WF ∧ r.ledger.state = s.ledger.state := by
  refine step_asks_rel p (oracles H w) (fun l l' => l.WF → l'.WF ∧ l'.state = l.state)
    (fun _ h => ⟨h, rfl⟩) ?_ hn hs hq
  intro argVals x l vals x' l' hwn hql
  cases hc : witnessClass name with
  | isolated =>
      have hkl := (hw.isolated hc).keepsLedger _ _ _ _ _ _ hwn
      rw [hkl]; exact ⟨hql, rfl⟩
  | user =>
      have hkl := (hw.user hc).keepsLedger _ _ _ _ _ _ hwn
      rw [hkl]; exact ⟨hql, rfl⟩
  | zswapOutput =>
      obtain ⟨gf, hgf, _⟩ := hw.zswapOutput hc
      have hwn' : w name argVals x l = some (vals, x', l') := hwn
      rw [hgf] at hwn'
      simp only [Option.map_eq_some_iff] at hwn'
      obtain ⟨⟨rv, xv, cv⟩, _, he⟩ := hwn'
      simp only [Prod.mk.injEq] at he
      obtain ⟨_, _, rfl⟩ := he
      exact ⟨hql, rfl⟩

/-- A statement that is not a ledger statement keeps the ledger well formed and its state
    unchanged. -/
private theorem step_keeps_wf {ω : Type} {H : Hooks} {w : WitnessOracle ω LedgerState}
    (hw : WitnessesOK w) {p : Prims} {s r : Exec.State ω LedgerState} {st : Stmt}
    (hst : ∀ g rs ops, st ≠ .ledger g rs ops) (hstT : ∀ g rs ops, st ≠ .ledgerTyped g rs ops)
    (hs : Exec.step p (oracles H w) s st = some r) (hq : s.ledger.WF) :
    r.ledger.WF ∧ r.ledger.state = s.ledger.state := by
  cases hn : st.witnessName? with
  | some name => exact witness_keeps_state_wf hw s r p hn hs hq
  | none =>
      have h := step_ledger_same p _ hs hst
        (fun _ _ _ _ _ hd => by subst hd; simp [Stmt.witnessName?] at hn) hstT
        (fun _ _ _ _ _ hd => by subst hd; simp [Stmt.witnessName?] at hn)
      rw [h]; exact ⟨hq, rfl⟩

private theorem hitStmts_steps_frame (p : Prims) (O : Exec.Oracles ω LedgerState)
    {e : QEntry} {g : Expr} {rs : List Var} {s r : Exec.State ω LedgerState}
    (hs : Exec.steps p O (hitStmts e g rs) s = some r) :
    r.ledger = s.ledger ∧ ∀ w, w ∉ rs → r.env w = s.env w := by
  have hpairs : ∀ (ps : List (Var × Var)) (f : Var × Var → Expr) (st0 st1 : Exec.State ω LedgerState),
      (∀ pair ∈ ps, pair.2 ∈ rs) →
      Exec.steps p O (ps.map fun pair => .bind pair.2 "" (f pair)) st0 = some st1 →
      st1.ledger = st0.ledger ∧ ∀ w, w ∉ rs → st1.env w = st0.env w := by
    intro ps f st0 st1 hmem hst
    induction ps generalizing st0 with
    | nil => simp [Exec.steps] at hst; subst hst; exact ⟨rfl, fun _ _ => rfl⟩
    | cons pair ps ih =>
        simp only [List.map_cons, Exec.steps, Exec.step, Option.bind_eq_bind, Option.pure_def] at hst
        cases hv : (f pair).eval p st0.env with
        | none => simp [hv] at hst
        | some x =>
            simp only [hv, Option.bind_some] at hst
            obtain ⟨hl, he⟩ := ih _ (fun q hq => hmem q (List.mem_cons_of_mem _ hq)) hst
            refine ⟨hl, fun w hw => ?_⟩
            rw [he w hw]
            have hne : w ≠ pair.2 := fun heq => hw (heq ▸ hmem pair (List.mem_cons_self ..))
            simp [Env.set, hne]
  have hz : ∀ pair ∈ e.rs.zip rs, pair.2 ∈ rs := fun pair hp =>
    (List.of_mem_zip hp).2
  simp only [hitStmts] at hs
  split at hs
  · exact hpairs _ _ s r hz hs
  · simp only [Exec.steps, Option.bind_eq_bind] at hs
    cases hcon : Exec.step p O s (.constrain g .bool) with
    | none => simp [hcon] at hs
    | some s1 =>
        simp only [hcon, Option.bind_some] at hs
        have hcon' : s1 = s := by
          simp only [Exec.step, Option.bind_eq_bind, Option.pure_def] at hcon
          cases hg : g.eval p s.env with
          | none => simp [hg] at hcon
          | some gv =>
              simp only [hg, Option.bind_some] at hcon
              split at hcon <;> simp at hcon
              exact hcon.symm
        subst s1
        exact hpairs _ _ s r hz hs

private theorem step_ledger_ro_wf {H : Hooks} {w : WitnessOracle ω LedgerState}
    {p : Prims} {s r : Exec.State ω LedgerState} {g : Expr} {rs : List Var} {ops : List (Op Expr)}
    (hq : s.ledger.WF) (hro : isReadOnlyQuery ops = true)
    (hs : Exec.step p (oracles H w) s (.ledger g rs ops) = some r) :
    r.ledger = s.ledger ∧ r.ledger.WF := by
  rcases step_ledger_cases p (oracles H w) hs with ⟨_, rfl⟩ | ⟨_, _, ⟨_, hl, _⟩ | ⟨_, req, _, hreq, hor, _⟩⟩
  · exact ⟨rfl, hq⟩
  · rw [hl]; exact ⟨rfl, hq⟩
  · have hrq := roQuery_preserves_state hro hq hreq hor
    rw [hrq]; exact ⟨rfl, hq⟩

private theorem step_ledger_wf {H : Hooks} {w : WitnessOracle ω LedgerState}
    {p : Prims} {s r : Exec.State ω LedgerState} {g : Expr} {rs : List Var} {ops : List (Op Expr)}
    (hq : s.ledger.WF)
    (hs : Exec.step p (oracles H w) s (.ledger g rs ops) = some r) :
    r.ledger.WF := by
  rcases step_ledger_cases p (oracles H w) hs with ⟨_, rfl⟩ | ⟨_, _, ⟨_, hl, _⟩ | ⟨_, _, _, _, hor, _⟩⟩
  · exact hq
  · rw [hl]; exact hq
  · exact ledgerOracle_wf hor

private theorem ledgerProblem_hitStmts {g : Expr} {rs₂ : List Var} {e : QEntry} :
    ∀ s ∈ hitStmts e g rs₂, s.ledgerProblem.isNone = true := by
  intro s hs
  simp only [hitStmts] at hs
  split at hs
  · simp only [List.mem_map] at hs
    obtain ⟨_, _, rfl⟩ := hs; rfl
  · simp only [List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨_, _, rfl⟩ <;> rfl

private theorem step_ledgerTyped_wf {H : Hooks} {w : WitnessOracle ω LedgerState}
    {p : Prims} {s r : Exec.State ω LedgerState} {g : Expr} {reads : List (Var × Zkir.IrType × List Var)}
    {ops : List (Op Expr)} (hq : s.ledger.WF)
    (hs : Exec.step p (oracles H w) s (.ledgerTyped g reads ops) = some r) :
    r.ledger.WF := by
  rcases step_ledgerTyped_cases p (oracles H w) hs with ⟨_, rfl⟩ | ⟨_, _, ⟨_, hl, _⟩ | ⟨_, _, _, _, hor, _⟩⟩
  · exact hq
  · rw [hl]; exact hq
  · exact ledgerOracle_wf hor

/-- The hit test of `go`: the entry found, if its bindings are `bindable`. -/
private abbrev hitFor (typed : List Var) (ops : List (Op Expr)) (g : Expr) (rs : List Var)
    (cache : List QEntry) : Option QEntry :=
  (findEntry ops g rs cache).filter fun e =>
    bindable typed rs (e.rs.map fun v => if e.guard == g then .var v else .select g (.var v) (.const 0))

private theorem go_ledgerProblem (typed : List Var) :
    ∀ (cache : List QEntry) (stmts : List Stmt),
      (∀ s ∈ stmts, s.ledgerProblem.isNone = true) →
      ∀ s' ∈ go typed cache stmts, s'.ledgerProblem.isNone = true
  | _, [], _, _, h => by simp [go] at h
  | cache, st :: stmts, hwf, s', hs => by
      have hst := hwf st (List.mem_cons_self ..)
      have hrest : ∀ s ∈ stmts, s.ledgerProblem.isNone = true := fun s h =>
        hwf s (List.mem_cons_of_mem _ h)
      cases st with
      | bind | assert | constrain | witness | bindVal | constrainEq | unpack | witnessTyped
      | ledgerTyped =>
          simp only [go, List.mem_cons] at hs
          rcases hs with rfl | hs'
          · exact hst
          · exact go_ledgerProblem typed _ stmts hrest s' hs'
      | ledger g rs ops =>
          simp only [go] at hs
          by_cases hc : ((IR.ledgerProblem rs ops).isNone && !ops.isEmpty && isReadOnlyQuery ops) = true
          · simp only [hc, ↓reduceIte] at hs
            cases hf : hitFor typed ops g rs cache with
            | none =>
                simp only [hitFor] at hf
                simp only [hf, List.mem_cons] at hs
                rcases hs with rfl | hs'
                · exact hst
                · exact go_ledgerProblem typed _ stmts hrest s' hs'
            | some e =>
                simp only [hitFor] at hf
                rw [hf] at hs
                simp only [List.mem_append] at hs
                rcases hs with h1 | h2
                · exact ledgerProblem_hitStmts s' h1
                · exact go_ledgerProblem typed _ stmts hrest s' h2
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs
            simp only [List.mem_cons] at hs
            rcases hs with rfl | hs'
            · exact hst
            · exact go_ledgerProblem typed _ stmts hrest s' hs'

private theorem go_steps (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    (hw : WitnessesOK w) (typed : List Var) :
    ∀ (stmts : List Stmt) (cache : List QEntry) (s : Exec.State ω LedgerState),
      (∀ st ∈ stmts, ∀ v ∈ st.typedDefs, v ∈ typed) →
      Env.NativesExcept s.env typed →
      s.ledger.WF →
      CacheInv H p s.env s.ledger cache →
      (Exec.steps p (oracles H w) (go typed cache stmts) s).map Exec.State.obs =
        (Exec.steps p (oracles H w) stmts s).map Exec.State.obs
  | [], _, _, _, _, _, _ => rfl
  | st :: stmts, cache, s, hsub, hnat, hq, hinv => by
      have hsub' : ∀ st' ∈ stmts, ∀ v ∈ st'.typedDefs, v ∈ typed := fun st' h =>
        hsub st' (List.mem_cons_of_mem _ h)
      -- The statement is kept and the scan goes on with `cache'`.
      have emit : ∀ cache', go typed cache (st :: stmts) = st :: go typed cache' stmts →
          (∀ s1, Exec.step p (oracles H w) s st = some s1 →
            s1.ledger.WF ∧ CacheInv H p s1.env s1.ledger cache') →
          (Exec.steps p (oracles H w) (go typed cache (st :: stmts)) s).map Exec.State.obs =
            (Exec.steps p (oracles H w) (st :: stmts) s).map Exec.State.obs := by
        intro cache' he hk
        rw [he]
        simp only [Exec.steps, Option.bind_eq_bind]
        cases h1 : Exec.step p (oracles H w) s st with
        | none => rfl
        | some s1 =>
            simp only [Option.bind_some]
            obtain ⟨hq1, hinv1⟩ := hk s1 h1
            exact go_steps H p w hw typed stmts cache' s1 hsub'
              (step_nativesExcept hnat (hsub st (List.mem_cons_self ..)) h1) hq1 hinv1
      -- Any other statement: entries mentioning what it binds are forgotten.
      have keep : (∀ g rs ops, st ≠ .ledger g rs ops) → (∀ g rs ops, st ≠ .ledgerTyped g rs ops) →
          go typed cache (st :: stmts) = st :: go typed (keepDisjoint cache st.binds) stmts →
          (Exec.steps p (oracles H w) (go typed cache (st :: stmts)) s).map Exec.State.obs =
            (Exec.steps p (oracles H w) (st :: stmts) s).map Exec.State.obs := by
        intro hst hstT he
        refine emit _ he fun s1 h1 => ?_
        obtain ⟨hq1, hst1⟩ := step_keeps_wf hw hst hstT h1 hq
        exact ⟨hq1, keepDisjoint_inv _ hinv hq1 hst1 fun x hx =>
          step_env_frame p _ h1 x (by rwa [Stmt.lrBinds_eq_binds])⟩
      cases st with
      | bind | assert | constrain | witness | bindVal | constrainEq | unpack | witnessTyped =>
          exact keep (by simp) (by simp) (by simp [go])
      | ledgerTyped g reads ops =>
          exact emit [] (by simp [go]) fun s1 h1 => ⟨step_ledgerTyped_wf hq h1, fun _ hx => by simp at hx⟩
      | ledger g rs ops =>
          by_cases hcond : ((IR.ledgerProblem rs ops).isNone && !ops.isEmpty && isReadOnlyQuery ops) = true
          · have hcond' := hcond
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond'
            obtain ⟨⟨hlp, hne⟩, hro⟩ := hcond'
            cases hf : hitFor typed ops g rs cache with
            | some e =>
                have hgo : go typed cache (.ledger g rs ops :: stmts) =
                    hitStmts e g rs ++ go typed (keepDisjoint cache rs) stmts := by
                  simp only [hitFor] at hf
                  simp only [go, hcond, ↓reduceIte, hf]
                obtain ⟨hf, hbd⟩ := Option.filter_eq_some_iff.mp hf
                simp only [bindable, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hbd
                have hrn : ∀ v ∈ rs, ∃ x, s.env v = .native x := fun v hv =>
                  hnat v fun ht => hbd.1 v hv (by simpa using ht)
                rw [hgo, steps_append]
                have hhit := hitStmts_sound (H := H) (p := p) (w := w) hq hinv hlp hne hrn hf
                simp only [Exec.steps, Option.bind_eq_bind]
                cases hL : Exec.steps p (oracles H w) (hitStmts e g rs) s with
                | none =>
                    cases hR : Exec.step p (oracles H w) s (.ledger g rs ops) with
                    | none => simp
                    | some _ => rw [hL, hR] at hhit; simp at hhit
                | some s1 =>
                    cases hR : Exec.step p (oracles H w) s (.ledger g rs ops) with
                    | none => rw [hL, hR] at hhit; simp at hhit
                    | some s2 =>
                        rw [hL, hR] at hhit
                        simp only [Option.map_some, Option.some.injEq] at hhit
                        simp only [Option.bind_some]
                        obtain ⟨hq1l, henv⟩ := hitStmts_steps_frame p (oracles H w) hL
                        have hq1 : s1.ledger.WF ∧ s1.ledger.state = s.ledger.state := by
                          rw [hq1l]; exact ⟨hq, rfl⟩
                        have hinv1 := keepDisjoint_inv rs hinv hq1.1 hq1.2 henv
                        have hnat1 : Env.NativesExcept s1.env typed := by
                          have he : s1.env = s2.env := by
                            simp only [Exec.State.obs, Prod.mk.injEq] at hhit; exact hhit.1
                          rw [he]
                          exact step_nativesExcept hnat (hsub _ (List.mem_cons_self ..)) hR
                        rw [go_steps H p w hw typed stmts (keepDisjoint cache rs) s1 hsub' hnat1 hq1.1 hinv1]
                        exact steps_obs p (oracles H w) stmts hhit
            | none =>
                have hgo : go typed cache (.ledger g rs ops :: stmts) = .ledger g rs ops ::
                    go typed (if varDisjoint g.vars rs then
                        { guard := g, rs, ops, vars := g.vars ++ rs ++ opsBlankVars ops } :: keepDisjoint cache rs
                      else keepDisjoint cache rs) stmts := by
                  simp only [hitFor] at hf
                  simp only [go, hcond, ↓reduceIte, hf]
                refine emit _ hgo fun s1 h1 => ?_
                have henv : ∀ x, x ∉ rs → s1.env x = s.env x := fun x hx =>
                  step_env_frame p _ h1 x (by simpa [Stmt.lrBinds] using hx)
                obtain ⟨hqeq, hq1wf⟩ := step_ledger_ro_wf hq hro h1
                have hinv_tail : CacheInv H p s1.env s1.ledger (keepDisjoint cache rs) :=
                  keepDisjoint_inv rs hinv hq1wf (by rw [hqeq]) henv
                by_cases hvd : varDisjoint g.vars rs = true
                · simp only [hvd, ↓reduceIte]
                  have hgdisj : ∀ x ∈ g.vars, x ∉ rs := (varDisjoint_iff g.vars rs).mp hvd
                  have hinv_new : EntryInv H p s1.env s1.ledger
                      { guard := g, rs, ops, vars := g.vars ++ rs ++ opsBlankVars ops } := by
                    refine ⟨hlp, hne, hro, rfl, ?_⟩
                    obtain ⟨hres_vars, hrs_nd, hbl_disj⟩ := ledgerProblem_parts hlp
                    rcases step_ledger_cases p (oracles H w) h1 with
                      ⟨hem, _⟩ | ⟨gv, hg, ⟨hb, hl, hass, hlg⟩ | ⟨hb, req, vals, hreq, hor, hass, hlg⟩⟩
                    · simp [hne] at hem
                    · have hg1 : g.eval p s1.env = some gv := by
                        rw [eval_congr_of (e₁ := s1.env) (e₂ := s.env) fun x hx => henv x (hgdisj x hx)]
                        exact hg
                      have hbl0 := ledgerGroups_implies_blank p s.env s1.env false hlp henv hlg
                      have hbl1 : ∀ op ∈ ops, (Expr.evalList p s1.env (op.blank.encode Expr.const)).isSome = true := by
                        intro op hop
                        rw [evalList_congr_blank p op (fun x hx => henv x (hbl_disj op hop x hx))]
                        exact hbl0 op hop
                      refine ⟨gv, false, hg1, hb, hbl1, (fun h => by cases h), fun _ => ?_⟩
                      rw [assign_reads hrs_nd hass, List.map_map]; rfl
                    · have hg1 : g.eval p s1.env = some gv := by
                        rw [eval_congr_of (e₁ := s1.env) (e₂ := s.env) fun x hx => henv x (hgdisj x hx)]
                        exact hg
                      have hbl0 := ledgerGroups_implies_blank p s.env s1.env true hlp henv hlg
                      have hbl1 : ∀ op ∈ ops, (Expr.evalList p s1.env (op.blank.encode Expr.const)).isSome = true := by
                        intro op hop
                        rw [evalList_congr_blank p op (fun x hx => henv x (hbl_disj op hop x hx))]
                        exact hbl0 op hop
                      have hreq1 : Exec.request p s1.env ops = some req :=
                        request_congr_blank p ops
                            (allResults_native hres_vars (natives_of_map (assign_reads hrs_nd hass)))
                          (fun op hop w hw => (henv w (hbl_disj op hop w hw)).symm) hreq
                      have hrq := roQuery_preserves_state hro hq hreq hor
                      have hor1 : ledgerOracle H req s1.ledger = some (vals, s1.ledger) := by
                        dsimp only [oracles] at hor
                        rw [hqeq] at hor ⊢
                        exact hor
                      refine ⟨gv, true, hg1, hb, hbl1, (fun _ => ⟨req, vals, hreq1, hor1, assign_reads hrs_nd hass⟩),
                        fun h => by cases h⟩
                  have hinv1 : CacheInv H p s1.env s1.ledger
                      ({ guard := g, rs, ops, vars := g.vars ++ rs ++ opsBlankVars ops } :: keepDisjoint cache rs) := by
                    intro e he
                    rcases List.mem_cons.mp he with rfl | hm
                    · exact hinv_new
                    · exact hinv_tail e hm
                  exact ⟨hq1wf, hinv1⟩
                · simp only [hvd, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨hq1wf, hinv_tail⟩
          · exact emit [] (by simp only [go, hcond, Bool.false_eq_true, ↓reduceIte])
              fun s1 h1 => ⟨step_ledger_wf hq h1, fun _ hx => by simp at hx⟩

end LedgerQueryReuse

/-- `Circuit.ledgerQueryReuse` is sound against the modelled ledger (`Pass.SoundLedger`). -/
theorem Circuit.ledgerQueryReuse_soundLedger : Pass.SoundLedger Circuit.ledgerQueryReuse := by
  refine ⟨fun {ω} H p w hw c inputs pr σ hσ => ?_⟩
  simp only [Exec.run, Circuit.ledgerQueryReuse, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      have hs := LedgerQueryReuse.go_steps H p w hw c.typedVars c.body.toList [] ⟨env0, [], [], [], pr, σ⟩
        c.typedDefs_typedVars (c.bindInputs_typedVars hb) hσ (fun _ hx => by simp at hx)
      cases h1 : Exec.steps p (oracles H w) (LedgerQueryReuse.go c.typedVars [] c.body.toList) ⟨env0, [], [], [], pr, σ⟩ with
      | none =>
          cases h2 : Exec.steps p (oracles H w) c.body.toList ⟨env0, [], [], [], pr, σ⟩ with
          | none => simp
          | some _ => rw [h1, h2] at hs; simp at hs
      | some r1 =>
          cases h2 : Exec.steps p (oracles H w) c.body.toList ⟨env0, [], [], [], pr, σ⟩ with
          | none => rw [h1, h2] at hs; simp at hs
          | some r2 =>
              rw [h1, h2] at hs
              simp only [Option.map_some, Option.some.injEq, Exec.State.obs, Prod.mk.injEq] at hs
              obtain ⟨henv, hpriv, hprv, hled⟩ := hs
              simp only [Option.bind_some, henv]
              cases evalOutputs p r2.env c.outputs with
              | none => simp
              | some outs => simp [Exec.Result.ledgerObservable, hpriv, hprv, hled]

/-- `Circuit.ledgerQueryReuse` preserves ledger well-formedness (`Pass.KeepsLedger`). -/
theorem Circuit.ledgerQueryReuse_checkLedger : Pass.KeepsLedger Circuit.ledgerQueryReuse := fun c h => by
  rw [LedgerWF.Circuit.checkLedger_ok_iff] at h ⊢
  intro s' hs
  exact Option.isNone_iff_eq_none.mp
    (LedgerQueryReuse.go_ledgerProblem c.typedVars [] c.body.toList (fun s hmem => by simp [h s hmem]) s'
      (by simpa [Circuit.ledgerQueryReuse] using hs))

end Damp.IR
