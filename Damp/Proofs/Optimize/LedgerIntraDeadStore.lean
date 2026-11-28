/-
Soundness and ledger well-formedness of `Circuit.ledgerIntraDeadStore`
(`Damp/Optimize/LedgerIntraDeadStore.lean`, `Pass.SoundLedger`, `Pass.KeepsLedger`).
-/
import Damp.Optimize.LedgerIntraDeadStore
import Damp.Proofs.Optimize.LedgerBatchPath
import Damp.Proofs.Optimize.LedgerPeephole
import Damp.Proofs.Optimize.LedgerCheck

namespace Damp.IR
open Damp.Impact Damp.Exec Damp.Ledger
open Damp.Zkir (Prims Group AlignAtom)

namespace LedgerIntraDeadStore

/-! ## Local monadic, `List.set`, and `assocSet` commutation helpers -/

private theorem bind_some_elim {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases hx : x with
  | none => simp [hx] at h
  | some a => exact ⟨a, rfl, by simpa [hx] using h⟩

private theorem request_append (p : Prims) (env : Env) :
    ∀ a b : List (Op Expr),
      Exec.request p env (a ++ b) =
        (Exec.request p env a).bind fun ra => (Exec.request p env b).map (ra ++ ·)
  | [], b => by
      simp only [List.nil_append, Exec.request, Option.bind_some]
      cases Exec.request p env b <;> rfl
  | op :: a, b => by
      simp only [List.cons_append, Exec.request, Option.bind_eq_bind]
      cases op.mapM (Expr.eval p env) with
      | none => simp
      | some _ =>
          simp only [Option.bind_some, request_append p env a b]
          cases Exec.request p env a with
          | none => simp
          | some _ =>
              simp only [Option.bind_some]
              cases Exec.request p env b <;> simp [Option.pure_def]

private theorem request_append_map_toR (p : Prims) (env : Env) (a b : List (Op Expr)) :
    (Exec.request p env (a ++ b)).bind (List.mapM Op.toR) =
      ((Exec.request p env a).bind (List.mapM Op.toR)).bind fun ra =>
        ((Exec.request p env b).bind (List.mapM Op.toR)).map (ra ++ ·) := by
  rw [request_append p env a b]
  cases Exec.request p env a with
  | none => rfl
  | some reqa =>
      simp only [Option.bind_some]
      cases Exec.request p env b with
      | none => simp
      | some reqb =>
          simp only [Option.map_some, Option.bind_some, List.mapM_append, Option.bind_eq_bind]
          cases reqa.mapM Op.toR <;> cases reqb.mapM Op.toR <;> simp

private theorem ledgerGroups_append (p : Prims) (env : Env) (act : Bool) :
    ∀ a b : List (Op Expr),
      ledgerGroups p env act (a ++ b) =
        (ledgerGroups p env act a).bind fun ga => (ledgerGroups p env act b).map (ga ++ ·)
  | [], b => by
      simp only [List.nil_append, ledgerGroups, Option.bind_some]
      cases ledgerGroups p env act b <;> rfl
  | op :: a, b => by
      simp only [List.cons_append, ledgerGroups, Option.bind_eq_bind]
      cases Expr.evalList p env (op.encode Expr.const) with
      | none => simp
      | some _ =>
          simp only [Option.bind_some, ledgerGroups_append p env act a b]
          cases ledgerGroups p env act a with
          | none => simp
          | some _ =>
              simp only [Option.bind_some]
              cases ledgerGroups p env act b <;> simp [Option.pure_def]

private theorem list_set_comm {α : Type} :
    ∀ (l : List α) {i j : Nat} (_ : i ≠ j) (x y : α),
      (l.set i x).set j y = (l.set j y).set i x
  | [], _, _, _, _, _ => rfl
  | _ :: _, 0, 0, h, _, _ => absurd rfl h
  | _ :: _, 0, _ + 1, _, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _, _ => rfl
  | _ :: as, i + 1, j + 1, h, x, y => by
      simp only [List.set_cons_succ, list_set_comm as (by omega : i ≠ j) x y]

private theorem list_set_set_self {α : Type} :
    ∀ (l : List α) (i : Nat) (x y : α), (l.set i x).set i y = l.set i y
  | [], _, _, _ => rfl
  | _ :: _, 0, _, _ => rfl
  | _ :: as, i + 1, x, y => by simp only [List.set_cons_succ, list_set_set_self as i x y]

private theorem list_set_getElem_ne {α : Type} :
    ∀ (l : List α) {i j : Nat} (_ : j ≠ i) (x : α), (l.set i x)[j]? = l[j]?
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, h, _ => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: as, i + 1, j + 1, h, x => by
      simp only [List.set_cons_succ, List.getElem?_cons_succ]
      exact list_set_getElem_ne as (by omega : j ≠ i) x

private theorem assocSet_assocSet_self {κ ν : Type} [DecidableEq κ] (k : κ) (v1 v2 : ν) :
    ∀ m : List (κ × ν), assocSet k v2 (assocSet k v1 m) = assocSet k v2 m
  | [] => by simp [assocSet]
  | (a, _) :: rest => by
      simp only [assocSet]
      by_cases h : a = k
      · subst h; simp [assocSet]
      · simp [assocSet, h, assocSet_assocSet_self k v1 v2 rest]

private theorem assocSet_comm_of_present {κ ν : Type} [DecidableEq κ] {k k' : κ} (hne : k' ≠ k)
    (v w : ν) :
    ∀ {m : List (κ × ν)}, (assocGet k m).isSome = true →
      assocSet k' w (assocSet k v m) = assocSet k v (assocSet k' w m)
  | [], h => by simp [assocGet] at h
  | (a, _) :: rest, h => by
      by_cases hk : a = k
      · subst hk
        simp only [assocSet, ite_true, hne.symm, ite_false]
      · by_cases hk' : a = k'
        · subst hk'
          have hget : (assocGet k rest).isSome = true := by
            simp only [assocGet, hk, ite_false] at h; exact h
          simp only [assocSet, hk, ite_false, ite_true]
        · have hget : (assocGet k rest).isSome = true := by
            simp only [assocGet, hk, ite_false] at h; exact h
          simp only [assocSet, hk, hk', ite_false,
            assocSet_comm_of_present hne v w hget]

private theorem jclosed_of_zero_skip : ∀ rs : List ROp, (∀ r ∈ rs, r.skipMax = 0) → jclosed rs :=
  LedgerBatchPath.jclosed_of_zero_skip

private theorem isConst_vals_mapM (p : Prims) (env : Env) :
    ∀ (es : List Expr) (vs : List Fr),
      es.all (fun e => match e with | .const _ => true | _ => false) = true →
      es.mapM (fun | .const c => some (Fr.ofInt c) | _ => none) = some vs →
      es.mapM (Expr.eval p env) = some vs
  | [], _, _, h => by simp at h; subst h; rfl
  | .const _ :: es, vs, ha, h => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_some] at h ⊢
      obtain ⟨vs', hv, hvs⟩ := bind_some_elim h
      simp only [Option.pure_def, Option.some.injEq] at hvs; cases hvs
      simp only [List.all_cons, Bool.true_and] at ha
      simp only [Expr.eval, isConst_vals_mapM p env es vs' ha hv, Option.bind_some, Option.pure_def]
  | .var _ :: _, _, ha, _ | .add _ _ :: _, _, ha, _ | .mul _ _ :: _, _, ha, _
  | .neg _ :: _, _, ha, _ | .lt _ _ _ :: _, _, ha, _ | .eq _ _ :: _, _, ha, _
  | .select _ _ _ :: _, _, ha, _ | .hash _ :: _, _, ha, _ | .phash _ _ _ :: _, _, ha, _
  | .divmod _ _ _ :: _, _, ha, _ | .disclose _ :: _, _, ha, _ | .invalid _ :: _, _, ha, _ => by
      simp at ha

private theorem isConst_varsList :
    ∀ es : List Expr, es.all (fun e => match e with | .const _ => true | _ => false) = true →
      Expr.varsList es = []
  | [] => fun _ => rfl
  | e :: es => fun hc => by
      simp only [List.all_cons, Bool.and_eq_true] at hc
      cases e with
      | const _ => simp [Expr.varsList, Expr.vars, isConst_varsList es hc.2]
      | _ => simp at hc

private theorem constAV_vals_aux :
    ∀ (es : List Expr) (vs : List Fr),
      es.mapM (fun | .const c => some (Fr.ofInt c) | _ => none) = some vs →
      es.all (fun e => match e with | .const _ => true | _ => false) = true
  | [], _, _ => rfl
  | e :: es, _, h => by
      cases e with
      | const _ =>
          simp only [List.mapM_cons, Option.bind_eq_bind] at h
          obtain ⟨_, _, h1⟩ := bind_some_elim h
          obtain ⟨ys, hys, _⟩ := bind_some_elim h1
          simp [List.all_cons, constAV_vals_aux es ys hys]
      | _ => simp [List.mapM_cons] at h

private theorem constAV_push_blank_vars (st : Bool) {k : Aligned Expr} {kv : AV}
    (h : constAV k = some kv) :
    Expr.varsList ((Op.push st k).blank.encode Expr.const) = [] := by
  have hc : k.vals.all (fun e => match e with | .const _ => true | _ => false) = true := by
    unfold constAV at h
    obtain ⟨vs, hvs, _⟩ := bind_some_elim h
    exact constAV_vals_aux k.vals vs hvs
  have henc : (((Op.push st k).blank.encode Expr.const).all fun e =>
      match e with | .const _ => true | _ => false) = true := by
    simp only [Op.blank, Op.encode, Aligned.encode, List.all_cons, List.all_append,
      Bool.true_and, Bool.and_eq_true]
    exact ⟨by simp [List.all_eq_true], hc⟩
  exact isConst_varsList _ henc

/-! ## `DisjointMid` decomposition for `findAndDropOverwrite` -/

private inductive DisjointMid (kv : AV) : List (Op Expr) → Prop
  | nil : DisjointMid kv []
  | write {k2 v2 rest kv2} :
      constAV k2 = some kv2 →
      LedgerPeephole.disjointKey kv kv2 = true →
      DisjointMid kv rest →
      DisjointMid kv (.push false k2 :: .push true v2 :: .ins false 1 :: rest)
  | child1 {k' op1 rest kv'} :
      constAV k' = some kv' →
      LedgerBatchPath.isSimpleChildBody [op1] = true →
      LedgerPeephole.disjointKey kv kv' = true →
      DisjointMid kv rest →
      DisjointMid kv (.idx false true [k'] :: op1 :: .ins true 1 :: rest)
  | child3 {k' op1 op2 op3 rest kv'} :
      constAV k' = some kv' →
      LedgerBatchPath.isSimpleChildBody [op1, op2, op3] = true →
      LedgerPeephole.disjointKey kv kv' = true →
      DisjointMid kv rest →
      DisjointMid kv (.idx false true [k'] :: op1 :: op2 :: op3 :: .ins true 1 :: rest)

private theorem findAndDropOverwrite_spec (kv vv1 : AV) :
    ∀ (rest : List (Op Expr)) {v2 : Aligned Expr} {rest' : List (Op Expr)},
      findAndDropOverwrite kv vv1 rest = some (v2, rest') →
      ∃ mid k2 tail vv2,
        constAV k2 = some kv ∧
        constAV v2 = some vv2 ∧
        vv1.toHash.isSome = vv2.toHash.isSome ∧
        LedgerBatchPath.ruleCTailSafe tail = true ∧
        DisjointMid kv mid ∧
        rest = mid ++ [.push false k2, .push true v2, .ins false 1] ++ tail ∧
        rest' = mid ++ tail := by
  intro rest v2 rest' h
  unfold findAndDropOverwrite at h
  split at h
  · next k2 v2' tail =>
      cases hck2 : constAV k2 with
      | none => simp [hck2] at h
      | some kv2 =>
          simp only [hck2] at h
          by_cases heq : (kv2 == kv) = true
          · have hkv : kv2 = kv := (beq_iff_eq ..).mp heq
            subst hkv
            simp only [heq, ite_true] at h
            cases hcv2 : constAV v2' with
            | none => simp [hcv2] at h
            | some vv2 =>
                simp only [hcv2] at h
                by_cases hcond : ((vv1.toHash.isSome == vv2.toHash.isSome) &&
                    LedgerBatchPath.ruleCTailSafe tail) = true
                · simp only [hcond, ite_true, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  exact ⟨[], k2, tail, vv2, hck2, hcv2, hcond.1, hcond.2, .nil, rfl, rfl⟩
                · simp [hcond] at h
          · simp only [heq, Bool.false_eq_true, ite_false] at h
            by_cases hdj : LedgerPeephole.disjointKey kv kv2 = true
            · simp only [hdj, ite_true] at h
              obtain ⟨⟨vf, tail'⟩, hm, hpair⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at hpair
              obtain ⟨rfl, rfl⟩ := hpair
              obtain ⟨mid, k2', tl, vv2, hk2', hv2', hhs, hrc, hdm, hrest, hrest'⟩ :=
                findAndDropOverwrite_spec kv vv1 tail hm
              exact ⟨.push false k2 :: .push true v2' :: .ins false 1 :: mid, k2', tl, vv2,
                hk2', hv2', hhs, hrc, .write hck2 hdj hdm,
                by simp [hrest], by simp [hrest']⟩
            · simp [hdj] at h
  · next k' op1 tail =>
      by_cases hcb : LedgerBatchPath.isSimpleChildBody [op1] = true
      · simp only [hcb, ite_true] at h
        cases hck' : constAV k' with
        | none => simp [hck'] at h
        | some kv' =>
            simp only [hck'] at h
            by_cases hdj : LedgerPeephole.disjointKey kv kv' = true
            · simp only [hdj, ite_true] at h
              obtain ⟨⟨vf, tail'⟩, hm, hpair⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at hpair
              obtain ⟨rfl, rfl⟩ := hpair
              obtain ⟨mid, k2', tl, vv2, hk2', hv2', hhs, hrc, hdm, hrest, hrest'⟩ :=
                findAndDropOverwrite_spec kv vv1 tail hm
              exact ⟨.idx false true [k'] :: op1 :: .ins true 1 :: mid, k2', tl, vv2,
                hk2', hv2', hhs, hrc, .child1 hck' hcb hdj hdm,
                by simp [hrest], by simp [hrest']⟩
            · simp [hdj] at h
      · simp [hcb] at h
  · next k' op1 op2 op3 tail _ =>
      by_cases hcb : LedgerBatchPath.isSimpleChildBody [op1, op2, op3] = true
      · simp only [hcb, ite_true] at h
        cases hck' : constAV k' with
        | none => simp [hck'] at h
        | some kv' =>
            simp only [hck'] at h
            by_cases hdj : LedgerPeephole.disjointKey kv kv' = true
            · simp only [hdj, ite_true] at h
              obtain ⟨⟨vf, tail'⟩, hm, hpair⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at hpair
              obtain ⟨rfl, rfl⟩ := hpair
              obtain ⟨mid, k2', tl, vv2, hk2', hv2', hhs, hrc, hdm, hrest, hrest'⟩ :=
                findAndDropOverwrite_spec kv vv1 tail hm
              exact ⟨.idx false true [k'] :: op1 :: op2 :: op3 :: .ins true 1 :: mid, k2', tl, vv2,
                hk2', hv2', hhs, hrc, .child3 hck' hcb hdj hdm,
                by simp [hrest], by simp [hrest']⟩
            · simp [hdj] at h
      · simp [hcb] at h
  · cases h

private theorem disjointMid_noJumps {kv : AV} :
    ∀ {mid : List (Op Expr)}, DisjointMid kv mid → LedgerBatchPath.noJumps mid = true
  | _, .nil => rfl
  | _, .write _ _ hrest => by
      have ih := disjointMid_noJumps hrest
      simp only [LedgerBatchPath.noJumps, List.all_cons, Bool.true_and] at ih ⊢
      exact ih
  | _, .child1 _ hcb _ hrest => by
      have ih := disjointMid_noJumps hrest
      have hcbnj := LedgerBatchPath.isSimpleChildBody_noJumps _ hcb
      simp only [LedgerBatchPath.noJumps, List.all_cons, List.all_nil, Bool.and_true,
        Bool.true_and, Bool.and_eq_true] at ih hcbnj ⊢
      exact ⟨hcbnj, ih⟩
  | _, .child3 _ hcb _ hrest => by
      have ih := disjointMid_noJumps hrest
      have hcbnj := LedgerBatchPath.isSimpleChildBody_noJumps _ hcb
      simp only [LedgerBatchPath.noJumps, List.all_cons, List.all_nil, Bool.and_true,
        Bool.true_and, Bool.and_eq_true] at ih hcbnj ⊢
      exact ⟨hcbnj.1, hcbnj.2.1, hcbnj.2.2, ih⟩

private theorem allResults_append (a b : List (Op Expr)) :
    allResults (a ++ b) = allResults a ++ allResults b := by
  induction a with
  | nil => rfl
  | cons _ _ _ => simp [allResults]

private theorem isSimpleChildBody_allResults :
    ∀ {ops : List (Op Expr)}, LedgerBatchPath.isSimpleChildBody ops = true → allResults ops = []
  | [.addi _], _ => rfl
  | [.subi _], _ => rfl
  | [.push false _, .push true _, .ins false 1], _ => rfl
  | [], h => by simp [LedgerBatchPath.isSimpleChildBody] at h
  | [x], h => by cases x <;> simp [LedgerBatchPath.isSimpleChildBody, allResults, Op.results] at h ⊢
  | [_, _], h => by simp [LedgerBatchPath.isSimpleChildBody] at h
  | [x, y, z], h => by
      cases x with
      | push st1 _ =>
          cases st1 with
          | true => simp [LedgerBatchPath.isSimpleChildBody] at h
          | false =>
              cases y with
              | push st2 _ =>
                  cases st2 with
                  | false => simp [LedgerBatchPath.isSimpleChildBody] at h
                  | true =>
                      cases z with
                      | ins c3 n3 =>
                          cases c3 with
                          | true => simp [LedgerBatchPath.isSimpleChildBody] at h
                          | false =>
                              cases n3 with
                              | zero => simp [LedgerBatchPath.isSimpleChildBody] at h
                              | succ m =>
                                  cases m <;> simp [LedgerBatchPath.isSimpleChildBody, allResults, Op.results] at h ⊢
                      | _ => simp [LedgerBatchPath.isSimpleChildBody] at h
              | _ => simp [LedgerBatchPath.isSimpleChildBody] at h
      | _ => simp [LedgerBatchPath.isSimpleChildBody] at h
  | _ :: _ :: _ :: _ :: _, h => by simp [LedgerBatchPath.isSimpleChildBody] at h

private theorem disjointMid_allResults {kv : AV} :
    ∀ {mid : List (Op Expr)}, DisjointMid kv mid → allResults mid = []
  | _, .nil => rfl
  | _, .write _ _ hrest => by
      have ih := disjointMid_allResults hrest
      simpa [allResults, Op.results] using ih
  | _, .child1 _ hcb _ hrest => by
      have ih := disjointMid_allResults hrest
      have hcr := isSimpleChildBody_allResults hcb
      simp [allResults, Op.results] at hcr ih ⊢
      exact ⟨hcr, ih⟩
  | _, .child3 _ hcb _ hrest => by
      have ih := disjointMid_allResults hrest
      have hcr := isSimpleChildBody_allResults hcb
      simp [allResults, Op.results] at hcr ih ⊢
      exact ⟨hcr.1, hcr.2.1, hcr.2.2, ih⟩

private theorem op_blank_popeq_iff (f : Expr → Option Fr) (op : Op Expr) (op' : Op Fr)
    (h : op.mapM f = some op') (c : Bool) (a : List AlignAtom) (r : List Fr) :
    Exec.blank op' = .popeq c a r → ∃ r0, op = .popeq c a r0 := by
  intro hb
  cases op with
  | popeq c0 a0 r0 =>
      simp only [Op.mapM, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨_, _, h1⟩ := bind_some_elim h
      simp only [Option.some.injEq] at h1; subst h1
      simp only [Exec.blank, Op.popeq.injEq] at hb
      obtain ⟨rfl, rfl, _⟩ := hb
      exact ⟨r0, rfl⟩
  | addi _ | subi _ | push _ _ | idx _ _ _ | pushState _ _ | idxStack _ =>
      simp only [Op.mapM, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨_, _, h1⟩ := bind_some_elim h
      simp only [Option.some.injEq] at h1; subst h1
      cases hb
  | lt | eq | type | size | and | or | neg | log | root | pop | add | sub
  | member | ckpt | pushNull _ | rem _ | dup _ | swap _ | ins _ _
  | branch _ | jmp _ | concat _ | concatCached _ =>
      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at h; subst h; cases hb

private theorem popeqAligns_nil_of_no_popeq (p : Prims) (env : Env) :
    ∀ {ops : List (Op Expr)} {req : List (Op Fr)},
      (∀ op ∈ ops, ∀ c a r, op ≠ .popeq c a r) →
      Exec.request p env ops = some req →
      popeqAligns req = []
  | [], _, _, h => by simp [Exec.request] at h; subst h; rfl
  | op :: ops, req, hnp, h => by
      simp only [Exec.request, Option.bind_eq_bind] at h
      obtain ⟨op', hm, hb⟩ := bind_some_elim h
      obtain ⟨reqRest, hr, heq⟩ := bind_some_elim hb
      simp only [Option.pure_def, Option.some.injEq] at heq; subst heq
      have h1 : ∀ c a r, Exec.blank op' ≠ .popeq c a r := by
        intro c a r hbad
        obtain ⟨r0, rfl⟩ := op_blank_popeq_iff (Expr.eval p env) op op' hm c a r hbad
        exact hnp (.popeq c a r0) (List.mem_cons_self ..) c a r0 rfl
      have ih := popeqAligns_nil_of_no_popeq p env (fun x hx => hnp x (List.mem_cons_of_mem _ hx)) hr
      cases hb : Exec.blank op' <;> simp only [popeqAligns, ih]
      exact absurd hb (h1 _ _ _)

private theorem disjointMid_no_popeq {kv : AV} :
    ∀ {mid : List (Op Expr)}, DisjointMid kv mid → ∀ op ∈ mid, ∀ c a r, op ≠ .popeq c a r
  | _, .nil, _, hop => by cases hop
  | _, .write _ _ hrest, op, hop => by
      rcases List.mem_cons.mp hop with rfl | hop
      · intro _ _ _ hbad; cases hbad
      · rcases List.mem_cons.mp hop with rfl | hop
        · intro _ _ _ hbad; cases hbad
        · rcases List.mem_cons.mp hop with rfl | hop
          · intro _ _ _ hbad; cases hbad
          · exact disjointMid_no_popeq hrest op hop
  | _, .child1 _ hcb _ hrest, op, hop => by
      simp only [List.mem_cons] at hop
      rcases hop with rfl | rfl | rfl | hop
      · intro _ _ _ hbad; cases hbad
      · intro _ _ _ rfl; simp [LedgerBatchPath.isSimpleChildBody] at hcb
      · intro _ _ _ hbad; cases hbad
      · exact disjointMid_no_popeq hrest op hop
  | _, .child3 _ hcb _ hrest, op, hop => by
      simp only [List.mem_cons] at hop
      rcases hop with rfl | rfl | rfl | rfl | rfl | hop
      · intro _ _ _ hbad; cases hbad
      · intro _ _ _ rfl; simp [LedgerBatchPath.isSimpleChildBody] at hcb
      · intro _ _ _ rfl; simp [LedgerBatchPath.isSimpleChildBody] at hcb
      · intro _ _ _ rfl; simp [LedgerBatchPath.isSimpleChildBody] at hcb
      · intro _ _ _ hbad; cases hbad
      · exact disjointMid_no_popeq hrest op hop

/-! ## `SVDiffAt`, `StatesDiffAt`, and VM commutation across `DisjointMid` -/

private def SVDiffAt (kv vv2 vv1 : AV) : SV → SV → Prop
  | .array es₁, .array es₂ =>
      ∃ i, kv.toU8 = some i ∧ i < es₂.length ∧ es₁ = es₂.set i (.cell vv2) ∧ es₂[i]? = some (.cell vv1)
  | .map m₁, .map m₂ =>
      m₁ = assocSet kv (.cell vv2) m₂ ∧ assocGet kv m₂ = some (.cell vv1)
  | .bmt h₁ leaves₁, .bmt h₂ leaves₂ =>
      ∃ i hash₁ hash₂, h₁ = h₂ ∧
        kv.toU64 = some i ∧ ¬(h₂ < 64 ∧ 2 ^ h₂ ≤ i) ∧
        vv1.toHash = some hash₁ ∧ vv2.toHash = some hash₂ ∧
        leaves₁ = assocSet i hash₂ leaves₂ ∧ assocGet i leaves₂ = some hash₁
  | _, _ => False

private def StatesDiffAt (kv vv2 vv1 : AV) (s₁ s₂ : VmState) : Prop :=
  ∃ e₁ e₂ st c rds,
    s₁ = ⟨e₁ :: st, c, rds⟩ ∧
    s₂ = ⟨e₂ :: st, c, rds⟩ ∧
    e₁.strong = e₂.strong ∧
    e₁.key = e₂.key ∧
    SVDiffAt kv vv2 vv1 e₁.val e₂.val

private theorem write_exec_body (H : Hooks) (kv vv : AV) (e : Entry) (st : List Entry)
    (c : Cache) (rds : List AV) (hm : st.length + 3 ≤ maxStackHeight) :
    runR H [.push false (.cell kv), .push true (.cell vv), .ins false 1] ⟨e :: st, c, rds⟩ =
      match e.val with
      | .array es =>
          match kv.toU8 with
          | some i =>
              if i < es.length then
                some ⟨{ val := .array (es.set i (.cell vv)), strong := e.strong,
                        key := (c.keyFor (insCache (c.get e.key) kv .full)).2 } :: st,
                      (c.keyFor (insCache (c.get e.key) kv .full)).1, rds⟩
              else none
          | none => none
      | .map m =>
          some ⟨{ val := .map (assocSet kv (.cell vv) m), strong := e.strong,
                  key := (c.keyFor (insCache (c.get e.key) kv .full)).2 } :: st,
                (c.keyFor (insCache (c.get e.key) kv .full)).1, rds⟩
      | .bmt h leaves =>
          match kv.toU64 with
          | some i =>
              if h < 64 ∧ 2 ^ h ≤ i then none
              else match vv.toHash with
                | some hash =>
                    some ⟨{ val := .bmt h (assocSet i hash leaves), strong := e.strong,
                            key := (c.keyFor (insCache (c.get e.key) kv .full)).2 } :: st,
                          (c.keyFor (insCache (c.get e.key) kv .full)).1, rds⟩
                | none => none
          | none => none
      | _ => none := by
  have hm1 : ¬ (st.length + 1 + 1 > maxStackHeight) := by omega
  have hm2 : ¬ (st.length + 1 + 1 + 1 > maxStackHeight) := by omega
  have hm3 : ¬ (st.length + 1 > maxStackHeight) := by omega
  have hst3 : ¬ (st.length + 1 + 1 + 1 < 3) := by omega
  rw [LedgerBatchPath.runR_zero_skip H _ _ _ rfl]
  simp only [ROp.exec, ROp.stackReq, VmState.push, List.length_cons, Nat.not_lt_zero,
    ite_false, Option.pure_def, Option.bind_some, hm1]
  rw [LedgerBatchPath.runR_zero_skip H _ _ _ rfl]
  simp only [ROp.exec, ROp.stackReq, VmState.push, List.length_cons, Nat.not_lt_zero,
    ite_false, Option.pure_def, Option.bind_some, hm2]
  rw [LedgerBatchPath.runR_zero_skip H _ _ _ rfl]
  simp only [ROp.exec, ROp.stackReq, List.length_cons, hst3, ite_false, VmState.pop, insLoop,
    SV.asCell, Bool.false_and, Bool.false_eq_true, Bool.true_and, Option.bind_some,
    Option.bind_eq_bind]
  cases e.val with
  | null | cell _ => simp [Option.bind_none]
  | array es =>
      cases hk : kv.toU8 with
      | none => simp [Option.bind_none]
      | some i =>
          by_cases hil : i < es.length
          · simp [hil, hm3, runR, Cache.get]
          · simp [hil, Option.bind_none]
  | map m => simp [hm3, runR, Cache.get]
  | bmt h leaves =>
      cases hk : kv.toU64 with
      | none => simp [Option.bind_none]
      | some i =>
          by_cases hbd : h < 64 ∧ 2 ^ h ≤ i
          · simp [hbd, Option.bind_none]
          · cases hh : vv.toHash with
            | none => simp [hbd, Option.bind_none]
            | some hash => simp [hbd, hm3, runR, Cache.get]

private theorem write1_diffAt (H : Hooks) (kv vv1 vv2 : AV) (s : VmState)
    (hhash : vv1.toHash.isSome = vv2.toHash.isSome) (hlen : s.stack.length = 3) :
    match runR H [.push false (.cell kv), .push true (.cell vv2), .ins false 1] s,
          runR H [.push false (.cell kv), .push true (.cell vv1), .ins false 1] s with
    | none, none => True
    | some s₁, some s₂ =>
        StatesDiffAt kv vv2 vv1 s₁ s₂ ∧ s₁.stack.length = 3 ∧ s₂.stack.length = 3
    | _, _ => False := by
  rcases s with ⟨stk, c, rds⟩
  rcases stk with _ | ⟨e, st⟩
  · simp at hlen
  · have hst3 : st.length + 3 ≤ maxStackHeight := by
      simp only [List.length_cons] at hlen; simp [maxStackHeight]; omega
    rw [write_exec_body H kv vv2 e st c rds hst3, write_exec_body H kv vv1 e st c rds hst3]
    cases hev : e.val with
    | null | cell _ => trivial
    | array es =>
        cases hk : kv.toU8 with
        | none => trivial
        | some i =>
            by_cases hil : i < es.length
            · simp only [hil, ite_true]
              refine ⟨⟨_, _, st, _, rds, rfl, rfl, rfl, rfl, i, hk, by simpa using hil,
                (list_set_set_self es i (.cell vv1) (.cell vv2)).symm, by simp [hil]⟩,
                by simpa using hlen, by simpa using hlen⟩
            · simp [hil]
    | map m =>
        refine ⟨⟨_, _, st, _, rds, rfl, rfl, rfl, rfl,
          (assocSet_assocSet_self kv (.cell vv1) (.cell vv2) m).symm,
          LedgerBatchPath.assocSet_get_same kv (.cell vv1) m⟩,
          by simpa using hlen, by simpa using hlen⟩
    | bmt h leaves =>
        cases hk : kv.toU64 with
        | none => trivial
        | some i =>
            by_cases hbd : h < 64 ∧ 2 ^ h ≤ i
            · simp [hbd]
            · simp only [hbd, ite_false]
              cases hh1 : vv1.toHash <;> cases hh2 : vv2.toHash <;> simp only [hh1, hh2] at hhash
              · trivial
              · cases hhash
              · cases hhash
              · rename_i hash1 hash2
                refine ⟨⟨_, _, st, _, rds, rfl, rfl, rfl, rfl, i, hash1, hash2, rfl, hk, hbd,
                  hh1, hh2, (assocSet_assocSet_self i hash1 hash2 leaves).symm,
                  LedgerBatchPath.assocSet_get_same i hash1 leaves⟩,
                  by simpa using hlen, by simpa using hlen⟩

private theorem write_disjoint_diffAt (H : Hooks) {kv vv2 vv1 kv2 wv2 : AV}
    (hd : LedgerPeephole.disjointKey kv kv2 = true) {s₁ s₂ : VmState}
    (hdiff : StatesDiffAt kv vv2 vv1 s₁ s₂) (hlen : s₁.stack.length = 3) :
    match runR H [.push false (.cell kv2), .push true (.cell wv2), .ins false 1] s₁,
          runR H [.push false (.cell kv2), .push true (.cell wv2), .ins false 1] s₂ with
    | none, none => True
    | some s₁', some s₂' =>
        StatesDiffAt kv vv2 vv1 s₁' s₂' ∧ s₁'.stack.length = 3 ∧ s₂'.stack.length = 3
    | _, _ => False := by
  simp only [LedgerPeephole.disjointKey, Bool.and_eq_true, bne_iff_ne, ne_eq] at hd
  obtain ⟨⟨hne, hu8⟩, hu64⟩ := hd
  obtain ⟨e₁, e₂, st, c, rds, rfl, rfl, hstr, hkey, hsvd⟩ := hdiff
  have hst3 : st.length + 3 ≤ maxStackHeight := by
    simp only [List.length_cons] at hlen; simp [maxStackHeight]; omega
  rw [write_exec_body H kv2 wv2 e₁ st c rds hst3, write_exec_body H kv2 wv2 e₂ st c rds hst3]
  rw [hstr, hkey]
  rcases he₁ : e₁.val with _ | _ | m₁ | es₁ | ⟨h₁, l₁⟩ <;>
    rcases he₂ : e₂.val with _ | _ | m₂ | es₂ | ⟨h₂, l₂⟩ <;>
    simp only [SVDiffAt, he₁, he₂] at hsvd
  · obtain ⟨hm, hg⟩ := hsvd
    subst hm
    have hne' : kv2 ≠ kv := Ne.symm hne
    have hpres : (assocGet kv m₂).isSome = true := by simp [hg]
    refine ⟨⟨_, _, st, _, rds, rfl, rfl, rfl, rfl,
      assocSet_comm_of_present hne' (.cell vv2) (.cell wv2) hpres,
      (LedgerBatchPath.assocSet_get_ne hne' (.cell wv2) m₂).trans hg⟩,
      by simpa using hlen, by simpa using hlen⟩
  · obtain ⟨i, hi, hil, hes, hget1⟩ := hsvd
    subst hes
    cases hi2 : kv2.toU8 with
    | none => trivial
    | some i2 =>
        have hne8 : i ≠ i2 := bne_iff_ne.mp (by simpa [hi, hi2] using hu8)
        have hil' : (es₂.set i (.cell vv2)).length = es₂.length := by simp
        by_cases h2l : i2 < es₂.length
        · simp only [hil', h2l, ite_true]
          refine ⟨⟨_, _, st, _, rds, rfl, rfl, rfl, rfl, i, hi, by simpa using hil,
            (list_set_comm es₂ (Ne.symm hne8) (.cell wv2) (.cell vv2)).symm,
            (list_set_getElem_ne es₂ hne8 (.cell wv2)).trans hget1⟩,
            by simpa using hlen, by simpa using hlen⟩
        · simp [hil', h2l]
  · obtain ⟨i, hash1, hash2, rfl, hi, hbd, hh1, hh2, hlv, hg⟩ := hsvd
    subst hlv
    cases hi2 : kv2.toU64 with
    | none => trivial
    | some i2 =>
        have hne64 : i ≠ i2 := bne_iff_ne.mp (by simpa [hi, hi2] using hu64)
        by_cases h2bd : h₁ < 64 ∧ 2 ^ h₁ ≤ i2
        · simp [h2bd]
        · cases hwh : wv2.toHash with
          | none => simp [h2bd]
          | some hashW =>
              simp only [h2bd, ite_false]
              have hpres : (assocGet i l₂).isSome = true := by simp [hg]
              refine ⟨⟨_, _, st, _, rds, rfl, rfl, rfl, rfl, i, hash1, hash2, rfl, hi, hbd,
                hh1, hh2, assocSet_comm_of_present hne64.symm hash2 hashW hpres,
                (LedgerBatchPath.assocSet_get_ne hne64.symm hashW l₂).trans hg⟩,
                by simpa using hlen, by simpa using hlen⟩

private inductive ChildR
  | addi (imm : Nat)
  | subi (imm : Nat)
  | cellIns (mk mv : AV)

private def ChildR.ops : ChildR → List ROp
  | .addi imm => [.addi imm]
  | .subi imm => [.subi imm]
  | .cellIns mk mv => [.push false (.cell mk), .push true (.cell mv), .ins false 1]

private theorem childR_req {p : Prims} {env : Env} (ops : List (Op Expr))
    (hs : LedgerBatchPath.isSimpleChildBody ops = true) (req : List (Op Fr)) (rops : List ROp)
    (hreq : Exec.request p env ops = some req) (hto : req.mapM Op.toR = some rops) :
    ∃ b : ChildR, rops = b.ops := by
  cases ops with
  | nil => simp [LedgerBatchPath.isSimpleChildBody] at hs
  | cons op1 rest =>
      cases rest with
      | nil =>
          cases op1 with
          | addi _ =>
              simp only [Exec.request, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hreq
              obtain ⟨op1', hop1, h1⟩ := bind_some_elim hreq
              simp only [Option.some.injEq] at h1; subst h1
              simp only [Op.mapM, Option.bind_eq_bind, Option.pure_def] at hop1
              obtain ⟨f1, _, hf1⟩ := bind_some_elim hop1
              simp only [Option.some.injEq] at hf1; subst hf1
              simp only [Exec.blank, Op.toR, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
                Option.pure_def, Option.bind_some] at hto
              cases him : immOf f1 with
              | none => simp [him] at hto
              | some imm => simp [him] at hto; subst hto; exact ⟨.addi imm, rfl⟩
          | subi _ =>
              simp only [Exec.request, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hreq
              obtain ⟨op1', hop1, h1⟩ := bind_some_elim hreq
              simp only [Option.some.injEq] at h1; subst h1
              simp only [Op.mapM, Option.bind_eq_bind, Option.pure_def] at hop1
              obtain ⟨f1, _, hf1⟩ := bind_some_elim hop1
              simp only [Option.some.injEq] at hf1; subst hf1
              simp only [Exec.blank, Op.toR, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
                Option.pure_def, Option.bind_some] at hto
              cases him : immOf f1 with
              | none => simp [him] at hto
              | some imm => simp [him] at hto; subst hto; exact ⟨.subi imm, rfl⟩
          | _ => simp [LedgerBatchPath.isSimpleChildBody] at hs
      | cons op2 rest2 =>
          cases rest2 with
          | nil => simp [LedgerBatchPath.isSimpleChildBody] at hs
          | cons op3 rest3 =>
              cases rest3 with
              | cons _ _ => simp [LedgerBatchPath.isSimpleChildBody] at hs
              | nil =>
                  cases op1 with
                  | push st1 mk =>
                      cases st1
                      · cases op2 with
                        | push st2 mv =>
                            cases st2
                            · simp [LedgerBatchPath.isSimpleChildBody] at hs
                            · cases op3 with
                              | ins c3 n3 =>
                                  cases c3
                                  · cases n3 with
                                    | zero => simp [LedgerBatchPath.isSimpleChildBody] at hs
                                    | succ n3' =>
                                        cases n3'
                                        · simp only [Exec.request, Op.mapM] at hreq
                                          simp only [Option.bind_eq_bind, Option.bind_assoc, Option.pure_def, Option.bind_some] at hreq
                                          obtain ⟨k', _, h1⟩ := bind_some_elim hreq
                                          obtain ⟨v', _, h2⟩ := bind_some_elim h1
                                          simp only [Option.some.injEq] at h2; subst h2
                                          simp only [Exec.blank, Op.toR, List.mapM_cons, List.mapM_nil] at hto
                                          simp only [Option.bind_eq_bind, Option.bind_assoc, Option.pure_def, Option.bind_some] at hto
                                          obtain ⟨ak, _, t1⟩ := bind_some_elim hto
                                          obtain ⟨av, _, t2⟩ := bind_some_elim t1
                                          simp only [Option.some.injEq] at t2; subst t2
                                          exact ⟨.cellIns ak av, rfl⟩
                                        · simp [LedgerBatchPath.isSimpleChildBody] at hs
                                  · simp [LedgerBatchPath.isSimpleChildBody] at hs
                              | _ => simp [LedgerBatchPath.isSimpleChildBody] at hs
                        | _ => simp [LedgerBatchPath.isSimpleChildBody] at hs
                      · simp [LedgerBatchPath.isSimpleChildBody] at hs
                  | _ => simp [LedgerBatchPath.isSimpleChildBody] at hs

private theorem exec_childR_step (H : Hooks) (b : ChildR) (child keyE cont₁ cont₂ : Entry)
    (st : List Entry) (c : Cache) (rds : List AV) (hm3 : st.length + 3 ≤ maxStackHeight) :
    match runR H b.ops ⟨child :: keyE :: cont₁ :: st, c, rds⟩,
          runR H b.ops ⟨child :: keyE :: cont₂ :: st, c, rds⟩ with
    | none, none => True
    | some ⟨ch₁' :: keyE₁' :: cont₁' :: st₁', c₁', rds₁'⟩,
      some ⟨ch₂' :: keyE₂' :: cont₂' :: st₂', c₂', rds₂'⟩ =>
        ch₁' = ch₂' ∧ keyE₁' = keyE ∧ cont₁' = cont₁ ∧ st₁' = st ∧ c₁' = c₂' ∧ rds₁' = rds ∧
        keyE₂' = keyE ∧ cont₂' = cont₂ ∧ st₂' = st ∧ rds₂' = rds
    | _, _ => False := by
  cases b with
  | addi imm =>
      have h1a : ¬ (st.length + 1 + 1 + 1 < 1) := by omega
      have h3a : ¬ (st.length + 1 + 1 + 1 > maxStackHeight) := by omega
      rw [ChildR.ops, LedgerBatchPath.runR_zero_skip H _ _ _ rfl,
        LedgerBatchPath.runR_zero_skip H _ _ _ rfl]
      simp only [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop,
        VmState.pushNew, VmState.push, List.length_cons, Option.bind_eq_bind, h1a, ite_false,
        Option.bind_some]
      cases child.val.asCell with
      | none => simp
      | some av =>
          cases hu : av.toU64 with
          | none => simp [hu]
          | some x =>
              by_cases hlt : x + imm < 2 ^ 64
              · simp [hu, hlt, h3a, runR]
              · simp [hu, hlt]
  | subi imm =>
      have h1a : ¬ (st.length + 1 + 1 + 1 < 1) := by omega
      have h3a : ¬ (st.length + 1 + 1 + 1 > maxStackHeight) := by omega
      rw [ChildR.ops, LedgerBatchPath.runR_zero_skip H _ _ _ rfl,
        LedgerBatchPath.runR_zero_skip H _ _ _ rfl]
      simp only [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop,
        VmState.pushNew, VmState.push, List.length_cons, Option.bind_eq_bind, h1a, ite_false,
        Option.bind_some]
      cases child.val.asCell with
      | none => simp
      | some av =>
          cases hu : av.toU64 with
          | none => simp [hu]
          | some x =>
              by_cases hle : imm ≤ x
              · simp [hu, hle, h3a, runR]
              · simp [hu, hle]
  | cellIns mk mv =>
      have h0a : ¬ (st.length + 1 + 1 + 1 + 1 + 1 < 3) := by omega
      have h3a : ¬ (st.length + 1 + 1 + 1 > maxStackHeight) := by omega
      rw [ChildR.ops, LedgerBatchPath.runR_zero_skip H _ _ _ rfl,
        LedgerBatchPath.runR_zero_skip H _ _ _ rfl]
      simp only [ROp.exec, ROp.stackReq, VmState.push, List.length_cons, Nat.not_lt_zero,
        ite_false, Option.pure_def, Option.bind_some]
      by_cases hm4 : st.length + 1 + 1 + 1 + 1 > maxStackHeight
      · simp [hm4]
      · simp only [hm4, ite_false]
        rw [LedgerBatchPath.runR_zero_skip H _ _ _ rfl, LedgerBatchPath.runR_zero_skip H _ _ _ rfl]
        simp only [ROp.exec, ROp.stackReq, VmState.push, List.length_cons, Nat.not_lt_zero,
          ite_false, Option.pure_def, Option.bind_some]
        by_cases hm5 : st.length + 1 + 1 + 1 + 1 + 1 > maxStackHeight
        · simp [hm5]
        · simp only [hm5, ite_false]
          rw [LedgerBatchPath.runR_zero_skip H _ _ _ rfl, LedgerBatchPath.runR_zero_skip H _ _ _ rfl]
          simp only [ROp.exec, ROp.stackReq, List.length_cons, h0a, ite_false, VmState.pop,
            insLoop, SV.asCell, Bool.false_and, Bool.false_eq_true, Option.bind_eq_bind,
            Option.bind_some]
          cases hcv : child.val with
          | null | cell _ => simp [Option.bind_none]
          | array es =>
              cases mk.toU8 with
              | none => simp [Option.bind_none]
              | some i =>
                  by_cases hil : i < es.length <;> simp [hil, h3a, runR, Option.bind_none]
          | map m => simp [h3a, runR]
          | bmt h leaves =>
              cases mk.toU64 with
              | none => simp [Option.bind_none]
              | some i =>
                  by_cases hbd : h < 64 ∧ 2 ^ h ≤ i
                  · simp [hbd, Option.bind_none]
                  · cases mv.toHash <;> simp [hbd, h3a, runR, Option.bind_none]

private theorem child_disjoint_diffAt (H : Hooks) {kv vv2 vv1 kv' : AV} (b : ChildR)
    (hd : LedgerPeephole.disjointKey kv kv' = true) {s₁ s₂ : VmState}
    (hdiff : StatesDiffAt kv vv2 vv1 s₁ s₂) (hlen : s₁.stack.length = 3) :
    let rops := [.idx false true [.value kv']] ++ b.ops ++ [.ins true 1]
    match runR H rops s₁, runR H rops s₂ with
    | none, none => True
    | some s₁', some s₂' =>
        StatesDiffAt kv vv2 vv1 s₁' s₂' ∧ s₁'.stack.length = 3 ∧ s₂'.stack.length = 3
    | _, _ => False := by
  intro rops
  simp only [LedgerPeephole.disjointKey, Bool.and_eq_true, bne_iff_ne, ne_eq] at hd
  obtain ⟨⟨hne, hu8⟩, hu64⟩ := hd
  obtain ⟨e₁, e₂, st, c, rds, rfl, rfl, hstr, hkey, hsvd⟩ := hdiff
  have hstLen : st.length = 2 := by simp only [List.length_cons] at hlen; omega
  have hst3 : st.length + 3 ≤ maxStackHeight := by simp [maxStackHeight, hstLen]
  have hnot3 : ¬ (st.length + 1 + 1 + 1 < 3) := by omega
  have hm3 : ¬ (st.length + 1 > maxStackHeight) := by simp [maxStackHeight, hstLen]
  have hj1 : jclosed [.idx false true [.value kv']] :=
    jclosed_of_zero_skip _ (by simp [ROp.skipMax])
  have hj2 : jclosed ([.idx false true [.value kv']] ++ b.ops) := by
    apply jclosed_of_zero_skip
    intro r hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | hr
    · rfl
    · cases b <;> simp [ChildR.ops] at hr <;> rcases hr with rfl | rfl | rfl <;> rfl
  dsimp only [rops]
  rw [runR_append H [.ins true 1] _ _ (Nat.le_refl _) hj2,
    runR_append H [.ins true 1] _ _ (Nat.le_refl _) hj2,
    runR_append H b.ops _ [.idx false true [.value kv']] (Nat.le_refl _) hj1,
    runR_append H b.ops _ [.idx false true [.value kv']] (Nat.le_refl _) hj1]
  have hlt1 : ¬ (st.length + 1 < 0 + 1) := by omega
  rw [LedgerBatchPath.runR_zero_skip H (.idx false true [.value kv']) _ _ rfl,
    LedgerBatchPath.runR_zero_skip H (.idx false true [.value kv']) _ _ rfl]
  simp only [ROp.exec, ROp.stackReq, List.filter, List.length_cons, List.length_nil,
    hlt1, ite_false, ite_true, List.drop_zero, List.nil_append, VmState.pop, List.foldl_cons,
    List.foldl_nil, idxWalk, SV.asCell, VmState.push, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]
  have hidSame :
      idxOne c e₁ kv' false =
        (idxOne c e₂ kv' false).map fun p => (p.1, { p.2 with strong := e₁.strong, key := e₁.key.push kv' }) := by
    rcases he₁ : e₁.val with _ | _ | m₁ | es₁ | ⟨h₁, l₁⟩ <;>
      rcases he₂ : e₂.val with _ | _ | m₂ | es₂ | ⟨h₂, l₂⟩ <;>
      simp only [SVDiffAt, he₁, he₂] at hsvd
    · obtain ⟨hm, _⟩ := hsvd
      subst hm
      simp only [idxOne, he₁, he₂, hstr, hkey]
      rw [LedgerBatchPath.assocSet_get_ne hne (.cell vv2) m₂]
      rfl
    · obtain ⟨i, hi, hil, hes, _⟩ := hsvd
      subst hes
      simp only [idxOne, he₁, he₂, hkey, Option.bind_eq_bind]
      cases hi' : kv'.toU8 with
      | none => rfl
      | some i' =>
          have hne8 : i ≠ i' := bne_iff_ne.mp (by simpa [hi, hi'] using hu8)
          simp only [Option.bind_some]
          rw [list_set_getElem_ne es₂ hne8.symm (.cell vv2)]
          cases es₂[i']? <;> simp [hstr]
    · obtain ⟨i, _, hash2, rfl, hi, _, _, _, hlv, _⟩ := hsvd
      subst hlv
      simp only [idxOne, he₁, he₂, hkey, Option.bind_eq_bind]
      cases hi' : kv'.toU64 with
      | none => rfl
      | some i' =>
          have hne64 : i ≠ i' := bne_iff_ne.mp (by simpa [hi, hi'] using hu64)
          by_cases hbd' : h₁ < 64 ∧ 2 ^ h₁ ≤ i'
          · simp [hbd']
          · simp only [Option.bind_some, hbd', ite_false, hstr]
            rw [LedgerBatchPath.assocSet_get_ne hne64 hash2 l₂]
            rfl
  cases hx2 : idxOne c e₂ kv' false with
  | none =>
      rw [hidSame, hx2]
      simp
  | some p2 =>
      rw [hidSame, hx2]
      simp only [Option.map_some, Option.bind_some]
      rcases p2 with ⟨c1, child2⟩
      have hidEq : ({ val := child2.val, strong := e₁.strong, key := e₁.key.push kv' } : Entry) = child2 := by
        rcases he₂ : e₂.val with _ | _ | m₂ | es₂ | ⟨h₂, l₂⟩ <;>
          simp only [idxOne, he₂, Option.bind_eq_bind] at hx2
        · cases hx2
        · cases hx2
        · simp only [Option.pure_def] at hx2
          cases hx2; simp [hstr, hkey]
        · cases h1 : kv'.toU8 <;> simp only [h1, Option.bind_none, Option.bind_some] at hx2
          · cases hx2
          · obtain ⟨res, _, hp⟩ := bind_some_elim hx2
            simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hp
            obtain ⟨_, rfl⟩ := hp; simp [hstr, hkey]
        · cases h1 : kv'.toU64 with
          | none => simp only [h1, Option.bind_none] at hx2; cases hx2
          | some i64 =>
              simp only [h1, Option.bind_some] at hx2
              by_cases hbd2 : h₂ < 64 ∧ 2 ^ h₂ ≤ i64
              · simp [hbd2] at hx2
              · simp only [hbd2, ite_false, Option.pure_def] at hx2
                cases hx2; simp [hstr, hkey]
      rw [hidEq]
      have hmx : ¬ (st.length + 1 + 1 + 1 > maxStackHeight) := by simp [maxStackHeight, hstLen]
      simp only [List.length_cons, hmx, ite_false, Option.bind_some, runR]
      have hsc := exec_childR_step H b child2 { val := .cell kv', strong := false, key := none }
        e₁ e₂ st c1 rds hst3
      cases hrb1 : runR H b.ops ⟨child2 :: { val := .cell kv', strong := false, key := none } :: e₁ :: st, c1, rds⟩ <;>
        cases hrb2 : runR H b.ops ⟨child2 :: { val := .cell kv', strong := false, key := none } :: e₂ :: st, c1, rds⟩
      · simp
      · simp [hrb1, hrb2] at hsc
      · simp [hrb1, hrb2] at hsc
      · rename_i sm₁ sm₂
        simp only [hrb1, hrb2] at hsc
        rcases sm₁ with ⟨stkm₁, cm₁, rdsm₁⟩
        rcases sm₂ with ⟨stkm₂, cm₂, rdsm₂⟩
        rcases stkm₁ with _ | ⟨ch₁', _ | ⟨kE₁', _ | ⟨c₁', st₁'⟩⟩⟩ <;>
          rcases stkm₂ with _ | ⟨ch₂', _ | ⟨kE₂', _ | ⟨c₂', st₂'⟩⟩⟩ <;>
          simp at hsc
        obtain ⟨rfl, rfl, hc1, rfl, rfl, rfl, rfl, hc2, rfl, rfl⟩ := hsc
        subst c₁'; subst c₂'
        simp only [Option.bind_some]
        rw [LedgerBatchPath.runR_zero_skip H (.ins true 1) [] _ rfl,
          LedgerBatchPath.runR_zero_skip H (.ins true 1) [] _ rfl]
        simp only [ROp.exec, ROp.stackReq, List.length_cons, hnot3, ite_false, VmState.pop,
          insLoop, SV.asCell, hkey, hstr, Option.bind_eq_bind, Option.bind_some]
        rcases he₁ : Entry.val e₁ with _ | _ | m₁ | es₁ | ⟨h₁, l₁⟩ <;>
          rcases he₂ : Entry.val e₂ with _ | _ | m₂ | es₂ | ⟨h₂, l₂⟩ <;>
          simp only [SVDiffAt, he₁, he₂] at hsvd
        · obtain ⟨hm, hg⟩ := hsvd
          subst hm
          have hne' : kv' ≠ kv := Ne.symm hne
          have hpres : (assocGet kv m₂).isSome = true := by simp [hg]
          by_cases hcc : cm₁.contains (e₂.key.push kv') = true
          · simp [hcc, hm3, runR]
            refine ⟨⟨_, _, st₂', _, rdsm₂, rfl, rfl, rfl, rfl,
              assocSet_comm_of_present hne' (.cell vv2) ch₁'.val hpres,
              (LedgerBatchPath.assocSet_get_ne hne' ch₁'.val m₂).trans hg⟩,
              by simp [hstLen]⟩
          · simp [hcc]
        · obtain ⟨i, hi, hil, hes, hget1⟩ := hsvd
          subst hes
          cases hi' : kv'.toU8 with
          | none => simp [Option.bind_none]
          | some i' =>
              have hne8 : i ≠ i' := bne_iff_ne.mp (by simpa [hi, hi'] using hu8)
              have hil' : (es₂.set i (.cell vv2)).length = es₂.length := by simp
              by_cases hil2 : i' < es₂.length
              · simp [hil', hil2, hm3, runR]
                refine ⟨⟨_, _, st₂', _, rdsm₂, rfl, rfl, rfl, rfl, i, hi, by simpa using hil,
                  (list_set_comm es₂ (Ne.symm hne8) ch₁'.val (.cell vv2)).symm,
                  (list_set_getElem_ne es₂ hne8 ch₁'.val).trans hget1⟩,
                  by simp [hstLen]⟩
              · simp [hil', hil2]
        · obtain ⟨i, hash1, hash2, rfl, hi, hbd, hh1, hh2, hlv, hg⟩ := hsvd
          subst hlv
          cases hi' : kv'.toU64 with
          | none => simp [Option.bind_none]
          | some i' =>
              have hne64 : i ≠ i' := bne_iff_ne.mp (by simpa [hi, hi'] using hu64)
              by_cases h2bd : h₁ < 64 ∧ 2 ^ h₁ ≤ i'
              · simp [h2bd, Option.bind_none]
              · cases hchc : ch₁'.val with
                | null | array _ | map _ | bmt _ _ => simp [Option.bind_none]
                | cell cval =>
                    cases hchh : cval.toHash with
                    | none => simp [hchh, Option.bind_none]
                    | some hash' =>
                        by_cases hcc : cm₁.contains (e₂.key.push kv') = true
                        · simp [h2bd, hchh, hcc, hm3, runR]
                          have hpres : (assocGet i l₂).isSome = true := by simp [hg]
                          refine ⟨⟨_, _, st₂', _, rdsm₂, rfl, rfl, rfl, rfl, i, hash1, hash2, rfl, hi, hbd,
                            hh1, hh2, assocSet_comm_of_present hne64.symm hash2 hash' hpres,
                            (LedgerBatchPath.assocSet_get_ne hne64.symm hash' l₂).trans hg⟩,
                            by simp [hstLen]⟩
                        · simp [h2bd, hchh, hcc]

private theorem disjointMid_diffAt (p : Prims) (env : Env) {kv : AV} :
    ∀ {mid : List (Op Expr)}, DisjointMid kv mid →
      ∀ {req : List (Op Fr)} {rmid : List ROp},
        Exec.request p env mid = some req →
        req.mapM Op.toR = some rmid →
        jclosed rmid ∧
        ∀ (H : Hooks) (vv2 vv1 : AV) (s₁ s₂ : VmState),
          StatesDiffAt kv vv2 vv1 s₁ s₂ → s₁.stack.length = 3 →
          match runR H rmid s₁, runR H rmid s₂ with
          | none, none => True
          | some s₁', some s₂' =>
              StatesDiffAt kv vv2 vv1 s₁' s₂' ∧ s₁'.stack.length = 3 ∧ s₂'.stack.length = 3
          | _, _ => False := by
  intro mid hdm
  induction hdm with
  | nil =>
      intro req rmid hreq hto
      simp [Exec.request] at hreq; subst hreq; simp at hto; subst hto
      exact ⟨trivial, fun H vv2 vv1 s₁ s₂ hd hl => by
        have h2 : s₂.stack.length = 3 := by
          obtain ⟨e₁, e₂, st, c, rds, rfl, rfl, _⟩ := hd; exact hl
        simp [runR, hd, hl, h2]⟩
  | write hk2 hdj hrest ih =>
      rename_i k2 v2 rest kv2
      intro req rmid hreq hto
      have hreq0 := hreq
      have hto0 := hto
      have hsplit : .push false k2 :: .push true v2 :: .ins false 1 :: rest =
          ([.push false k2, .push true v2, .ins false 1] : List (Op Expr)) ++ rest := rfl
      rw [hsplit, request_append] at hreq
      obtain ⟨ra, hra, hrb⟩ := bind_some_elim hreq
      obtain ⟨rb, hrb', hraEq⟩ := Option.map_eq_some_iff.mp hrb
      subst hraEq
      rw [List.mapM_append] at hto
      obtain ⟨roa, hroa, hrob⟩ := bind_some_elim hto
      obtain ⟨rob, hrob', hroaEq⟩ := bind_some_elim hrob
      simp only [Option.pure_def, Option.some.injEq] at hroaEq; subst hroaEq
      obtain ⟨kf, hkf, havk, _⟩ := LedgerPeephole.constAV_spec p env hk2
      simp only [Exec.request, Op.mapM, Option.bind_eq_bind, Option.pure_def] at hra
      rw [hkf] at hra
      simp only [Option.bind_some] at hra
      cases hv2 : v2.mapM (Expr.eval p env) with
      | none => simp [hv2] at hra
      | some vf =>
          simp only [hv2, Option.bind_some, Option.some.injEq] at hra
          subst hra
          simp only [Exec.blank, List.mapM_cons, List.mapM_nil, Op.toR, Option.bind_eq_bind,
            Option.pure_def, Option.bind_some, havk] at hroa
          cases hvf : AV.ofAligned vf with
          | none => simp [hvf] at hroa
          | some wv2 =>
              simp only [hvf, Option.bind_some, Option.some.injEq] at hroa
              subst hroa
              obtain ⟨_, ihrest⟩ := ih hrb' hrob'
              have hjw : jclosed [.push false (.cell kv2), .push true (.cell wv2), .ins false 1] := by
                apply jclosed_of_zero_skip
                intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl <;> rfl
              refine ⟨LedgerBatchPath.noJumps_jclosed (p := p) (env := env)
                (disjointMid_noJumps (DisjointMid.write hk2 hdj hrest)) hreq0 hto0,
                fun H vv2 vv1 s₁ s₂ hd hl => ?_⟩
              rw [runR_append H rob _ _ (Nat.le_refl _) hjw s₁,
                runR_append H rob _ _ (Nat.le_refl _) hjw s₂]
              have hw := write_disjoint_diffAt H (wv2 := wv2) hdj hd hl
              cases h1 : runR H [.push false (.cell kv2), .push true (.cell wv2), .ins false 1] s₁ <;>
                cases h2 : runR H [.push false (.cell kv2), .push true (.cell wv2), .ins false 1] s₂ <;>
                simp [h1, h2] at hw ⊢
              obtain ⟨hd', hl1', _⟩ := hw
              exact ihrest H vv2 vv1 _ _ hd' hl1'
  | child1 hk' hcb hdj hrest ih =>
      rename_i k' op1 rest kv'
      intro req rmid hreq hto
      have hreq0 := hreq
      have hto0 := hto
      have hsplit : .idx false true [k'] :: op1 :: .ins true 1 :: rest =
          ([.idx false true [k']] ++ [op1] ++ [.ins true 1]) ++ rest := rfl
      rw [hsplit, request_append] at hreq
      obtain ⟨ra, hra, hrb⟩ := bind_some_elim hreq
      obtain ⟨rb, hrb', hraEq⟩ := Option.map_eq_some_iff.mp hrb
      subst hraEq
      rw [List.mapM_append] at hto
      obtain ⟨roa, hroa, hrob⟩ := bind_some_elim hto
      obtain ⟨rob, hrob', hroaEq⟩ := bind_some_elim hrob
      simp only [Option.pure_def, Option.some.injEq] at hroaEq; subst hroaEq
      rw [request_append] at hra
      obtain ⟨ra12, hra12, hra3b⟩ := bind_some_elim hra
      obtain ⟨ra3, hra3, hraEq⟩ := Option.map_eq_some_iff.mp hra3b; subst hraEq
      rw [request_append] at hra12
      obtain ⟨ra1, hra1, hra2b⟩ := bind_some_elim hra12
      obtain ⟨ra2, hra2, hra12Eq⟩ := Option.map_eq_some_iff.mp hra2b; subst hra12Eq
      rw [List.mapM_append] at hroa
      obtain ⟨roa12, hroa12, hroab⟩ := bind_some_elim hroa
      obtain ⟨roa3, hroa3, hroaEq⟩ := bind_some_elim hroab
      simp only [Option.pure_def, Option.some.injEq] at hroaEq; subst hroaEq
      rw [List.mapM_append] at hroa12
      obtain ⟨roa1, hroa1, hroa12b⟩ := bind_some_elim hroa12
      obtain ⟨roa2, hroa2, hroa12Eq⟩ := bind_some_elim hroa12b
      simp only [Option.pure_def, Option.some.injEq] at hroa12Eq; subst hroa12Eq
      obtain ⟨kf, hkf, havk, _⟩ := LedgerPeephole.constAV_spec p env hk'
      simp [Exec.request, Op.mapM, hkf, Exec.blank] at hra1
      subst hra1
      simp [Op.toR, havk] at hroa1
      subst hroa1
      simp [Exec.request, Op.mapM, Exec.blank] at hra3
      subst hra3
      simp [Op.toR] at hroa3
      subst hroa3
      obtain ⟨b, hbEq⟩ := childR_req [op1] hcb ra2 roa2 hra2 hroa2
      subst hbEq
      obtain ⟨_, ihrest⟩ := ih hrb' hrob'
      have hjblk : jclosed ([.idx false true [.value kv']] ++ b.ops ++ [.ins true 1]) := by
        apply jclosed_of_zero_skip
        intro r hr; simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with (rfl | hr) | rfl
        · rfl
        · cases b <;> simp [ChildR.ops] at hr <;> rcases hr with rfl | rfl | rfl <;> rfl
        · rfl
      refine ⟨LedgerBatchPath.noJumps_jclosed (p := p) (env := env)
        (disjointMid_noJumps (DisjointMid.child1 hk' hcb hdj hrest)) hreq0 hto0,
        fun H vv2 vv1 s₁ s₂ hd hl => ?_⟩
      rw [runR_append H rob _ _ (Nat.le_refl _) hjblk s₁,
        runR_append H rob _ _ (Nat.le_refl _) hjblk s₂]
      have hch := child_disjoint_diffAt H b hdj hd hl
      dsimp only at hch
      cases h1 : runR H ([.idx false true [.value kv']] ++ b.ops ++ [.ins true 1]) s₁ <;>
        cases h2 : runR H ([.idx false true [.value kv']] ++ b.ops ++ [.ins true 1]) s₂
      · trivial
      · rw [h1, h2] at hch; exact False.elim hch
      · rw [h1, h2] at hch; exact False.elim hch
      · simp only [h1, h2] at hch
        exact ihrest H vv2 vv1 _ _ hch.1 hch.2.1
  | child3 hk' hcb hdj hrest ih =>
      rename_i k' op1 op2 op3 rest kv'
      intro req rmid hreq hto
      have hreq0 := hreq
      have hto0 := hto
      have hsplit : .idx false true [k'] :: op1 :: op2 :: op3 :: .ins true 1 :: rest =
          ([.idx false true [k']] ++ [op1, op2, op3] ++ [.ins true 1]) ++ rest := rfl
      rw [hsplit, request_append] at hreq
      obtain ⟨ra, hra, hrb⟩ := bind_some_elim hreq
      obtain ⟨rb, hrb', hraEq⟩ := Option.map_eq_some_iff.mp hrb
      subst hraEq
      rw [List.mapM_append] at hto
      obtain ⟨roa, hroa, hrob⟩ := bind_some_elim hto
      obtain ⟨rob, hrob', hroaEq⟩ := bind_some_elim hrob
      simp only [Option.pure_def, Option.some.injEq] at hroaEq; subst hroaEq
      rw [request_append] at hra
      obtain ⟨ra12, hra12, hra3b⟩ := bind_some_elim hra
      obtain ⟨ra3, hra3, hraEq⟩ := Option.map_eq_some_iff.mp hra3b; subst hraEq
      rw [request_append] at hra12
      obtain ⟨ra1, hra1, hra2b⟩ := bind_some_elim hra12
      obtain ⟨ra2, hra2, hra12Eq⟩ := Option.map_eq_some_iff.mp hra2b; subst hra12Eq
      rw [List.mapM_append] at hroa
      obtain ⟨roa12, hroa12, hroab⟩ := bind_some_elim hroa
      obtain ⟨roa3, hroa3, hroaEq⟩ := bind_some_elim hroab
      simp only [Option.pure_def, Option.some.injEq] at hroaEq; subst hroaEq
      rw [List.mapM_append] at hroa12
      obtain ⟨roa1, hroa1, hroa12b⟩ := bind_some_elim hroa12
      obtain ⟨roa2, hroa2, hroa12Eq⟩ := bind_some_elim hroa12b
      simp only [Option.pure_def, Option.some.injEq] at hroa12Eq; subst hroa12Eq
      obtain ⟨kf, hkf, havk, _⟩ := LedgerPeephole.constAV_spec p env hk'
      simp [Exec.request, Op.mapM, hkf, Exec.blank] at hra1
      subst hra1
      simp [Op.toR, havk] at hroa1
      subst hroa1
      simp [Exec.request, Op.mapM, Exec.blank] at hra3
      subst hra3
      simp [Op.toR] at hroa3
      subst hroa3
      obtain ⟨b, hbEq⟩ := childR_req [op1, op2, op3] hcb ra2 roa2 hra2 hroa2
      subst hbEq
      obtain ⟨_, ihrest⟩ := ih hrb' hrob'
      have hjblk : jclosed ([.idx false true [.value kv']] ++ b.ops ++ [.ins true 1]) := by
        apply jclosed_of_zero_skip
        intro r hr; simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with (rfl | hr) | rfl
        · rfl
        · cases b <;> simp [ChildR.ops] at hr <;> rcases hr with rfl | rfl | rfl <;> rfl
        · rfl
      refine ⟨LedgerBatchPath.noJumps_jclosed (p := p) (env := env)
        (disjointMid_noJumps (DisjointMid.child3 hk' hcb hdj hrest)) hreq0 hto0,
        fun H vv2 vv1 s₁ s₂ hd hl => ?_⟩
      rw [runR_append H rob _ _ (Nat.le_refl _) hjblk s₁,
        runR_append H rob _ _ (Nat.le_refl _) hjblk s₂]
      have hch := child_disjoint_diffAt H b hdj hd hl
      dsimp only at hch
      cases h1 : runR H ([.idx false true [.value kv']] ++ b.ops ++ [.ins true 1]) s₁ <;>
        cases h2 : runR H ([.idx false true [.value kv']] ++ b.ops ++ [.ins true 1]) s₂
      · trivial
      · rw [h1, h2] at hch; exact False.elim hch
      · rw [h1, h2] at hch; exact False.elim hch
      · simp only [h1, h2] at hch
        exact ihrest H vv2 vv1 _ _ hch.1 hch.2.1

private theorem write2_collapse (H : Hooks) {kv vv2 vv1 : AV} {s₁ s₂ : VmState}
    (hdiff : StatesDiffAt kv vv2 vv1 s₁ s₂) (hs1 : s₁.stack.length = 3) :
    ∃ s₂',
      runR H [.push false (.cell kv), .push true (.cell vv2), .ins false 1] s₂ = some s₂' ∧
      s₁.er [] = s₂'.er [] := by
  obtain ⟨e₁, e₂, st, c, rds, rfl, rfl, hstr, _, hsvd⟩ := hdiff
  have hst3 : st.length + 3 ≤ maxStackHeight := by
    simp only [List.length_cons] at hs1; simp [maxStackHeight]; omega
  rw [write_exec_body H kv vv2 e₂ st c rds hst3]
  rcases he₁ : e₁.val with _ | _ | m₁ | es₁ | ⟨h₁, l₁⟩ <;>
    rcases he₂ : e₂.val with _ | _ | m₂ | es₂ | ⟨h₂, l₂⟩ <;>
    simp only [SVDiffAt, he₁, he₂] at hsvd
  · obtain ⟨hm, _⟩ := hsvd
    subst hm
    refine ⟨_, rfl, ?_⟩
    simp [VmState.er, Entry.er, hstr, he₁]
  · obtain ⟨i, hi, hil, hes, _⟩ := hsvd
    subst hes
    refine ⟨_, by rw [hi]; simp only [hil, ite_true]; rfl, ?_⟩
    simp [VmState.er, Entry.er, hstr, he₁]
  · obtain ⟨i, _, hash2, rfl, hi, hbd, _, hh2, hlv, _⟩ := hsvd
    subst hlv
    refine ⟨_, by rw [hi]; simp only [hbd, ite_false, hh2]; rfl, ?_⟩
    simp [VmState.er, Entry.er, hstr, he₁]

private theorem constImm?_spec (p : Prims) (env : Env) {e : Expr} {d : Nat}
    (h : constImm? e = some d) :
    ∃ c : Int, e = .const c ∧ immOf (Fr.ofInt c) = some d ∧
      d < 2 ^ 32 ∧
      Exec.request p env [.addi e] = some [.addi (Fr.ofInt c)] ∧
      Exec.request p env [.subi e] = some [.subi (Fr.ofInt c)] ∧
      (Exec.request p env [.addi e]).bind (List.mapM Op.toR) = some [.addi d] ∧
      (Exec.request p env [.subi e]).bind (List.mapM Op.toR) = some [.subi d] ∧
      (ledgerGroups p env true [.addi e]).isSome = true ∧
      (ledgerGroups p env false [.addi e]).isSome = true ∧
      (ledgerGroups p env true [.subi e]).isSome = true ∧
      (ledgerGroups p env false [.subi e]).isSome = true ∧
      Expr.varsList ((Op.addi e).blank.encode Expr.const) = [] ∧
      Expr.varsList ((Op.subi e).blank.encode Expr.const) = [] := by
  cases e with
  | const c =>
      simp only [constImm?] at h
      have hd : d < 2 ^ 32 := by
        unfold immOf at h
        split at h
        · simp at h; subst h; assumption
        · simp at h
      have haddi : (ledgerGroups p env true [.addi (.const c)]).isSome = true := by
        simp [ledgerGroups, Op.encode, Expr.evalList, Expr.eval]
      have haddiF : (ledgerGroups p env false [.addi (.const c)]).isSome = true := by
        simp [ledgerGroups, Op.encode, Expr.evalList, Expr.eval]
      have hsubi : (ledgerGroups p env true [.subi (.const c)]).isSome = true := by
        simp [ledgerGroups, Op.encode, Expr.evalList, Expr.eval]
      have hsubiF : (ledgerGroups p env false [.subi (.const c)]).isSome = true := by
        simp [ledgerGroups, Op.encode, Expr.evalList, Expr.eval]
      refine ⟨c, rfl, h, hd, ?_, ?_, ?_, ?_, haddi, haddiF, hsubi, hsubiF, rfl, rfl⟩
      · simp [Exec.request, Op.mapM, Expr.eval, Exec.blank]
      · simp [Exec.request, Op.mapM, Expr.eval, Exec.blank]
      · simp [Exec.request, Op.mapM, Expr.eval, Exec.blank, Op.toR, h]
      · simp [Exec.request, Op.mapM, Expr.eval, Exec.blank, Op.toR, h]
  | _ => simp [constImm?] at h

private theorem toHash_ofU64 {n : Nat} (hn : n < 2 ^ 64) :
    (AV.ofU64 n).toHash = some n := by
  have : n < 2 ^ 256 := Nat.lt_trans hn (by decide)
  simp [AV.ofU64, AV.toHash, this]

private theorem u64Aligned_spec {n : Nat} (hn : n < 2 ^ 64) :
    constAV (u64Aligned n) = some (AV.ofU64 n) := by
  have hmod : n < Fr.modulus := Nat.lt_trans hn (by decide : 2 ^ 64 < Fr.modulus)
  have hv : (Fr.ofNat n).val = n := Nat.mod_eq_of_lt hmod
  have haw : atomWidth (.bytes 8) = 1 := rfl
  have haof : atomOfFields (.bytes 8) [Fr.ofNat n] = n := by
    simp [atomOfFields, hv]
  have haf : atomFits (.bytes 8) n = true := by
    simp [atomFits, show 8 * 8 = 64 by omega, hn]
  have hof : AV.ofAligned ⟨[.bytes 8], [Fr.ofInt (n : Int)]⟩ = some (AV.ofU64 n) := by
    rw [Fr.ofInt_natCast]
    simp [AV.ofAligned, AV.ofFields, haw, haof, haf, AV.ofU64]
  simp [constAV, u64Aligned, hof]

private theorem findAndFoldCounter_spec (kv : AV) (c : Nat) :
    ∀ (rest : List (Op Expr)) {v2 : Aligned Expr} {rest' : List (Op Expr)},
      findAndFoldCounter kv c rest = some (v2, rest') →
      ∃ (mid : List (Op Expr)) (k2 : Aligned Expr) (isAdd : Bool) (dExpr : Expr)
        (c2 : Bool) (d : Nat) (tail : List (Op Expr)),
        constAV k2 = some kv ∧
        constImm? dExpr = some d ∧
        (if isAdd = true then c + d < 2 ^ 64 ∧ v2 = u64Aligned (c + d) else d ≤ c ∧ v2 = u64Aligned (c - d)) ∧
        LedgerBatchPath.ruleCTailSafe tail = true ∧
        DisjointMid kv mid ∧
        rest = mid ++ [.idx false true [k2], (if isAdd = true then .addi dExpr else .subi dExpr), .ins c2 1] ++ tail ∧
        rest' = mid ++ tail := by
  intro rest v2 rest' h
  unfold findAndFoldCounter at h
  split at h
  · next k2 dExpr c2 tail =>
      by_cases heq : (constAV k2 == some kv) = true
      · have hk2 : constAV k2 = some kv := (beq_iff_eq ..).mp heq
        simp only [heq, ite_true] at h
        cases hcd : constImm? dExpr with
        | none => simp [hcd] at h
        | some d =>
            simp only [hcd] at h
            by_cases hcond : (c + d < 2 ^ 64 && LedgerBatchPath.ruleCTailSafe tail) = true
            · simp only [hcond, ite_true, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              exact ⟨[], k2, true, dExpr, c2, d, tail, hk2, hcd, ⟨hcond.1, rfl⟩, hcond.2, .nil, rfl, rfl⟩
            · simp [hcond] at h
      · simp only [heq, Bool.false_eq_true, ite_false] at h
        cases hck2 : constAV k2 with
        | none => simp [hck2] at h
        | some kv2 =>
            simp only [hck2] at h
            by_cases hok : (c2 && LedgerPeephole.disjointKey kv kv2) = true
            · simp only [Bool.and_eq_true] at hok
              rcases hok with ⟨rfl, hdj⟩
              simp only [Bool.true_and, hdj, ite_true] at h
              obtain ⟨⟨vf, tail'⟩, hm, hpair⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at hpair
              obtain ⟨rfl, rfl⟩ := hpair
              obtain ⟨mid, k2', isAdd, dExpr', c2', d', tl, hk2', hd', hbd, hrc, hdm, hrest, hrest'⟩ :=
                findAndFoldCounter_spec kv c tail hm
              exact ⟨.idx false true [k2] :: .addi dExpr :: .ins true 1 :: mid, k2', isAdd, dExpr', c2', d', tl,
                hk2', hd', hbd, hrc, .child1 hck2 rfl hdj hdm, by simp [hrest], by simp [hrest']⟩
            · simp [hok] at h
  · next _ k2 dExpr c2 tail =>
      by_cases heq : (constAV k2 == some kv) = true
      · have hk2 : constAV k2 = some kv := (beq_iff_eq ..).mp heq
        simp only [heq, ite_true] at h
        cases hcd : constImm? dExpr with
        | none => simp [hcd] at h
        | some d =>
            simp only [hcd] at h
            by_cases hcond : (d ≤ c && LedgerBatchPath.ruleCTailSafe tail) = true
            · simp only [hcond, ite_true, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              exact ⟨[], k2, false, dExpr, c2, d, tail, hk2, hcd, ⟨hcond.1, rfl⟩, hcond.2, .nil, rfl, rfl⟩
            · simp [hcond] at h
      · simp only [heq, Bool.false_eq_true, ite_false] at h
        cases hck2 : constAV k2 with
        | none => simp [hck2] at h
        | some kv2 =>
            simp only [hck2] at h
            by_cases hok : (c2 && LedgerPeephole.disjointKey kv kv2) = true
            · simp only [Bool.and_eq_true] at hok
              rcases hok with ⟨rfl, hdj⟩
              simp only [Bool.true_and, hdj, ite_true] at h
              obtain ⟨⟨vf, tail'⟩, hm, hpair⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at hpair
              obtain ⟨rfl, rfl⟩ := hpair
              obtain ⟨mid, k2', isAdd, dExpr', c2', d', tl, hk2', hd', hbd, hrc, hdm, hrest, hrest'⟩ :=
                findAndFoldCounter_spec kv c tail hm
              exact ⟨.idx false true [k2] :: .subi dExpr :: .ins true 1 :: mid, k2', isAdd, dExpr', c2', d', tl,
                hk2', hd', hbd, hrc, .child1 hck2 rfl hdj hdm, by simp [hrest], by simp [hrest']⟩
            · simp [hok] at h
  · next k2 v2' tail =>
      cases hck2 : constAV k2 with
      | none => simp [hck2] at h
      | some kv2 =>
          simp only [hck2] at h
          by_cases hdj : ((kv2 != kv) && LedgerPeephole.disjointKey kv kv2) = true
          · simp only [hdj, ite_true] at h
            obtain ⟨⟨vf, tail'⟩, hm, hpair⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at hpair
            obtain ⟨rfl, rfl⟩ := hpair
            obtain ⟨mid, k2', isAdd, dExpr', c2', d', tl, hk2', hd', hbd, hrc, hdm, hrest, hrest'⟩ :=
              findAndFoldCounter_spec kv c tail hm
            simp only [Bool.and_eq_true] at hdj
            exact ⟨.push false k2 :: .push true v2' :: .ins false 1 :: mid, k2', isAdd, dExpr', c2', d', tl,
              hk2', hd', hbd, hrc, .write hck2 hdj.2 hdm, by simp [hrest], by simp [hrest']⟩
          · simp [hdj] at h
  · next k' op1 tail _ _ =>
      by_cases hcb : LedgerBatchPath.isSimpleChildBody [op1] = true
      · simp only [hcb, ite_true] at h
        cases hck' : constAV k' with
        | none => simp [hck'] at h
        | some kv' =>
            simp only [hck'] at h
            by_cases hdj : LedgerPeephole.disjointKey kv kv' = true
            · simp only [hdj, ite_true] at h
              obtain ⟨⟨vf, tail'⟩, hm, hpair⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at hpair
              obtain ⟨rfl, rfl⟩ := hpair
              obtain ⟨mid, k2', isAdd, dExpr', c2', d', tl, hk2', hd', hbd, hrc, hdm, hrest, hrest'⟩ :=
                findAndFoldCounter_spec kv c tail hm
              exact ⟨.idx false true [k'] :: op1 :: .ins true 1 :: mid, k2', isAdd, dExpr', c2', d', tl,
                hk2', hd', hbd, hrc, .child1 hck' hcb hdj hdm, by simp [hrest], by simp [hrest']⟩
            · simp [hdj] at h
      · simp [hcb] at h
  · next k' op1 op2 op3 tail _ _ _ =>
      by_cases hcb : LedgerBatchPath.isSimpleChildBody [op1, op2, op3] = true
      · simp only [hcb, ite_true] at h
        cases hck' : constAV k' with
        | none => simp [hck'] at h
        | some kv' =>
            simp only [hck'] at h
            by_cases hdj : LedgerPeephole.disjointKey kv kv' = true
            · simp only [hdj, ite_true] at h
              obtain ⟨⟨vf, tail'⟩, hm, hpair⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at hpair
              obtain ⟨rfl, rfl⟩ := hpair
              obtain ⟨mid, k2', isAdd, dExpr', c2', d', tl, hk2', hd', hbd, hrc, hdm, hrest, hrest'⟩ :=
                findAndFoldCounter_spec kv c tail hm
              exact ⟨.idx false true [k'] :: op1 :: op2 :: op3 :: .ins true 1 :: mid, k2', isAdd, dExpr', c2', d', tl,
                hk2', hd', hbd, hrc, .child3 hck' hcb hdj hdm, by simp [hrest], by simp [hrest']⟩
            · simp [hdj] at h
      · simp [hcb] at h
  · simp at h

private theorem toU64_toHash {v : AV} {n : Nat} (h : v.toU64 = some n) :
    v.toHash = some n ∧ n < 2 ^ 64 := by
  unfold AV.toU64 at h
  split at h
  · next x hx =>
      by_cases hx' : x < 2 ^ 64
      · simp only [hx', ite_true, Option.some.injEq] at h
        subst h
        have hx256 : x < 2 ^ 256 := Nat.lt_trans hx' (by decide)
        exact ⟨by simp [AV.toHash, hx, hx256], hx'⟩
      · simp [hx'] at h
  · simp at h

private theorem counterStep_collapse (H : Hooks) {kv vv2 vv1 : AV} {c d : Nat} {isAdd c2 : Bool}
    {s₁ s₂ : VmState}
    (hok2 : LedgerBatchPath.CacheKeysOk s₂)
    (hdiff : StatesDiffAt kv vv2 vv1 s₁ s₂) (hs1 : s₁.stack.length = 3)
    (hu1 : vv1.toU64 = some c)
    (hres : if isAdd then c + d < 2 ^ 64 ∧ vv2 = AV.ofU64 (c + d) else d ≤ c ∧ vv2 = AV.ofU64 (c - d)) :
    ∃ s₂',
      runR H [.idx false true [.value kv], (if isAdd then .addi d else .subi d), .ins c2 1] s₂ = some s₂' ∧
      s₁.er [] = s₂'.er [] := by
  obtain ⟨e₁, e₂, st, cache, rds, rfl, rfl, hstr, _, hsvd⟩ := hdiff
  have hstLen : st.length = 2 := by simp only [List.length_cons] at hs1; omega
  have hm_top : ¬ (st.length + 1 > maxStackHeight) := by simp [maxStackHeight, hstLen]
  have hm_mid : ¬ (st.length + 1 + 1 > maxStackHeight) := by simp [maxStackHeight, hstLen]
  have hm_3 : ¬ (st.length + 1 + 1 + 1 > maxStackHeight) := by simp [maxStackHeight, hstLen]
  have hlt1 : ¬ (st.length + 1 < 0 + 1) := by omega
  have hlt3 : ¬ (st.length + 1 + 1 + 1 < 3) := by omega
  have hlt1_3 : ¬ (st.length + 1 + 1 + 1 < 1) := by omega
  have hhit : (cache.visit (e₂.key.push kv)).1.contains (e₂.key.push kv) = true := by
    apply LedgerBatchPath.cache_visit_contains_of_ok
    intro n p hn
    have he2 : e₂ ∈ (e₂ :: st) := List.mem_cons_self ..
    cases hek : e₂.key with
    | none => simp [CKey.push, hek] at hn
    | some np =>
        rcases np with ⟨m, ps⟩
        simp [CKey.push, hek] at hn
        rcases hn with ⟨rfl, _⟩
        exact hok2 e₂ he2 m ps hek
  rw [LedgerBatchPath.runR_zero_skip H (.idx false true [.value kv]) _ _ rfl]
  simp only [ROp.exec, ROp.stackReq, List.filter, List.length_cons, List.length_nil,
    hlt1, ite_false, ite_true, List.drop_zero, List.nil_append, VmState.pop, List.foldl_cons,
    List.foldl_nil, idxWalk, SV.asCell, VmState.push, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, idxOne, Bool.false_and, Bool.false_eq_true]
  have hc_lt : c < 2 ^ 64 := (toU64_toHash hu1).2
  have ⟨hc64, hv2_eq⟩ : (if isAdd then c + d else c - d) < 2 ^ 64 ∧ vv2 = AV.ofU64 (if isAdd then c + d else c - d) := by
    cases isAdd <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hres ⊢
    · exact ⟨by omega, hres.2⟩
    · exact hres
  rcases he₁ : e₁.val with _ | _ | m₁ | es₁ | ⟨h₁, l₁⟩ <;>
    rcases he₂ : e₂.val with _ | _ | m₂ | es₂ | ⟨h₂, l₂⟩ <;>
    simp only [SVDiffAt, he₁, he₂] at hsvd
  · obtain ⟨hm, hget⟩ := hsvd
    subst hm; subst hv2_eq
    simp only [Option.getD_some, hget, Option.bind_some]
    cases isAdd
    · obtain ⟨hle, _⟩ := hres
      simp only [Bool.false_eq_true, ite_false]
      rw [LedgerBatchPath.runR_zero_skip H (.subi d) _ _ rfl]
      simp only [ROp.exec, ROp.stackReq, List.length_cons, hlt1_3, ite_false,
        VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, hu1, hle, ite_true,
        VmState.pushNew, VmState.push, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hm_3]
      rw [LedgerBatchPath.runR_zero_skip H (.ins c2 1) _ _ rfl]
      simp [ROp.exec, ROp.stackReq, hlt3, VmState.pop, insLoop, SV.asCell, he₂, hhit, hm_top, runR,
        VmState.er, Entry.er, hstr, he₁]
    · obtain ⟨hov, _⟩ := hres
      simp only [ite_true]
      rw [LedgerBatchPath.runR_zero_skip H (.addi d) _ _ rfl]
      simp only [ROp.exec, ROp.stackReq, List.length_cons, hlt1_3, ite_false,
        VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, hu1, hov, ite_true,
        VmState.pushNew, VmState.push, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hm_3]
      rw [LedgerBatchPath.runR_zero_skip H (.ins c2 1) _ _ rfl]
      simp [ROp.exec, ROp.stackReq, hlt3, VmState.pop, insLoop, SV.asCell, he₂, hhit, hm_top, runR,
        VmState.er, Entry.er, hstr, he₁]
  · obtain ⟨i, hi, hil, hes, hget⟩ := hsvd
    subst hes; subst hv2_eq
    have hi_get : es₂[i]? = some (.cell vv1) := hget
    simp only [hi, Option.bind_some, hi_get]
    cases isAdd
    · obtain ⟨hle, _⟩ := hres
      simp only [Bool.false_eq_true, ite_false]
      rw [LedgerBatchPath.runR_zero_skip H (.subi d) _ _ rfl]
      simp only [ROp.exec, ROp.stackReq, List.length_cons, hlt1_3, ite_false,
        VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, hu1, hle, ite_true,
        VmState.pushNew, VmState.push, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hm_3]
      rw [LedgerBatchPath.runR_zero_skip H (.ins c2 1) _ _ rfl]
      simp [ROp.exec, ROp.stackReq, hlt3, VmState.pop, insLoop, SV.asCell, he₂, hi, hil, hm_top,
        runR, VmState.er, Entry.er, hstr, he₁]
    · obtain ⟨hov, _⟩ := hres
      simp only [ite_true]
      rw [LedgerBatchPath.runR_zero_skip H (.addi d) _ _ rfl]
      simp only [ROp.exec, ROp.stackReq, List.length_cons, hlt1_3, ite_false,
        VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, hu1, hov, ite_true,
        VmState.pushNew, VmState.push, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hm_3]
      rw [LedgerBatchPath.runR_zero_skip H (.ins c2 1) _ _ rfl]
      simp [ROp.exec, ROp.stackReq, hlt3, VmState.pop, insLoop, SV.asCell, he₂, hi, hil, hm_top,
        runR, VmState.er, Entry.er, hstr, he₁]
  · obtain ⟨i, hash1, hash2, rfl, hi, hbd, hh1, hh2, hlv, hget⟩ := hsvd
    subst hlv; subst hv2_eq
    obtain ⟨hh_u1, hc64'⟩ := toU64_toHash hu1
    rw [hh_u1, Option.some.injEq] at hh1; subst hh1
    have hofh : (AV.ofHash c).toU64 = some c := by
      simp [AV.ofHash, AV.toU64, hc64']
    have hofh_res : (AV.ofU64 (if isAdd then c + d else c - d)).toHash = some (if isAdd then c + d else c - d) :=
      toHash_ofU64 hc64
    rw [hofh_res, Option.some.injEq] at hh2; subst hh2
    simp only [hi, Option.bind_some, hbd, ite_false, hget]
    cases isAdd
    · obtain ⟨hle, _⟩ := hres
      simp only [Bool.false_eq_true, ite_false]
      simp only [Bool.false_eq_true, ite_false] at hofh_res
      rw [LedgerBatchPath.runR_zero_skip H (.subi d) _ _ rfl]
      simp only [ROp.exec, ROp.stackReq, List.length_cons, hlt1_3, ite_false,
        VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, hofh, hle, ite_true,
        VmState.pushNew, VmState.push, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hm_3]
      rw [LedgerBatchPath.runR_zero_skip H (.ins c2 1) _ _ rfl]
      simp [ROp.exec, ROp.stackReq, hlt3, VmState.pop, insLoop, SV.asCell, he₂, hhit, hi, hbd,
        hofh_res, hm_top, runR, VmState.er, Entry.er, hstr, he₁]
    · obtain ⟨hov, _⟩ := hres
      simp only [ite_true]
      simp only [ite_true] at hofh_res
      rw [LedgerBatchPath.runR_zero_skip H (.addi d) _ _ rfl]
      simp only [ROp.exec, ROp.stackReq, List.length_cons, hlt1_3, ite_false,
        VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, hofh, hov, ite_true,
        VmState.pushNew, VmState.push, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hm_3]
      rw [LedgerBatchPath.runR_zero_skip H (.ins c2 1) _ _ rfl]
      simp [ROp.exec, ROp.stackReq, hlt3, VmState.pop, insLoop, SV.asCell, he₂, hhit, hi, hbd,
        hofh_res, hm_top, runR, VmState.er, Entry.er, hstr, he₁]

private theorem pushWrite_const_spec (p : Prims) (env : Env) {k v : Aligned Expr} {kv vv : AV}
    (hk : constAV k = some kv) (hv : constAV v = some vv) :
    ∃ kf vf,
      Exec.request p env [.push false k, .push true v, .ins false 1] =
        some [.push false kf, .push true vf, .ins false 1] ∧
      ((Exec.request p env [.push false k, .push true v, .ins false 1]).bind (List.mapM Op.toR)) =
        some [.push false (.cell kv), .push true (.cell vv), .ins false 1] ∧
      (ledgerGroups p env true [.push false k, .push true v, .ins false 1]).isSome = true ∧
      (ledgerGroups p env false [.push false k, .push true v, .ins false 1]).isSome = true ∧
      LedgerBatchPath.noJumps [.push false k, .push true v, .ins false 1] = true ∧
      allResults [.push false k, .push true v, .ins false 1] = [] ∧
      (([.push false k, .push true v, .ins false 1] : List (Op Expr)).flatMap
        fun op => Expr.varsList (op.blank.encode Expr.const)) = [] := by
  obtain ⟨kf, hkreq, hkto, hklgT, hklgF, hkvars⟩ := LedgerPeephole.push_const_spec p env false hk
  obtain ⟨vf, hvreq, hvto, hvlgT, hvlgF, hvvars⟩ := LedgerPeephole.push_const_spec p env true hv
  have hsplit : ([Op.push false k, Op.push true v, Op.ins false 1] : List (Op Expr)) =
      [Op.push false k] ++ [Op.push true v] ++ [Op.ins false 1] := rfl
  have hinsReq : Exec.request p env [.ins false 1] = some [.ins false 1] := by
    simp [Exec.request, Op.mapM, Exec.blank]
  have hinsTo : (Exec.request p env [.ins false 1]).bind (List.mapM Op.toR) = some [.ins false 1] := by
    simp [Exec.request, Op.mapM, Exec.blank, Op.toR]
  have hinsT : (ledgerGroups p env true [.ins false 1]).isSome = true := by
    simp [ledgerGroups, Op.encode, Expr.evalList, Expr.eval]
  have hinsF : (ledgerGroups p env false [.ins false 1]).isSome = true := by
    simp [ledgerGroups, Op.encode, Expr.evalList, Expr.eval]
  have hlgT : (ledgerGroups p env true [.push false k, .push true v, .ins false 1]).isSome = true := by
    rw [hsplit, ledgerGroups_append, ledgerGroups_append]
    obtain ⟨_, h1⟩ := Option.isSome_iff_exists.mp hklgT
    obtain ⟨_, h2⟩ := Option.isSome_iff_exists.mp hvlgT
    obtain ⟨_, h3⟩ := Option.isSome_iff_exists.mp hinsT
    simp [h1, h2, h3]
  have hlgF : (ledgerGroups p env false [.push false k, .push true v, .ins false 1]).isSome = true := by
    rw [hsplit, ledgerGroups_append, ledgerGroups_append]
    obtain ⟨_, h1⟩ := Option.isSome_iff_exists.mp hklgF
    obtain ⟨_, h2⟩ := Option.isSome_iff_exists.mp hvlgF
    obtain ⟨_, h3⟩ := Option.isSome_iff_exists.mp hinsF
    simp [h1, h2, h3]
  refine ⟨kf, vf, ?_, ?_, hlgT, hlgF, rfl, rfl, ?_⟩
  · rw [hsplit, request_append, request_append, hkreq, hvreq, hinsReq]
    rfl
  · rw [hsplit, request_append_map_toR, request_append_map_toR, hkto, hvto, hinsTo]
    rfl
  · simp [hkvars, hvvars, show Expr.varsList ((Op.ins false 1).blank.encode Expr.const) = [] from rfl]

/-! ## Single hoist step equivalence (`oneHoistStep_spec`) -/

private theorem oneHoistStep_spec (p : Prims) (env : Env)
    {k v1 v2 k2 : Aligned Expr} {kv vv1 vv2 : AV} {mid tail : List (Op Expr)}
    (hk : constAV k = some kv) (hv1 : constAV v1 = some vv1)
    (hk2 : constAV k2 = some kv) (hv2 : constAV v2 = some vv2)
    (hhash : vv1.toHash.isSome = vv2.toHash.isSome)
    (hrc : LedgerBatchPath.ruleCTailSafe tail = true)
    (hdm : DisjointMid kv mid) :
    let lhs := [.push false k, .push true v2, .ins false 1] ++ mid ++ tail
    let rhs := [.push false k, .push true v1, .ins false 1] ++ mid ++
      [.push false k2, .push true v2, .ins false 1] ++ tail
    (Exec.request p env lhs).isSome = (Exec.request p env rhs).isSome ∧
    ((Exec.request p env lhs).bind (List.mapM Op.toR)).isSome =
      ((Exec.request p env rhs).bind (List.mapM Op.toR)).isSome ∧
    (∀ act, (ledgerGroups p env act lhs).isSome = (ledgerGroups p env act rhs).isSome) ∧
    (∀ reqL reqR, Exec.request p env lhs = some reqL → Exec.request p env rhs = some reqR →
      popeqAligns reqL = popeqAligns reqR) ∧
    allResults lhs = allResults rhs ∧
    (∀ w, w ∈ lhs.flatMap (fun op => Expr.varsList (op.blank.encode Expr.const)) →
      w ∈ rhs.flatMap (fun op => Expr.varsList (op.blank.encode Expr.const))) ∧
    (∀ H s, LedgerBatchPath.CacheKeysOk s → s.stack.length = 3 →
      (((Exec.request p env lhs).bind (List.mapM Op.toR)).bind fun rops => (runR H rops s).map (·.er [])) =
      (((Exec.request p env rhs).bind (List.mapM Op.toR)).bind fun rops => (runR H rops s).map (·.er []))) := by
  intro lhs rhs
  obtain ⟨kf1', vf1', hreqW1', hw1'_tor, hw1'_lgT, hw1'_lgF, _, hw1'_res, hw1'_vars⟩ :=
    pushWrite_const_spec p env hk hv2
  obtain ⟨kf1, vf1, hreqW1, hw1_tor, hw1_lgT, hw1_lgF, _, hw1_res, hw1_vars⟩ :=
    pushWrite_const_spec p env hk hv1
  obtain ⟨kf2, vf2, hreqW2, hw2_tor, hw2_lgT, hw2_lgF, _, hw2_res, hw2_vars⟩ :=
    pushWrite_const_spec p env hk2 hv2
  have hpW1' : popeqAligns [.push false kf1', .push true vf1', .ins false 1] = [] := by
    simp [popeqAligns]
  have hpW1 : popeqAligns [.push false kf1, .push true vf1, .ins false 1] = [] := by
    simp [popeqAligns]
  have hpW2 : popeqAligns [.push false kf2, .push true vf2, .ins false 1] = [] := by
    simp [popeqAligns]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [lhs, rhs]
    simp only [request_append, hreqW1', hreqW1, hreqW2, Option.bind_some, Option.map_some]
    cases Exec.request p env mid <;> cases Exec.request p env tail <;> rfl
  · dsimp only [lhs, rhs]
    simp only [request_append_map_toR, hw1'_tor, hw1_tor, hw2_tor, Option.bind_some, Option.map_some]
    cases (Exec.request p env mid).bind (List.mapM Op.toR) <;>
      cases (Exec.request p env tail).bind (List.mapM Op.toR) <;> rfl
  · intro act
    have hg1' : (ledgerGroups p env act [.push false k, .push true v2, .ins false 1]).isSome = true := by
      cases act <;> assumption
    have hg1 : (ledgerGroups p env act [.push false k, .push true v1, .ins false 1]).isSome = true := by
      cases act <;> assumption
    have hg2 : (ledgerGroups p env act [.push false k2, .push true v2, .ins false 1]).isSome = true := by
      cases act <;> assumption
    obtain ⟨_, h1'⟩ := Option.isSome_iff_exists.mp hg1'
    obtain ⟨_, h1⟩ := Option.isSome_iff_exists.mp hg1
    obtain ⟨_, h2⟩ := Option.isSome_iff_exists.mp hg2
    dsimp only [lhs, rhs]
    simp only [ledgerGroups_append, h1', h1, h2, Option.bind_some, Option.map_some]
    cases ledgerGroups p env act mid <;> cases ledgerGroups p env act tail <;> rfl
  · intro reqL reqR hL hR
    dsimp only [lhs] at hL; dsimp only [rhs] at hR
    rw [request_append, request_append, hreqW1'] at hL
    simp only [Option.bind_some] at hL
    obtain ⟨reqMW1_L, hMW1_L, htl_L⟩ := bind_some_elim hL
    obtain ⟨reqM_L, hreqM_L, hMW1Eq_L⟩ := Option.map_eq_some_iff.mp hMW1_L
    obtain ⟨reqT_L, hreqT_L, hEqL⟩ := Option.map_eq_some_iff.mp htl_L
    rw [request_append] at hR
    obtain ⟨reqMW2_R, hreqMW2_R, htlR⟩ := bind_some_elim hR
    obtain ⟨reqT_R, hreqT_R, hEqR⟩ := Option.map_eq_some_iff.mp htlR
    rw [request_append, hreqW2] at hreqMW2_R
    obtain ⟨reqMW1_R, hreqMW1_R, hw2R⟩ := bind_some_elim hreqMW2_R
    obtain ⟨w2_R, hw2EqR, hmW2EqR⟩ := Option.map_eq_some_iff.mp hw2R
    cases hw2EqR
    rw [request_append, hreqW1] at hreqMW1_R
    simp only [Option.bind_some] at hreqMW1_R
    obtain ⟨reqM_R, hreqM_R, hmEqR⟩ := Option.map_eq_some_iff.mp hreqMW1_R
    rw [hreqM_L] at hreqM_R; cases hreqM_R
    rw [hreqT_L] at hreqT_R; cases hreqT_R
    subst hEqL; subst hMW1Eq_L; subst hEqR; subst hmW2EqR; subst hmEqR
    have hpM := popeqAligns_nil_of_no_popeq p env (disjointMid_no_popeq hdm) hreqM_L
    simp only [LedgerBatchPath.popeqAligns_append, hpW1', hpW1, hpW2, hpM, List.nil_append]
  · dsimp only [lhs, rhs]
    simp only [allResults_append, hw1'_res, hw1_res, hw2_res, List.nil_append, List.append_nil]
  · intro w hw
    dsimp only [lhs] at hw; dsimp only [rhs]
    simp only [List.flatMap_cons, List.flatMap_append, List.mem_append,
      constAV_push_blank_vars false hk, constAV_push_blank_vars true hv2,
      constAV_push_blank_vars false hk2, constAV_push_blank_vars true hv1,
      show Expr.varsList ((Op.ins false 1).blank.encode Expr.const) = [] from rfl,
      List.not_mem_nil, false_or] at hw ⊢
    rcases hw with hw_mid | hw_tail
    · exact Or.inl (Or.inl hw_mid)
    · exact Or.inr hw_tail
  · intro H s hsok hslen
    dsimp only [lhs, rhs]
    simp only [request_append_map_toR, hw1'_tor, hw1_tor, hw2_tor, Option.bind_some, Option.map_some]
    cases hmid : (Exec.request p env mid).bind (List.mapM Op.toR) with
    | none => rfl
    | some rmid =>
        cases htail : (Exec.request p env tail).bind (List.mapM Op.toR) with
        | none => rfl
        | some rtail =>
            simp only [Option.bind_some, Option.map_some]
            obtain ⟨reqM, hreqM, htoM⟩ := bind_some_elim hmid
            obtain ⟨reqT, hreqT, htoT⟩ := bind_some_elim htail
            obtain ⟨hjmid, hmidDiff⟩ := disjointMid_diffAt p env hdm hreqM htoM
            have hjw1' : jclosed [.push false (.cell kv), .push true (.cell vv2), .ins false 1] := by
              apply jclosed_of_zero_skip; intro r hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl <;> rfl
            have hjw1 : jclosed [.push false (.cell kv), .push true (.cell vv1), .ins false 1] := by
              apply jclosed_of_zero_skip; intro r hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl <;> rfl
            have hjw2 : jclosed [.push false (.cell kv), .push true (.cell vv2), .ins false 1] := hjw1'
            have hRassoc :
                ([ROp.push false (.cell kv), .push true (.cell vv1), .ins false 1] ++ rmid ++
                  [.push false (.cell kv), .push true (.cell vv2), .ins false 1] ++ rtail) =
                [.push false (.cell kv), .push true (.cell vv1), .ins false 1] ++
                  (rmid ++ ([.push false (.cell kv), .push true (.cell vv2), .ins false 1] ++ rtail)) := by
              simp [List.append_assoc]
            rw [List.append_assoc,
              runR_append H (rmid ++ rtail) _ _ (Nat.le_refl _) hjw1' s,
              hRassoc,
              runR_append H _ _ _ (Nat.le_refl _) hjw1 s]
            have hw1 := write1_diffAt H kv vv1 vv2 s hhash hslen
            cases h1 : runR H [.push false (.cell kv), .push true (.cell vv2), .ins false 1] s <;>
              cases h2 : runR H [.push false (.cell kv), .push true (.cell vv1), .ins false 1] s <;>
              simp [h1, h2] at hw1 ⊢
            rename_i s₁ s₂
            obtain ⟨hdiff, hl1, _⟩ := hw1
            have hok1 := LedgerBatchPath.runR_cacheKeys H _ s s₁ hsok h1
            have hok2 := LedgerBatchPath.runR_cacheKeys H _ s s₂ hsok h2
            rw [show (rmid ++ ROp.push false (.cell kv) :: ROp.push true (.cell vv2) :: ROp.ins false 1 :: rtail) =
                rmid ++ ([ROp.push false (.cell kv), .push true (.cell vv2), .ins false 1] ++ rtail) from rfl]
            have hstep2 :
                runR H (rmid ++ ([ROp.push false (.cell kv), .push true (.cell vv2), .ins false 1] ++ rtail)) s₂ =
                  (runR H rmid s₂).bind
                    (runR H ([ROp.push false (.cell kv), .push true (.cell vv2), .ins false 1] ++ rtail)) :=
              runR_append H ([ROp.push false (.cell kv), .push true (.cell vv2), .ins false 1] ++ rtail) _ _
                (Nat.le_refl _) hjmid s₂
            rw [runR_append H rtail _ _ (Nat.le_refl _) hjmid s₁, hstep2]
            have hmd := hmidDiff H vv2 vv1 s₁ s₂ hdiff hl1
            cases hm1 : runR H rmid s₁ <;> cases hm2 : runR H rmid s₂ <;> simp [hm1, hm2] at hmd ⊢
            rename_i s₁' s₂'
            obtain ⟨hdiff', hl1', _⟩ := hmd
            have hok1' := LedgerBatchPath.runR_cacheKeys H rmid s₁ s₁' hok1 hm1
            have hok2' := LedgerBatchPath.runR_cacheKeys H rmid s₂ s₂' hok2 hm2
            rw [show (ROp.push false (.cell kv) :: ROp.push true (.cell vv2) :: ROp.ins false 1 :: rtail) =
                [ROp.push false (.cell kv), .push true (.cell vv2), .ins false 1] ++ rtail from rfl]
            rw [runR_append H rtail _ _ (Nat.le_refl _) hjw2 s₂']
            obtain ⟨s₂'', hw2, her⟩ := write2_collapse H hdiff' hl1'
            rw [hw2]
            simp only [Option.bind_some]
            have hok2'' := LedgerBatchPath.runR_cacheKeys H _ s₂' s₂'' hok2' hw2
            exact LedgerBatchPath.runR_er_ruleC p env H tail.length tail reqT rtail s₁' s₂''
              (Nat.le_refl _) hrc hreqT htoT hok1' hok2'' her

private theorem oneFoldCounterStep_spec (p : Prims) (env : Env)
    {k v1 k2 v2 : Aligned Expr} {kv vv1 : AV} {c d : Nat} {isAdd c2 : Bool}
    {dExpr : Expr} {mid tail : List (Op Expr)}
    (hk : constAV k = some kv) (hv1 : constAV v1 = some vv1) (hu1 : vv1.toU64 = some c)
    (hk2 : constAV k2 = some kv) (hd : constImm? dExpr = some d)
    (hres : if isAdd then c + d < 2 ^ 64 ∧ v2 = u64Aligned (c + d) else d ≤ c ∧ v2 = u64Aligned (c - d))
    (hrc : LedgerBatchPath.ruleCTailSafe tail = true)
    (hdm : DisjointMid kv mid) :
    let lhs := [.push false k, .push true v2, .ins false 1] ++ mid ++ tail
    let rhs := [.push false k, .push true v1, .ins false 1] ++ mid ++
      [.idx false true [k2], (if isAdd then .addi dExpr else .subi dExpr), .ins c2 1] ++ tail
    (Exec.request p env lhs).isSome = (Exec.request p env rhs).isSome ∧
    ((Exec.request p env lhs).bind (List.mapM Op.toR)).isSome =
      ((Exec.request p env rhs).bind (List.mapM Op.toR)).isSome ∧
    (∀ act, (ledgerGroups p env act lhs).isSome = (ledgerGroups p env act rhs).isSome) ∧
    (∀ reqL reqR, Exec.request p env lhs = some reqL → Exec.request p env rhs = some reqR →
      popeqAligns reqL = popeqAligns reqR) ∧
    allResults lhs = allResults rhs ∧
    (∀ w, w ∈ lhs.flatMap (fun op => Expr.varsList (op.blank.encode Expr.const)) →
      w ∈ rhs.flatMap (fun op => Expr.varsList (op.blank.encode Expr.const))) ∧
    (∀ H s, LedgerBatchPath.CacheKeysOk s → s.stack.length = 3 →
      (((Exec.request p env lhs).bind (List.mapM Op.toR)).bind fun rops => (runR H rops s).map (·.er [])) =
      (((Exec.request p env rhs).bind (List.mapM Op.toR)).bind fun rops => (runR H rops s).map (·.er []))) := by
  intro lhs rhs
  have hc_lt : c < 2 ^ 64 := (toU64_toHash hu1).2
  have ⟨hc64, hv2_eq⟩ : (if isAdd then c + d else c - d) < 2 ^ 64 ∧ v2 = u64Aligned (if isAdd then c + d else c - d) := by
    cases isAdd <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hres ⊢
    · exact ⟨by omega, hres.2⟩
    · exact hres
  subst hv2_eq
  have hv2 : constAV (u64Aligned (if isAdd then c + d else c - d)) =
      some (AV.ofU64 (if isAdd then c + d else c - d)) := u64Aligned_spec hc64
  have hhash : vv1.toHash.isSome = (AV.ofU64 (if isAdd then c + d else c - d)).toHash.isSome := by
    rw [(toU64_toHash hu1).1, toHash_ofU64 hc64]; rfl
  obtain ⟨kf1', vf1', hreqW1', hw1'_tor, hw1'_lgT, hw1'_lgF, _, hw1'_res, hw1'_vars⟩ :=
    pushWrite_const_spec p env hk hv2
  obtain ⟨kf1, vf1, hreqW1, hw1_tor, hw1_lgT, hw1_lgF, _, hw1_res, hw1_vars⟩ :=
    pushWrite_const_spec p env hk hv1
  obtain ⟨kf2, hkf2, havk2, _⟩ := LedgerPeephole.constAV_spec p env hk2
  obtain ⟨_, _, _, hkf2_lgT, hkf2_lgF, _⟩ := LedgerPeephole.push_const_spec p env false hk2
  obtain ⟨cImm, rfl, him, hd32, haddR, hsubR, haddT, hsubT, haddGT, haddGF, hsubGT, hsubGF, haddV, hsubV⟩ :=
    constImm?_spec p env hd
  have hidx_req : Exec.request p env [.idx false true [k2]] = some [.idx false true [kf2]] := by
    simp [Exec.request, Op.mapM, hkf2, Exec.blank]
  have hidx_tor : (Exec.request p env [.idx false true [k2]]).bind (List.mapM Op.toR) =
      some [.idx false true [.value kv]] := by
    simp [hidx_req, Op.toR, havk2]
  have hins_req : Exec.request p env [.ins c2 1] = some [.ins c2 1] := by
    simp [Exec.request, Op.mapM, Exec.blank]
  have hins_tor : (Exec.request p env [.ins c2 1]).bind (List.mapM Op.toR) = some [.ins c2 1] := by
    simp [hins_req, Op.toR]
  have hins_lgT : (ledgerGroups p env true [.ins c2 1]).isSome = true := by
    simp [ledgerGroups, Op.encode, Expr.evalList, Expr.eval]
  have hins_lgF : (ledgerGroups p env false [.ins c2 1]).isSome = true := by
    simp [ledgerGroups, Op.encode, Expr.evalList, Expr.eval]
  have hidx_lg : ∀ act, (ledgerGroups p env act [.idx false true [k2]]).isSome = true := by
    intro act
    have hk2_enc : (Expr.evalList p env (k2.encode Expr.const)).isSome = true := by
      simp only [ledgerGroups, Op.encode, Expr.evalList, Expr.eval, Option.bind_eq_bind] at hkf2_lgT
      cases h : Expr.evalList p env (k2.encode Expr.const) <;> simp_all
    obtain ⟨ek2, hek2⟩ := Option.isSome_iff_exists.mp hk2_enc
    simp [ledgerGroups, Op.encode, Expr.evalList, Expr.eval, hek2]
  have hidx_lgT : (ledgerGroups p env true [.idx false true [k2]]).isSome = true := hidx_lg true
  have hidx_lgF : (ledgerGroups p env false [.idx false true [k2]]).isSome = true := hidx_lg false
  let step2 : List (Op Expr) := [.idx false true [k2], (if isAdd then .addi (.const cImm) else .subi (.const cImm)), .ins c2 1]
  have hstep2_split : step2 = [.idx false true [k2]] ++ [if isAdd then .addi (.const cImm) else .subi (.const cImm)] ++ [.ins c2 1] := rfl
  have hstep2_req : ∃ req2, Exec.request p env step2 = some req2 ∧ popeqAligns req2 = [] := by
    rw [hstep2_split, request_append, request_append, hidx_req]
    cases isAdd
    · simp only [Bool.false_eq_true, ite_false, hsubR, hins_req, Option.bind_some, Option.map_some]
      exact ⟨_, rfl, by simp [popeqAligns]⟩
    · simp only [ite_true, haddR, hins_req, Option.bind_some, Option.map_some]
      exact ⟨_, rfl, by simp [popeqAligns]⟩
  obtain ⟨reqS2, hreqS2, hpS2⟩ := hstep2_req
  have hstep2_tor : (Exec.request p env step2).bind (List.mapM Op.toR) =
      some [.idx false true [.value kv], (if isAdd then .addi d else .subi d), .ins c2 1] := by
    rw [hstep2_split, request_append_map_toR, request_append_map_toR, hidx_tor]
    cases isAdd <;> simp [haddT, hsubT, hins_tor]
  have hstep2_lg : ∀ act, (ledgerGroups p env act step2).isSome = true := by
    intro act
    have hidxA : (ledgerGroups p env act [.idx false true [k2]]).isSome = true := by
      cases act <;> assumption
    have hinsA : (ledgerGroups p env act [.ins c2 1]).isSome = true := by
      cases act <;> assumption
    have hopA : (ledgerGroups p env act [if isAdd then .addi (.const cImm) else .subi (.const cImm)]).isSome = true := by
      cases act <;> cases isAdd <;> assumption
    obtain ⟨_, h1⟩ := Option.isSome_iff_exists.mp hidxA
    obtain ⟨_, h2⟩ := Option.isSome_iff_exists.mp hopA
    obtain ⟨_, h3⟩ := Option.isSome_iff_exists.mp hinsA
    rw [hstep2_split, ledgerGroups_append, ledgerGroups_append, h1, h2, h3]
    rfl
  have hpW1' : popeqAligns [.push false kf1', .push true vf1', .ins false 1] = [] := by
    simp [popeqAligns]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [lhs, rhs]
    change (Exec.request p env ([.push false k, .push true (u64Aligned (if isAdd then c + d else c - d)), .ins false 1] ++ mid ++ tail)).isSome =
      (Exec.request p env (([.push false k, .push true v1, .ins false 1] ++ mid ++ step2) ++ tail)).isSome
    simp only [request_append, hreqW1', hreqW1, hreqS2, Option.bind_some, Option.map_some]
    cases Exec.request p env mid <;> cases Exec.request p env tail <;> rfl
  · dsimp only [lhs, rhs]
    change ((Exec.request p env ([.push false k, .push true (u64Aligned (if isAdd then c + d else c - d)), .ins false 1] ++ mid ++ tail)).bind
        (List.mapM Op.toR)).isSome =
      ((Exec.request p env (([.push false k, .push true v1, .ins false 1] ++ mid ++ step2) ++ tail)).bind
        (List.mapM Op.toR)).isSome
    simp only [request_append_map_toR, hw1'_tor, hw1_tor, hstep2_tor, Option.bind_some, Option.map_some]
    cases (Exec.request p env mid).bind (List.mapM Op.toR) <;>
      cases (Exec.request p env tail).bind (List.mapM Op.toR) <;> rfl
  · intro act
    have hg1' : (ledgerGroups p env act [.push false k, .push true (u64Aligned (if isAdd then c + d else c - d)), .ins false 1]).isSome = true := by
      cases act <;> assumption
    have hg1 : (ledgerGroups p env act [.push false k, .push true v1, .ins false 1]).isSome = true := by
      cases act <;> assumption
    obtain ⟨_, h1'⟩ := Option.isSome_iff_exists.mp hg1'
    obtain ⟨_, h1⟩ := Option.isSome_iff_exists.mp hg1
    obtain ⟨_, h2⟩ := Option.isSome_iff_exists.mp (hstep2_lg act)
    dsimp only [lhs, rhs]
    change (ledgerGroups p env act ([.push false k, .push true (u64Aligned (if isAdd then c + d else c - d)), .ins false 1] ++ mid ++ tail)).isSome =
      (ledgerGroups p env act (([.push false k, .push true v1, .ins false 1] ++ mid ++ step2) ++ tail)).isSome
    simp only [ledgerGroups_append, h1', h1, h2, Option.bind_some, Option.map_some]
    cases ledgerGroups p env act mid <;> cases ledgerGroups p env act tail <;> rfl
  · intro reqL reqR hL hR
    dsimp only [lhs] at hL; dsimp only [rhs] at hR
    rw [request_append, request_append, hreqW1'] at hL
    simp only [Option.bind_some] at hL
    obtain ⟨reqMW1_L, hMW1_L, htl_L⟩ := bind_some_elim hL
    obtain ⟨reqM_L, hreqM_L, hMW1Eq_L⟩ := Option.map_eq_some_iff.mp hMW1_L
    obtain ⟨reqT_L, hreqT_L, hEqL⟩ := Option.map_eq_some_iff.mp htl_L
    change Exec.request p env (([.push false k, .push true v1, .ins false 1] ++ mid ++ step2) ++ tail) = some reqR at hR
    rw [request_append] at hR
    obtain ⟨reqMW2_R, hreqMW2_R, htlR⟩ := bind_some_elim hR
    obtain ⟨reqT_R, hreqT_R, hEqR⟩ := Option.map_eq_some_iff.mp htlR
    rw [request_append, hreqS2] at hreqMW2_R
    obtain ⟨reqMW1_R, hreqMW1_R, hs2R⟩ := bind_some_elim hreqMW2_R
    obtain ⟨w2_R, hw2EqR, hmW2EqR⟩ := Option.map_eq_some_iff.mp hs2R
    cases hw2EqR
    rw [request_append, hreqW1] at hreqMW1_R
    simp only [Option.bind_some] at hreqMW1_R
    obtain ⟨reqM_R, hreqM_R, hmEqR⟩ := Option.map_eq_some_iff.mp hreqMW1_R
    rw [hreqM_L] at hreqM_R; cases hreqM_R
    rw [hreqT_L] at hreqT_R; cases hreqT_R
    subst hEqL; subst hMW1Eq_L; subst hEqR; subst hmW2EqR; subst hmEqR
    have hpM := popeqAligns_nil_of_no_popeq p env (disjointMid_no_popeq hdm) hreqM_L
    simp only [LedgerBatchPath.popeqAligns_append, hpM, hpS2, List.nil_append, popeqAligns]
  · dsimp only [lhs, rhs]
    cases isAdd <;> simp [allResults, List.flatMap_append, List.flatMap_cons, Op.results]
  · intro w hw
    dsimp only [lhs] at hw; dsimp only [rhs]
    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.mem_append,
      constAV_push_blank_vars false hk, constAV_push_blank_vars true hv2,
      constAV_push_blank_vars true hv1,
      show Expr.varsList ((Op.ins false 1).blank.encode Expr.const) = [] from rfl,
      List.not_mem_nil, false_or] at hw ⊢
    rcases hw with hw_mid | hw_tail
    · simp [hw_mid]
    · exact Or.inr hw_tail
  · intro H s hsok hslen
    dsimp only [lhs, rhs]
    change (((Exec.request p env ([.push false k, .push true (u64Aligned (if isAdd then c + d else c - d)), .ins false 1] ++ mid ++ tail)).bind
        (List.mapM Op.toR)).bind fun rops => (runR H rops s).map (·.er [])) =
      (((Exec.request p env (([.push false k, .push true v1, .ins false 1] ++ mid ++ step2) ++ tail)).bind
        (List.mapM Op.toR)).bind fun rops => (runR H rops s).map (·.er []))
    simp only [request_append_map_toR, hw1'_tor, hw1_tor, hstep2_tor, Option.bind_some, Option.map_some]
    cases hmid : (Exec.request p env mid).bind (List.mapM Op.toR) with
    | none => rfl
    | some rmid =>
        cases htail : (Exec.request p env tail).bind (List.mapM Op.toR) with
        | none => rfl
        | some rtail =>
            simp only [Option.bind_some, Option.map_some]
            obtain ⟨reqM, hreqM, htoM⟩ := bind_some_elim hmid
            obtain ⟨reqT, hreqT, htoT⟩ := bind_some_elim htail
            obtain ⟨hjmid, hmidDiff⟩ := disjointMid_diffAt p env hdm hreqM htoM
            let vv2 := AV.ofU64 (if isAdd then c + d else c - d)
            have hjw1' : jclosed [.push false (.cell kv), .push true (.cell vv2), .ins false 1] := by
              apply jclosed_of_zero_skip; intro r hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl <;> rfl
            have hjw1 : jclosed [.push false (.cell kv), .push true (.cell vv1), .ins false 1] := by
              apply jclosed_of_zero_skip; intro r hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl <;> rfl
            have hRassoc :
                ([ROp.push false (.cell kv), .push true (.cell vv1), .ins false 1] ++ rmid ++
                  [.idx false true [.value kv], (if isAdd then .addi d else .subi d), .ins c2 1] ++ rtail) =
                [.push false (.cell kv), .push true (.cell vv1), .ins false 1] ++
                  (rmid ++ ([.idx false true [.value kv], (if isAdd then .addi d else .subi d), .ins c2 1] ++ rtail)) := by
              simp [List.append_assoc]
            rw [List.append_assoc,
              runR_append H (rmid ++ rtail) _ _ (Nat.le_refl _) hjw1' s,
              hRassoc,
              runR_append H _ _ _ (Nat.le_refl _) hjw1 s]
            have hw1 := write1_diffAt H kv vv1 vv2 s hhash hslen
            cases h1 : runR H [.push false (.cell kv), .push true (.cell vv2), .ins false 1] s <;>
              cases h2 : runR H [.push false (.cell kv), .push true (.cell vv1), .ins false 1] s <;>
              simp [h1, h2] at hw1 ⊢
            rename_i s₁ s₂
            obtain ⟨hdiff, hl1, _⟩ := hw1
            have hok1 := LedgerBatchPath.runR_cacheKeys H _ s s₁ hsok h1
            have hok2 := LedgerBatchPath.runR_cacheKeys H _ s s₂ hsok h2
            rw [show (rmid ++ ROp.idx false true [.value kv] :: (if isAdd then ROp.addi d else .subi d) ::
                  ROp.ins c2 1 :: rtail) =
                rmid ++ ([.idx false true [.value kv], (if isAdd then .addi d else .subi d), .ins c2 1] ++ rtail) from rfl]
            have hstep2 :
                runR H (rmid ++ ([.idx false true [.value kv], (if isAdd then .addi d else .subi d), .ins c2 1] ++ rtail)) s₂ =
                  (runR H rmid s₂).bind
                    (runR H ([.idx false true [.value kv], (if isAdd then .addi d else .subi d), .ins c2 1] ++ rtail)) :=
              runR_append H ([.idx false true [.value kv], (if isAdd then .addi d else .subi d), .ins c2 1] ++ rtail)
                _ _ (Nat.le_refl _) hjmid s₂
            rw [runR_append H rtail _ _ (Nat.le_refl _) hjmid s₁, hstep2]
            have hmd := hmidDiff H vv2 vv1 s₁ s₂ hdiff hl1
            cases hm1 : runR H rmid s₁ <;> cases hm2 : runR H rmid s₂ <;> simp [hm1, hm2] at hmd ⊢
            rename_i s₁' s₂'
            obtain ⟨hdiff', hl1', _⟩ := hmd
            have hok1' := LedgerBatchPath.runR_cacheKeys H rmid s₁ s₁' hok1 hm1
            have hok2' := LedgerBatchPath.runR_cacheKeys H rmid s₂ s₂' hok2 hm2
            have hjs2 : jclosed [.idx false true [.value kv], (if isAdd then .addi d else .subi d), .ins c2 1] := by
              apply jclosed_of_zero_skip; intro r hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · rfl
              · cases isAdd <;> rfl
              · rfl
            rw [show (ROp.idx false true [.value kv] :: (if isAdd then ROp.addi d else .subi d) :: ROp.ins c2 1 :: rtail) =
                [.idx false true [.value kv], (if isAdd then .addi d else .subi d), .ins c2 1] ++ rtail from rfl]
            rw [runR_append H rtail _ _ (Nat.le_refl _) hjs2 s₂']
            have hres' : if isAdd then c + d < 2 ^ 64 ∧ vv2 = AV.ofU64 (c + d) else d ≤ c ∧ vv2 = AV.ofU64 (c - d) := by
              cases isAdd <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hres ⊢
              · exact ⟨hres.1, rfl⟩
              · exact ⟨hres.1, rfl⟩
            obtain ⟨s₂'', hw2, her⟩ := counterStep_collapse H hok2' hdiff' hl1' hu1 hres'
            rw [hw2]
            simp only [Option.bind_some]
            have hok2'' := LedgerBatchPath.runR_cacheKeys H _ s₂' s₂'' hok2' hw2
            exact LedgerBatchPath.runR_er_ruleC p env H tail.length tail reqT rtail s₁' s₂''
              (Nat.le_refl _) hrc hreqT htoT hok1' hok2'' her

/-! ## Stack-depth invariant and `hoistDeadOps_spec` -/

private theorem step_single_props (p : Prims) (env : Env) (H : Hooks)
    (op : Op Expr) (depth : Option Nat) (tailP tailO : List (Op Expr)) (s : VmState)
    (hnj : LedgerBatchPath.noJumps [op] = true)
    (htorEq : ((Exec.request p env tailP).bind (List.mapM Op.toR)).isSome =
      ((Exec.request p env tailO).bind (List.mapM Op.toR)).isSome)
    (hd : ∀ d, depth = some d → s.stack.length = d)
    (ih : ∀ H' s', LedgerBatchPath.CacheKeysOk s' → s'.stack.length ≤ maxStackHeight →
      (∀ d', LedgerPeephole.stepDepth depth op = some d' → s'.stack.length = d') →
      ((Exec.request p env tailP).bind (List.mapM Op.toR)).bind (fun rops => (runR H' rops s').map (·.er [])) =
      ((Exec.request p env tailO).bind (List.mapM Op.toR)).bind (fun rops => (runR H' rops s').map (·.er [])))
    (hsok : LedgerBatchPath.CacheKeysOk s) (_hm : s.stack.length ≤ maxStackHeight) :
    ((Exec.request p env (op :: tailP)).bind (List.mapM Op.toR)).bind (fun rops => (runR H rops s).map (·.er [])) =
    ((Exec.request p env (op :: tailO)).bind (List.mapM Op.toR)).bind (fun rops => (runR H rops s).map (·.er [])) := by
  have hsplit : ∀ t, op :: t = [op] ++ t := fun _ => rfl
  rw [hsplit tailP, hsplit tailO, request_append_map_toR, request_append_map_toR]
  cases hreq : (Exec.request p env [op]).bind (List.mapM Op.toR) with
  | none => rfl
  | some rs =>
      have hdec : ∃ (op1 : Op Fr) (r1 : ROp),
          op.mapM (Expr.eval p env) = some op1 ∧ Op.toR (Exec.blank op1) = some r1 ∧ rs = [r1] := by
        simp only [Exec.request, Option.bind_eq_bind] at hreq
        cases hr1 : op.mapM (Expr.eval p env) with
        | none => simp [hr1] at hreq
        | some op1 =>
            simp only [hr1, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
              Option.bind_some, Option.pure_def] at hreq
            cases hr2 : Op.toR (Exec.blank op1) with
            | none => simp [hr2] at hreq
            | some r1 =>
                simp only [hr2, Option.bind_some, Option.some.injEq] at hreq
                exact ⟨op1, r1, rfl, hr2, hreq.symm⟩
      obtain ⟨op', r0, hopm, hr0, rfl⟩ := hdec
      have hskip : r0.skipMax = 0 := by
        rw [(toR_props hr0).1, blank_skipN, mapM_skipN hopm]
        cases op <;> simp [Op.skipN, LedgerBatchPath.noJumps] at hnj ⊢
      cases htP : (Exec.request p env tailP).bind (List.mapM Op.toR) <;>
        cases htO : (Exec.request p env tailO).bind (List.mapM Op.toR) <;>
        simp [htP, htO] at htorEq
      · rfl
      · rename_i rP rO
        simp only [Option.map_some, Option.bind_some, List.singleton_append]
        rw [LedgerBatchPath.runR_zero_skip H r0 rP s hskip,
          LedgerBatchPath.runR_zero_skip H r0 rO s hskip]
        cases hx : r0.exec H s with
        | none => rfl
        | some pk =>
            by_cases hmx : maxStackHeight < pk.1.stack.length
            · simp [hmx]
            · simp [hmx]
              have ⟨_, hsd⟩ := LedgerPeephole.stepDepth_sound H hnj hopm hr0 hx
              have hres := ih H pk.1 (LedgerBatchPath.rop_exec_cacheKeys H r0 s pk.1 pk.2 hsok hx)
                (Nat.le_of_not_lt hmx) (fun d' h => LedgerPeephole.stepDepth_some_mono hd hsd d' h)
              rw [htP, htO] at hres
              exact hres

private theorem hoistDeadOps_fallback_eq (depth : Option Nat) (fuel : Nat) (k v1 : Aligned Expr)
    (rest : List (Op Expr))
    (hnone : depth = some 3 → ∀ kv vv1, constAV k = some kv → constAV v1 = some vv1 →
      findAndDropOverwrite kv vv1 rest = none ∧
      (match vv1.toU64 with | some c => findAndFoldCounter kv c rest | none => none) = none) :
    hoistDeadOps depth (fuel + 1) (.push false k :: .push true v1 :: .ins false 1 :: rest) =
      .push false k :: hoistDeadOps (LedgerPeephole.stepDepth depth (.push false k)) fuel
        (.push true v1 :: .ins false 1 :: rest) := by
  cases hd : depth with
  | none => rfl
  | some d =>
      by_cases hd3 : d = 3
      · subst hd3
        simp only [hoistDeadOps, beq_self_eq_true, ite_true]
        cases hck : constAV k <;> cases hcv : constAV v1 <;> try rfl
        rename_i kv vv1
        obtain ⟨h1, h2⟩ := hnone hd kv vv1 hck hcv
        dsimp only
        rw [h1]
        dsimp only
        cases hu : vv1.toU64 with
        | none => rfl
        | some c =>
            simp only [hu] at h2 ⊢
            rw [h2]
            rfl
      · simp [hoistDeadOps, hd3]

private theorem hoistDeadOps_step_eq (depth : Option Nat) (fuel : Nat) (op : Op Expr) (rest : List (Op Expr))
    (hnp : ∀ k v1 rest0, op = .push false k → rest = .push true v1 :: .ins false 1 :: rest0 →
      depth = some 3 → ∀ kv vv1, constAV k = some kv → constAV v1 = some vv1 →
      findAndDropOverwrite kv vv1 rest0 = none ∧
      (match vv1.toU64 with | some c => findAndFoldCounter kv c rest0 | none => none) = none) :
    hoistDeadOps depth (fuel + 1) (op :: rest) =
      op :: hoistDeadOps (LedgerPeephole.stepDepth depth op) fuel rest := by
  cases op with
  | push st k =>
      cases st with
      | true => rfl
      | false =>
          cases rest with
          | nil => rfl
          | cons op2 r2 =>
              cases op2 with
              | push st2 v1 =>
                  cases st2 with
                  | false => rfl
                  | true =>
                      cases r2 with
                      | nil => rfl
                      | cons op3 rest0 =>
                          cases op3 with
                          | ins c3 n3 =>
                              cases c3 with
                              | true => rfl
                              | false =>
                                  cases n3 with
                                  | zero => rfl
                                  | succ m =>
                                      cases m with
                                      | succ _ => rfl
                                      | zero => exact hoistDeadOps_fallback_eq depth fuel k v1 rest0 (hnp k v1 rest0 rfl rfl)
                          | _ => rfl
              | _ => rfl
  | _ => rfl

private theorem hoistDeadOps_spec (p : Prims) (env : Env) :
    ∀ (fuel : Nat) (depth : Option Nat) (ops : List (Op Expr)),
      LedgerBatchPath.noJumps ops = true →
      (Exec.request p env (hoistDeadOps depth fuel ops)).isSome = (Exec.request p env ops).isSome ∧
      ((Exec.request p env (hoistDeadOps depth fuel ops)).bind (List.mapM Op.toR)).isSome =
        ((Exec.request p env ops).bind (List.mapM Op.toR)).isSome ∧
      (∀ act, (ledgerGroups p env act (hoistDeadOps depth fuel ops)).isSome =
        (ledgerGroups p env act ops).isSome) ∧
      (∀ reqP reqO, Exec.request p env (hoistDeadOps depth fuel ops) = some reqP →
        Exec.request p env ops = some reqO → popeqAligns reqP = popeqAligns reqO) ∧
      (∀ H s, LedgerBatchPath.CacheKeysOk s → s.stack.length ≤ maxStackHeight →
        (∀ d, depth = some d → s.stack.length = d) →
        (((Exec.request p env (hoistDeadOps depth fuel ops)).bind (List.mapM Op.toR)).bind
          fun rops => (runR H rops s).map (·.er [])) =
        (((Exec.request p env ops).bind (List.mapM Op.toR)).bind
          fun rops => (runR H rops s).map (·.er [])))
  | 0, _, ops, _ =>
      ⟨rfl, rfl, fun _ => rfl, fun _ _ h1 h2 => by dsimp [hoistDeadOps] at h1; rw [h1] at h2; cases h2; rfl,
       fun _ _ _ _ _ => rfl⟩
  | _ + 1, _, [], _ =>
      ⟨rfl, rfl, fun _ => rfl, fun _ _ h1 h2 => by dsimp [hoistDeadOps] at h1; rw [h1] at h2; cases h2; rfl,
       fun _ _ _ _ _ => rfl⟩
  | fuel + 1, depth, op :: rest, hnj => by
      by_cases hmatch : ∃ k v1 rest0, op = .push false k ∧ rest = .push true v1 :: .ins false 1 :: rest0 ∧
          depth = some 3 ∧ ∃ kv vv1 v2 rest',
            constAV k = some kv ∧ constAV v1 = some vv1 ∧ findAndDropOverwrite kv vv1 rest0 = some (v2, rest')
      · rcases hmatch with ⟨k, v1, rest0, rfl, rfl, rfl, kv, vv1, v2, rest', hk, hv1, hfd⟩
        have hstep : hoistDeadOps (some 3) (fuel + 1) (.push false k :: .push true v1 :: .ins false 1 :: rest0) =
            hoistDeadOps (some 3) fuel (.push false k :: .push true v2 :: .ins false 1 :: rest') := by
          simp [hoistDeadOps, hk, hv1, hfd]
        rw [hstep]
        obtain ⟨mid, k2, tail, vv2, hk2, hv2, hhash, hrc, hdm, rfl, rfl⟩ :=
          findAndDropOverwrite_spec kv vv1 rest0 hfd
        have hnj' : LedgerBatchPath.noJumps ([.push false k, .push true v2, .ins false 1] ++ mid ++ tail) = true := by
          simp only [LedgerBatchPath.noJumps, List.all_append, Bool.and_eq_true]
          exact ⟨⟨rfl, disjointMid_noJumps hdm⟩, LedgerBatchPath.ruleCTailSafe_noJumps tail hrc⟩
        obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := hoistDeadOps_spec p env fuel (some 3) _ hnj'
        obtain ⟨s1, s2, s3, s4, _, _, s7⟩ := oneHoistStep_spec p env hk hv1 hk2 hv2 hhash hrc hdm
        simp only [List.append_assoc] at ih1 ih2 ih3 ih4 ih5 s1 s2 s3 s4 s7 hnj' ⊢
        refine ⟨ih1.trans s1, ih2.trans s2, fun act => (ih3 act).trans (s3 act), ?_, ?_⟩
        · intro reqP reqO hP hO
          have hex : (Exec.request p env (.push false k :: .push true v2 :: .ins false 1 :: (mid ++ tail))).isSome = true := by
            change (Exec.request p env ([.push false k, .push true v2, .ins false 1] ++ (mid ++ tail))).isSome = true
            rw [s1]
            simpa [List.append_assoc] using Option.isSome_iff_exists.mpr ⟨reqO, hO⟩
          obtain ⟨reqM, hM⟩ := Option.isSome_iff_exists.mp hex
          exact (ih4 reqP reqM hP hM).trans (s4 reqM reqO hM hO)
        · intro H s hsok hsm hd
          exact (ih5 H s hsok hsm hd).trans (s7 H s hsok (hd 3 rfl))
      · by_cases hfold : ∃ k v1 rest0, op = .push false k ∧ rest = .push true v1 :: .ins false 1 :: rest0 ∧
            depth = some 3 ∧ ∃ kv vv1 c v2 rest',
              constAV k = some kv ∧ constAV v1 = some vv1 ∧ vv1.toU64 = some c ∧
              findAndDropOverwrite kv vv1 rest0 = none ∧ findAndFoldCounter kv c rest0 = some (v2, rest')
        · rcases hfold with ⟨k, v1, rest0, rfl, rfl, rfl, kv, vv1, c, v2, rest', hk, hv1, hu1, hnone1, hfc⟩
          have hstep : hoistDeadOps (some 3) (fuel + 1) (.push false k :: .push true v1 :: .ins false 1 :: rest0) =
              hoistDeadOps (some 3) fuel (.push false k :: .push true v2 :: .ins false 1 :: rest') := by
            simp [hoistDeadOps, hk, hv1, hu1, hnone1, hfc]
          rw [hstep]
          obtain ⟨mid, k2, isAdd, dExpr, c2, d, tail, hk2, hd, hres, hrc, hdm, rfl, rfl⟩ :=
            findAndFoldCounter_spec kv c rest0 hfc
          have hnj' : LedgerBatchPath.noJumps ([.push false k, .push true v2, .ins false 1] ++ mid ++ tail) = true := by
            simp only [LedgerBatchPath.noJumps, List.all_append, Bool.and_eq_true]
            exact ⟨⟨rfl, disjointMid_noJumps hdm⟩, LedgerBatchPath.ruleCTailSafe_noJumps tail hrc⟩
          obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := hoistDeadOps_spec p env fuel (some 3) _ hnj'
          obtain ⟨s1, s2, s3, s4, _, _, s7⟩ :=
            oneFoldCounterStep_spec p env hk hv1 hu1 hk2 hd hres hrc hdm
          simp only [List.append_assoc] at ih1 ih2 ih3 ih4 ih5 s1 s2 s3 s4 s7 hnj' ⊢
          refine ⟨ih1.trans s1, ih2.trans s2, fun act => (ih3 act).trans (s3 act), ?_, ?_⟩
          · intro reqP reqO hP hO
            have hex : (Exec.request p env (.push false k :: .push true v2 :: .ins false 1 :: (mid ++ tail))).isSome = true := by
              change (Exec.request p env ([.push false k, .push true v2, .ins false 1] ++ (mid ++ tail))).isSome = true
              rw [s1]
              simpa [List.append_assoc] using Option.isSome_iff_exists.mpr ⟨reqO, hO⟩
            obtain ⟨reqM, hM⟩ := Option.isSome_iff_exists.mp hex
            exact (ih4 reqP reqM hP hM).trans (s4 reqM reqO hM hO)
          · intro H s hsok hsm hd'
            exact (ih5 H s hsok hsm hd').trans (s7 H s hsok (hd' 3 rfl))
        · have hnp : ∀ k v1 rest0, op = .push false k → rest = .push true v1 :: .ins false 1 :: rest0 →
              depth = some 3 → ∀ kv vv1, constAV k = some kv → constAV v1 = some vv1 →
              findAndDropOverwrite kv vv1 rest0 = none ∧
              (match vv1.toU64 with | some c => findAndFoldCounter kv c rest0 | none => none) = none := by
            intro k v1 rest0 h1 h2 h3 kv vv1 hck hcv
            subst h1; subst h2
            cases hfd : findAndDropOverwrite kv vv1 rest0 with
            | some p0 => exact absurd ⟨k, v1, rest0, rfl, rfl, h3, kv, vv1, p0.1, p0.2, hck, hcv, hfd⟩ hmatch
            | none =>
                refine ⟨rfl, ?_⟩
                cases hu : vv1.toU64 with
                | none => rfl
                | some c =>
                    cases hfc : findAndFoldCounter kv c rest0 with
                    | none => exact hfc
                    | some p0 => exact absurd ⟨k, v1, rest0, rfl, rfl, h3, kv, vv1, c, p0.1, p0.2, hck, hcv, hu, hfd, hfc⟩ hfold
          rw [hoistDeadOps_step_eq depth fuel op rest hnp]
          have hnj_rest : LedgerBatchPath.noJumps rest = true := by
            simp only [LedgerBatchPath.noJumps, List.all_cons, Bool.and_eq_true] at hnj; exact hnj.2
          have hnj_op : LedgerBatchPath.noJumps [op] = true := by
            simp only [LedgerBatchPath.noJumps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hnj ⊢
            exact hnj.1
          obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := hoistDeadOps_spec p env fuel (LedgerPeephole.stepDepth depth op) rest hnj_rest
          have hsplit : ∀ t : List (Op Expr), op :: t = [op] ++ t := fun _ => rfl
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · simp only [Exec.request, Option.bind_eq_bind]
            cases op.mapM (Expr.eval p env) with
            | none => rfl
            | some _ =>
                cases hrb : Exec.request p env (hoistDeadOps _ fuel rest) <;>
                  cases hro : Exec.request p env rest <;> simp [hrb, hro] at ih1 ⊢
          · rw [hsplit (hoistDeadOps _ fuel rest), hsplit rest, request_append_map_toR, request_append_map_toR]
            cases (Exec.request p env [op]).bind (List.mapM Op.toR) with
            | none => rfl
            | some _ =>
                cases hrb : (Exec.request p env (hoistDeadOps _ fuel rest)).bind (List.mapM Op.toR) <;>
                  cases hro : (Exec.request p env rest).bind (List.mapM Op.toR) <;> simp [hrb, hro] at ih2 ⊢
          · intro act
            simp only [ledgerGroups, Option.bind_eq_bind]
            cases Expr.evalList p env (op.encode Expr.const) with
            | none => rfl
            | some _ =>
                have h3 := ih3 act
                cases hrb : ledgerGroups p env act (hoistDeadOps _ fuel rest) <;>
                  cases hro : ledgerGroups p env act rest <;> simp [hrb, hro] at h3 ⊢
          · intro reqP reqO hP hO
            rw [hsplit (hoistDeadOps _ fuel rest), request_append] at hP
            rw [hsplit rest, request_append] at hO
            obtain ⟨ra1, hra1, hrb1⟩ := bind_some_elim hP
            obtain ⟨rb1, hrb1', hEq1⟩ := Option.map_eq_some_iff.mp hrb1
            obtain ⟨ra2, hra2, hrb2⟩ := bind_some_elim hO
            obtain ⟨rb2, hrb2', hEq2⟩ := Option.map_eq_some_iff.mp hrb2
            rw [hra1] at hra2; cases hra2
            subst hEq1; subst hEq2
            rw [LedgerBatchPath.popeqAligns_append, LedgerBatchPath.popeqAligns_append, ih4 rb1 rb2 hrb1' hrb2']
          · intro H s hsok hm hd
            exact step_single_props p env H op depth _ _ s hnj_op ih2 hd
              (fun H' s' hok' hm' hd' => ih5 H' s' hok' hm' hd') hsok hm

private theorem hoistDeadOps_allResults :
    ∀ (fuel : Nat) (depth : Option Nat) (ops : List (Op Expr)),
      allResults (hoistDeadOps depth fuel ops) = allResults ops
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | fuel + 1, depth, op :: rest => by
      by_cases hmatch : ∃ k v1 rest0, op = .push false k ∧ rest = .push true v1 :: .ins false 1 :: rest0 ∧
          depth = some 3 ∧ ∃ kv vv1 v2 rest',
            constAV k = some kv ∧ constAV v1 = some vv1 ∧ findAndDropOverwrite kv vv1 rest0 = some (v2, rest')
      · rcases hmatch with ⟨k, v1, rest0, rfl, rfl, rfl, kv, vv1, v2, rest', hk, hv1, hfd⟩
        have hstep : hoistDeadOps (some 3) (fuel + 1) (.push false k :: .push true v1 :: .ins false 1 :: rest0) =
            hoistDeadOps (some 3) fuel (.push false k :: .push true v2 :: .ins false 1 :: rest') := by
          simp [hoistDeadOps, hk, hv1, hfd]
        rw [hstep, hoistDeadOps_allResults fuel (some 3) _]
        obtain ⟨mid, k2, tail, vv2, _, _, _, _, hdm, rfl, rfl⟩ :=
          findAndDropOverwrite_spec kv vv1 rest0 hfd
        simp only [allResults, List.flatMap_cons, List.flatMap_append, Op.results, List.nil_append]
        rw [show List.flatMap Op.results mid = allResults mid from rfl, disjointMid_allResults hdm]
        simp
      · by_cases hfold : ∃ k v1 rest0, op = .push false k ∧ rest = .push true v1 :: .ins false 1 :: rest0 ∧
            depth = some 3 ∧ ∃ kv vv1 c v2 rest',
              constAV k = some kv ∧ constAV v1 = some vv1 ∧ vv1.toU64 = some c ∧
              findAndDropOverwrite kv vv1 rest0 = none ∧ findAndFoldCounter kv c rest0 = some (v2, rest')
        · rcases hfold with ⟨k, v1, rest0, rfl, rfl, rfl, kv, vv1, c, v2, rest', hk, hv1, hu1, hnone1, hfc⟩
          have hstep : hoistDeadOps (some 3) (fuel + 1) (.push false k :: .push true v1 :: .ins false 1 :: rest0) =
              hoistDeadOps (some 3) fuel (.push false k :: .push true v2 :: .ins false 1 :: rest') := by
            simp [hoistDeadOps, hk, hv1, hu1, hnone1, hfc]
          rw [hstep, hoistDeadOps_allResults fuel (some 3) _]
          obtain ⟨mid, k2, isAdd, dExpr, c2, d, tail, _, _, _, _, hdm, rfl, rfl⟩ :=
            findAndFoldCounter_spec kv c rest0 hfc
          simp only [allResults, List.flatMap_cons, List.flatMap_append, Op.results, List.nil_append]
          rw [show List.flatMap Op.results mid = allResults mid from rfl, disjointMid_allResults hdm]
          cases isAdd <;> simp
        · have hnp : ∀ k v1 rest0, op = .push false k → rest = .push true v1 :: .ins false 1 :: rest0 →
              depth = some 3 → ∀ kv vv1, constAV k = some kv → constAV v1 = some vv1 →
              findAndDropOverwrite kv vv1 rest0 = none ∧
              (match vv1.toU64 with | some c => findAndFoldCounter kv c rest0 | none => none) = none := by
            intro k v1 rest0 h1 h2 h3 kv vv1 hck hcv
            subst h1; subst h2
            cases hfd : findAndDropOverwrite kv vv1 rest0 with
            | some p0 => exact absurd ⟨k, v1, rest0, rfl, rfl, h3, kv, vv1, p0.1, p0.2, hck, hcv, hfd⟩ hmatch
            | none =>
                refine ⟨rfl, ?_⟩
                cases hu : vv1.toU64 with
                | none => rfl
                | some c =>
                    cases hfc : findAndFoldCounter kv c rest0 with
                    | none => exact hfc
                    | some p0 => exact absurd ⟨k, v1, rest0, rfl, rfl, h3, kv, vv1, c, p0.1, p0.2, hck, hcv, hu, hfd, hfc⟩ hfold
          rw [hoistDeadOps_step_eq depth fuel op rest hnp]
          simp only [allResults, List.flatMap_cons]
          rw [show List.flatMap Op.results (hoistDeadOps (LedgerPeephole.stepDepth depth op) fuel rest) =
            allResults (hoistDeadOps (LedgerPeephole.stepDepth depth op) fuel rest) from rfl,
            hoistDeadOps_allResults fuel _ rest]
          rfl

private theorem hoistDeadOps_vars_sub :
    ∀ (fuel : Nat) (depth : Option Nat) (ops : List (Op Expr)) (w : Var),
      w ∈ (hoistDeadOps depth fuel ops).flatMap (fun op => Expr.varsList (op.blank.encode Expr.const)) →
      w ∈ ops.flatMap (fun op => Expr.varsList (op.blank.encode Expr.const))
  | 0, _, _, _, h => h
  | _ + 1, _, [], _, h => h
  | fuel + 1, depth, op :: rest, w, h => by
      by_cases hmatch : ∃ k v1 rest0, op = .push false k ∧ rest = .push true v1 :: .ins false 1 :: rest0 ∧
          depth = some 3 ∧ ∃ kv vv1 v2 rest',
            constAV k = some kv ∧ constAV v1 = some vv1 ∧ findAndDropOverwrite kv vv1 rest0 = some (v2, rest')
      · rcases hmatch with ⟨k, v1, rest0, rfl, rfl, rfl, kv, vv1, v2, rest', hk, hv1, hfd⟩
        have hstep : hoistDeadOps (some 3) (fuel + 1) (.push false k :: .push true v1 :: .ins false 1 :: rest0) =
            hoistDeadOps (some 3) fuel (.push false k :: .push true v2 :: .ins false 1 :: rest') := by
          simp [hoistDeadOps, hk, hv1, hfd]
        rw [hstep] at h
        have hw1 := hoistDeadOps_vars_sub fuel (some 3) _ w h
        obtain ⟨mid, k2, tail, vv2, hk2, hv2, _, _, _, rfl, rfl⟩ :=
          findAndDropOverwrite_spec kv vv1 rest0 hfd
        simp only [List.flatMap_cons, List.flatMap_append, List.mem_append,
          constAV_push_blank_vars false hk, constAV_push_blank_vars true hv2,
          constAV_push_blank_vars false hk2, constAV_push_blank_vars true hv1,
          show Expr.varsList ((Op.ins false 1).blank.encode Expr.const) = [] from rfl,
          List.not_mem_nil, false_or] at hw1 ⊢
        rcases hw1 with hw_mid | hw_tail
        · simp [hw_mid]
        · simp [hw_tail]
      · by_cases hfold : ∃ k v1 rest0, op = .push false k ∧ rest = .push true v1 :: .ins false 1 :: rest0 ∧
            depth = some 3 ∧ ∃ kv vv1 c v2 rest',
              constAV k = some kv ∧ constAV v1 = some vv1 ∧ vv1.toU64 = some c ∧
              findAndDropOverwrite kv vv1 rest0 = none ∧ findAndFoldCounter kv c rest0 = some (v2, rest')
        · rcases hfold with ⟨k, v1, rest0, rfl, rfl, rfl, kv, vv1, c, v2, rest', hk, hv1, hu1, hnone1, hfc⟩
          have hstep : hoistDeadOps (some 3) (fuel + 1) (.push false k :: .push true v1 :: .ins false 1 :: rest0) =
              hoistDeadOps (some 3) fuel (.push false k :: .push true v2 :: .ins false 1 :: rest') := by
            simp [hoistDeadOps, hk, hv1, hu1, hnone1, hfc]
          rw [hstep] at h
          have hw1 := hoistDeadOps_vars_sub fuel (some 3) _ w h
          obtain ⟨mid, k2, isAdd, dExpr, c2, d, tail, hk2, _, hres, _, _, rfl, rfl⟩ :=
            findAndFoldCounter_spec kv c rest0 hfc
          have hc_lt : c < 2 ^ 64 := (toU64_toHash hu1).2
          have ⟨hc64, hv2_eq⟩ : (if isAdd then c + d else c - d) < 2 ^ 64 ∧ v2 = u64Aligned (if isAdd then c + d else c - d) := by
            cases isAdd <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hres ⊢
            · exact ⟨by omega, hres.2⟩
            · exact hres
          subst hv2_eq
          have hv2 : constAV (u64Aligned (if isAdd then c + d else c - d)) =
              some (AV.ofU64 (if isAdd then c + d else c - d)) := u64Aligned_spec hc64
          simp only [List.flatMap_cons, List.flatMap_append, List.mem_append,
            constAV_push_blank_vars false hk, constAV_push_blank_vars true hv2,
            constAV_push_blank_vars true hv1,
            show Expr.varsList ((Op.ins false 1).blank.encode Expr.const) = [] from rfl,
            List.not_mem_nil, false_or] at hw1 ⊢
          rcases hw1 with hw_mid | hw_tail
          · simp [hw_mid]
          · simp [hw_tail]
        · have hnp : ∀ k v1 rest0, op = .push false k → rest = .push true v1 :: .ins false 1 :: rest0 →
              depth = some 3 → ∀ kv vv1, constAV k = some kv → constAV v1 = some vv1 →
              findAndDropOverwrite kv vv1 rest0 = none ∧
              (match vv1.toU64 with | some c => findAndFoldCounter kv c rest0 | none => none) = none := by
            intro k v1 rest0 h1 h2 h3 kv vv1 hck hcv
            subst h1; subst h2
            cases hfd : findAndDropOverwrite kv vv1 rest0 with
            | some p0 => exact absurd ⟨k, v1, rest0, rfl, rfl, h3, kv, vv1, p0.1, p0.2, hck, hcv, hfd⟩ hmatch
            | none =>
                refine ⟨rfl, ?_⟩
                cases hu : vv1.toU64 with
                | none => rfl
                | some c =>
                    cases hfc : findAndFoldCounter kv c rest0 with
                    | none => exact hfc
                    | some p0 => exact absurd ⟨k, v1, rest0, rfl, rfl, h3, kv, vv1, c, p0.1, p0.2, hck, hcv, hu, hfd, hfc⟩ hfold
          rw [hoistDeadOps_step_eq depth fuel op rest hnp] at h
          simp only [List.flatMap_cons, List.mem_append] at h ⊢
          rcases h with hw_op | hw_rest
          · exact Or.inl hw_op
          · exact Or.inr (hoistDeadOps_vars_sub fuel _ rest w hw_rest)

/-! ## `ledgerOracle` equivalence, `checkLedger`, and `Pass.SoundLedger` -/

private theorem query_of_er_eq (H : Hooks) {r₁ r₂ : List ROp} {q : LedgerState}
    (h : (runR H r₁ q.vm).map (·.er []) = (runR H r₂ q.vm).map (·.er [])) :
    query H r₁ q = query H r₂ q := by
  unfold query
  cases h1 : runR H r₁ q.vm with
  | none =>
      cases h2 : runR H r₂ q.vm with
      | none => simp only [Option.bind_eq_bind, Option.bind_none]
      | some _ => simp [h1, h2] at h
  | some s1 =>
      cases h2 : runR H r₂ q.vm with
      | none => simp [h1, h2] at h
      | some s2 =>
          rw [h1, h2] at h
          simp only [Option.map_some, Option.some.injEq] at h
          have hrs : (s1.er []).reads = (s2.er []).reads := congrArg VmState.reads h
          have hstk : (s1.er []).stack = (s2.er []).stack := congrArg VmState.stack h
          dsimp [VmState.er] at hrs hstk
          simp only [Option.bind_eq_bind, Option.bind_some]
          rw [hrs]
          rcases hs1 : s1.stack with _ | ⟨a1, _ | ⟨b1, _ | ⟨c1, _ | ⟨d1, _⟩⟩⟩⟩ <;>
            rcases hs2 : s2.stack with _ | ⟨a2, _ | ⟨b2, _ | ⟨c2, _ | ⟨d2, _⟩⟩⟩⟩ <;>
            simp [hs1, hs2] at hstk ⊢
          simp only [Entry.er, Entry.mk.injEq] at hstk
          obtain ⟨⟨haV, haS, _⟩, ⟨hbV, _, _⟩, _⟩ := hstk
          simp only [haV, haS, hbV]

private theorem hoistDeadOps_ledgerOracle (p : Prims) (env : Env) (H : Hooks) (q : LedgerState)
    (ops : List (Op Expr)) (hnj : LedgerBatchPath.noJumps ops = true) :
    ((Exec.request p env (hoistDeadOps (some 3) ops.length ops)).bind (ledgerOracle H · q)) =
      ((Exec.request p env ops).bind (ledgerOracle H · q)) := by
  obtain ⟨h1, htoR, _, h3, h4⟩ := hoistDeadOps_spec p env ops.length (some 3) ops hnj
  have hm3 : q.vm.stack.length ≤ maxStackHeight := by
    rw [vm_eq]; simp [initStack, maxStackHeight]
  have hlen3 : q.vm.stack.length = 3 := by rw [vm_eq]; rfl
  have hvm := h4 H q.vm (LedgerBatchPath.vm_init_cacheKeys q) hm3 (fun d hd => by cases hd; exact hlen3)
  cases hreqB : Exec.request p env (hoistDeadOps (some 3) ops.length ops) <;>
    cases hreqO : Exec.request p env ops
  · rfl
  · rw [hreqB, hreqO] at h1; cases h1
  · rw [hreqB, hreqO] at h1; cases h1
  · rename_i reqB reqO
    simp only [Option.bind_some, ledgerOracle, Option.bind_eq_bind]
    simp only [hreqB, hreqO, Option.bind_some] at htoR hvm
    cases htB : reqB.mapM Op.toR <;> cases htO : reqO.mapM Op.toR
    · rfl
    · rw [htB, htO] at htoR; cases htoR
    · rw [htB, htO] at htoR; cases htoR
    · rename_i rB rO
      simp only [htB, htO, Option.bind_some] at hvm
      simp only [Option.bind_some]
      rw [query_of_er_eq H hvm]
      cases query H rO q with
      | none => rfl
      | some rq => simp only [Option.bind_some, h3 reqB reqO hreqB hreqO]

private def SameObs {ω σ : Type} (s₁ s₂ : Exec.State ω σ) : Prop :=
  s₁.env = s₂.env ∧ s₁.priv = s₂.priv ∧ s₁.pub = s₂.pub ∧
    s₁.private_ = s₂.private_ ∧ s₁.ledger = s₂.ledger

private theorem hoistDeadStmt_step {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    (st : Stmt) {s₁ s₂ : Exec.State ω LedgerState} (hs : SameObs s₁ s₂) :
    match Exec.step p (oracles H w) s₁ (hoistDeadStmt st), Exec.step p (oracles H w) s₂ st with
    | none, none => True
    | some s₁', some s₂' => SameObs s₁' s₂'
    | _, _ => False := by
  obtain ⟨henv, hpriv, hpub, hprv, hled⟩ := hs
  have hkeep : ∀ st0 : Stmt,
      match Exec.step p (oracles H w) s₁ st0, Exec.step p (oracles H w) s₂ st0 with
      | none, none => True
      | some s₁', some s₂' => SameObs s₁' s₂'
      | _, _ => False := by
    intro st0
    cases st0 with
    | bind v _ e =>
        simp only [Exec.step, Option.bind_eq_bind, henv]
        cases he : e.eval p s₂.env <;> simp [SameObs, hpriv, hpub, hprv, hled]
    | assert c _ =>
        simp only [Exec.step, Option.bind_eq_bind, henv]
        cases hc : c.eval p s₂.env with
        | none => simp
        | some v => cases hb : asBool v with
          | none => simp [hb]
          | some b => cases b <;> simp [hb, SameObs, henv, hpriv, hpub, hprv, hled]
    | constrain e r =>
        simp only [Exec.step, Option.bind_eq_bind, henv]
        cases he : e.eval p s₂.env with
        | none => simp
        | some v => by_cases hr : r.holds v <;> simp [hr, SameObs, henv, hpriv, hpub, hprv, hled]
    | witness g name args outs _ =>
        simp only [Exec.step, Option.bind_eq_bind, henv, hprv, hled, oracles]
        cases hg0 : g.eval p s₂.env with
        | none => simp
        | some gv =>
            cases ho : outs.isEmpty with
            | true =>
                simp only [ite_true]
                by_cases hg : gv = 1
                · simp only [hg]
                  cases ha : Expr.evalList p s₂.env args with
                  | none => simp
                  | some avs =>
                      cases hw : w name avs s₂.private_ s₂.ledger with
                      | none => simp [hw]
                      | some res =>
                          cases hre : res.1 with
                          | nil => simp [hw, hre, SameObs, hpriv, hpub]
                          | cons _ _ => simp [hw, hre]
                · simp [hg, SameObs, henv, hpriv, hpub, hprv, hled]
            | false =>
                simp only [Bool.false_eq_true, ite_false]
                cases hb : asBool gv with
                | none => simp [hb]
                | some b =>
                    cases b with
                    | false =>
                        cases assign s₂.env outs (outs.map fun _ => 0) <;> simp [hb, SameObs, hpriv, hpub]
                    | true =>
                        cases ha : Expr.evalList p s₂.env args with
                        | none => simp [hb]
                        | some avs =>
                            cases hw : w name avs s₂.private_ s₂.ledger with
                            | none => simp [hb, hw]
                            | some res =>
                                cases hass : assign s₂.env outs res.1 <;> simp [hb, hw, hass, SameObs, hpriv, hpub]
    | ledger g rs ops =>
        simp only [Exec.step, Option.bind_eq_bind, henv, hled]
        cases hg0 : g.eval p s₂.env with
        | none => simp
        | some gv =>
            cases hne : rs.isEmpty && ops.isEmpty with
            | true => simp [SameObs, henv, hpriv, hpub, hprv, hled]
            | false =>
                simp only [Bool.false_eq_true, ite_false]
                cases hb : asBool gv with
                | none => simp [hb]
                | some b =>
                    cases b with
                    | false =>
                        cases hass : assign s₂.env (rs.map fun v => (v, none)) (rs.map fun _ => 0) with
                        | none => simp [hb]
                        | some env' =>
                            cases hlg : ledgerGroups p env' false ops <;>
                              simp [hb, hlg, SameObs, hpriv, hpub, hprv]
                    | true =>
                        cases hreq : Exec.request p s₂.env ops with
                        | none => simp [hb]
                        | some req =>
                            cases hle : (oracles H w).ledger req s₂.ledger with
                            | none => simp [hb, hle]
                            | some res =>
                                cases hass : assign s₂.env (rs.map fun v => (v, none)) res.1 with
                                | none => simp [hb, hle, hass]
                                | some env' =>
                                    cases hlg : ledgerGroups p env' true ops <;>
                                      simp [hb, hle, hass, hlg, SameObs, hpriv, hpub, hprv]
  cases st with
  | bind _ _ _ | assert _ _ | constrain _ _ | witness _ _ _ _ _ => exact hkeep _
  | ledger g rs ops =>
      unfold hoistDeadStmt
      by_cases hcond : (ops.length ≤ 10000 && LedgerBatchPath.noJumps ops) = true
      · simp only [hcond, ite_true]
        have hnj : LedgerBatchPath.noJumps ops = true := (Bool.and_eq_true .. |>.mp hcond).2
        by_cases hempBad : ((hoistDeadOps (some 3) ops.length ops).isEmpty && !ops.isEmpty) = true
        · simp only [hempBad, ite_true]; exact hkeep _
        · simp only [hempBad, Bool.false_eq_true, ite_false]
          have hempEq : (hoistDeadOps (some 3) ops.length ops).isEmpty = ops.isEmpty := by
            cases ops with
            | nil => rfl
            | cons a rest =>
                simp only [List.isEmpty_cons, Bool.not_false, Bool.and_true] at hempBad
                cases hp : hoistDeadOps (some 3) (a :: rest).length (a :: rest) with
                | nil => rw [hp] at hempBad; cases hempBad rfl
                | cons _ _ => rfl
          have his := (hoistDeadOps_spec p s₂.env ops.length (some 3) ops hnj).1
          have hor := hoistDeadOps_ledgerOracle p s₂.env H s₂.ledger ops hnj
          simp only [Exec.step, Option.bind_eq_bind, henv, hled, hempEq]
          cases hg0 : g.eval p s₂.env with
          | none => simp
          | some gv =>
              cases hne : rs.isEmpty && ops.isEmpty with
              | true => simp [SameObs, henv, hpriv, hpub, hprv, hled]
              | false =>
                  simp only [Bool.false_eq_true, ite_false]
                  cases hb : asBool gv with
                  | none => simp [hb]
                  | some b =>
                      cases b with
                      | false =>
                          cases hass : assign s₂.env (rs.map fun v => (v, none)) (rs.map fun _ => 0) with
                          | none => simp [hb]
                          | some env' =>
                              have hlg3 := (hoistDeadOps_spec p env' ops.length (some 3) ops hnj).2.2.1 false
                              cases hlg1 : ledgerGroups p env' false (hoistDeadOps (some 3) ops.length ops) <;>
                                cases hlg2 : ledgerGroups p env' false ops <;>
                                simp [hlg1, hlg2] at hlg3 ⊢ <;>
                                simp [hb, SameObs, hpriv, hpub, hprv]
                      | true =>
                          simp only [oracles] at hor ⊢
                          cases h1 : (Exec.request p s₂.env (hoistDeadOps (some 3) ops.length ops)).bind
                              (ledgerOracle H · s₂.ledger) with
                          | none =>
                              cases h2 : (Exec.request p s₂.env ops).bind (ledgerOracle H · s₂.ledger) with
                              | none =>
                                  cases hreq1 : Exec.request p s₂.env (hoistDeadOps (some 3) ops.length ops) <;>
                                    cases hreq2 : Exec.request p s₂.env ops
                                  · simp [hb]
                                  · simp [hreq1, hreq2] at his
                                  · simp [hreq1, hreq2] at his
                                  · simp only [hreq1, hreq2, Option.bind_some] at h1 h2
                                    simp [hb, h1, h2]
                              | some _ => rw [h1, h2] at hor; cases hor
                          | some res =>
                              cases h2 : (Exec.request p s₂.env ops).bind (ledgerOracle H · s₂.ledger) with
                              | none => rw [h1, h2] at hor; cases hor
                              | some res2 =>
                                  rw [h1, h2] at hor
                                  simp only [Option.some.injEq] at hor; subst hor
                                  obtain ⟨req1, hreq1, hle1⟩ := bind_some_elim h1
                                  obtain ⟨req2, hreq2, hle2⟩ := bind_some_elim h2
                                  simp only [hb, hreq1, hreq2, hle1, hle2, Option.bind_some]
                                  cases hass : assign s₂.env (rs.map fun v => (v, none)) res.1 with
                                  | none => simp
                                  | some env' =>
                                      have hlg3 := (hoistDeadOps_spec p env' ops.length (some 3) ops hnj).2.2.1 true
                                      cases hlg1 : ledgerGroups p env' true (hoistDeadOps (some 3) ops.length ops) <;>
                                        cases hlg2 : ledgerGroups p env' true ops <;>
                                        simp [hlg1, hlg2] at hlg3 ⊢ <;>
                                        simp [SameObs, hpriv, hpub, hprv]
      · simp only [hcond, Bool.false_eq_true, ite_false]; exact hkeep _

private theorem hoistDeadStmts_steps {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState) :
    ∀ (l : List Stmt) {s₁ s₂ : Exec.State ω LedgerState},
      SameObs s₁ s₂ →
      match Exec.steps p (oracles H w) (l.map hoistDeadStmt) s₁, Exec.steps p (oracles H w) l s₂ with
      | none, none => True
      | some s₁', some s₂' => SameObs s₁' s₂'
      | _, _ => False
  | [], _, _, hs => hs
  | st :: ss, _, _, hs => by
      simp only [List.map_cons, Exec.steps, Option.bind_eq_bind]
      have h1 := hoistDeadStmt_step H p w st hs
      cases h1s : Exec.step p (oracles H w) _ (hoistDeadStmt st) <;>
        cases h2s : Exec.step p (oracles H w) _ st <;>
        simp [h1s, h2s] at h1
      · trivial
      · exact hoistDeadStmts_steps H p w ss h1

private theorem hoistDeadStmt_ledgerProblem :
    ∀ {st : Stmt}, st.ledgerProblem = none → (hoistDeadStmt st).ledgerProblem = none
  | .bind _ _ _, h => h
  | .assert _ _, h => h
  | .constrain _ _, h => h
  | .witness _ _ _ _ _, h => h
  | .ledger g rs ops, h => by
      unfold hoistDeadStmt
      by_cases hcond : (ops.length ≤ 10000 && LedgerBatchPath.noJumps ops) = true
      · simp only [hcond, ite_true]
        by_cases hemp : ((hoistDeadOps (some 3) ops.length ops).isEmpty && !ops.isEmpty) = true
        · simp only [hemp, ite_true]; exact h
        · simp only [hemp, Bool.false_eq_true, ite_false]
          simp only [Stmt.ledgerProblem, IR.ledgerProblem] at h ⊢
          by_cases ha : (allResults ops == rs.map Expr.var) = true
          · by_cases hn : decide rs.Nodup = true
            · simp only [hoistDeadOps_allResults, ha, hn, Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
              cases hf : List.find? rs.contains
                  ((hoistDeadOps (some 3) ops.length ops).flatMap fun op => Expr.varsList (op.blank.encode Expr.const)) with
              | none => rfl
              | some w =>
                  exfalso
                  have hmem := List.mem_of_find?_eq_some hf
                  have hw := List.find?_some hf
                  have hsub := hoistDeadOps_vars_sub ops.length (some 3) ops w hmem
                  cases hf0 : List.find? rs.contains (ops.flatMap fun op => Expr.varsList (op.blank.encode Expr.const)) with
                  | none =>
                      have := List.find?_eq_none.mp hf0 w hsub
                      simp_all
                  | some _ => simp [hf0] at h
            · simp [ha, hn] at h
          · simp [ha] at h
      · simp only [hcond, Bool.false_eq_true, ite_false]; exact h

end LedgerIntraDeadStore

/-- `Circuit.ledgerIntraDeadStore` is sound against the modelled ledger (`Pass.SoundLedger`). -/
theorem Circuit.ledgerIntraDeadStore_soundLedger : Pass.SoundLedger Circuit.ledgerIntraDeadStore := by
  refine ⟨fun {ω} H p w _ c inputs pr σ _ => ?_⟩
  simp only [Exec.run, Circuit.ledgerIntraDeadStore, List.toList_toArray, Option.bind_eq_bind]
  cases bindInputs (fun _ => 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      have hs := LedgerIntraDeadStore.hoistDeadStmts_steps H p w c.body.toList
        (s₁ := ⟨env0, [], [], [], pr, σ⟩) (s₂ := ⟨env0, [], [], [], pr, σ⟩)
        ⟨rfl, rfl, rfl, rfl, rfl⟩
      cases h1 : Exec.steps p (oracles H w) (c.body.toList.map LedgerIntraDeadStore.hoistDeadStmt)
          ⟨env0, [], [], [], pr, σ⟩ with
      | none =>
          cases h2 : Exec.steps p (oracles H w) c.body.toList ⟨env0, [], [], [], pr, σ⟩ with
          | none => rfl
          | some r2 => rw [h1, h2] at hs; cases hs
      | some r1 =>
          cases h2 : Exec.steps p (oracles H w) c.body.toList ⟨env0, [], [], [], pr, σ⟩ with
          | none => rw [h1, h2] at hs; cases hs
          | some r2 =>
              rw [h1, h2] at hs
              obtain ⟨henv, hpriv, hpub, hprv, hled⟩ := hs
              simp only [Option.bind_some, henv]
              cases ho : Expr.evalList p r2.env c.outputs with
              | none => simp
              | some outs =>
                  simp [Option.bind_some, Option.pure_def, Option.map_some,
                    Exec.Result.ledgerObservable, hpriv, hpub, hprv, hled]

/-- `Circuit.ledgerIntraDeadStore` keeps ledger statements well formed (`Pass.KeepsLedger`). -/
theorem Circuit.ledgerIntraDeadStore_checkLedger : Pass.KeepsLedger Circuit.ledgerIntraDeadStore := fun c h => by
  simp only [Circuit.checkLedger, Circuit.ledgerIntraDeadStore, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  intro s hs
  obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
  exact LedgerIntraDeadStore.hoistDeadStmt_ledgerProblem (h s0 hs0)

end Damp.IR
