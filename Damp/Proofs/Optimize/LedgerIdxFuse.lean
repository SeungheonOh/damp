/-
Soundness and ledger well-formedness of `Circuit.ledgerIdxFuse`
(`Damp/Optimize/LedgerIdxFuse.lean`, `Pass.SoundLedger` and `Pass.KeepsLedger`).
-/
import Damp.Optimize.LedgerIdxFuse
import Damp.Proofs.Optimize.LedgerDupRead

namespace Damp.IR
open Damp.Impact Damp.Exec Damp.Ledger
open Damp.Zkir (Prims Group)

namespace LedgerIdxFuse

/-! ## VM `idxWalk` and `runR` fusion -/

private theorem idxWalk_append_noPush (cached : Bool) :
    ∀ (ks1 ks2 : List Entry) (s : VmState) (curr : Entry),
      idxWalk cached false (ks1 ++ ks2) s curr =
        (idxWalk cached false ks1 s curr).bind fun s1 =>
          match s1.pop with
          | some (curr1, s1') => idxWalk cached false ks2 s1' curr1
          | none => none
  | [], ks2, s, curr => by
      simp [idxWalk, VmState.pop, VmState.push]
  | k :: ks1, ks2, s, curr => by
      simp only [List.cons_append, idxWalk, Bool.false_eq_true, ite_false, Option.bind_eq_bind]
      cases hkey : k.val.asCell with
      | none => simp
      | some av =>
          simp only [Option.bind_some]
          cases idxOne s.cache curr av cached with
          | none => simp
          | some p1 =>
              simp only [Option.bind_some]
              exact idxWalk_append_noPush cached ks1 ks2 { s with cache := p1.1 } p1.2

private theorem idxWalk_stack_len_noPush (cached : Bool) :
    ∀ (ks : List Entry) (s : VmState) (curr : Entry) (s' : VmState),
      idxWalk cached false ks s curr = some s' →
      s'.stack.length = s.stack.length + 1
  | [], s, curr, s', h => by
      simp only [idxWalk, Option.some.injEq] at h
      subst h
      simp [VmState.push]
  | k :: ks, s, curr, s', h => by
      simp only [idxWalk, Bool.false_eq_true, ite_false, Option.bind_eq_bind] at h
      cases hkey : k.val.asCell with
      | none => simp [hkey] at h
      | some av =>
          simp only [hkey, Option.bind_some] at h
          cases h1 : idxOne s.cache curr av cached with
          | none => simp [h1] at h
          | some p1 =>
              simp only [h1, Option.bind_some] at h
              exact idxWalk_stack_len_noPush cached ks { s with cache := p1.1 } p1.2 s' h

private theorem rop_idx_value_filter (f : Key → Bool) (hf : ∀ v, f (.value v) = false) :
    ∀ (ps : List AV), (ps.map Key.value).filter f = []
  | [] => rfl
  | p :: ps => by simp [hf p, rop_idx_value_filter f hf ps]

private theorem rop_idx_value_refine
    (f : List Entry × List Entry → Key → List Entry × List Entry)
    (hf : ∀ a v, f a (.value v) = (a.1 ++ [{ val := .cell v, strong := false, key := none }], a.2))
    (ps : List AV) (acc keys : List Entry) :
    ((ps.map Key.value).foldl f (acc, keys)).1 =
      acc ++ ps.map fun v => { val := .cell v, strong := false, key := none } := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.foldl_cons, hf]
      have ih1 := ih (acc ++ [{ val := .cell p, strong := false, key := none }])
      simpa [List.append_assoc] using ih1

private theorem rop_exec_idx_value (H : Hooks) (c : Bool) (ps : List AV) (s : VmState) :
    (ROp.idx c false (ps.map Key.value)).exec H s =
      match s.pop with
      | some (curr, s') =>
          (idxWalk c false (ps.map fun v => { val := .cell v, strong := false, key := none }) s' curr).map (·, 0)
      | none => none := by
  unfold ROp.exec
  have hreq : (ROp.idx c false (ps.map Key.value)).stackReq = 1 := by
    simp only [ROp.stackReq]
    rw [rop_idx_value_filter _ (fun _ => rfl) ps]
    rfl
  rw [hreq]
  cases hst : s.stack with
  | nil => simp [VmState.pop, hst]
  | cons curr es =>
      have hlen : ¬((curr :: es).length < 1) := by simp
      simp only [hlen, ite_false, Option.bind_eq_bind]
      rw [rop_idx_value_filter _ (fun _ => rfl) ps]
      simp only [List.length_nil, List.take_zero, List.drop_zero, VmState.pop, hst, Option.bind_some]
      rw [rop_idx_value_refine _ (fun _ _ => rfl) ps [] []]
      simp only [List.nil_append]
      cases idxWalk c false (ps.map fun v => { val := .cell v, strong := false, key := none })
          { stack := es, cache := s.cache, reads := s.reads, ckpts := s.ckpts } curr <;> simp [Option.map]

private theorem runR_idx_fuse (H : Hooks) (c : Bool) (ps1 ps2 : List AV) (rest : List ROp) (s : VmState) :
    runR H (ROp.idx c false (ps1.map Key.value) :: ROp.idx c false (ps2.map Key.value) :: rest) s =
      runR H (ROp.idx c false ((ps1 ++ ps2).map Key.value) :: rest) s := by
  rw [runR, runR]
  simp only [rop_exec_idx_value, Option.bind_eq_bind]
  cases hp : s.pop with
  | none => rfl
  | some p =>
      rcases p with ⟨curr, s0⟩
      simp only [List.map_append, idxWalk_append_noPush]
      cases hw1 : idxWalk c false (ps1.map fun v => { val := .cell v, strong := false, key := none }) s0 curr with
      | none => rfl
      | some s1 =>
          have hs0 : s0.stack.length + 1 = s.stack.length := by
            unfold VmState.pop at hp
            cases hss : s.stack with
            | nil => simp [hss] at hp
            | cons _ _ =>
                simp only [hss, Option.some.injEq, Prod.mk.injEq] at hp
                obtain ⟨_, rfl⟩ := hp; simp
          have hs1len := idxWalk_stack_len_noPush c _ s0 curr s1 hw1
          rw [hs0] at hs1len
          simp only [Option.map_some, Option.bind_some, List.drop_zero]
          cases hp1 : s1.pop with
          | none =>
              exfalso
              unfold VmState.pop at hp1
              cases hss : s1.stack with
              | nil => rw [hss] at hs1len; simp at hs1len; omega
              | cons _ _ => simp [hss] at hp1
          | some p1 =>
              rcases p1 with ⟨curr1, s1'⟩
              have hs1'len : s1'.stack.length + 1 = s1.stack.length := by
                unfold VmState.pop at hp1
                cases hss : s1.stack with
                | nil => simp [hss] at hp1
                | cons _ _ =>
                    simp only [hss, Option.some.injEq, Prod.mk.injEq] at hp1
                    obtain ⟨_, rfl⟩ := hp1; simp
              cases hw2 : idxWalk c false (ps2.map fun v => { val := .cell v, strong := false, key := none }) s1' curr1 with
              | none =>
                  by_cases hmax : s1.stack.length > maxStackHeight
                  · simp [hmax, hw2]
                  · simp [hmax, runR, rop_exec_idx_value, hp1, hw2]
              | some s2 =>
                  have hs2len : s2.stack.length = s1.stack.length := by
                    have := idxWalk_stack_len_noPush c _ s1' curr1 s2 hw2
                    omega
                  by_cases hmax : s1.stack.length > maxStackHeight
                  · have h2 : s2.stack.length > maxStackHeight := by omega
                    simp [hmax, h2, hw2]
                  · have h2 : ¬(s2.stack.length > maxStackHeight) := by omega
                    simp only [hmax, ite_false]
                    rw [runR, rop_exec_idx_value, hp1]
                    simp [hw2, h2]

/-! ## Request, `Op.toR`, `compileOps`, `ledgerGroups`, and `ledgerProblem` invariance -/

private def compileOps (p : Prims) (env : Env) (ops : List (Op Expr)) : Option (List ROp) :=
  (Exec.request p env ops).bind (List.mapM Op.toR)

private theorem compileOps_cons (p : Prims) (env : Env) (op : Op Expr) (ops : List (Op Expr)) :
    compileOps p env (op :: ops) =
      (op.mapM (Expr.eval p env)).bind fun opf =>
        (Op.toR (Exec.blank opf)).bind fun rop =>
          (compileOps p env ops).map fun rops => rop :: rops := by
  simp only [compileOps, Exec.request, Option.bind_eq_bind]
  cases op.mapM (Expr.eval p env) with
  | none => rfl
  | some opf =>
      simp only [Option.bind_some]
      cases hr : Exec.request p env ops with
      | none =>
          simp only [Option.map_none, Option.bind_none]
          cases Op.toR (Exec.blank opf) <;> rfl
      | some rf =>
          simp only [Option.bind_some, Option.pure_def, List.mapM_cons,
            Option.bind_eq_bind]
          cases Op.toR (Exec.blank opf) with
          | none => simp
          | some rop =>
              simp only [Option.bind_some]
              cases rf.mapM Op.toR <;> simp

private theorem compileOps_length {p : Prims} {env : Env} {ops : List (Op Expr)} {rops : List ROp}
    (h : compileOps p env ops = some rops) : rops.length = ops.length := by
  induction ops generalizing rops with
  | nil => simp [compileOps, Exec.request] at h; subst h; rfl
  | cons op ops ih =>
      rw [compileOps_cons] at h
      cases h1 : op.mapM (Expr.eval p env) with
      | none => simp [h1] at h
      | some opf =>
          simp only [h1, Option.bind_some] at h
          cases h2 : Op.toR (Exec.blank opf) with
          | none => simp [h2] at h
          | some rop =>
              simp only [h2, Option.bind_some, Option.map_eq_some_iff] at h
              obtain ⟨rs, hrs, rfl⟩ := h
              simp [ih hrs]

private theorem compileOps_drop (p : Prims) (env : Env) :
    ∀ (k : Nat) (ops : List (Op Expr)) (rops : List ROp),
      compileOps p env ops = some rops →
      compileOps p env (ops.drop k) = some (rops.drop k)
  | 0, ops, rops, h => by simpa using h
  | _ + 1, [], rops, h => by
      have hl := compileOps_length h
      simp at hl; subst hl; simp [compileOps, Exec.request]
  | k + 1, op :: ops, rops, h => by
      rw [compileOps_cons] at h
      cases h1 : op.mapM (Expr.eval p env) with
      | none => simp [h1] at h
      | some opf =>
          simp only [h1, Option.bind_some] at h
          cases h2 : Op.toR (Exec.blank opf) with
          | none => simp [h2] at h
          | some rop =>
              simp only [h2, Option.bind_some, Option.map_eq_some_iff] at h
              obtain ⟨rs, hrs, rfl⟩ := h
              simpa using compileOps_drop p env k ops rs hrs

private theorem mapM_eval_ofAligned_append (p : Prims) (env : Env) (p1 p2 : List (Aligned Expr)) :
    ((p1 ++ p2).mapM fun (a : Aligned Expr) => (a.mapM (Expr.eval p env)).bind AV.ofAligned) =
      (p1.mapM fun (a : Aligned Expr) => (a.mapM (Expr.eval p env)).bind AV.ofAligned).bind fun v1 =>
        (p2.mapM fun (a : Aligned Expr) => (a.mapM (Expr.eval p env)).bind AV.ofAligned).map (v1 ++ ·) := by
  induction p1 with
  | nil => simp [List.mapM_nil]
  | cons x xs ih =>
      simp only [List.cons_append, List.mapM_cons, Option.bind_eq_bind]
      cases (x.mapM (Expr.eval p env)).bind AV.ofAligned with
      | none => rfl
      | some v =>
          simp only [Option.bind_some, ih]
          cases xs.mapM (fun (a : Aligned Expr) => (a.mapM (Expr.eval p env)).bind AV.ofAligned) <;>
            cases p2.mapM (fun (a : Aligned Expr) => (a.mapM (Expr.eval p env)).bind AV.ofAligned) <;> simp

private theorem op_toR_idx_pair (p : Prims) (env : Env) (c : Bool)
    (p1 p2 : List (Aligned Expr)) (rest : List (Op Expr)) :
    (compileOps p env (.idx c false (p1 ++ p2) :: rest)).isSome =
      (compileOps p env (.idx c false p1 :: .idx c false p2 :: rest)).isSome ∧
    (∀ rops1 rops2,
      compileOps p env (.idx c false (p1 ++ p2) :: rest) = some rops1 →
      compileOps p env (.idx c false p1 :: .idx c false p2 :: rest) = some rops2 →
      ∃ (vs1 vs2 : List AV) (rr : List ROp),
        rops1 = .idx c false ((vs1 ++ vs2).map Key.value) :: rr ∧
        rops2 = .idx c false (vs1.map Key.value) :: .idx c false (vs2.map Key.value) :: rr) := by
  have hsingle : ∀ (ps : List (Aligned Expr)) (tl : List (Op Expr)),
      compileOps p env (.idx c false ps :: tl) =
        (ps.mapM fun (a : Aligned Expr) => (a.mapM (Expr.eval p env)).bind AV.ofAligned).bind fun vs =>
          (compileOps p env tl).map fun rr => .idx c false (vs.map Key.value) :: rr := by
    intro ps tl
    rw [compileOps_cons]
    have hm1 : (Op.idx c false ps).mapM (Expr.eval p env) =
        (ps.mapM (fun (a : Aligned Expr) => a.mapM (Expr.eval p env))).map (.idx c false) := by
      simp only [Op.mapM, Option.pure_def, Option.bind_eq_bind]
      cases ps.mapM (fun (a : Aligned Expr) => a.mapM (Expr.eval p env)) <;> rfl
    have hcomm : (ps.mapM fun (a : Aligned Expr) => (a.mapM (Expr.eval p env)).bind AV.ofAligned) =
        (ps.mapM (fun (a : Aligned Expr) => a.mapM (Expr.eval p env))).bind (List.mapM AV.ofAligned) := by
      clear hm1
      induction ps with
      | nil => simp
      | cons a as ih =>
          simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
          cases ha : Aligned.mapM (Expr.eval p env) a with
          | none => simp
          | some af =>
              simp only [Option.bind_some]
              cases hav : AV.ofAligned af with
              | none =>
                  simp only [Option.bind_none]
                  cases hasf : List.mapM (fun (a : Aligned Expr) => Aligned.mapM (Expr.eval p env) a) as <;>
                    simp [hav]
              | some av =>
                  simp only [Option.bind_some, ih]
                  cases hasf : List.mapM (fun (a : Aligned Expr) => Aligned.mapM (Expr.eval p env) a) as with
                  | none => simp
                  | some asf =>
                      simp only [Option.bind_some, List.mapM_cons, hav]
                      cases asf.mapM AV.ofAligned <;> simp
    rw [hm1, hcomm]
    cases ps.mapM (fun (a : Aligned Expr) => a.mapM (Expr.eval p env)) with
    | none => rfl
    | some psf =>
        simp only [Option.map_some, Option.bind_some, Exec.blank, Op.toR, Option.pure_def]
        cases psf.mapM AV.ofAligned with
        | none => rfl
        | some vs =>
            simp only [Option.bind_some]
            cases compileOps p env tl <;> rfl
  rw [hsingle (p1 ++ p2) rest, hsingle p1 (.idx c false p2 :: rest), hsingle p2 rest,
    mapM_eval_ofAligned_append]
  refine ⟨?_, ?_⟩
  · cases p1.mapM (fun (a : Aligned Expr) => (a.mapM (Expr.eval p env)).bind AV.ofAligned) <;>
      cases p2.mapM (fun (a : Aligned Expr) => (a.mapM (Expr.eval p env)).bind AV.ofAligned) <;>
      cases compileOps p env rest <;> rfl
  · intro rops1 rops2 h1 h2
    cases hps1 : p1.mapM (fun (a : Aligned Expr) => (a.mapM (Expr.eval p env)).bind AV.ofAligned) with
    | none => simp [hps1] at h1
    | some vs1 =>
        simp only [hps1, Option.bind_some] at h1 h2
        cases hps2 : p2.mapM (fun (a : Aligned Expr) => (a.mapM (Expr.eval p env)).bind AV.ofAligned) with
        | none => simp [hps2] at h1
        | some vs2 =>
            simp only [hps2, Option.map_some, Option.bind_some] at h1 h2
            cases hc : compileOps p env rest with
            | none => simp [hc] at h1
            | some rr =>
                simp only [hc, Option.map_some, Option.some.injEq] at h1 h2
                exact ⟨vs1, vs2, rr, h1.symm, h2.symm⟩

private theorem evalList_const_head_isSome (p : Prims) (env : Env) (k : Int) (xs : List Expr) :
    (Expr.evalList p env (.const k :: xs)).isSome = (Expr.evalList p env xs).isSome := by
  simp only [Expr.evalList, Expr.eval_const, Option.bind_eq_bind, Option.bind_some]
  cases Expr.evalList p env xs <;> rfl

private theorem evalList_append_isSome (p : Prims) (env : Env) (xs ys : List Expr) :
    (Expr.evalList p env (xs ++ ys)).isSome = ((Expr.evalList p env xs).isSome && (Expr.evalList p env ys).isSome) := by
  induction xs with
  | nil => simp [Expr.evalList]
  | cons x xs ih =>
      simp only [List.cons_append, Expr.evalList, Option.bind_eq_bind]
      cases x.eval p env with
      | none => simp
      | some vx =>
          have hb : ∀ o : Option (List Fr), (o.bind fun rs => some (vx :: rs)).isSome = o.isSome :=
            fun o => by cases o <;> rfl
          simp only [Option.bind_some, Option.pure_def]
          rw [hb, ih]
          cases Expr.evalList p env xs <;> cases Expr.evalList p env ys <;> rfl

private theorem ledgerGroups_cons (p : Prims) (env : Env) (act : Bool) (op : Op Expr) (ops : List (Op Expr)) :
    (ledgerGroups p env act (op :: ops)).isSome =
      ((Expr.evalList p env (op.encode Expr.const)).isSome && (ledgerGroups p env act ops).isSome) := by
  simp only [ledgerGroups, Option.bind_eq_bind, Option.pure_def]
  cases Expr.evalList p env (op.encode Expr.const) with
  | none => rfl
  | some g =>
      simp only [Option.bind_some]
      cases ledgerGroups p env act ops <;> rfl

private def opPopeqAlign? : Op Expr → Option (List Zkir.AlignAtom)
  | .popeq _ al _ => some al
  | _ => none

private def popeqAligns' : List (Op Expr) → List (List Zkir.AlignAtom)
  | [] => []
  | op :: ops => match opPopeqAlign? op with
    | some al => al :: popeqAligns' ops
    | none => popeqAligns' ops

private theorem request_cons (p : Prims) (env : Env) (op : Op Expr) (ops : List (Op Expr)) :
    Exec.request p env (op :: ops) =
      (op.mapM (Expr.eval p env)).bind fun opf =>
        (Exec.request p env ops).map (Exec.blank opf :: ·) := by
  simp only [Exec.request, Option.bind_eq_bind, Option.pure_def]
  cases op.mapM (Expr.eval p env) with
  | none => rfl
  | some opf =>
      simp only [Option.bind_some]
      cases Exec.request p env ops <;> rfl

private theorem op_mapM_popeqAligns {p : Prims} {env : Env} {op : Op Expr} {opf : Op Fr}
    {rest : List (Op Fr)} (h : op.mapM (Expr.eval p env) = some opf) :
    popeqAligns (Exec.blank opf :: rest) =
      match opPopeqAlign? op with
      | some al => al :: popeqAligns rest
      | none => popeqAligns rest := by
  cases op <;> simp only [Op.mapM, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  all_goals
    first
    | (cases h; rfl)
    | (obtain ⟨_, _, rfl⟩ := h; rfl)
    | (obtain ⟨_, _, _, _, rfl⟩ := h; rfl)

private theorem request_popeqAligns (p : Prims) (env : Env) :
    ∀ (ops : List (Op Expr)) (req : List (Op Fr)),
      Exec.request p env ops = some req → popeqAligns req = popeqAligns' ops
  | [], req, h => by
      simp only [Exec.request, Option.some.injEq] at h; subst h; rfl
  | op :: ops, req, h => by
      rw [request_cons] at h
      cases h1 : op.mapM (Expr.eval p env) with
      | none => simp [h1] at h
      | some opf =>
          simp only [h1, Option.bind_some, Option.map_eq_some_iff] at h
          obtain ⟨rrest, hrr, rfl⟩ := h
          rw [op_mapM_popeqAligns h1, popeqAligns', request_popeqAligns p env ops rrest hrr]

private theorem request_idx_pair_isSome (p : Prims) (env : Env) (c : Bool)
    (p1 p2 : List (Aligned Expr)) (rest : List (Op Expr)) :
    (Exec.request p env (.idx c false (p1 ++ p2) :: rest)).isSome =
      (Exec.request p env (.idx c false p1 :: .idx c false p2 :: rest)).isSome := by
  have hsingle : ∀ (ps : List (Aligned Expr)) (tl : List (Op Expr)),
      (Exec.request p env (.idx c false ps :: tl)).isSome =
        ((ps.mapM (fun (a : Aligned Expr) => a.mapM (Expr.eval p env))).isSome && (Exec.request p env tl).isSome) := by
    intro ps tl
    rw [request_cons]
    have hm1 : (Op.idx c false ps).mapM (Expr.eval p env) =
        (ps.mapM (fun (a : Aligned Expr) => a.mapM (Expr.eval p env))).map (.idx c false) := by
      simp only [Op.mapM, Option.pure_def, Option.bind_eq_bind]
      cases ps.mapM (fun (a : Aligned Expr) => a.mapM (Expr.eval p env)) <;> rfl
    rw [hm1]
    cases ps.mapM (fun (a : Aligned Expr) => a.mapM (Expr.eval p env)) with
    | none => simp
    | some _ =>
        simp only [Option.map_some, Option.bind_some, Option.isSome_some]
        cases Exec.request p env tl <;> simp
  have happ : ∀ (xs ys : List (Aligned Expr)),
      ((xs ++ ys).mapM (fun (a : Aligned Expr) => a.mapM (Expr.eval p env))).isSome =
        ((xs.mapM (fun (a : Aligned Expr) => a.mapM (Expr.eval p env))).isSome &&
         (ys.mapM (fun (a : Aligned Expr) => a.mapM (Expr.eval p env))).isSome) := by
    intro xs ys
    induction xs with
    | nil => simp [List.mapM_nil]
    | cons x xs ih =>
        simp only [List.cons_append, List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
        cases x.mapM (Expr.eval p env) with
        | none => simp
        | some af =>
            have hb : ∀ o : Option (List (Aligned Fr)), (o.bind fun rs => some (af :: rs)).isSome = o.isSome :=
              fun o => by cases o <;> rfl
            simp only [Option.bind_some]
            rw [hb, ih]
            cases xs.mapM (fun (a : Aligned Expr) => a.mapM (Expr.eval p env)) <;>
              cases ys.mapM (fun (a : Aligned Expr) => a.mapM (Expr.eval p env)) <;> rfl
  rw [hsingle (p1 ++ p2) rest, hsingle p1 (.idx c false p2 :: rest), hsingle p2 rest,
    happ, Bool.and_assoc]

private theorem ledgerGroups_idx_pair_isSome (p : Prims) (env : Env) (act c : Bool)
    (p1 p2 : List (Aligned Expr)) (rest : List (Op Expr)) :
    (ledgerGroups p env act (.idx c false (p1 ++ p2) :: rest)).isSome =
      (ledgerGroups p env act (.idx c false p1 :: .idx c false p2 :: rest)).isSome := by
  simp only [ledgerGroups_cons, Op.encode, List.flatMap_append]
  rw [evalList_const_head_isSome, evalList_const_head_isSome, evalList_const_head_isSome,
    evalList_append_isSome, Bool.and_assoc]

private theorem op_idx_blank_vars (c : Bool) (ps : List (Aligned Expr)) :
    Expr.varsList (((Op.idx c false ps).blank).encode Expr.const) =
      Expr.varsList (ps.flatMap (Aligned.encode Expr.const)) := by
  simp only [Op.blank, Op.encode, Expr.varsList, Expr.vars, List.nil_append]

private theorem fuseOps_step_eq (remSkip fuel : Nat) (op : Op Expr) (rest : List (Op Expr))
    (hnp : remSkip = 0 → ∀ c1 p1 c2 p2 rest',
      op = .idx c1 false p1 → rest = .idx c2 false p2 :: rest' →
      (c1 == c2 && 1 ≤ p1.length && 1 ≤ p2.length && p1.length + p2.length ≤ 16) = false) :
    fuseOps remSkip (fuel + 1) (op :: rest) =
      op :: fuseOps (if remSkip == 0 then LedgerDupRead.opSkip op
        else max (remSkip - 1) (LedgerDupRead.opSkip op)) fuel rest := by
  cases remSkip with
  | zero =>
      simp only [beq_self_eq_true, ite_true]
      cases op with
      | idx c1 psh1 p1 =>
          cases psh1 with
          | true => rfl
          | false =>
              cases rest with
              | nil => rfl
              | cons op2 rest2 =>
                  cases op2 with
                  | idx c2 psh2 p2 =>
                      cases psh2 with
                      | true => rfl
                      | false =>
                          have hf := hnp rfl c1 p1 c2 p2 rest2 rfl rfl
                          simp only [fuseOps, hf, Bool.false_eq_true, ite_false, LedgerDupRead.opSkip]
                  | _ => rfl
      | _ => rfl
  | succ r => rfl

private theorem fuseOps_isEmpty :
    ∀ (fuel remSkip : Nat) (ops : List (Op Expr)),
      (fuseOps remSkip fuel ops).isEmpty = ops.isEmpty
  | 0, _, ops => by simp [fuseOps]
  | _ + 1, _, [] => rfl
  | fuel + 1, remSkip, op :: rest => by
      by_cases hpair : remSkip = 0 ∧ ∃ c1 p1 c2 p2 rest', op = .idx c1 false p1 ∧ rest = .idx c2 false p2 :: rest' ∧
          (c1 == c2 && 1 ≤ p1.length && 1 ≤ p2.length && p1.length + p2.length ≤ 16) = true
      · rcases hpair with ⟨rfl, c1, p1, c2, p2, rest', rfl, rfl, hcond⟩
        have hc : c1 = c2 := by simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1.1.1
        subst hc
        have hf' : fuseOps 0 (fuel + 1) (.idx c1 false p1 :: .idx c1 false p2 :: rest') =
            fuseOps 0 fuel (.idx c1 false (p1 ++ p2) :: rest') := by
          simp only [fuseOps, hcond, ite_true]
        rw [hf', fuseOps_isEmpty fuel 0 (.idx c1 false (p1 ++ p2) :: rest')]
        rfl
      · have hnp : remSkip = 0 → ∀ c1 p1 c2 p2 rest',
            op = .idx c1 false p1 → rest = .idx c2 false p2 :: rest' →
            (c1 == c2 && 1 ≤ p1.length && 1 ≤ p2.length && p1.length + p2.length ≤ 16) = false := by
          intro hr c1 p1 c2 p2 rest' h1 h2
          cases hcond : (c1 == c2 && 1 ≤ p1.length && 1 ≤ p2.length && p1.length + p2.length ≤ 16)
          · rfl
          · exact absurd ⟨hr, c1, p1, c2, p2, rest', h1, h2, hcond⟩ hpair
        rw [fuseOps_step_eq remSkip fuel op rest hnp]
        rfl

private theorem fuseOps_meta :
    ∀ (fuel remSkip : Nat) (ops : List (Op Expr)),
      ops.length ≤ fuel →
      let ops' := fuseOps remSkip fuel ops
      ops'.length ≤ ops.length ∧
      (∀ p env, (compileOps p env ops').isSome = (compileOps p env ops).isSome) ∧
      (∀ p env act, (ledgerGroups p env act ops').isSome = (ledgerGroups p env act ops).isSome) ∧
      allResults ops' = allResults ops ∧
      popeqAligns' ops' = popeqAligns' ops ∧
      (∀ v, (ops'.flatMap fun op => Expr.varsList (op.blank.encode Expr.const)).contains v =
            (ops.flatMap fun op => Expr.varsList (op.blank.encode Expr.const)).contains v) ∧
      (∀ p env, (Exec.request p env ops').isSome = (Exec.request p env ops).isSome)
  | fuel, remSkip, [], _ => by
      cases fuel <;> simp [fuseOps]
  | 0, _, _ :: _, hlen => by simp at hlen
  | fuel + 1, remSkip, op :: rest, hlen => by
      by_cases hpair : remSkip = 0 ∧ ∃ c1 p1 c2 p2 rest', op = .idx c1 false p1 ∧ rest = .idx c2 false p2 :: rest' ∧
          (c1 == c2 && 1 ≤ p1.length && 1 ≤ p2.length && p1.length + p2.length ≤ 16) = true
      · rcases hpair with ⟨rfl, c1, p1, c2, p2, rest', rfl, rfl, hcond⟩
        have hc : c1 = c2 := by simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1.1.1
        subst hc
        have hf' : fuseOps 0 (fuel + 1) (.idx c1 false p1 :: .idx c1 false p2 :: rest') =
            fuseOps 0 fuel (.idx c1 false (p1 ++ p2) :: rest') := by
          simp only [fuseOps, hcond, ite_true]
        have hlen' : (.idx c1 false (p1 ++ p2) :: rest').length ≤ fuel := by simp at hlen ⊢; omega
        obtain ⟨ihLen, ihComp, ihGrp, ihRes, ihAl, ihVar, ihReq⟩ :=
          fuseOps_meta fuel 0 (.idx c1 false (p1 ++ p2) :: rest') hlen'
        rw [hf']
        refine ⟨Nat.le_trans ihLen (by simp), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro p env
          rw [ihComp p env, (op_toR_idx_pair p env c1 p1 p2 rest').1]
        · intro p env act
          rw [ihGrp p env act, ledgerGroups_idx_pair_isSome]
        · rw [ihRes]; simp [allResults, Op.results]
        · rw [ihAl]; simp [popeqAligns', opPopeqAlign?]
        · intro v
          have hb : ∀ a b : Bool, (a = true ↔ b = true) → a = b := by
            intro a b h; cases a <;> cases b <;> simp_all
          apply hb
          have hv := ihVar v
          have hvIff : (fuseOps 0 fuel (.idx c1 false (p1 ++ p2) :: rest') |>.flatMap
              fun op => Expr.varsList (op.blank.encode Expr.const)).contains v = true ↔
            ((.idx c1 false (p1 ++ p2) :: rest' |>.flatMap
              fun op => Expr.varsList (op.blank.encode Expr.const)).contains v = true) := by
            rw [hv]
          rw [hvIff]
          have hpairVars : ∀ w, w ∈ Expr.varsList ((Op.idx c1 false (p1 ++ p2)).blank.encode Expr.const) ↔
              w ∈ Expr.varsList ((Op.idx c1 false p1).blank.encode Expr.const) ∨
                w ∈ Expr.varsList ((Op.idx c1 false p2).blank.encode Expr.const) := by
            intro w
            rw [op_idx_blank_vars, op_idx_blank_vars, op_idx_blank_vars]
            simp [Damp.Emit.varsList_eq_flatMap, List.flatMap_append, List.mem_append, List.mem_flatMap]
          simp only [List.contains_iff_mem, List.mem_flatMap, List.mem_cons]
          constructor
          · rintro ⟨opw, (rfl | hopw), hw⟩
            · rcases (hpairVars v).mp hw with hw1 | hw2
              · exact ⟨.idx c1 false p1, Or.inl rfl, hw1⟩
              · exact ⟨.idx c1 false p2, Or.inr (Or.inl rfl), hw2⟩
            · exact ⟨opw, Or.inr (Or.inr hopw), hw⟩
          · rintro ⟨opw, (rfl | rfl | hopw), hw⟩
            · exact ⟨.idx c1 false (p1 ++ p2), Or.inl rfl, (hpairVars v).mpr (Or.inl hw)⟩
            · exact ⟨.idx c1 false (p1 ++ p2), Or.inl rfl, (hpairVars v).mpr (Or.inr hw)⟩
            · exact ⟨opw, Or.inr hopw, hw⟩
        · intro p env
          rw [ihReq p env, request_idx_pair_isSome]
      · have hnp : remSkip = 0 → ∀ c1 p1 c2 p2 rest',
            op = .idx c1 false p1 → rest = .idx c2 false p2 :: rest' →
            (c1 == c2 && 1 ≤ p1.length && 1 ≤ p2.length && p1.length + p2.length ≤ 16) = false := by
          intro hr c1 p1 c2 p2 rest' h1 h2
          cases hcond : (c1 == c2 && 1 ≤ p1.length && 1 ≤ p2.length && p1.length + p2.length ≤ 16)
          · rfl
          · exact absurd ⟨hr, c1, p1, c2, p2, rest', h1, h2, hcond⟩ hpair
        have hstep := fuseOps_step_eq remSkip fuel op rest hnp
        have hlen' : rest.length ≤ fuel := by simp at hlen; omega
        let remNext := if remSkip == 0 then LedgerDupRead.opSkip op
          else max (remSkip - 1) (LedgerDupRead.opSkip op)
        have hrem : (if (remSkip == 0) = true then LedgerDupRead.opSkip op
            else max (remSkip - 1) (LedgerDupRead.opSkip op)) = remNext := rfl
        obtain ⟨ihLen, ihComp, ihGrp, ihRes, ihAl, ihVar, ihReq⟩ :=
          fuseOps_meta fuel remNext rest hlen'
        rw [hstep]
        refine ⟨Nat.succ_le_succ ihLen, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro p env
          rw [compileOps_cons, compileOps_cons]
          cases op.mapM (Expr.eval p env) with
          | none => rfl
          | some opf =>
              simp only [Option.bind_some]
              cases Op.toR (Exec.blank opf) with
              | none => rfl
              | some rop =>
                  simp only [Option.bind_some]
                  have hi := ihComp p env
                  cases h1 : compileOps p env (fuseOps remNext fuel rest) <;>
                    cases h2 : compileOps p env rest <;> simp_all
        · intro p env act
          rw [ledgerGroups_cons, ledgerGroups_cons, ihGrp p env act]
        · simp only [allResults, List.flatMap_cons]; congr 1
        · rw [hrem]; simp only [popeqAligns']; cases opPopeqAlign? op <;> simp [ihAl]
        · intro v
          rw [hrem]
          have hb : ∀ a b : Bool, (a = true ↔ b = true) → a = b := by
            intro a b h; cases a <;> cases b <;> simp_all
          apply hb
          have hv := ihVar v
          simp only [List.flatMap_cons, List.contains_iff_mem, List.mem_append]
          constructor
          · rintro (h1 | h2)
            · exact Or.inl h1
            · exact Or.inr (List.contains_iff_mem.mp (hv ▸ List.contains_iff_mem.mpr h2))
          · rintro (h1 | h2)
            · exact Or.inl h1
            · exact Or.inr (List.contains_iff_mem.mp (hv.symm ▸ List.contains_iff_mem.mpr h2))
        · intro p env
          rw [request_cons, request_cons]
          cases op.mapM (Expr.eval p env) with
          | none => rfl
          | some opf =>
              simp only [Option.bind_some]
              have hi := ihReq p env
              cases h1 : Exec.request p env (fuseOps remNext fuel rest) <;>
                cases h2 : Exec.request p env rest <;> simp_all

private theorem fuseOps_drop_le :
    ∀ (j remSkip fuel : Nat) (ops : List (Op Expr)),
      j ≤ remSkip → j ≤ ops.length → ops.length ≤ fuel →
      ∃ r' f',
        (fuseOps remSkip fuel ops).drop j = fuseOps r' f' (ops.drop j) ∧
        (ops.drop j).length ≤ f' ∧
        f' ≤ fuel ∧
        j ≤ (fuseOps remSkip fuel ops).length
  | 0, remSkip, fuel, ops, _, _, hlen =>
      ⟨remSkip, fuel, rfl, hlen, Nat.le_refl _, Nat.zero_le _⟩
  | _ + 1, 0, _, _, hj, _, _ => by omega
  | _ + 1, _ + 1, 0, _ :: _, _, _, hlen => by simp at hlen
  | _ + 1, _ + 1, _, [], _, hjlen, _ => by simp at hjlen
  | j + 1, remSkip + 1, fuel + 1, op :: rest, hj, hjlen, hlen => by
      simp only [fuseOps, List.drop_succ_cons, List.length_cons]
      have hj' : j ≤ max (remSkip + 1 - 1) (LedgerDupRead.opSkip op) := by omega
      have hjlen' : j ≤ rest.length := by simp at hjlen; omega
      have hlen' : rest.length ≤ fuel := by simp at hlen; omega
      obtain ⟨r', f', hdrop, hf', hf'le, hjn⟩ :=
        fuseOps_drop_le j (max (remSkip + 1 - 1) (LedgerDupRead.opSkip op)) fuel rest hj' hjlen' hlen'
      exact ⟨r', f', hdrop, hf', Nat.le_trans hf'le (Nat.le_succ _), Nat.succ_le_succ hjn⟩

private theorem runR_fuseOps (H : Hooks) (p : Prims) (env : Env)
    (fuel remSkip : Nat) (ops : List (Op Expr)) (rops' rops : List ROp) (s : VmState)
    (hlen : ops.length ≤ fuel)
    (hc1 : compileOps p env (fuseOps remSkip fuel ops) = some rops')
    (hc2 : compileOps p env ops = some rops) :
    runR H rops' s = runR H rops s := by
  match fuel, remSkip, ops with
  | fuel, remSkip, [] =>
      have h0 : fuseOps remSkip fuel [] = [] := by cases fuel <;> rfl
      rw [h0] at hc1
      rw [hc1] at hc2; cases hc2; rfl
  | 0, _, _ :: _ => simp at hlen
  | fuel + 1, remSkip, op :: rest =>
      by_cases hpair : remSkip = 0 ∧ ∃ c1 p1 c2 p2 rest', op = .idx c1 false p1 ∧ rest = .idx c2 false p2 :: rest' ∧
          (c1 == c2 && 1 ≤ p1.length && 1 ≤ p2.length && p1.length + p2.length ≤ 16) = true
      · rcases hpair with ⟨rfl, c1, p1, c2, p2, rest', rfl, rfl, hcond⟩
        have hc : c1 = c2 := by simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1.1.1
        subst hc
        have hf' : fuseOps 0 (fuel + 1) (.idx c1 false p1 :: .idx c1 false p2 :: rest') =
            fuseOps 0 fuel (.idx c1 false (p1 ++ p2) :: rest') := by
          simp only [fuseOps, hcond, ite_true]
        rw [hf'] at hc1
        have hcomp : (compileOps p env (.idx c1 false (p1 ++ p2) :: rest')).isSome = true := by
          have := (op_toR_idx_pair p env c1 p1 p2 rest').1
          have h2s : (compileOps p env (.idx c1 false p1 :: .idx c1 false p2 :: rest')).isSome = true := by
            simp [hc2]
          exact this.trans h2s
        obtain ⟨rmid, hmid⟩ := Option.isSome_iff_exists.mp hcomp
        have hlen' : (.idx c1 false (p1 ++ p2) :: rest').length ≤ fuel := by simp at hlen ⊢; omega
        have ih := runR_fuseOps H p env fuel 0 (.idx c1 false (p1 ++ p2) :: rest') rops' rmid s hlen' hc1 hmid
        obtain ⟨vs1, vs2, rr, rfl, rfl⟩ := (op_toR_idx_pair p env c1 p1 p2 rest').2 rmid rops hmid hc2
        exact ih.trans (runR_idx_fuse H c1 vs1 vs2 rr s).symm
      · have hnp : ∀ (hr : remSkip = 0) c1 p1 c2 p2 rest',
            op = .idx c1 false p1 → rest = .idx c2 false p2 :: rest' →
            (c1 == c2 && 1 ≤ p1.length && 1 ≤ p2.length && p1.length + p2.length ≤ 16) = false := by
          intro hr c1 p1 c2 p2 rest' h1 h2
          cases hcond : (c1 == c2 && 1 ≤ p1.length && 1 ≤ p2.length && p1.length + p2.length ≤ 16)
          · rfl
          · exact absurd ⟨hr, c1, p1, c2, p2, rest', h1, h2, hcond⟩ hpair
        have hstep := fuseOps_step_eq remSkip fuel op rest hnp
        rw [hstep] at hc1
        rw [compileOps_cons] at hc1 hc2
        cases h1 : op.mapM (Expr.eval p env) with
        | none => simp [h1] at hc2
        | some opf =>
            simp only [h1, Option.bind_some] at hc1 hc2
            cases h2 : Op.toR (Exec.blank opf) with
            | none => simp [h2] at hc2
            | some rop =>
                simp only [h2, Option.bind_some, Option.map_eq_some_iff] at hc1 hc2
                obtain ⟨rs1, hrs1, rfl⟩ := hc1
                obtain ⟨rs2, hrs2, rfl⟩ := hc2
                rw [runR, runR]
                simp only [Option.bind_eq_bind]
                cases hex : rop.exec H s with
                | none => rfl
                | some sk =>
                    rcases sk with ⟨s', k⟩
                    simp only [Option.bind_some]
                    have hsk_le : k ≤ LedgerDupRead.opSkip op := by
                      have hskipR : k ≤ rop.skipMax := exec_skip H hex
                      have hro : rop.skipMax ≤ LedgerDupRead.opSkip op := by
                        cases op <;> simp only [Op.mapM, Option.pure_def, Option.bind_eq_bind,
                          Option.bind_eq_some_iff, Option.some.injEq] at h1
                        all_goals
                          first
                          | (subst h1; simp only [Exec.blank, Op.toR, Option.some.injEq] at h2;
                             subst h2; simp [ROp.skipMax, LedgerDupRead.opSkip])
                          | (obtain ⟨_, _, h1'⟩ := h1;
                             first
                             | (subst h1'; simp only [Exec.blank, Op.toR, Option.some.injEq] at h2;
                                subst h2; simp [ROp.skipMax, LedgerDupRead.opSkip])
                             | (obtain ⟨_, _, rfl⟩ := h1';
                                simp only [Exec.blank, Op.toR, Option.bind_eq_bind,
                                  Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h2;
                                first
                                | (subst h2; simp [ROp.skipMax, LedgerDupRead.opSkip])
                                | (obtain ⟨_, _, h2'⟩ := h2; subst h2'; simp [ROp.skipMax, LedgerDupRead.opSkip])
                                | (obtain ⟨_, _, _, _, rfl⟩ := h2; simp [ROp.skipMax, LedgerDupRead.opSkip])))
                      exact Nat.le_trans hskipR hro
                    let remNext := if remSkip == 0 then LedgerDupRead.opSkip op
                      else max (remSkip - 1) (LedgerDupRead.opSkip op)
                    have hk_rem : k ≤ remNext := by
                      dsimp only [remNext]
                      cases remSkip with
                      | zero => simp [hsk_le]
                      | succ _ => exact Nat.le_trans hsk_le (Nat.le_max_right _ _)
                    have hlen_rest : rest.length ≤ fuel := by simp at hlen; omega
                    have hrs1_len : rs1.length = (fuseOps remNext fuel rest).length :=
                      compileOps_length hrs1
                    have hrs2_len : rs2.length = rest.length := compileOps_length hrs2
                    have hmeta_rest := (fuseOps_meta fuel remNext rest hlen_rest).1
                    by_cases hkgt : k > rest.length
                    · have h1gt : k > rs1.length := by omega
                      have h2gt : k > rs2.length := by omega
                      simp [h1gt, h2gt]
                    · have hk_le_rest : k ≤ rest.length := Nat.le_of_not_lt hkgt
                      obtain ⟨r', f', hdrop, hf', hf'le, hjn⟩ :=
                        fuseOps_drop_le k remNext fuel rest hk_rem hk_le_rest hlen_rest
                      have h1le : ¬(k > rs1.length) := by omega
                      have h2le : ¬(k > rs2.length) := by omega
                      simp only [h1le, h2le, ite_false]
                      by_cases hstk : s'.stack.length > maxStackHeight
                      · simp [hstk]
                      · simp only [hstk, ite_false]
                        have hc1d := compileOps_drop p env k _ rs1 hrs1
                        have hc2d := compileOps_drop p env k rest rs2 hrs2
                        rw [hdrop] at hc1d
                        have hf'_lt : f' < fuel + 1 := Nat.lt_succ_of_le hf'le
                        exact runR_fuseOps H p env f' r' (rest.drop k) (rs1.drop k) (rs2.drop k) s' hf' hc1d hc2d
  termination_by fuel
  decreasing_by all_goals omega

private theorem query_of_runR_eq (H : Hooks) {r₁ r₂ : List ROp} {q : LedgerState}
    (h : runR H r₁ q.vm = runR H r₂ q.vm) :
    query H r₁ q = query H r₂ q := by
  simp only [query, h]

private theorem fuseOps_ledgerOracle (p : Prims) (env : Env) (H : Hooks) (q : LedgerState)
    (ops : List (Op Expr)) :
    ((Exec.request p env (fuseOps 0 ops.length ops)).bind (ledgerOracle H · q)) =
      ((Exec.request p env ops).bind (ledgerOracle H · q)) := by
  let ops' := fuseOps 0 ops.length ops
  have hm := fuseOps_meta ops.length 0 ops (Nat.le_refl _)
  obtain ⟨_, hcomp, _, _, hAl, _, hreq⟩ := hm
  cases hreq1 : Exec.request p env ops' with
  | none =>
      cases hreq2 : Exec.request p env ops with
      | none => rfl
      | some _ => have := hreq p env; simp [ops', hreq1, hreq2] at this
  | some req1 =>
      cases hreq2 : Exec.request p env ops with
      | none => have := hreq p env; simp [ops', hreq1, hreq2] at this
      | some req2 =>
          simp only [Option.bind_some, ledgerOracle, Option.bind_eq_bind]
          have hcm1 : compileOps p env ops' = (Exec.request p env ops').bind (List.mapM Op.toR) := rfl
          have hcm2 : compileOps p env ops = (Exec.request p env ops).bind (List.mapM Op.toR) := rfl
          cases ht1 : req1.mapM Op.toR with
          | none =>
              cases ht2 : req2.mapM Op.toR with
              | none => rfl
              | some _ =>
                  have hc := hcomp p env
                  simp [hcm1, hcm2, ops', hreq1, hreq2, ht1, ht2] at hc
          | some rops1 =>
              cases ht2 : req2.mapM Op.toR with
              | none =>
                  have hc := hcomp p env
                  simp [hcm1, hcm2, ops', hreq1, hreq2, ht1, ht2] at hc
              | some rops2 =>
                  simp only [Option.bind_some]
                  have hrun := runR_fuseOps H p env ops.length 0 ops rops1 rops2 q.vm (Nat.le_refl _)
                    (by simp only [compileOps]; rw [hreq1]; exact ht1)
                    (by simp only [compileOps]; rw [hreq2]; exact ht2)
                  rw [query_of_runR_eq H hrun]
                  cases query H rops2 q with
                  | none => rfl
                  | some rq =>
                      have hpa1 := request_popeqAligns p env ops' req1 hreq1
                      have hpa2 := request_popeqAligns p env ops req2 hreq2
                      rw [hpa1, hpa2, hAl]

private def SameObs {ω σ : Type} (s₁ s₂ : Exec.State ω σ) : Prop :=
  s₁.env = s₂.env ∧ s₁.priv = s₂.priv ∧ s₁.pub = s₂.pub ∧
    s₁.private_ = s₂.private_ ∧ s₁.ledger = s₂.ledger

private theorem bind_some_elim {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases hx : x with
  | none => simp [hx] at h
  | some a => exact ⟨a, rfl, by simpa [hx] using h⟩

private theorem fuseStmt_step {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    (st : Stmt) {s₁ s₂ : Exec.State ω LedgerState} (hs : SameObs s₁ s₂) :
    match Exec.step p (oracles H w) s₁ (fuseStmt st), Exec.step p (oracles H w) s₂ st with
    | none, none => True
    | some s₁', some s₂' => SameObs s₁' s₂'
    | _, _ => False := by
  obtain ⟨henv, hpriv, hpub, hprv, hled⟩ := hs
  cases st with
  | bind v _ e =>
      simp only [fuseStmt, Exec.step, Option.bind_eq_bind, henv]
      cases he : e.eval p s₂.env <;> simp [SameObs, hpriv, hpub, hprv, hled]
  | assert c _ =>
      simp only [fuseStmt, Exec.step, Option.bind_eq_bind, henv]
      cases hc : c.eval p s₂.env with
      | none => simp
      | some v => cases hb : asBool v with
        | none => simp [hb]
        | some b => cases b <;> simp [hb, SameObs, henv, hpriv, hpub, hprv, hled]
  | constrain e r =>
      simp only [fuseStmt, Exec.step, Option.bind_eq_bind, henv]
      cases he : e.eval p s₂.env with
      | none => simp
      | some v => by_cases hr : r.holds v <;> simp [hr, SameObs, henv, hpriv, hpub, hprv, hled]
  | witness g name args outs _ =>
      simp only [fuseStmt, Exec.step, Option.bind_eq_bind, henv, hprv, hled, oracles]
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
      have hm := fuseOps_meta ops.length 0 ops (Nat.le_refl _)
      obtain ⟨_, _, hgrp, _, _, _, hreq⟩ := hm
      have hempEq : (fuseOps 0 ops.length ops).isEmpty = ops.isEmpty := fuseOps_isEmpty ops.length 0 ops
      have hor := fuseOps_ledgerOracle p s₂.env H s₂.ledger ops
      simp only [fuseStmt, Exec.step, Option.bind_eq_bind, henv, hled]
      rw [hempEq]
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
                          have hg' := hgrp p env' false
                          cases hlg1 : ledgerGroups p env' false (fuseOps 0 ops.length ops) <;>
                            cases hlg2 : ledgerGroups p env' false ops <;>
                            simp_all [SameObs]
                  | true =>
                      simp only [oracles] at hor ⊢
                      cases hB : (Exec.request p s₂.env (fuseOps 0 ops.length ops)).bind (ledgerOracle H · s₂.ledger) <;>
                        cases hO : (Exec.request p s₂.env ops).bind (ledgerOracle H · s₂.ledger)
                      · cases hreqB : Exec.request p s₂.env (fuseOps 0 ops.length ops) <;>
                          cases hreqO : Exec.request p s₂.env ops
                        · simp [hb]
                        · have := hreq p s₂.env; simp [hreqB, hreqO] at this
                        · have := hreq p s₂.env; simp [hreqB, hreqO] at this
                        · rw [hreqB] at hB
                          rw [hreqO] at hO
                          simp only [Option.bind_some] at hB hO
                          simp [hb, hB, hO]
                      · rw [hB, hO] at hor; cases hor
                      · rw [hB, hO] at hor; cases hor
                      · rename_i rB rO
                        obtain ⟨reqB, hreqB, hleB⟩ := bind_some_elim hB
                        obtain ⟨reqO, hreqO, hleO⟩ := bind_some_elim hO
                        rw [hB, hO] at hor
                        simp only [Option.some.injEq] at hor; cases hor
                        simp only [hb, hreqB, hreqO, hleB, hleO, Option.bind_some]
                        cases hass : assign s₂.env (rs.map fun v => (v, none)) rB.1 with
                        | none => simp
                        | some env' =>
                            have hg' := hgrp p env' true
                            cases hlg1 : ledgerGroups p env' true (fuseOps 0 ops.length ops) <;>
                              cases hlg2 : ledgerGroups p env' true ops
                            · simp [hlg1, hlg2]
                            · simp [hlg1, hlg2] at hg'
                            · simp [hlg1, hlg2] at hg'
                            · simp [hlg1, hlg2, SameObs, hpriv, hpub, hprv]
  | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
      have hn : s₁.norm = s₂.norm := norm_eq_of_obs (by simp [Exec.State.obs, henv, hprv, hled, hpriv])
      simp only [fuseStmt]
      rw [step_norm p _ s₁, step_norm p _ s₂, hn]
      cases Exec.step p (oracles H w) s₂.norm _ <;> simp [SameObs, hpub]

private theorem fuseStmts_steps {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState) :
    ∀ (l : List Stmt) {s₁ s₂ : Exec.State ω LedgerState},
      SameObs s₁ s₂ →
      match Exec.steps p (oracles H w) (l.map fuseStmt) s₁, Exec.steps p (oracles H w) l s₂ with
      | none, none => True
      | some s₁', some s₂' => SameObs s₁' s₂'
      | _, _ => False
  | [], _, _, hs => hs
  | st :: ss, _, _, hs => by
      simp only [List.map_cons, Exec.steps, Option.bind_eq_bind]
      have h1 := fuseStmt_step H p w st hs
      cases h1s : Exec.step p (oracles H w) _ (fuseStmt st) <;>
        cases h2s : Exec.step p (oracles H w) _ st <;>
        simp [h1s, h2s] at h1
      · trivial
      · exact fuseStmts_steps H p w ss h1

private theorem fuseStmt_ledgerProblem :
    ∀ {st : Stmt}, st.ledgerProblem = none → (fuseStmt st).ledgerProblem = none
  | .bind _ _ _, h => h
  | .assert _ _, h => h
  | .constrain _ _, h => h
  | .witness _ _ _ _ _, h => h
  | .bindVal _ _ _, h | .constrainEq _ _, h | .unpack _ _ _, h | .witnessTyped _ _ _ _ _, h
  | .ledgerTyped _ _ _, h => h
  | .ledger g rs ops, h => by
      simp only [fuseStmt, Stmt.ledgerProblem, IR.ledgerProblem] at h ⊢
      have hm := fuseOps_meta ops.length 0 ops (Nat.le_refl _)
      obtain ⟨_, _, _, hres, _, hvars, _⟩ := hm
      rw [hres]
      split at h <;> rename_i h1
      · simp at h
      · split at h <;> rename_i h2
        · simp at h
        · simp only [h1, h2]
          cases hf2 : (ops.flatMap fun op => Expr.varsList (op.blank.encode Expr.const)).find? rs.contains with
          | some _ => simp [hf2] at h
          | none =>
              have hne : ∀ v ∈ ops.flatMap fun op => Expr.varsList (op.blank.encode Expr.const),
                  rs.contains v = false := by
                intro v hv
                have := List.find?_eq_none.mp hf2 v hv
                simpa using this
              have hf1 : ((fuseOps 0 ops.length ops).flatMap
                  fun op => Expr.varsList (op.blank.encode Expr.const)).find? rs.contains = none := by
                apply List.find?_eq_none.mpr
                intro v hv
                have hvC : ((fuseOps 0 ops.length ops).flatMap
                    fun op => Expr.varsList (op.blank.encode Expr.const)).contains v = true :=
                  List.contains_iff_mem.mpr hv
                rw [hvars v] at hvC
                have hv0 : v ∈ ops.flatMap fun op => Expr.varsList (op.blank.encode Expr.const) :=
                  List.contains_iff_mem.mp hvC
                have hrf := hne v hv0
                simpa [List.contains_iff_mem] using hrf
              simp [hf1]

end LedgerIdxFuse

/-- `Circuit.ledgerIdxFuse` is sound against the modelled ledger (`Pass.SoundLedger`). -/
theorem Circuit.ledgerIdxFuse_soundLedger : Pass.SoundLedger Circuit.ledgerIdxFuse := by
  refine ⟨fun {ω} H p w _ c inputs pr σ _ => ?_⟩
  simp only [Exec.run, Circuit.ledgerIdxFuse, List.toList_toArray, Option.bind_eq_bind]
  cases bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      have hs := LedgerIdxFuse.fuseStmts_steps H p w c.body.toList
        (s₁ := ⟨env0, [], [], [], pr, σ⟩) (s₂ := ⟨env0, [], [], [], pr, σ⟩)
        ⟨rfl, rfl, rfl, rfl, rfl⟩
      cases h1 : Exec.steps p (oracles H w) (c.body.toList.map LedgerIdxFuse.fuseStmt)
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
              cases ho : evalOutputs p r2.env c.outputs with
              | none => simp
              | some outs =>
                  simp [Option.bind_some, Option.pure_def, Option.map_some,
                    Exec.Result.ledgerObservable, hpriv, hpub, hprv, hled]

/-- `Circuit.ledgerIdxFuse` keeps ledger statements well formed (`Pass.KeepsLedger`). -/
theorem Circuit.ledgerIdxFuse_checkLedger : Pass.KeepsLedger Circuit.ledgerIdxFuse := fun c h => by
  simp only [Circuit.checkLedger, Circuit.ledgerIdxFuse, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  intro s hs
  obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
  exact LedgerIdxFuse.fuseStmt_ledgerProblem (h s0 hs0)

end Damp.IR