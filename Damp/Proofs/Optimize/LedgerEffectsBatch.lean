/-
Soundness and ledger well-formedness of `Circuit.ledgerEffectsBatch`
(`Damp/Optimize/LedgerEffectsBatch.lean`, `Pass.SoundLedger`, `Pass.KeepsLedger`).
-/
import Damp.Optimize.LedgerEffectsBatch
import Damp.Proofs.Ledger.OptMerge
import Damp.Proofs.Optimize.LedgerSink
import Damp.Proofs.Optimize.LedgerMerge
import Damp.Proofs.Optimize.LedgerPeephole

namespace Damp.IR
open Damp.Impact Damp.Exec Damp.Ledger
open Damp.Zkir (Prims Group)

namespace LedgerEffectsBatch

/-! ## Generic option, list, and association helpers -/

private theorem bind_some_elim {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases hx : x with
  | none => simp [hx] at h
  | some a => simp only [hx, Option.bind_some] at h; exact ⟨a, rfl, h⟩

private theorem list_set_self {α : Type} : ∀ (l : List α) (n : Nat) (x : α),
    l[n]? = some x → l.set n x = l
  | [], _, _, h => by simp at h
  | _ :: xs, 0, _, h => by simp at h; subst h; rfl
  | _ :: xs, n + 1, x, h => by
      simp only [List.getElem?_cons_succ] at h
      simp [List.set, list_set_self xs n x h]

private theorem assocSet_self_of_get {κ ν : Type} [DecidableEq κ] {k : κ} {v : ν} :
    ∀ {m : List (κ × ν)}, assocGet k m = some v → assocSet k v m = m
  | [], h => by simp [assocGet] at h
  | (k', v') :: rest, h => by
      simp only [assocGet] at h
      simp only [assocSet]
      split at h
      · next heq => subst heq; cases h; simp
      · next hne => simp [hne, assocSet_self_of_get h]

private theorem assocSet_get_same' {κ ν : Type} [DecidableEq κ] (k : κ) (v : ν) :
    ∀ m : List (κ × ν), assocGet k (assocSet k v m) = some v
  | [] => by simp [assocSet, assocGet]
  | (k', v') :: rest => by
      simp only [assocSet]
      by_cases h : k' = k
      · subst h; simp [assocGet]
      · simp [h, assocGet, assocSet_get_same' k v rest]

private theorem assocSet_get_ne' {κ ν : Type} [DecidableEq κ] {k k' : κ} (hne : k' ≠ k) (v : ν) :
    ∀ m : List (κ × ν), assocGet k (assocSet k' v m) = assocGet k m
  | [] => by simp [assocSet, assocGet, hne]
  | (a, b) :: rest => by
      simp only [assocSet]
      by_cases h : a = k'
      · subst h; simp [assocGet, hne]
      · simp only [h, ite_false, assocGet]
        split <;> simp_all [assocSet_get_ne' hne v rest]

private theorem assocSet_overwrite {κ ν : Type} [DecidableEq κ] (k : κ) (v₁ v₂ : ν) :
    ∀ m : List (κ × ν), assocSet k v₂ (assocSet k v₁ m) = assocSet k v₂ m
  | [] => by simp [assocSet]
  | (k', v') :: rest => by
      simp only [assocSet]
      by_cases h : k' = k
      · subst h; simp [assocSet]
      · simp [h, assocSet, assocSet_overwrite k v₁ v₂ rest]

private theorem list_getElem_set_ne {α : Type} (x : α) :
    ∀ (l : List α) {i j : Nat} (hj : j < l.length), j ≠ i →
      (l.set i x)[j]'(by simp [hj]) = l[j]
  | [], _, _, hj, _ => by simp at hj
  | _ :: xs, 0, 0, _, h => absurd rfl h
  | _ :: xs, 0, _ + 1, _, _ => rfl
  | _ :: xs, _ + 1, 0, _, _ => rfl
  | _ :: xs, i + 1, j + 1, hj, h => by
      have hij : j ≠ i := fun he => h (by omega)
      exact list_getElem_set_ne x xs (by simp at hj; omega) hij

private theorem list_getElem?_set_ne {α : Type} (x : α) :
    ∀ (l : List α) {i j : Nat}, j ≠ i → (l.set i x)[j]? = l[j]?
  | [], _, _, _ => by simp
  | _ :: xs, 0, 0, h => absurd rfl h
  | _ :: xs, 0, _ + 1, _ => by simp [List.set]
  | _ :: xs, _ + 1, 0, _ => by simp [List.set]
  | _ :: xs, i + 1, j + 1, h => by
      have hij : j ≠ i := fun he => h (by omega)
      simp [List.set, list_getElem?_set_ne x xs hij]

private theorem decodeEffects_isArray {v : SV} (h : decodeEffects v = some v) : ∃ es, v = .array es := by
  cases v with
  | array es => exact ⟨es, rfl⟩
  | null | cell _ | map _ | bmt _ _ => simp [decodeEffects] at h

private theorem list_set_comm {α : Type} {i₁ i₂ : Nat} (hne : i₁ ≠ i₂) (a b : α) :
    ∀ l : List α, (l.set i₁ a).set i₂ b = (l.set i₂ b).set i₁ a
  | [] => rfl
  | _ :: xs => by
      cases i₁ with
      | zero =>
          cases i₂ with
          | zero => exact absurd rfl hne
          | succ j => simp [List.set]
      | succ i =>
          cases i₂ with
          | zero => simp [List.set]
          | succ j =>
              have hij : i ≠ j := fun h => hne (by omega)
              simp [List.set, list_set_comm hij a b xs]

private theorem list_set_overwrite {α : Type} (i : Nat) (a b : α) :
    ∀ l : List α, (l.set i a).set i b = l.set i b
  | [] => rfl
  | _ :: xs => by
      cases i with
      | zero => simp [List.set]
      | succ j => simp [List.set, list_set_overwrite j a b xs]

/-! ## Cache `.full` invariance -/

private theorem ctree_visit_of_get_full : ∀ (p q : List AV) (t : CTree),
    t.get p = .full → t.visit (p ++ q) = (t, true)
  | [], _, .full, _ => by simp [CTree.visit]
  | [], _, .part _, h => by simp [CTree.get] at h
  | _ :: _, _, .full, _ => by simp [CTree.visit]
  | k :: ks, q, .part cs, h => by
      simp only [CTree.get] at h
      cases hget : assocGet k cs with
      | none => simp [hget] at h
      | some c =>
          simp only [hget] at h
          have ih := ctree_visit_of_get_full ks q c h
          simp only [List.cons_append, CTree.visit, hget, ih]
          simp [assocSet_self_of_get hget]

private theorem cache_visit_push_full (c : Cache) (ck : CKey) (kv : AV) (h : c.get ck = .full) :
    c.visit (ck.push kv) = (c, true) := by
  cases ck with
  | none => rfl
  | some np =>
      obtain ⟨n, p⟩ := np
      simp only [Cache.get] at h
      cases hn : c[n]? with
      | none => simp [hn] at h
      | some t =>
          simp only [hn] at h
          have hv := ctree_visit_of_get_full p [kv] t h
          simp only [CKey.push, Cache.visit, Option.map_some]
          rw [hn]; dsimp only; rw [hv]; simp [list_set_self c n t hn]

private theorem cache_contains_push_full (c : Cache) (ck : CKey) (kv : AV) (h : c.get ck = .full) :
    c.contains (ck.push kv) = true :=
  Cache.get_full_contains c (ck.push kv) (Cache.get_full_push c ck kv h)

/-! ## Straight-line `runR` splitting -/

private theorem noJumps_append {a b : List (Op Expr)} :
    LedgerBatchPath.noJumps (a ++ b) = (LedgerBatchPath.noJumps a && LedgerBatchPath.noJumps b) := by
  simp [LedgerBatchPath.noJumps, List.all_append]

private theorem noJump_skipN {op : Op Expr}
    (hnb : (match op with | .branch _ | .jmp _ => false | _ => true) = true) :
    op.skipN = 0 := by
  cases op <;> simp at hnb ⊢ <;> rfl

private theorem noJumps_allEval_jclosed {p : Prims} {env : Env} :
    ∀ {ops : List (Op Expr)} {rops : List ROp},
      LedgerBatchPath.noJumps ops = true → AllEval p env ops rops → jclosed rops
  | [], [], _, _ => trivial
  | [], _ :: _, _, he => he.elim
  | _ :: _, [], _, he => he.elim
  | _ :: _, _ :: _, hnj, ⟨hr, hrest⟩ => by
      simp only [LedgerBatchPath.noJumps, List.all_cons, Bool.and_eq_true] at hnj
      have hsk : _ = 0 := (OpEvals.props hr).1.trans (noJump_skipN hnj.1)
      exact ⟨by omega, noJumps_allEval_jclosed hnj.2 hrest⟩

private theorem noJumps_rops {p : Prims} {env : Env} {ops : List (Op Expr)}
    {req : List (Op Fr)} {rops : List ROp}
    (hnj : LedgerBatchPath.noJumps ops = true)
    (hr : Exec.request p env ops = some req) (ht : req.mapM Op.toR = some rops) :
    jclosed rops :=
  noJumps_allEval_jclosed hnj (request_allEval hr ht)

private theorem runR_append_noJumps_s (H : Hooks) (l₂ : List ROp) :
    ∀ l₁ : List ROp, jclosed l₁ → ∀ s, runR H (l₁ ++ l₂) s = (runR H l₁ s).bind (runR H l₂) :=
  fun l₁ hj s => runR_append H l₂ l₁.length l₁ (Nat.le_refl _) hj s

/-! ## SV & `runR` algebra for effects set-inserts -/

/-- Read a child entry inside a state container at constant key `key` (`idxOne` SV step). -/
private def svGetAt (curr : SV) (key : AV) : Option SV :=
  match curr with
  | .array es => do
      let i ← key.toU8
      es[i]?
  | .map m => some ((assocGet key m).getD .null)
  | .bmt h leaves => do
      let i ← key.toU64
      if h < 64 ∧ 2 ^ h ≤ i then none
      else some (match assocGet i leaves with | some hash => .cell (AV.ofHash hash) | none => .null)
  | _ => none

/-- Update a child entry inside a state container at constant key `k` (`insLoop` SV step). -/
private def svSetAt (cont : SV) (k : AV) (val : SV) : Option SV :=
  match cont with
  | .array es => do
      let i ← k.toU8
      if i < es.length then some (.array (es.set i val)) else none
  | .map m => some (.map (assocSet k val m))
  | .bmt h leaves => do
      let i ← k.toU64
      if h < 64 ∧ 2 ^ h ≤ i then none
      else do
        let c ← val.asCell
        let hash ← c.toHash
        some (.bmt h (assocSet i hash leaves))
  | _ => none

/-- Semantic action of one effects set-insert atom `(sAV, kAV)` on container value `v`. -/
private def setInsSV (v : SV) (sAV kAV : AV) : Option SV := do
  let m ← svGetAt v sAV
  let m' ← svSetAt m kAV .null
  svSetAt v sAV m'

private def NonBmtContainer (v : SV) : Prop :=
  (∃ es, v = .array es) ∨ (∃ ms, v = .map ms)

private theorem svSetAt_null_of_bmt_get {h : Nat} {leaves : List (Nat × Nat)} {sAV kAV : AV} :
    (svGetAt (.bmt h leaves) sAV).bind (svSetAt · kAV .null) = none := by
  simp only [svGetAt, Option.bind_eq_bind]
  cases sAV.toU64 with
  | none => rfl
  | some i =>
      simp only [Option.bind_some]
      split
      · rfl
      · simp only [Option.bind_some]
        cases assocGet i leaves <;> simp [svSetAt]

private theorem svGetAt_svSetAt_nonBmt {v : SV} (hv : NonBmtContainer v) (sAV : AV) (m : SV) :
    ∀ v1, svSetAt v sAV m = some v1 → svGetAt v1 sAV = some m ∧ NonBmtContainer v1 := by
  intro v1 h
  rcases hv with ⟨es, rfl⟩ | ⟨ms, rfl⟩
  · simp only [svSetAt, Option.bind_eq_bind] at h
    cases hu : sAV.toU8 with
    | none => simp [hu] at h
    | some i =>
        simp only [hu, Option.bind_some] at h
        split at h
        · next hlt =>
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨by simp [svGetAt, hu, hlt], Or.inl ⟨_, rfl⟩⟩
        · simp at h
  · simp only [svSetAt, Option.some.injEq] at h
    subst h
    exact ⟨by simp [svGetAt, assocSet_get_same'], Or.inr ⟨_, rfl⟩⟩

private theorem svSetAt_overwrite_nonBmt {v : SV} (hv : NonBmtContainer v) (sAV : AV) (m₁ m₂ : SV) :
    ∀ v1, svSetAt v sAV m₁ = some v1 → svSetAt v1 sAV m₂ = svSetAt v sAV m₂ := by
  intro v1 h
  rcases hv with ⟨es, rfl⟩ | ⟨ms, rfl⟩
  · simp only [svSetAt, Option.bind_eq_bind] at h ⊢
    cases hu : sAV.toU8 with
    | none => simp [hu] at h ⊢
    | some i =>
        simp only [hu, Option.bind_some] at h ⊢
        split at h
        · next hlt =>
          simp only [Option.some.injEq] at h
          subst h
          simp [hlt]
        · simp at h
  · simp only [svSetAt, Option.some.injEq] at h ⊢
    subst h
    simp [assocSet_overwrite]

private theorem svSetAt_of_svGetAt_nonBmt {v : SV} (hv : NonBmtContainer v) {sAV : AV} {m0 : SV}
    (hg : svGetAt v sAV = some m0) (m' : SV) : (svSetAt v sAV m').isSome = true := by
  rcases hv with ⟨es, rfl⟩ | ⟨ms, rfl⟩
  · simp only [svGetAt, Option.bind_eq_bind] at hg
    cases hu : sAV.toU8 with
    | none => simp [hu] at hg
    | some i =>
        simp only [hu, Option.bind_some] at hg
        have hlt : i < es.length := by
          cases Decidable.em (i < es.length) with
          | inl h => exact h
          | inr h => simp [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hg
        simp [svSetAt, hu, hlt]
  · simp [svSetAt]

private theorem disjointKey_u8 {s1 s2 : AV} (hd : LedgerPeephole.disjointKey s1 s2 = true) :
    s1 ≠ s2 ∧ ∀ i1 i2, s1.toU8 = some i1 → s2.toU8 = some i2 → i1 ≠ i2 := by
  simp only [LedgerPeephole.disjointKey, Bool.and_eq_true, bne_iff_ne, ne_eq] at hd
  refine ⟨hd.1.1, fun i1 i2 h1 h2 => ?_⟩
  have h2u := hd.1.2
  rw [h1, h2] at h2u
  simpa using h2u

private theorem setInsSV_array_pres {es : List SV} {s k : AV} {v' : SV}
    (h : setInsSV (.array es) s k = some v') : ∃ es', v' = .array es' := by
  simp only [setInsSV, svGetAt, svSetAt, Option.bind_eq_bind] at h
  obtain ⟨m, _, h1⟩ := bind_some_elim h
  obtain ⟨m', _, h2⟩ := bind_some_elim h1
  obtain ⟨i, _, h3⟩ := bind_some_elim h2
  split at h3 <;> simp at h3
  exact ⟨_, h3.symm⟩

private theorem setInsSV_array (es : List SV) (s k : AV) :
    setInsSV (.array es) s k =
      (s.toU8.bind fun i => es[i]?.bind fun m =>
        (svSetAt m k .null).bind fun m' =>
          if i < es.length then some (.array (es.set i m')) else none) := by
  simp only [setInsSV, svGetAt, Option.bind_eq_bind]
  cases hu : s.toU8 with
  | none => rfl
  | some i =>
      simp only [Option.bind_some]
      cases es[i]? with
      | none => rfl
      | some m =>
          simp only [Option.bind_some]
          cases svSetAt m k .null <;> simp [svSetAt, hu]

private theorem setInsSV_comm {s1 s2 : AV} (hd : LedgerPeephole.disjointKey s1 s2 = true)
    (es : List SV) (k1 k2 : AV) :
    (setInsSV (.array es) s1 k1).bind (setInsSV · s2 k2) =
      (setInsSV (.array es) s2 k2).bind (setInsSV · s1 k1) := by
  obtain ⟨_, hneU8⟩ := disjointKey_u8 hd
  rw [setInsSV_array es s1 k1, setInsSV_array es s2 k2]
  cases hu1 : s1.toU8 with
  | none =>
      simp only [Option.bind_none]
      cases hu2 : s2.toU8 with
      | none => rfl
      | some i2 =>
          simp only [Option.bind_some]
          cases he2 : es[i2]? with
          | none => rfl
          | some m2 =>
              simp only [Option.bind_some]
              cases hm2 : svSetAt m2 k2 .null with
              | none => rfl
              | some m2' =>
                  simp only [Option.bind_some]
                  split
                  · simp [setInsSV_array, hu1]
                  · rfl
  | some i1 =>
      cases hu2 : s2.toU8 with
      | none =>
          simp only [Option.bind_none, Option.bind_some]
          cases he1 : es[i1]? with
          | none => rfl
          | some m1 =>
              simp only [Option.bind_some]
              cases hm1 : svSetAt m1 k1 .null with
              | none => rfl
              | some m1' =>
                  simp only [Option.bind_some]
                  split
                  · simp [setInsSV_array, hu2]
                  · rfl
      | some i2 =>
          have hij := hneU8 i1 i2 hu1 hu2
          simp only [Option.bind_some]
          by_cases hlt1 : i1 < es.length <;> by_cases hlt2 : i2 < es.length
          · have he1 : es[i1]? = some es[i1] := List.getElem?_eq_getElem hlt1
            have he2 : es[i2]? = some es[i2] := List.getElem?_eq_getElem hlt2
            rw [he1, he2]
            simp only [Option.bind_some, hlt1, hlt2, ite_true]
            cases hm1 : svSetAt es[i1] k1 .null <;> cases hm2 : svSetAt es[i2] k2 .null
            · rfl
            · rename_i m2'
              have he1' : (es.set i2 m2')[i1]? = some es[i1] :=
                (list_getElem?_set_ne m2' es hij).trans he1
              simp [setInsSV_array, hu1, he1', hm1]
            · rename_i m1'
              have he2' : (es.set i1 m1')[i2]? = some es[i2] :=
                (list_getElem?_set_ne m1' es hij.symm).trans he2
              simp [setInsSV_array, hu2, he2', hm2]
            · rename_i m1' m2'
              simp only [Option.bind_some, setInsSV_array, hu1, hu2,
                List.getElem?_eq_getElem (by simpa using hlt1 : i1 < (es.set i2 m2').length),
                List.getElem?_eq_getElem (by simpa using hlt2 : i2 < (es.set i1 m1').length)]
              rw [list_getElem_set_ne m2' es hlt1 hij, list_getElem_set_ne m1' es hlt2 hij.symm,
                hm1, hm2]
              simp only [Option.bind_some, List.length_set, hlt1, hlt2, ite_true, list_set_comm hij]
          · have he1 : es[i1]? = some es[i1] := List.getElem?_eq_getElem hlt1
            have he2 : es[i2]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt2)
            rw [he1, he2]
            simp only [Option.bind_some, Option.bind_none, hlt1, ite_true]
            cases hm1 : svSetAt es[i1] k1 .null with
            | none => rfl
            | some m1' =>
                have he2' : (es.set i1 m1')[i2]? = none :=
                  (list_getElem?_set_ne m1' es hij.symm).trans he2
                simp [setInsSV_array, hu2, he2']
          · have he1 : es[i1]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt1)
            have he2 : es[i2]? = some es[i2] := List.getElem?_eq_getElem hlt2
            rw [he1, he2]
            simp only [Option.bind_some, Option.bind_none, hlt2, ite_true]
            cases hm2 : svSetAt es[i2] k2 .null with
            | none => rfl
            | some m2' =>
                have he1' : (es.set i2 m2')[i1]? = none :=
                  (list_getElem?_set_ne m2' es hij).trans he1
                simp [setInsSV_array, hu1, he1']
          · have he1 : es[i1]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt1)
            have he2 : es[i2]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt2)
            simp [he1, he2]

/-! ## VM execution of one atom and batched same-slot runs -/

private theorem exec_push_weak (H : Hooks) (s : VmState) (v : SV) :
    (ROp.push false v).exec H s = some (s.push { val := v, strong := false, key := none }, 0) := by
  simp [ROp.exec, ROp.stackReq]

private theorem idxOne_of_top (c : Cache) (e : Entry) (sAV : AV) (hfull : c.get e.key = .full) :
    idxOne c e sAV true = (svGetAt e.val sAV).map fun res =>
      (c, { val := res, strong := e.strong, key := e.key.push sAV }) := by
  unfold idxOne
  have hvis := cache_visit_push_full c e.key sAV hfull
  dsimp only
  rw [hvis]
  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, Option.bind_eq_bind]
  cases hv : e.val with
  | null | cell _ => simp [svGetAt]
  | map m => simp [svGetAt]
  | array es =>
      simp only [svGetAt, Option.bind_eq_bind]
      cases hs : sAV.toU8 with
      | none => rfl
      | some i =>
          simp only [Option.bind_some]
          cases es[i]? <;> rfl
  | bmt h leaves =>
      simp only [svGetAt, Option.bind_eq_bind]
      cases hs : sAV.toU64 with
      | none => rfl
      | some i =>
          simp only [Option.bind_some]
          split
          · rfl
          · cases assocGet i leaves <;> simp

private theorem exec_idx_eff_top (H : Hooks) (c0 : Cache) (rd0 : List AV) (e : Entry)
    (rest : List Entry) (sAV : AV) (hfull : c0.get e.key = .full) :
    (ROp.idx true true [.value sAV]).exec H ⟨e :: rest, c0, rd0⟩ =
      (svGetAt e.val sAV).map fun m =>
        (⟨{ val := m, strong := e.strong, key := e.key.push sAV } ::
            { val := .cell sAV, strong := false, key := none } :: e :: rest, c0, rd0⟩, 0) := by
  simp only [ROp.exec, ROp.stackReq, List.filter, List.length_nil, List.length_cons, Nat.zero_add,
    show ¬ rest.length + 1 < 1 by omega, ite_false, Option.bind_eq_bind, VmState.pop,
    List.take, List.drop, List.foldl, List.nil_append, Option.bind_some, idxWalk, ite_true,
    SV.asCell, idxOne_of_top c0 e sAV hfull, VmState.push, Option.pure_def]
  cases svGetAt e.val sAV with
  | none => simp [Option.map]
  | some m => simp [Option.map]

private theorem insLoop1_sv (stk_rest : List Entry) (c0 : Cache) (rd0 : List AV)
    (k : AV) (curr cont : Entry) (hcc : c0.get cont.key = .full) :
    insLoop true 1 ⟨⟨.cell k, false, none⟩ :: cont :: stk_rest, c0, rd0⟩ curr .full =
      (svSetAt cont.val k curr.val).map fun next =>
        (⟨stk_rest, c0, rd0⟩,
         { val := next, strong := curr.strong && cont.strong, key := curr.key },
         .full) := by
  unfold insLoop
  simp only [VmState.pop, Option.bind_eq_bind, Option.bind_some, SV.asCell,
    cache_contains_push_full c0 cont.key k hcc, Bool.not_true, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ite_false]
  cases hval : cont.val with
  | null | cell _ => simp [svSetAt]
  | map ms =>
      simp [svSetAt, hcc, insCache, insLoop, Option.map]
  | array es =>
      simp only [svSetAt, Option.bind_eq_bind]
      cases hu : k.toU8 with
      | none => simp
      | some i =>
          simp only [Option.bind_some]
          split
          · simp [hcc, insCache, insLoop, Option.map]
          · simp
  | bmt ht leaves =>
      simp only [svSetAt, Option.bind_eq_bind]
      cases hu : k.toU64 with
      | none => simp
      | some i =>
          simp only [Option.bind_some]
          split
          · simp
          · cases hcv : curr.val with
            | cell c =>
                cases hh : c.toHash with
                | none => simp [SV.asCell, hh]
                | some hash =>
                    simp only [SV.asCell, hh, Option.bind_some, Option.map_some,
                      hcc, insCache, insLoop]
            | null | array _ | map _ | bmt _ _ =>
                simp [SV.asCell]

private theorem exec_ins1_cached_top (H : Hooks) (c0 : Cache) (rd0 : List AV)
    (msv : SV) (kAV sAV : AV) (ck : CKey) (e : Entry) (rest : List Entry)
    (hcc : c0.get ck = .full) :
    (ROp.ins true 1).exec H
      ⟨⟨.null, false, none⟩ :: ⟨.cell kAV, false, none⟩ ::
        ⟨msv, false, ck⟩ :: ⟨.cell sAV, false, none⟩ :: e :: rest, c0, rd0⟩ =
      (svSetAt msv kAV .null).map fun m' =>
        (⟨⟨m', false, none⟩ :: ⟨.cell sAV, false, none⟩ :: e :: rest, c0, rd0⟩, 0) := by
  rw [exec_ins_gen]
  have hreq : ¬ (⟨.null, false, none⟩ :: ⟨.cell kAV, false, none⟩ ::
      ⟨msv, false, ck⟩ :: ⟨.cell sAV, false, none⟩ :: e :: rest : List Entry).length < 2 * 1 + 1 := by
    simp
  simp only [hreq, ite_false, VmState.pop, Option.bind_some, Cache.get]
  rw [insLoop1_sv (⟨.cell sAV, false, none⟩ :: e :: rest) c0 rd0 kAV ⟨.null, false, none⟩ ⟨msv, false, ck⟩ hcc]
  cases svSetAt msv kAV .null with
  | none => rfl
  | some m' => simp [Cache.keyFor]

private theorem insLoop2_eq (cached : Bool) (s : VmState) (curr : Entry) (cc : CTree) :
    insLoop cached 2 s curr cc = (do
      let (key, s) ← s.pop
      let (container, s) ← s.pop
      let k ← key.val.asCell
      let hit := s.cache.contains (container.key.push k)
      let isArray := match container.val with | .array _ => true | _ => false
      if cached && !hit && !isArray then none
      let next ← match container.val with
        | .array es => do
            let i ← k.toU8
            if i < es.length then some (SV.array (es.set i curr.val)) else none
        | .map m => some (SV.map (assocSet k curr.val m))
        | .bmt h leaves => do
            let i ← k.toU64
            if h < 64 ∧ 2 ^ h ≤ i then none
            else do
              let c ← curr.val.asCell
              let hash ← c.toHash
              some (SV.bmt h (assocSet i hash leaves))
        | _ => none
      let curr : Entry := { val := next, strong := curr.strong && container.strong, key := curr.key }
      let cc := insCache (s.cache.get container.key) k cc
      insLoop cached 1 s curr cc) := rfl

private theorem exec_ins2_cached_top (H : Hooks) (c0 : Cache) (rd0 : List AV)
    (msv : SV) (kAV sAV : AV) (ck : CKey) (e : Entry) (rest : List Entry)
    (he : e.strong = false) (hcc : c0.get ck = .full) (hfull : c0.get e.key = .full) :
    (ROp.ins true 2).exec H
      ⟨⟨.null, false, none⟩ :: ⟨.cell kAV, false, none⟩ ::
        ⟨msv, false, ck⟩ :: ⟨.cell sAV, false, none⟩ :: e :: rest, c0, rd0⟩ =
      ((svSetAt msv kAV .null).bind (svSetAt e.val sAV)).map fun v' =>
        (⟨⟨v', false, none⟩ :: rest, c0, rd0⟩, 0) := by
  rw [exec_ins_gen]
  have hreq : ¬ (⟨.null, false, none⟩ :: ⟨.cell kAV, false, none⟩ ::
      ⟨msv, false, ck⟩ :: ⟨.cell sAV, false, none⟩ :: e :: rest : List Entry).length < 2 * 2 + 1 := by
    simp
  simp only [hreq, ite_false, VmState.pop, Option.bind_eq_bind, Option.bind_some, insLoop2_eq]
  simp only [Option.bind_some, SV.asCell,
    cache_contains_push_full c0 ck kAV hcc, Bool.not_true, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ite_false]
  have hnone : c0.get none = .full := rfl
  simp only [hnone]
  cases hval : msv with
  | null | cell _ => simp [svSetAt]
  | bmt ht leaves =>
      simp only [svSetAt, Option.bind_eq_bind]
      cases hu : kAV.toU64 with
      | none => simp
      | some i =>
          simp only [Option.bind_some]
          split <;> simp [SV.asCell]
  | map m =>
      have hm_set : svSetAt (.map m) kAV .null = some (.map (assocSet kAV .null m)) := rfl
      rw [hm_set]
      simp only [Option.bind_some, hcc, insCache]
      rw [insLoop1_sv rest c0 rd0 sAV ⟨.map (assocSet kAV .null m), false, none⟩ e hfull]
      cases svSetAt e.val sAV (.map (assocSet kAV .null m)) with
      | none => simp [Option.map]
      | some v' => simp [Option.map, he, Cache.keyFor]
  | array es =>
      have ha_set : svSetAt (.array es) kAV .null =
          kAV.toU8.bind fun i => if i < es.length then some (.array (es.set i .null)) else none := by
        simp [svSetAt]
      rw [ha_set]
      cases hu : kAV.toU8 with
      | none => simp [Option.map]
      | some i =>
          simp only [Option.bind_some]
          split
          · next hlt =>
            simp only [Option.bind_some, hcc, insCache]
            rw [insLoop1_sv rest c0 rd0 sAV ⟨.array (es.set i .null), false, none⟩ e hfull]
            cases svSetAt e.val sAV (.array (es.set i .null)) with
            | none => simp [Option.map]
            | some v' => simp [Option.map, he, Cache.keyFor]
          · simp [Option.map]

private def atomROps (sAV kAV : AV) : List ROp :=
  [.idx true true [.value sAV], .push false (.cell kAV), .push false .null, .ins true 2]

private def emitKeysROps : List AV → List ROp
  | [] => []
  | [k] => [.push false (.cell k), .push false .null, .ins true 2]
  | k :: ks => .push false (.cell k) :: .push false .null :: .ins true 1 :: emitKeysROps ks

private theorem atomROps_jclosed (sAV kAV : AV) : jclosed (atomROps sAV kAV) := by
  simp [atomROps, jclosed, ROp.skipMax]

private theorem runR_step_noSkip (H : Hooks) (r : ROp) (rest : List ROp) (s s1 : VmState)
    (hex : r.exec H s = some (s1, 0)) (hlen : s1.stack.length ≤ maxStackHeight) :
    runR H (r :: rest) s = runR H rest s1 := by
  rw [runR_cons, hex]
  simp [Nat.not_lt.mpr hlen]

private theorem runAtomR_eq (H : Hooks) (c0 : Cache) (rd0 : List AV) (e : Entry) (rest : List Entry)
    (he : e.strong = false) (hfull : c0.get e.key = .full)
    (hst : rest.length + 5 ≤ maxStackHeight) (sAV kAV : AV) :
    runR H (atomROps sAV kAV) ⟨e :: rest, c0, rd0⟩ =
      (setInsSV e.val sAV kAV).map fun v' => ⟨⟨v', false, none⟩ :: rest, c0, rd0⟩ := by
  simp only [atomROps, runR_cons, exec_idx_eff_top H c0 rd0 e rest sAV hfull]
  cases hm : svGetAt e.val sAV with
  | none => simp [setInsSV, hm]
  | some m =>
      simp only [Option.map_some, Option.bind_some]
      have hlen1 : ¬ (0 : Nat) > ([ROp.push false (.cell kAV), .push false .null, .ins true 2] : List ROp).length := by
        simp
      have hstk1 : ¬ ({ val := m, strong := e.strong, key := e.key.push sAV } ::
          { val := SV.cell sAV, strong := false, key := none } :: e :: rest).length > maxStackHeight := by
        simp; omega
      simp only [hlen1, hstk1, ite_false, List.drop_zero]
      rw [runR_step_noSkip H (.push false (.cell kAV)) _ _ _ (exec_push_weak H _ _)
        (by simp [VmState.push]; omega)]
      rw [runR_step_noSkip H (.push false .null) _ _ _ (exec_push_weak H _ _)
        (by simp [VmState.push]; omega)]
      have hfull1 : c0.get (e.key.push sAV) = .full := Cache.get_full_push c0 e.key sAV hfull
      simp only [VmState.push, he]
      rw [runR_cons, exec_ins2_cached_top H c0 rd0 m kAV sAV (e.key.push sAV) e rest he hfull1 hfull]
      simp only [setInsSV, hm, Option.bind_eq_bind, Option.bind_some]
      cases hm' : svSetAt m kAV .null with
      | none => simp [Option.map]
      | some m' =>
          simp only [Option.bind_some]
          cases svSetAt e.val sAV m' with
          | none => simp [Option.map]
          | some v' =>
              have hlen2 : ¬ (0 : Nat) > ([] : List ROp).length := by simp
              have hstk2 : ¬ (⟨v', false, none⟩ :: rest).length > maxStackHeight := by simp; omega
              simp only [Option.map_some, Option.bind_some, runR, hlen2, hstk2, ite_false, List.drop_zero]

private theorem emitKeysROps_eq (H : Hooks) (c0 : Cache) (rd0 : List AV)
    (e : Entry) (rest : List Entry)
    (he : e.strong = false) (hfull : c0.get e.key = .full)
    (hv : NonBmtContainer e.val) (sAV : AV) (hlen : rest.length + 5 ≤ maxStackHeight) :
    ∀ (ks : List AV) (k : AV) (m : SV) (v1 : SV),
      svSetAt e.val sAV m = some v1 →
      runR H (emitKeysROps (k :: ks))
        ⟨⟨m, false, none⟩ :: ⟨.cell sAV, false, none⟩ :: e :: rest, c0, rd0⟩ =
        runR H ((k :: ks).flatMap fun ki => atomROps sAV ki)
          ⟨⟨v1, false, none⟩ :: rest, c0, rd0⟩
  | [], k, m, v1, hv1 => by
      simp only [emitKeysROps, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hfull_none : c0.get none = .full := rfl
      rw [runR_step_noSkip H (.push false (.cell k)) _ _ _ (exec_push_weak H _ _)
        (by simp [VmState.push]; omega)]
      rw [runR_step_noSkip H (.push false .null) _ _ _ (exec_push_weak H _ _)
        (by simp [VmState.push]; omega)]
      simp only [VmState.push]
      rw [runR_cons, exec_ins2_cached_top H c0 rd0 m k sAV none e rest he hfull_none hfull]
      rw [runAtomR_eq H c0 rd0 ⟨v1, false, none⟩ rest rfl rfl hlen sAV k]
      have hget : svGetAt v1 sAV = some m := (svGetAt_svSetAt_nonBmt hv sAV m v1 hv1).1
      simp only [setInsSV, hget, Option.bind_eq_bind, Option.bind_some]
      cases hm' : svSetAt m k .null with
      | none => simp [Option.map]
      | some m' =>
          simp only [Option.bind_some]
          rw [svSetAt_overwrite_nonBmt hv sAV m m' v1 hv1]
          cases svSetAt e.val sAV m' with
          | none => simp [Option.map]
          | some v' =>
              have hle1 : ¬ (0 : Nat) > ([] : List ROp).length := by simp
              have hle2 : ¬ (⟨v', false, none⟩ :: rest).length > maxStackHeight := by simp; omega
              simp only [Option.map_some, Option.bind_some, runR, hle1, hle2, ite_false, List.drop_zero]
  | k2 :: ks, k1, m, v1, hv1 => by
      simp only [emitKeysROps, List.flatMap_cons]
      have hfull_none : c0.get none = .full := rfl
      rw [runR_step_noSkip H (.push false (.cell k1)) _ _ _ (exec_push_weak H _ _)
        (by simp [VmState.push]; omega)]
      rw [runR_step_noSkip H (.push false .null) _ _ _ (exec_push_weak H _ _)
        (by simp [VmState.push]; omega)]
      simp only [VmState.push]
      rw [runR_cons, exec_ins1_cached_top H c0 rd0 m k1 sAV none e rest hfull_none]
      rw [runR_append_noJumps_s H _ (atomROps sAV k1) (atomROps_jclosed sAV k1)]
      rw [runAtomR_eq H c0 rd0 ⟨v1, false, none⟩ rest rfl rfl hlen sAV k1]
      have hget : svGetAt v1 sAV = some m := (svGetAt_svSetAt_nonBmt hv sAV m v1 hv1).1
      simp only [setInsSV, hget, Option.bind_eq_bind, Option.bind_some]
      cases hm' : svSetAt m k1 .null with
      | none => simp [Option.map]
      | some m' =>
          simp only [Option.bind_some, Option.map_some]
          have hnonb1 : NonBmtContainer v1 := (svGetAt_svSetAt_nonBmt hv sAV m v1 hv1).2
          obtain ⟨v2, hv2⟩ := Option.isSome_iff_exists.mp (svSetAt_of_svGetAt_nonBmt hnonb1 hget m')
          have hv2_e : svSetAt e.val sAV m' = some v2 := by
            rw [← svSetAt_overwrite_nonBmt hv sAV m m' v1 hv1]; exact hv2
          have hle1 : ¬ (0 : Nat) > (emitKeysROps (k2 :: ks)).length := by simp
          have hstk2 : ¬ (⟨m', false, none⟩ :: ⟨.cell sAV, false, none⟩ :: e :: rest).length > maxStackHeight := by
            simp; omega
          simp only [hv2, Option.map_some, Option.bind_some, hle1, ite_false, List.drop_zero, hstk2]
          exact emitKeysROps_eq H c0 rd0 e rest he hfull hv sAV hlen ks k2 m' v2 hv2_e

private theorem runBatchedRun_eq (H : Hooks) (c0 : Cache) (rd0 : List AV)
    (e : Entry) (rest : List Entry) (he : e.strong = false) (hfull : c0.get e.key = .full)
    (hst : rest.length + 5 ≤ maxStackHeight) (sAV : AV) :
    ∀ (k : AV) (ks : List AV),
      runR H (.idx true true [.value sAV] :: emitKeysROps (k :: ks)) ⟨e :: rest, c0, rd0⟩ =
        runR H ((k :: ks).flatMap fun ki => atomROps sAV ki) ⟨e :: rest, c0, rd0⟩ := by
  intro k ks
  rw [runR_cons, exec_idx_eff_top H c0 rd0 e rest sAV hfull]
  cases hm : svGetAt e.val sAV with
  | none =>
      simp only [Option.map_none, Option.bind_none]
      cases ks <;> simp only [List.flatMap_cons]
      · simp only [List.flatMap_nil, List.append_nil]
        rw [runAtomR_eq H c0 rd0 e rest he hfull hst sAV k]
        simp [setInsSV, hm]
      · rw [runR_append_noJumps_s H _ (atomROps sAV k) (atomROps_jclosed sAV k)]
        rw [runAtomR_eq H c0 rd0 e rest he hfull hst sAV k]
        simp [setInsSV, hm]
  | some m =>
      simp only [Option.map_some, Option.bind_some]
      have hle1 : ¬ (0 : Nat) > (emitKeysROps (k :: ks)).length := by simp
      have hstk1 : ¬ ({ val := m, strong := e.strong, key := e.key.push sAV } ::
          { val := SV.cell sAV, strong := false, key := none } :: e :: rest).length > maxStackHeight := by
        simp; omega
      simp only [hle1, hstk1, ite_false, List.drop_zero]
      cases ks with
      | nil =>
          rw [emitKeysROps, runR_step_noSkip H (.push false (.cell k)) _ _ _ (exec_push_weak H _ _)
            (by simp [VmState.push]; omega)]
          rw [runR_step_noSkip H (.push false .null) _ _ _ (exec_push_weak H _ _)
            (by simp [VmState.push]; omega)]
          have hfull1 : c0.get (e.key.push sAV) = .full := Cache.get_full_push c0 e.key sAV hfull
          simp only [VmState.push, he]
          rw [runR_cons, exec_ins2_cached_top H c0 rd0 m k sAV (e.key.push sAV) e rest he hfull1 hfull]
          rw [List.flatMap_singleton, runAtomR_eq H c0 rd0 e rest he hfull hst sAV k]
          simp only [setInsSV, hm, Option.bind_eq_bind, Option.bind_some]
          cases hm' : svSetAt m k .null with
          | none => simp [Option.map]
          | some m' =>
              simp only [Option.bind_some]
              cases svSetAt e.val sAV m' with
              | none => simp [Option.map]
              | some v' =>
                  have hle2 : ¬ (0 : Nat) > ([] : List ROp).length := by simp
                  have hstk2 : ¬ (⟨v', false, none⟩ :: rest).length > maxStackHeight := by simp; omega
                  simp only [Option.map_some, Option.bind_some, runR, hle2, hstk2, ite_false, List.drop_zero]
      | cons k2 ks' =>
          simp only [emitKeysROps]
          rw [runR_step_noSkip H (.push false (.cell k)) _ _ _ (exec_push_weak H _ _)
            (by simp [VmState.push]; omega)]
          rw [runR_step_noSkip H (.push false .null) _ _ _ (exec_push_weak H _ _)
            (by simp [VmState.push]; omega)]
          have hfull1 : c0.get (e.key.push sAV) = .full := Cache.get_full_push c0 e.key sAV hfull
          simp only [VmState.push, he]
          rw [runR_cons, exec_ins1_cached_top H c0 rd0 m k sAV (e.key.push sAV) e rest hfull1]
          rw [List.flatMap_cons, runR_append_noJumps_s H _ (atomROps sAV k) (atomROps_jclosed sAV k)]
          rw [runAtomR_eq H c0 rd0 e rest he hfull hst sAV k]
          simp only [setInsSV, hm, Option.bind_eq_bind, Option.bind_some]
          cases hm' : svSetAt m k .null with
          | none => simp [Option.map]
          | some m' =>
              simp only [Option.bind_some, Option.map_some]
              have hnonb_or : NonBmtContainer e.val ∨ ¬ NonBmtContainer e.val := by
                cases hev : e.val with
                | array es => exact Or.inl (Or.inl ⟨es, rfl⟩)
                | map ms => exact Or.inl (Or.inr ⟨ms, rfl⟩)
                | null => exact Or.inr (fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)
                | cell _ => exact Or.inr (fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)
                | bmt _ _ => exact Or.inr (fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)
              rcases hnonb_or with hnonb | hnnonb
              · obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp (svSetAt_of_svGetAt_nonBmt hnonb hm m')
                simp only [hv1, Option.map_some, Option.bind_some]
                have hle2 : ¬ (0 : Nat) > (emitKeysROps (k2 :: ks')).length := by simp
                have hstk2 : ¬ (⟨m', false, none⟩ :: ⟨.cell sAV, false, none⟩ :: e :: rest).length > maxStackHeight := by
                  simp; omega
                simp only [hle2, hstk2, ite_false, List.drop_zero]
                exact emitKeysROps_eq H c0 rd0 e rest he hfull hnonb sAV hst ks' k2 m' v1 hv1
              · exfalso
                cases hev : e.val with
                | null => simp [hev, svGetAt] at hm
                | cell _ => simp [hev, svGetAt] at hm
                | map ms => exact hnnonb (Or.inr ⟨ms, hev⟩)
                | array es => exact hnnonb (Or.inl ⟨es, hev⟩)
                | bmt ht leaves =>
                    have hbad : (svGetAt (.bmt ht leaves) sAV).bind (svSetAt · k .null) = none :=
                      svSetAt_null_of_bmt_get
                    rw [hev] at hm
                    rw [hm] at hbad
                    simp [hm'] at hbad

/-! ## Pairwise execution, grouping permutation soundness, and request/group equivalence -/

private def runAtomsSV (v : SV) : List (AV × AV) → Option SV
  | [] => some v
  | (sAV, kAV) :: rest => (setInsSV v sAV kAV).bind (runAtomsSV · rest)

private theorem runAtomsSV_append (v : SV) : ∀ a b : List (AV × AV),
    runAtomsSV v (a ++ b) = (runAtomsSV v a).bind (runAtomsSV · b)
  | [], b => by simp [runAtomsSV]
  | (sAV, kAV) :: a, b => by
      simp only [List.cons_append, runAtomsSV]
      cases setInsSV v sAV kAV with
      | none => rfl
      | some v1 => exact runAtomsSV_append v1 a b

private theorem runAtomsSV_array_pres : ∀ (ps : List (AV × AV)) (es : List SV) {v' : SV},
    runAtomsSV (.array es) ps = some v' → ∃ es', v' = .array es'
  | [], es, _, h => by simp [runAtomsSV] at h; exact ⟨es, h.symm⟩
  | (sAV, kAV) :: rest, es, _, h => by
      simp only [runAtomsSV] at h
      obtain ⟨v1, hv1, hrest⟩ := bind_some_elim h
      obtain ⟨es1, rfl⟩ := setInsSV_array_pres hv1
      exact runAtomsSV_array_pres rest es1 hrest

private theorem runPairsR_eq (H : Hooks) :
    ∀ (p1 : AV × AV) (ps : List (AV × AV)) (c0 : Cache) (rd0 : List AV) (e : Entry) (rest : List Entry),
      e.strong = false → c0.get e.key = .full → rest.length + 5 ≤ maxStackHeight →
      runR H ((p1 :: ps).flatMap fun pr => atomROps pr.1 pr.2) ⟨e :: rest, c0, rd0⟩ =
        (runAtomsSV e.val (p1 :: ps)).map fun v' => ⟨⟨v', false, none⟩ :: rest, c0, rd0⟩
  | (s1, k1), [], c0, rd0, e, rest, he, hfull, hst => by
      simp only [List.flatMap_singleton, runAtomsSV]
      rw [runAtomR_eq H c0 rd0 e rest he hfull hst s1 k1]
      cases setInsSV e.val s1 k1 <;> rfl
  | (s1, k1), (s2, k2) :: ps, c0, rd0, e, rest, he, hfull, hst => by
      simp only [List.flatMap_cons, runAtomsSV]
      rw [runR_append_noJumps_s H _ (atomROps s1 k1) (atomROps_jclosed s1 k1)]
      rw [runAtomR_eq H c0 rd0 e rest he hfull hst s1 k1]
      cases hsv : setInsSV e.val s1 k1 with
      | none => simp
      | some v1 =>
          simp only [Option.map_some, Option.bind_some]
          exact runPairsR_eq H (s2, k2) ps c0 rd0 ⟨v1, false, none⟩ rest rfl rfl hst

private def atomsSlotsOk (atoms : List SetInsAtom) : Prop :=
  ∀ a ∈ atoms, LedgerBatchPath.isConstKey a.slot = true ∧ constAV a.slot = some a.slotAV

private def evalAtomKeys (p : Prims) (env : Env) : List SetInsAtom → Option (List (AV × AV))
  | [] => some []
  | a :: rest => do
      let kf ← a.key.mapM (Expr.eval p env)
      let kAV ← AV.ofAligned kf
      let tail ← evalAtomKeys p env rest
      pure ((a.slotAV, kAV) :: tail)

private theorem evalAtomKeys_length (p : Prims) (env : Env) :
    ∀ (atoms : List SetInsAtom) (ps : List (AV × AV)),
      evalAtomKeys p env atoms = some ps → ps.length = atoms.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [evalAtomKeys] at h
  | a :: atoms, ps, h => by
      simp only [evalAtomKeys, Option.bind_eq_bind] at h
      obtain ⟨kf, _, h1⟩ := bind_some_elim h
      obtain ⟨kAV, _, h2⟩ := bind_some_elim h1
      obtain ⟨tl, htl, h3⟩ := bind_some_elim h2
      simp only [Option.pure_def, Option.some.injEq] at h3
      subst h3
      simp [evalAtomKeys_length p env atoms tl htl]

private theorem evalAtomKeys_append (p : Prims) (env : Env) :
    ∀ a b : List SetInsAtom,
      evalAtomKeys p env (a ++ b) =
        (evalAtomKeys p env a).bind fun pa => (evalAtomKeys p env b).map (pa ++ ·)
  | [], b => by simp [evalAtomKeys]
  | a :: xs, b => by
      simp only [List.cons_append, evalAtomKeys, Option.bind_eq_bind]
      cases a.key.mapM (Expr.eval p env) with
      | none => simp
      | some kf =>
          simp only [Option.bind_some]
          cases AV.ofAligned kf with
          | none => simp
          | some kAV =>
              simp only [Option.bind_some, evalAtomKeys_append p env xs b]
              cases evalAtomKeys p env xs with
              | none => simp
              | some pa => cases evalAtomKeys p env b <;> simp

private def AtomsEquiv (xs ys : List SetInsAtom) : Prop :=
  atomsSlotsOk xs ∧ atomsSlotsOk ys ∧
  ∀ p env, (evalAtomKeys p env xs).isSome = (evalAtomKeys p env ys).isSome ∧
    ∀ px py (es : List SV), evalAtomKeys p env xs = some px → evalAtomKeys p env ys = some py →
      runAtomsSV (.array es) px = runAtomsSV (.array es) py

private theorem atomsEquiv_refl {xs : List SetInsAtom} (hok : atomsSlotsOk xs) :
    AtomsEquiv xs xs :=
  ⟨hok, hok, fun _ _ => ⟨rfl, fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2; rfl⟩⟩

private theorem atomsEquiv_trans {a b c : List SetInsAtom} (h1 : AtomsEquiv a b) (h2 : AtomsEquiv b c) :
    AtomsEquiv a c := by
  refine ⟨h1.1, h2.2.1, fun p env => ⟨(h1.2.2 p env).1.trans (h2.2.2 p env).1, fun pa pc es ha hc => ?_⟩⟩
  have hsb : (evalAtomKeys p env b).isSome = true := by
    rw [← (h1.2.2 p env).1, ha]; rfl
  obtain ⟨pb, hb⟩ := Option.isSome_iff_exists.mp hsb
  exact ((h1.2.2 p env).2 pa pb es ha hb).trans ((h2.2.2 p env).2 pb pc es hb hc)

private theorem atomsEquiv_append {a1 b1 a2 b2 : List SetInsAtom}
    (h1 : AtomsEquiv a1 b1) (h2 : AtomsEquiv a2 b2) :
    AtomsEquiv (a1 ++ a2) (b1 ++ b2) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun p env => ?_⟩
  · rcases List.mem_append.mp hx with h | h
    · exact h1.1 x h
    · exact h2.1 x h
  · rcases List.mem_append.mp hx with h | h
    · exact h1.2.1 x h
    · exact h2.2.1 x h
  · rw [evalAtomKeys_append, evalAtomKeys_append]
    constructor
    · have e1 := (h1.2.2 p env).1
      have e2 := (h2.2.2 p env).1
      cases ha1 : evalAtomKeys p env a1 <;> cases hb1 : evalAtomKeys p env b1 <;>
        cases ha2 : evalAtomKeys p env a2 <;> cases hb2 : evalAtomKeys p env b2 <;>
        simp_all
    · intro px py es hpx hpy
      obtain ⟨pa1, hpa1, h1'⟩ := bind_some_elim hpx
      obtain ⟨pa2, hpa2, rfl⟩ := Option.map_eq_some_iff.mp h1'
      obtain ⟨pb1, hpb1, h2'⟩ := bind_some_elim hpy
      obtain ⟨pb2, hpb2, rfl⟩ := Option.map_eq_some_iff.mp h2'
      rw [runAtomsSV_append, runAtomsSV_append, (h1.2.2 p env).2 pa1 pb1 es hpa1 hpb1]
      cases hmid : runAtomsSV (.array es) pb1 with
      | none => rfl
      | some v1 =>
          obtain ⟨es1, rfl⟩ := runAtomsSV_array_pres pb1 es hmid
          exact (h2.2.2 p env).2 pa2 pb2 es1 hpa2 hpb2

private theorem singleton_ok {a : SetInsAtom}
    (ha : LedgerBatchPath.isConstKey a.slot = true ∧ constAV a.slot = some a.slotAV) :
    atomsSlotsOk [a] := fun x hx => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx; exact ha

private theorem pair_ok {a b : SetInsAtom}
    (ha : LedgerBatchPath.isConstKey a.slot = true ∧ constAV a.slot = some a.slotAV)
    (hb : LedgerBatchPath.isConstKey b.slot = true ∧ constAV b.slot = some b.slotAV) :
    atomsSlotsOk [a, b] := fun x hx => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> assumption

private theorem atomsEquiv_swap {a b : SetInsAtom}
    (ha : LedgerBatchPath.isConstKey a.slot = true ∧ constAV a.slot = some a.slotAV)
    (hb : LedgerBatchPath.isConstKey b.slot = true ∧ constAV b.slot = some b.slotAV)
    (hd : LedgerPeephole.disjointKey a.slotAV b.slotAV = true) :
    AtomsEquiv [a, b] [b, a] := by
  refine ⟨pair_ok ha hb, pair_ok hb ha, fun p env => ?_⟩
  simp only [evalAtomKeys, Option.bind_eq_bind]
  cases ha1 : a.key.mapM (Expr.eval p env) <;> cases hb1 : b.key.mapM (Expr.eval p env) <;>
    simp only [Option.bind_none, Option.bind_some]
  · exact ⟨by simp, fun _ _ _ h _ => by cases h⟩
  · cases AV.ofAligned _ <;> exact ⟨by simp, fun _ _ _ h _ => by cases h⟩
  · cases AV.ofAligned _ <;> exact ⟨by simp, fun _ _ _ h _ => by cases h⟩
  · rename_i kfa kfb
    cases hak : AV.ofAligned kfa <;> cases hbk : AV.ofAligned kfb <;>
      simp only [Option.bind_none, Option.bind_some]
    · exact ⟨by simp, fun _ _ _ h _ => by cases h⟩
    · exact ⟨by simp, fun _ _ _ h _ => by cases h⟩
    · exact ⟨by simp, fun _ _ _ h _ => by cases h⟩
    · refine ⟨rfl, fun px py es h1 h2 => ?_⟩
      simp only [Option.pure_def, Option.bind_some, Option.some.injEq] at h1 h2
      subst h1; subst h2
      rename_i kavA kavB
      simpa [Option.bind_eq_bind, runAtomsSV] using setInsSV_comm hd es kavA kavB

private theorem insertAfterSameRev_equiv (a : SetInsAtom)
    (ha : LedgerBatchPath.isConstKey a.slot = true ∧ constAV a.slot = some a.slotAV) :
    ∀ (acc acc' : List SetInsAtom),
      atomsSlotsOk acc → insertAfterSameRev a acc = some acc' →
      AtomsEquiv acc'.reverse (acc.reverse ++ [a])
  | [], _, _, h => by simp [insertAfterSameRev] at h
  | b :: rest, acc', hacc, h => by
      have hb : LedgerBatchPath.isConstKey b.slot = true ∧ constAV b.slot = some b.slotAV := hacc b (by simp)
      have hrest : atomsSlotsOk rest := fun x hx => hacc x (by simp [hx])
      simp only [insertAfterSameRev] at h
      split at h
      · simp at h; subst h
        simp only [List.reverse_cons]
        exact atomsEquiv_refl (by
          intro x hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hx
          rcases hx with (hx | rfl) | rfl
          · exact hacc x (by simp [hx])
          · exact hb
          · exact ha)
      · split at h
        · next hd =>
          obtain ⟨mid, hm, rfl⟩ := Option.map_eq_some_iff.mp h
          have ih := insertAfterSameRev_equiv a ha rest mid hrest hm
          have hstep : AtomsEquiv (mid.reverse ++ [b]) ((rest.reverse ++ [a]) ++ [b]) :=
            atomsEquiv_append ih (atomsEquiv_refl (singleton_ok hb))
          have hswp : AtomsEquiv ((rest.reverse ++ [a]) ++ [b]) ((b :: rest).reverse ++ [a]) := by
            simp only [List.reverse_cons, List.append_assoc]
            exact atomsEquiv_append
              (atomsEquiv_refl (fun x hx => hrest x (List.mem_reverse.mp hx)))
              (atomsEquiv_swap ha hb hd)
          simpa [List.reverse_cons] using atomsEquiv_trans hstep hswp
        · simp at h

private theorem groupAtomsRev_equiv :
    ∀ (acc rest : List SetInsAtom),
      atomsSlotsOk acc → atomsSlotsOk rest →
      AtomsEquiv (groupAtomsRev acc rest) (acc.reverse ++ rest)
  | acc, [], hacc, _ => by
      simpa [groupAtomsRev] using atomsEquiv_refl (fun x hx => hacc x (List.mem_reverse.mp hx))
  | acc, a :: rest, hacc, hrest => by
      have ha : LedgerBatchPath.isConstKey a.slot = true ∧ constAV a.slot = some a.slotAV := hrest a (by simp)
      have hrest' : atomsSlotsOk rest := fun x hx => hrest x (by simp [hx])
      simp only [groupAtomsRev]
      cases hins : insertAfterSameRev a acc with
      | none =>
          have ih := groupAtomsRev_equiv (a :: acc) rest
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact ha; exact hacc x hx) hrest'
          simpa [hins, List.reverse_cons, List.append_assoc] using ih
      | some acc' =>
          have hok' : atomsSlotsOk acc'.reverse := (insertAfterSameRev_equiv a ha acc acc' hacc hins).1
          have ih := groupAtomsRev_equiv acc' rest (fun x hx => hok' x (List.mem_reverse.mpr hx)) hrest'
          have hsw := atomsEquiv_append (insertAfterSameRev_equiv a ha acc acc' hacc hins) (atomsEquiv_refl hrest')
          simpa [hins, List.append_assoc] using atomsEquiv_trans ih hsw

private theorem groupAtoms_equiv {xs : List SetInsAtom} (h : atomsSlotsOk xs) :
    AtomsEquiv (groupAtoms xs) xs := by
  simpa [groupAtoms] using groupAtomsRev_equiv [] xs (fun _ hx => by cases hx) h

private theorem groupAtomsRev_length : ∀ acc rest : List SetInsAtom,
    (groupAtomsRev acc rest).length = acc.length + rest.length := by
  have hins_len : ∀ a (acc acc' : List SetInsAtom),
      insertAfterSameRev a acc = some acc' → acc'.length = acc.length + 1 := by
    intro a acc
    induction acc with
    | nil => intro _ h; simp [insertAfterSameRev] at h
    | cons b rest ih =>
        intro acc' h
        simp only [insertAfterSameRev] at h
        split at h
        · simp at h; subst h; simp
        · split at h
          · obtain ⟨mid, hm, rfl⟩ := Option.map_eq_some_iff.mp h
            simp [ih mid hm]
          · simp at h
  intro acc rest
  induction rest generalizing acc with
  | nil => simp [groupAtomsRev]
  | cons a rest ih =>
      simp only [groupAtomsRev]
      cases h : insertAfterSameRev a acc with
      | none =>
          have hl := ih (a :: acc)
          simp [hl]; omega
      | some acc' =>
          have hl := ih acc'
          have hl2 := hins_len a acc acc' h
          simp [hl, hl2]; omega

private theorem groupAtoms_length (xs : List SetInsAtom) :
    (groupAtoms xs).length = xs.length := by
  simpa [groupAtoms] using groupAtomsRev_length [] xs

/-! ## Bridging `Op Expr` ↔ `ROp` and `Exec.request` / `ledgerGroups` / `ledgerProblem` -/

private theorem varsList_append (a b : List Expr) :
    Expr.varsList (a ++ b) = Expr.varsList a ++ Expr.varsList b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [Expr.varsList, ih]

private theorem constExprs_varsList :
    ∀ es : List Expr, es.all (fun e => match e with | .const _ => true | _ => false) = true →
      Expr.varsList es = []
  | [], _ => rfl
  | .const _ :: es, h => by
      simp only [List.all_cons, Bool.true_and] at h
      simp [Expr.varsList, Expr.vars, constExprs_varsList es h]
  | .var _ :: _, h | .invalid _ :: _, h | .neg _ :: _, h | .disclose _ :: _, h
  | .divmod _ _ _ :: _, h | .add _ _ :: _, h | .mul _ _ :: _, h | .lt _ _ _ :: _, h
  | .eq _ _ :: _, h | .select _ _ _ :: _, h | .hash _ :: _, h | .phash _ _ _ :: _, h => by
      simp at h

private theorem alignVars_nil (xs : List Zkir.AlignAtom) :
    Expr.varsList (xs.map fun a => Expr.const (atomCode a)) = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [Expr.varsList, Expr.vars, ih]

private theorem isConst_evalList (p : Prims) (env : Env) :
    ∀ es : List Expr, es.all (fun e => match e with | .const _ => true | _ => false) = true →
      (Expr.evalList p env es).isSome = true
  | [], _ => rfl
  | .const c :: es, h => by
      simp only [List.all_cons, Bool.true_and] at h
      obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp (isConst_evalList p env es h)
      simp [Expr.evalList, Expr.eval, hys]
  | .var _ :: _, h | .invalid _ :: _, h | .neg _ :: _, h | .disclose _ :: _, h
  | .divmod _ _ _ :: _, h | .add _ _ :: _, h | .mul _ _ :: _, h | .lt _ _ _ :: _, h
  | .eq _ _ :: _, h | .select _ _ _ :: _, h | .hash _ :: _, h | .phash _ _ _ :: _, h => by
      simp at h

private theorem align_isConst_all (xs : List Zkir.AlignAtom) :
    (xs.map fun a => Expr.const (atomCode a)).all
      (fun e => match e with | .const _ => true | _ => false) = true := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [List.all_cons, ih]

private theorem idx_constKey_spec (p : Prims) (env : Env) {slot : Aligned Expr} {sAV : AV}
    (hc : constAV slot = some sAV) :
    ∃ sf,
      Exec.request p env [.idx true true [slot]] = some [.idx true true [sf]] ∧
      ((Exec.request p env [.idx true true [slot]]).bind (List.mapM Op.toR)) =
        some [.idx true true [.value sAV]] ∧
      (ledgerGroups p env true [.idx true true [slot]]).isSome = true ∧
      (ledgerGroups p env false [.idx true true [slot]]).isSome = true ∧
      Expr.varsList ((Op.idx true true [slot]).encode Expr.const) = [] := by
  obtain ⟨sf, hsf, hav, hconst⟩ := LedgerPeephole.constAV_spec p env hc
  have henc_const : (((Op.idx true true [slot]).encode Expr.const).all fun e =>
      match e with | .const _ => true | _ => false) = true := by
    have hvals : slot.vals.all (fun e => match e with | .const _ => true | _ => false) = true := by
      rw [List.all_eq_true]
      intro x hx
      cases x <;> simp [List.all_eq_true.mp hconst _ hx]
    simp [Op.encode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Aligned.encode, List.all_cons, List.all_append, hvals]
  obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp (isConst_evalList p env _ henc_const)
  refine ⟨sf, ?_, ?_, by simp [ledgerGroups, hys], by simp [ledgerGroups, hys], ?_⟩
  · simp [Exec.request, Op.mapM, hsf, Exec.blank]
  · simp [Exec.request, Op.mapM, hsf, Exec.blank, Op.toR, hav]
  · exact constExprs_varsList _ henc_const

private theorem pushNull_ops_spec (p : Prims) (env : Env) (st : Bool) :
    Exec.request p env [.pushNull st] = some [.pushNull st] ∧
    (Exec.request p env [.pushNull st]).bind (List.mapM Op.toR) = some [.push st .null] ∧
    (ledgerGroups p env true [.pushNull st]).isSome = true ∧
    (ledgerGroups p env false [.pushNull st]).isSome = true ∧
    Expr.varsList ((Op.pushNull st).encode Expr.const) = [] := by
  refine ⟨rfl, ?_, ?_, ?_, by simp [Op.encode, Expr.varsList, Expr.vars]⟩
  · simp [Exec.request, Op.mapM, Exec.blank, Op.toR]
  all_goals simp [ledgerGroups, Op.encode, Expr.evalList, Expr.eval]

private theorem ins_ops_spec (p : Prims) (env : Env) (c : Bool) (n : Nat) :
    Exec.request p env [.ins c n] = some [.ins c n] ∧
    (Exec.request p env [.ins c n]).bind (List.mapM Op.toR) = some [.ins c n] ∧
    (ledgerGroups p env true [.ins c n]).isSome = true ∧
    (ledgerGroups p env false [.ins c n]).isSome = true ∧
    Expr.varsList ((Op.ins c n).encode Expr.const) = [] := by
  refine ⟨rfl, rfl, ?_, ?_, by simp [Op.encode, Expr.varsList, Expr.vars]⟩
  all_goals simp [ledgerGroups, Op.encode, Expr.evalList, Expr.eval]

private theorem push_false_key_req (p : Prims) (env : Env) (key : Aligned Expr) :
    (((Exec.request p env [.push false key]).bind (List.mapM Op.toR)) =
      (key.mapM (Expr.eval p env)).bind fun kf =>
        (AV.ofAligned kf).map fun kAV => [.push false (.cell kAV)]) ∧
    (Exec.request p env [.push false key]).isSome = (key.mapM (Expr.eval p env)).isSome ∧
    (∀ act, (ledgerGroups p env act [.push false key]).isSome = (key.mapM (Expr.eval p env)).isSome) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Exec.request, Op.mapM, Option.bind_eq_bind]
    cases hk : key.mapM (Expr.eval p env) with
    | none => simp
    | some kf =>
        simp only [Option.bind_some, Exec.blank, Option.pure_def, List.mapM_cons, List.mapM_nil, Op.toR]
        cases ha : AV.ofAligned kf <;> simp
  · simp only [Exec.request, Op.mapM, Option.bind_eq_bind]
    cases key.mapM (Expr.eval p env) <;> simp [Exec.blank]
  · intro act
    simp only [ledgerGroups, Op.encode, Aligned.encode, Option.bind_eq_bind]
    have hpre : (Expr.evalList p env
        (Expr.const 16 :: Expr.const 1 :: Expr.const key.align.length ::
          key.align.map fun a => Expr.const (atomCode a))).isSome = true := by
      apply isConst_evalList
      simp only [List.all_cons, Bool.true_and]
      exact align_isConst_all key.align
    obtain ⟨preVs, hpreVs⟩ := Option.isSome_iff_exists.mp hpre
    have hsplit : ∀ xs ys : List Expr,
        (Expr.evalList p env (xs ++ ys)).isSome =
          ((Expr.evalList p env xs).isSome && (Expr.evalList p env ys).isSome) := by
      intro xs ys
      induction xs with
      | nil => simp [Expr.evalList]
      | cons x xs ih =>
          simp only [List.cons_append, Expr.evalList, Option.bind_eq_bind]
          cases Expr.eval p env x with
          | none => simp
          | some _ =>
              simp only [Option.bind_some]
              have bc : ∀ z : Option (List Fr), ∀ hd,
                  (z.bind fun t => pure (hd :: t)).isSome = z.isSome := fun z _ => by cases z <;> rfl
              rw [bc, bc, ih]
    have hm_eq : (Expr.evalList p env key.vals).isSome = (key.mapM (Expr.eval p env)).isSome := by
      simp only [Aligned.mapM, Option.bind_eq_bind]
      have hl : (key.vals.mapM (Expr.eval p env)) = Expr.evalList p env key.vals := by
        induction key.vals with
        | nil => rfl
        | cons x xs ih => simp [List.mapM_cons, Expr.evalList, ih]
      rw [hl]
      cases Expr.evalList p env key.vals <;> simp
    have hall := hsplit (Expr.const 16 :: Expr.const 1 :: Expr.const key.align.length ::
      key.align.map fun a => Expr.const (atomCode a)) key.vals
    simp only [List.cons_append, hpreVs, Option.isSome_some, Bool.true_and, hm_eq] at hall
    cases htot : Expr.evalList p env (Expr.const 16 :: Expr.const 1 :: Expr.const key.align.length ::
      (List.map (fun a => Expr.const (atomCode a)) key.align ++ key.vals)) with
    | none =>
        have hnone : (Expr.evalList p env (Expr.const 16 :: Expr.const 1 :: Expr.const key.align.length ::
            (List.map (fun a => Expr.const (atomCode a)) key.align ++ key.vals))).isSome = false := by
          simp [htot]
        rw [hnone] at hall
        cases hkm : key.mapM (Expr.eval p env) with
        | none => simp [htot]
        | some _ => simp [hkm] at hall
    | some _ =>
        have hsome : (Expr.evalList p env (Expr.const 16 :: Expr.const 1 :: Expr.const key.align.length ::
            (List.map (fun a => Expr.const (atomCode a)) key.align ++ key.vals))).isSome = true := by
          simp [htot]
        rw [hsome] at hall
        cases hkm : key.mapM (Expr.eval p env) with
        | none => simp [hkm] at hall
        | some _ => simp [htot]

private theorem evalList_append_isSome (p : Prims) (env : Env) (a b : List Expr) :
    (Expr.evalList p env (a ++ b)).isSome =
      ((Expr.evalList p env a).isSome && (Expr.evalList p env b).isSome) := by
  induction a with
  | nil => simp [Expr.evalList]
  | cons x xs ih =>
      simp only [List.cons_append, Expr.evalList, Option.bind_eq_bind]
      cases Expr.eval p env x with
      | none => simp
      | some _ =>
          simp only [Option.bind_some]
          have bc : ∀ z : Option (List Fr), ∀ hd,
              (z.bind fun t => pure (hd :: t)).isSome = z.isSome := fun z _ => by cases z <;> rfl
          rw [bc, bc, ih]

private theorem request_append_map_toR (p : Prims) (env : Env) (a b : List (Op Expr)) :
    (Exec.request p env (a ++ b)).bind (List.mapM Op.toR) =
      ((Exec.request p env a).bind (List.mapM Op.toR)).bind fun ra =>
        ((Exec.request p env b).bind (List.mapM Op.toR)).map (ra ++ ·) := by
  rw [lm_request_append]
  cases ha : Exec.request p env a with
  | none => simp
  | some reqa =>
      cases hb : Exec.request p env b with
      | none => simp
      | some reqb =>
          simp only [Option.bind_some]
          cases hr1 : reqa.mapM Op.toR <;> cases hr2 : reqb.mapM Op.toR <;>
            simp [Option.map, hr1, hr2]

private theorem request_isSome_append (p : Prims) (env : Env) (a b : List (Op Expr)) :
    (Exec.request p env (a ++ b)).isSome =
      ((Exec.request p env a).isSome && (Exec.request p env b).isSome) := by
  rw [lm_request_append]
  cases Exec.request p env a <;> cases Exec.request p env b <;> simp

private theorem ledgerGroups_append_isSome (p : Prims) (env : Env) (act : Bool) :
    ∀ a b : List (Op Expr),
      (ledgerGroups p env act (a ++ b)).isSome =
        ((ledgerGroups p env act a).isSome && (ledgerGroups p env act b).isSome)
  | [], b => by simp [ledgerGroups]
  | op :: a, b => by
      simp only [List.cons_append, ledgerGroups, Option.bind_eq_bind]
      cases Expr.evalList p env (op.encode Expr.const) with
      | none => simp
      | some _ =>
          simp only [Option.bind_some]
          have bc : ∀ z : Option (List Group), ∀ hd,
              (z.bind fun t => pure (hd :: t)).isSome = z.isSome := fun z _ => by cases z <;> rfl
          rw [bc, bc, ledgerGroups_append_isSome p env act a b]

private theorem atoms_ops_props (p : Prims) (env : Env) :
    ∀ atoms : List SetInsAtom,
      atomsSlotsOk atoms →
      (Exec.request p env (atoms.flatMap SetInsAtom.ops)).isSome =
        (atoms.mapM fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)).isSome ∧
      (∀ act, (ledgerGroups p env act (atoms.flatMap SetInsAtom.ops)).isSome =
        (atoms.mapM fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)).isSome) ∧
      ((Exec.request p env (atoms.flatMap SetInsAtom.ops)).bind (List.mapM Op.toR) =
        (evalAtomKeys p env atoms).map fun ps => ps.flatMap fun pr => atomROps pr.1 pr.2) ∧
      (∀ req, Exec.request p env (atoms.flatMap SetInsAtom.ops) = some req → popeqAligns req = []) ∧
      LedgerBatchPath.noJumps (atoms.flatMap SetInsAtom.ops) = true
  | [], _ => ⟨rfl, fun _ => rfl, rfl, fun req h => by simp [Exec.request] at h; subst h; rfl, rfl⟩
  | a :: atoms, hok => by
      have ha : LedgerBatchPath.isConstKey a.slot = true ∧ constAV a.slot = some a.slotAV := hok a (by simp)
      have ih := atoms_ops_props p env atoms (fun x hx => hok x (by simp [hx]))
      obtain ⟨sf, hidx_req, hidx_tor, hidx_gt, hidx_gf, _⟩ := idx_constKey_spec p env ha.2
      obtain ⟨hpn_req, hpn_tor, hpn_gt, hpn_gf, _⟩ := pushNull_ops_spec p env false
      obtain ⟨hins_req, hins_tor, hins_gt, hins_gf, _⟩ := ins_ops_spec p env true 2
      obtain ⟨hpk_tor, hpk_is, hpk_g⟩ := push_false_key_req p env a.key
      have ha_req_is : (Exec.request p env a.ops).isSome = (a.key.mapM (Expr.eval p env)).isSome := by
        simp only [SetInsAtom.ops]
        rw [show [Op.idx true true [a.slot], Op.push false a.key, Op.pushNull false, Op.ins true 2] =
            [Op.idx true true [a.slot]] ++ [Op.push false a.key] ++ ([Op.pushNull false] ++ [Op.ins true 2]) by simp]
        rw [request_isSome_append, request_isSome_append, request_isSome_append, hidx_req, hpn_req, hins_req, hpk_is]
        simp
      have ha_grp_is : ∀ act, (ledgerGroups p env act a.ops).isSome = (a.key.mapM (Expr.eval p env)).isSome := by
        intro act
        simp only [SetInsAtom.ops]
        rw [show [Op.idx true true [a.slot], Op.push false a.key, Op.pushNull false, Op.ins true 2] =
            [Op.idx true true [a.slot]] ++ [Op.push false a.key] ++ ([Op.pushNull false] ++ [Op.ins true 2]) by simp]
        rw [ledgerGroups_append_isSome, ledgerGroups_append_isSome, ledgerGroups_append_isSome]
        have hgidx : (ledgerGroups p env act [.idx true true [a.slot]]).isSome = true := by
          cases act <;> assumption
        have hgpn : (ledgerGroups p env act [.pushNull false]).isSome = true := by
          cases act <;> assumption
        have hgins : (ledgerGroups p env act [.ins true 2]).isSome = true := by
          cases act <;> assumption
        rw [hgidx, hgpn, hgins, hpk_g act]; simp
      have ha_tor : (Exec.request p env a.ops).bind (List.mapM Op.toR) =
          (a.key.mapM (Expr.eval p env)).bind fun kf => (AV.ofAligned kf).map fun kAV => atomROps a.slotAV kAV := by
        simp only [SetInsAtom.ops]
        rw [show [Op.idx true true [a.slot], Op.push false a.key, Op.pushNull false, Op.ins true 2] =
            [Op.idx true true [a.slot]] ++ ([Op.push false a.key] ++ ([Op.pushNull false] ++ [Op.ins true 2])) by simp]
        rw [request_append_map_toR, hidx_tor, Option.bind_some, request_append_map_toR, hpk_tor]
        cases a.key.mapM (Expr.eval p env) with
        | none => simp
        | some kf =>
            simp only [Option.bind_some, request_append_map_toR, hpn_tor, hins_tor, Option.bind_some]
            cases AV.ofAligned kf with
            | none => simp
            | some kAV => simp [atomROps]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.flatMap_cons, request_isSome_append, ha_req_is, ih.1]
        simp only [List.mapM_cons, Option.bind_eq_bind]
        cases a.key.mapM (Expr.eval p env) <;> cases atoms.mapM (fun a => a.key.mapM (Expr.eval p env)) <;> simp
      · intro act
        rw [List.flatMap_cons, ledgerGroups_append_isSome, ha_grp_is act, ih.2.1 act]
        simp only [List.mapM_cons, Option.bind_eq_bind]
        cases a.key.mapM (Expr.eval p env) <;> cases atoms.mapM (fun a => a.key.mapM (Expr.eval p env)) <;> simp
      · rw [List.flatMap_cons, request_append_map_toR, ha_tor, ih.2.2.1]
        simp only [evalAtomKeys, Option.bind_eq_bind]
        cases a.key.mapM (Expr.eval p env) with
        | none => simp
        | some kf =>
            simp only [Option.bind_some]
            cases AV.ofAligned kf with
            | none => simp
            | some kAV =>
                simp only [Option.bind_some]
                cases evalAtomKeys p env atoms <;> simp
      · intro req hreq
        rw [List.flatMap_cons, lm_request_append] at hreq
        obtain ⟨ra, hra, h1⟩ := bind_some_elim hreq
        obtain ⟨rt, hrt, rfl⟩ := Option.map_eq_some_iff.mp h1
        rw [popeqAligns_append, ih.2.2.2.1 rt hrt]
        cases hfk : a.key.mapM (Expr.eval p env) with
        | none => simp [SetInsAtom.ops, Exec.request, Op.mapM, hfk] at hra
        | some kf =>
            cases hidx : [a.slot].mapM (fun x => x.mapM (Expr.eval p env)) with
            | none => simp [SetInsAtom.ops, Exec.request, Op.mapM, hidx] at hra
            | some sf' =>
                simp [SetInsAtom.ops, Exec.request, Op.mapM, hidx, hfk] at hra
                subst hra; rfl
      · simp [SetInsAtom.ops, LedgerBatchPath.noJumps]

private theorem takeSameSlot_spec (av : AV) :
    ∀ xs : List SetInsAtom,
      (∀ x ∈ (takeSameSlot av xs).1, ∃ a, a ∈ xs ∧ a.key = x ∧ a.slotAV = av) ∧
      (takeSameSlot av xs).2.length ≤ xs.length ∧
      ∃ pref, xs = pref ++ (takeSameSlot av xs).2 ∧
        (∀ a ∈ pref, a.slotAV = av) ∧ (pref.map SetInsAtom.key = (takeSameSlot av xs).1)
  | [] => by simp [takeSameSlot]
  | a :: rest => by
      simp only [takeSameSlot]
      split
      · next heq =>
        obtain ⟨h1, hlen, pref, hsplit, hpref, hmap⟩ := takeSameSlot_spec av rest
        refine ⟨fun x hx => ?_, by show (takeSameSlot av rest).2.length ≤ rest.length + 1; omega,
          a :: pref, congrArg (a :: ·) hsplit, fun b hb => ?_, by simp [hmap]⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨a, by simp, rfl, by simpa using heq⟩
          · obtain ⟨b, hb1, hb2, hb3⟩ := h1 x hx; exact ⟨b, by simp [hb1], hb2, hb3⟩
        · rcases List.mem_cons.mp hb with rfl | hb
          · simpa using heq
          · exact hpref b hb
      · simp

private theorem option_bind_map_some_isSome {α β : Type} (x : Option α) (f : α → β) :
    (x.bind fun a => some (f a)).isSome = x.isSome := by cases x <;> rfl

private theorem emitRunKeys_props (p : Prims) (env : Env) :
    ∀ ks : List (Aligned Expr),
      (Exec.request p env (emitRunKeys ks)).isSome =
        (ks.mapM (fun (k : Aligned Expr) => k.mapM (Expr.eval p env))).isSome ∧
      (∀ act, (ledgerGroups p env act (emitRunKeys ks)).isSome =
        (ks.mapM (fun (k : Aligned Expr) => k.mapM (Expr.eval p env))).isSome) ∧
      ((Exec.request p env (emitRunKeys ks)).bind (List.mapM Op.toR) =
        (ks.mapM (fun (k : Aligned Expr) => (k.mapM (Expr.eval p env)).bind AV.ofAligned)).map emitKeysROps) ∧
      (∀ req, Exec.request p env (emitRunKeys ks) = some req → popeqAligns req = []) ∧
      LedgerBatchPath.noJumps (emitRunKeys ks) = true
  | [] => ⟨rfl, fun _ => rfl, rfl, fun _ h => by cases h; rfl, rfl⟩
  | [k] => by
      obtain ⟨hpk_tor, hpk_is, hpk_g⟩ := push_false_key_req p env k
      obtain ⟨hpn_req, hpn_tor, hpn_gt, hpn_gf, _⟩ := pushNull_ops_spec p env false
      obtain ⟨hins_req, hins_tor, hins_gt, hins_gf, _⟩ := ins_ops_spec p env true 2
      have hk_map : ([k].mapM (fun (x : Aligned Expr) => x.mapM (Expr.eval p env))).isSome = (k.mapM (Expr.eval p env)).isSome := by
        simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind]
        cases k.mapM (Expr.eval p env) <;> simp
      refine ⟨?_, ?_, ?_, ?_, by simp [emitRunKeys, LedgerBatchPath.noJumps]⟩
      · simp only [emitRunKeys]
        rw [show [Op.push false k, Op.pushNull false, Op.ins true 2] =
            [Op.push false k] ++ ([Op.pushNull false] ++ [Op.ins true 2]) by simp]
        rw [request_isSome_append, request_isSome_append, hpk_is, hpn_req, hins_req, hk_map]
        simp
      · intro act
        simp only [emitRunKeys]
        rw [show [Op.push false k, Op.pushNull false, Op.ins true 2] =
            [Op.push false k] ++ ([Op.pushNull false] ++ [Op.ins true 2]) by simp]
        rw [ledgerGroups_append_isSome, ledgerGroups_append_isSome, hpk_g act]
        have hgpn : (ledgerGroups p env act [.pushNull false]).isSome = true := by cases act <;> assumption
        have hgins : (ledgerGroups p env act [.ins true 2]).isSome = true := by cases act <;> assumption
        rw [hgpn, hgins, hk_map]; simp
      · simp only [emitRunKeys]
        rw [show [Op.push false k, Op.pushNull false, Op.ins true 2] =
            [Op.push false k] ++ ([Op.pushNull false] ++ [Op.ins true 2]) by simp]
        rw [request_append_map_toR, hpk_tor]
        simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind]
        cases k.mapM (Expr.eval p env) with
        | none => simp
        | some kf =>
            simp only [Option.bind_some, request_append_map_toR, hpn_tor, hins_tor, Option.bind_some]
            cases AV.ofAligned kf <;> simp [emitKeysROps]
      · intro req hreq
        simp only [emitRunKeys, Exec.request, Op.mapM, Option.bind_eq_bind] at hreq
        obtain ⟨o1, ho1, h1⟩ := bind_some_elim hreq
        simp at h1; subst h1
        obtain ⟨_, _, ho1_eq⟩ := bind_some_elim ho1
        cases ho1_eq; rfl
  | k1 :: k2 :: ks => by
      have ih := emitRunKeys_props p env (k2 :: ks)
      obtain ⟨hpk_tor, hpk_is, hpk_g⟩ := push_false_key_req p env k1
      obtain ⟨hpn_req, hpn_tor, hpn_gt, hpn_gf, _⟩ := pushNull_ops_spec p env false
      obtain ⟨hins_req, hins_tor, hins_gt, hins_gf, _⟩ := ins_ops_spec p env true 1
      have split_eq : emitRunKeys (k1 :: k2 :: ks) =
          ([Op.push false k1] ++ ([Op.pushNull false] ++ [Op.ins true 1])) ++ emitRunKeys (k2 :: ks) := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [split_eq, request_isSome_append, request_isSome_append, request_isSome_append,
          hpk_is, hpn_req, hins_req, ih.1]
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
        cases k1.mapM (Expr.eval p env) with
        | none => simp
        | some _ => simp [option_bind_map_some_isSome]
      · intro act
        rw [split_eq, ledgerGroups_append_isSome, ledgerGroups_append_isSome, ledgerGroups_append_isSome,
          hpk_g act, ih.2.1 act]
        have hgpn : (ledgerGroups p env act [.pushNull false]).isSome = true := by cases act <;> assumption
        have hgins : (ledgerGroups p env act [.ins true 1]).isSome = true := by cases act <;> assumption
        rw [hgpn, hgins]
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
        cases k1.mapM (Expr.eval p env) with
        | none => simp
        | some _ => simp [option_bind_map_some_isSome]
      · rw [split_eq, request_append_map_toR, request_append_map_toR, hpk_tor]
        simp only [List.mapM_cons, Option.bind_eq_bind]
        cases hk1 : k1.mapM (Expr.eval p env) with
        | none => simp
        | some kf1 =>
            simp only [Option.bind_some, request_append_map_toR, hpn_tor, hins_tor, Option.bind_some, ih.2.2.1]
            cases hkav1 : AV.ofAligned kf1 with
            | none => simp
            | some kAV1 =>
                simp only [Option.bind_some]
                cases hfk2 : (k2.mapM (Expr.eval p env)).bind AV.ofAligned with
                | none => simp [List.mapM_cons, hfk2]
                | some kAV2 =>
                    simp only [List.mapM_cons, hfk2, Option.bind_some, Option.pure_def]
                    cases hks : ks.mapM (fun (k : Aligned Expr) => (k.mapM (Expr.eval p env)).bind AV.ofAligned) with
                    | none => simp
                    | some xs =>
                        simp only [Option.bind_some, Option.map_some, emitKeysROps]
                        cases xs <;> rfl
      · intro req hreq
        rw [split_eq, lm_request_append] at hreq
        obtain ⟨ra, hra, h1⟩ := bind_some_elim hreq
        obtain ⟨rt, hrt, rfl⟩ := Option.map_eq_some_iff.mp h1
        rw [popeqAligns_append, ih.2.2.2.1 rt hrt]
        cases hk : k1.mapM (Expr.eval p env) with
        | none => simp [Exec.request, Op.mapM, hk] at hra
        | some kf => simp [Exec.request, Op.mapM, hk] at hra; subst hra; rfl
      · rw [split_eq, noJumps_append, noJumps_append, noJumps_append, ih.2.2.2.2]
        rfl

/-! ## `emitBatched`, `peelSetIns`, `scanOps`, `batchOps`, and final pass soundness -/

private theorem mapM_isSome_iff_forall {α β : Type} (f : α → Option β) :
    ∀ xs : List α, (xs.mapM f).isSome = true ↔ ∀ x ∈ xs, (f x).isSome = true
  | [] => by simp
  | a :: xs => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, List.mem_cons]
      cases ha : f a with
      | none =>
          simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff]
          exact fun h => by have := h a (Or.inl rfl); simp [ha] at this
      | some _ =>
          simp only [Option.bind_some]
          have hbc : ∀ z : Option (List β), ∀ hd : β, (z.bind fun t => some (hd :: t)).isSome = z.isSome :=
            fun z _ => by cases z <;> rfl
          rw [hbc, mapM_isSome_iff_forall f xs]
          constructor
          · intro h x hx
            rcases hx with rfl | hx
            · simp [ha]
            · exact h x hx
          · intro h x hx; exact h x (Or.inr hx)

private theorem insertAfterSameRev_mem (a : SetInsAtom) :
    ∀ acc acc' : List SetInsAtom, insertAfterSameRev a acc = some acc' →
      ∀ x, x ∈ acc' ↔ x = a ∨ x ∈ acc
  | [], _, h => by simp [insertAfterSameRev] at h
  | b :: rest, acc', h => by
      simp only [insertAfterSameRev] at h
      split at h
      · simp at h; subst h; intro x; simp [List.mem_cons]
      · split at h
        · obtain ⟨mid, hm, rfl⟩ := Option.map_eq_some_iff.mp h
          have ih := insertAfterSameRev_mem a rest mid hm
          intro x; simp [List.mem_cons, ih, or_left_comm]
        · simp at h

private theorem groupAtomsRev_mem_iff :
    ∀ acc rest : List SetInsAtom, ∀ x, x ∈ groupAtomsRev acc rest ↔ x ∈ acc ∨ x ∈ rest
  | acc, [], x => by simp [groupAtomsRev]
  | acc, a :: rest, x => by
      simp only [groupAtomsRev]
      cases hins : insertAfterSameRev a acc with
      | none =>
          have ih := groupAtomsRev_mem_iff (a :: acc) rest x
          simp only [Option.getD_none]
          rw [ih, List.mem_cons, List.mem_cons]
          constructor
          · intro hx
            rcases hx with (rfl | hx) | hx
            · right; left; rfl
            · left; exact hx
            · right; right; exact hx
          · intro hx
            rcases hx with hx | rfl | hx
            · left; right; exact hx
            · left; left; rfl
            · right; exact hx
      | some acc' =>
          have ih := groupAtomsRev_mem_iff acc' rest x
          have hm := insertAfterSameRev_mem a acc acc' hins x
          simp only [Option.getD_some]
          rw [ih, hm, List.mem_cons]
          constructor
          · intro hx
            rcases hx with (rfl | hx) | hx
            · right; left; rfl
            · left; exact hx
            · right; right; exact hx
          · intro hx
            rcases hx with hx | rfl | hx
            · left; right; exact hx
            · left; left; rfl
            · right; exact hx

private theorem groupAtoms_mem_iff (xs : List SetInsAtom) (x : SetInsAtom) :
    x ∈ groupAtoms xs ↔ x ∈ xs := by
  simpa [groupAtoms] using groupAtomsRev_mem_iff [] xs x

private theorem evalAtomKeys_sameSlot (p : Prims) (env : Env) (av : AV) :
    ∀ xs : List SetInsAtom, (∀ a ∈ xs, a.slotAV = av) →
      ((xs.mapM fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)).isSome =
        ((xs.map SetInsAtom.key).mapM fun (k : Aligned Expr) => k.mapM (Expr.eval p env)).isSome) ∧
      (evalAtomKeys p env xs =
        ((xs.map SetInsAtom.key).mapM fun (k : Aligned Expr) => (k.mapM (Expr.eval p env)).bind AV.ofAligned).map
          (List.map (av, ·)))
  | [], _ => ⟨rfl, rfl⟩
  | a :: xs, hav => by
      have ha : a.slotAV = av := hav a (by simp)
      have ih := evalAtomKeys_sameSlot p env av xs (fun x hx => hav x (by simp [hx]))
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
        cases a.key.mapM (Expr.eval p env) with
        | none => simp
        | some _ =>
            simp only [Option.bind_some, option_bind_map_some_isSome, ih.1]
      · simp only [List.map_cons, List.mapM_cons, evalAtomKeys, Option.bind_eq_bind, Option.pure_def, ha]
        cases hka : a.key.mapM (Expr.eval p env) with
        | none => simp
        | some kf =>
            simp only [Option.bind_some]
            cases AV.ofAligned kf with
            | none => simp
            | some kAV =>
                simp only [Option.bind_some, ih.2]
                cases (xs.map SetInsAtom.key).mapM fun (k : Aligned Expr) =>
                    (k.mapM (Expr.eval p env)).bind AV.ofAligned <;> simp

private theorem map_atomROps_sameSlot (av : AV) :
    ∀ ks : List AV,
      (ks.map (av, ·)).flatMap (fun pr => atomROps pr.1 pr.2) = ks.flatMap (atomROps av)
  | [] => rfl
  | k :: ks => by simp [map_atomROps_sameSlot av ks]

private theorem emitKeysROps_jclosed : ∀ ks : List AV, jclosed (emitKeysROps ks)
  | [] => trivial
  | [_] => by simp [emitKeysROps, jclosed, ROp.skipMax]
  | _ :: k2 :: ks => by
      simp [emitKeysROps, jclosed, ROp.skipMax]
      exact emitKeysROps_jclosed (k2 :: ks)

private theorem emitBatched_nil : ∀ fuel, emitBatched fuel [] = []
  | 0 => rfl
  | _ + 1 => rfl

private theorem emitBatched_spec (p : Prims) (env : Env) :
    ∀ (fuel : Nat) (atoms : List SetInsAtom),
      atoms.length ≤ fuel → atomsSlotsOk atoms →
      (Exec.request p env (emitBatched fuel atoms)).isSome =
        (atoms.mapM fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)).isSome ∧
      (∀ act, (ledgerGroups p env act (emitBatched fuel atoms)).isSome =
        (atoms.mapM fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)).isSome) ∧
      ((Exec.request p env (emitBatched fuel atoms)).bind (List.mapM Op.toR)).isSome =
        (evalAtomKeys p env atoms).isSome ∧
      (∀ req, Exec.request p env (emitBatched fuel atoms) = some req → popeqAligns req = []) ∧
      LedgerBatchPath.noJumps (emitBatched fuel atoms) = true ∧
      (∀ (H : Hooks) (c0 : Cache) (rd0 : List AV) (e : Entry) (rest : List Entry) (es : List SV)
          (ps : List (AV × AV)) (rops : List ROp),
        e.val = .array es → e.strong = false → c0.get e.key = .full → (atoms = [] → e.key = none) →
        rest.length + 5 ≤ maxStackHeight →
        evalAtomKeys p env atoms = some ps →
        ((Exec.request p env (emitBatched fuel atoms)).bind (List.mapM Op.toR)) = some rops →
        runR H rops ⟨e :: rest, c0, rd0⟩ =
          (runAtomsSV (.array es) ps).map fun v' => ⟨⟨v', false, none⟩ :: rest, c0, rd0⟩)
  | fuel, [], _, _ => by
      rw [emitBatched_nil fuel]
      refine ⟨rfl, fun _ => rfl, rfl, fun _ h => by cases h; rfl, rfl, ?_⟩
      intro H c0 rd0 e rest es ps rops hev hes _ hnil hst hps hrops
      have hke := hnil rfl
      cases e; simp only at hev hes hke
      subst hev; subst hes; subst hke
      cases hrops
      cases ps with
      | nil => simp [runR, runAtomsSV]
      | cons _ _ => simp [evalAtomKeys] at hps
  | 0, _ :: _, hlen, _ => by simp at hlen
  | fuel + 1, a :: rest, hlen, hok => by
      have ha : LedgerBatchPath.isConstKey a.slot = true ∧ constAV a.slot = some a.slotAV := hok a (by simp)
      obtain ⟨_, htk_len, pref, hsplit, hpref, hmap⟩ := takeSameSlot_spec a.slotAV rest
      have hrem_ok : atomsSlotsOk (takeSameSlot a.slotAV rest).2 := by
        intro x hx; apply hok x; rw [List.mem_cons]; right; rw [hsplit]; simp [hx]
      have hrem_len : (takeSameSlot a.slotAV rest).2.length ≤ fuel := by
        simp only [List.length_cons] at hlen; omega
      have ih := emitBatched_spec p env fuel (takeSameSlot a.slotAV rest).2 hrem_len hrem_ok
      obtain ⟨sf, hidx_req, hidx_tor, hidx_gt, hidx_gf, _⟩ := idx_constKey_spec p env ha.2
      have hkprops := emitRunKeys_props p env (a.key :: (takeSameSlot a.slotAV rest).1)
      have hrun_ok : ∀ x ∈ a :: pref, x.slotAV = a.slotAV := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx; rfl; exact hpref x hx
      have hsame := evalAtomKeys_sameSlot p env a.slotAV (a :: pref) hrun_ok
      have hmap_run : (a :: pref).map SetInsAtom.key = a.key :: (takeSameSlot a.slotAV rest).1 := by
        simp [hmap]
      have hsplit_all : a :: rest = (a :: pref) ++ (takeSameSlot a.slotAV rest).2 := by
        rw [List.cons_append]; exact congrArg (a :: ·) hsplit
      have hrun_is : ((a :: pref).mapM fun (x : SetInsAtom) => x.key.mapM (Expr.eval p env)).isSome =
          ((a.key :: (takeSameSlot a.slotAV rest).1).mapM fun (k : Aligned Expr) => k.mapM (Expr.eval p env)).isSome := by
        rw [hsame.1, hmap_run]
      have hrun_eval : evalAtomKeys p env (a :: pref) =
          ((a.key :: (takeSameSlot a.slotAV rest).1).mapM fun (k : Aligned Expr) =>
            (k.mapM (Expr.eval p env)).bind AV.ofAligned).map (List.map (a.slotAV, ·)) := by
        rw [hsame.2, hmap_run]
      have emit_eq : emitBatched (fuel + 1) (a :: rest) =
          ([Op.idx true true [a.slot]] ++ emitRunKeys (a.key :: (takeSameSlot a.slotAV rest).1)) ++
            emitBatched fuel (takeSameSlot a.slotAV rest).2 := rfl
      have hmap_app : ∀ xs ys : List SetInsAtom,
          ((xs ++ ys).mapM fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)).isSome =
            (((xs.mapM fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)).isSome) &&
             ((ys.mapM fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)).isSome)) := by
        intro xs ys
        cases happ_eq : (xs ++ ys).mapM (fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)) with
        | none =>
            by_cases h1x : (xs.mapM fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)).isSome = true <;>
              by_cases h2y : (ys.mapM fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)).isSome = true
            · exfalso
              obtain ⟨r1, hr1⟩ := Option.isSome_iff_exists.mp h1x
              obtain ⟨r2, hr2⟩ := Option.isSome_iff_exists.mp h2y
              have happ : (xs ++ ys).mapM (fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)) = some (r1 ++ r2) := by
                rw [List.mapM_append, hr1, hr2]; rfl
              rw [happ] at happ_eq; cases happ_eq
            · simp [h1x, h2y]
            · simp [h1x, h2y]
            · simp [h1x, h2y]
        | some r =>
            rw [List.mapM_append] at happ_eq
            obtain ⟨r1, hr1, h2'⟩ := bind_some_elim happ_eq
            obtain ⟨r2, hr2, _⟩ := bind_some_elim h2'
            simp [hr1, hr2]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [emit_eq, request_isSome_append, request_isSome_append, hidx_req, hkprops.1, ih.1]
        rw [hsplit_all, hmap_app, hrun_is]
        cases ((a.key :: (takeSameSlot a.slotAV rest).1).mapM fun (k : Aligned Expr) => k.mapM (Expr.eval p env)).isSome <;>
          cases ((takeSameSlot a.slotAV rest).2.mapM fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)).isSome <;> rfl
      · intro act
        rw [emit_eq, ledgerGroups_append_isSome, ledgerGroups_append_isSome, ih.2.1 act]
        have hgidx : (ledgerGroups p env act [.idx true true [a.slot]]).isSome = true := by
          cases act
          · exact hidx_gf
          · exact hidx_gt
        rw [hgidx, hkprops.2.1 act, hsplit_all, hmap_app, hrun_is]
        cases ((a.key :: (takeSameSlot a.slotAV rest).1).mapM fun (k : Aligned Expr) => k.mapM (Expr.eval p env)).isSome <;>
          cases ((takeSameSlot a.slotAV rest).2.mapM fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)).isSome <;> rfl
      · rw [emit_eq, request_append_map_toR, request_append_map_toR, hidx_tor, Option.bind_some,
          hkprops.2.2.1, hsplit_all, evalAtomKeys_append, hrun_eval]
        cases hks : (a.key :: (takeSameSlot a.slotAV rest).1).mapM
            (fun (k : Aligned Expr) => (k.mapM (Expr.eval p env)).bind AV.ofAligned) with
        | none => simp
        | some kAVs =>
            simp only [Option.map_some, Option.bind_some]
            have ih3 := ih.2.2.1
            cases hr1 : (Exec.request p env (emitBatched fuel (takeSameSlot a.slotAV rest).2)).bind (List.mapM Op.toR) <;>
              cases hr2 : evalAtomKeys p env (takeSameSlot a.slotAV rest).2 <;>
              simp [hr1, hr2] at ih3 ⊢
      · intro req hreq
        rw [emit_eq, lm_request_append, lm_request_append] at hreq
        obtain ⟨r12, h12, h3'⟩ := bind_some_elim hreq
        obtain ⟨rt, hrt, rfl⟩ := Option.map_eq_some_iff.mp h3'
        obtain ⟨r1, hr1, h2'⟩ := bind_some_elim h12
        obtain ⟨r2, hr2, rfl⟩ := Option.map_eq_some_iff.mp h2'
        rw [popeqAligns_append, popeqAligns_append, ih.2.2.2.1 rt hrt, hkprops.2.2.2.1 r2 hr2]
        have heq_r1 : r1 = [.idx true true [sf]] := by
          rw [hidx_req] at hr1; exact (Option.some.inj hr1).symm
        subst heq_r1; rfl
      · rw [emit_eq, noJumps_append, noJumps_append, hkprops.2.2.2.2, ih.2.2.2.2.1]
        rfl
      · intro H c0 rd0 e stkRest es ps rops hev he hfull _ hst hps hrops
        rw [hsplit_all, evalAtomKeys_append, hrun_eval] at hps
        obtain ⟨ps1, hps1, hps_tail⟩ := bind_some_elim hps
        obtain ⟨ps2, hps2, hps_eq⟩ := Option.map_eq_some_iff.mp hps_tail
        subst hps_eq
        obtain ⟨kAVs, hkAVs, rfl⟩ := Option.map_eq_some_iff.mp hps1
        cases kAVs with
        | nil =>
            have hk_copy := hkAVs
            rw [List.mapM_cons] at hk_copy
            cases h1 : (a.key.mapM (Expr.eval p env)).bind AV.ofAligned <;>
              cases h2 : (takeSameSlot a.slotAV rest).1.mapM
                (fun (k : Aligned Expr) => (k.mapM (Expr.eval p env)).bind AV.ofAligned) <;>
              simp [h1, h2] at hk_copy
        | cons kAV0 kAVtl =>
            rw [emit_eq, request_append_map_toR, request_append_map_toR, hidx_tor, Option.bind_some,
              hkprops.2.2.1, hkAVs] at hrops
            simp only [Option.map_some, Option.bind_some] at hrops
            obtain ⟨rt, hrt, hrops_eq⟩ := Option.map_eq_some_iff.mp hrops
            subst hrops_eq
            rw [show ([ROp.idx true true [.value a.slotAV]] ++ emitKeysROps (kAV0 :: kAVtl)) ++ rt =
                (ROp.idx true true [.value a.slotAV] :: emitKeysROps (kAV0 :: kAVtl)) ++ rt from rfl]
            rw [runR_append_noJumps_s H _ (ROp.idx true true [.value a.slotAV] :: emitKeysROps (kAV0 :: kAVtl))
              (by simp [jclosed, ROp.skipMax, emitKeysROps_jclosed])]
            rw [runBatchedRun_eq H c0 rd0 e stkRest he hfull hst a.slotAV kAV0 kAVtl]
            rw [← map_atomROps_sameSlot a.slotAV (kAV0 :: kAVtl), List.map_cons,
              runPairsR_eq H (a.slotAV, kAV0) (kAVtl.map (a.slotAV, ·)) c0 rd0 e stkRest he hfull hst,
              ← List.map_cons, hev, runAtomsSV_append (.array es) ((kAV0 :: kAVtl).map (a.slotAV, ·)) ps2]
            cases hrun1 : runAtomsSV (.array es) ((kAV0 :: kAVtl).map (a.slotAV, ·)) with
            | none => simp
            | some v1 =>
                simp only [Option.map_some, Option.bind_some]
                obtain ⟨es1, rfl⟩ := runAtomsSV_array_pres _ es hrun1
                exact ih.2.2.2.2.2 H c0 rd0 ⟨.array es1, false, none⟩ stkRest es1 ps2 rt rfl rfl rfl (fun _ => rfl) hst hps2 hrt

private theorem peelSetIns_spec : ∀ (n : Nat) (ops : List (Op Expr)), ops.length ≤ n →
    ops = (peelSetIns ops).1.flatMap SetInsAtom.ops ++ (peelSetIns ops).2 ∧
    atomsSlotsOk (peelSetIns ops).1
  | 0, [], _ => ⟨rfl, fun _ h => by cases h⟩
  | 0, _ :: _, h => by simp at h
  | n + 1, ops, hlen => by
      unfold peelSetIns
      split
      · next slot key rest =>
        by_cases hc : LedgerBatchPath.isConstKey slot = true
        · simp only [hc, ite_true]
          cases hav : constAV slot with
          | none => exact ⟨rfl, fun _ h => by cases h⟩
          | some av =>
              have ih := peelSetIns_spec n rest (by simp at hlen; omega)
              refine ⟨?_, fun x hx => ?_⟩
              · simp only [List.flatMap_cons, SetInsAtom.ops, List.cons_append, List.nil_append]
                exact congrArg (.idx true true [slot] :: .push false key :: .pushNull false :: .ins true 2 :: ·) ih.1
              · simp only [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact ⟨hc, hav⟩
                · exact ih.2 x hx
        · simp [hc]; exact fun _ h => by cases h
      · exact ⟨rfl, fun _ h => by cases h⟩

private theorem scanOps_spec : ∀ (ops revPre : List (Op Expr)),
    scanOps revPre ops = revPre.reverse ++ ops ∨
    ∃ (pre : List (Op Expr)) (atoms : List SetInsAtom) (after : List (Op Expr)),
      revPre.reverse ++ ops = pre ++ .swap 0 :: atoms.flatMap SetInsAtom.ops ++ after ∧
      scanOps revPre ops = pre ++ .swap 0 :: emitBatched atoms.length (groupAtoms atoms) ++ after ∧
      atomsSlotsOk atoms ∧ mcheck false mboundary (pre.length + 1) pre minit = true ∧ 2 ≤ atoms.length
  | [], revPre => Or.inl (by simp [scanOps])
  | op :: rest, revPre => by
      by_cases hswap0 : op = .swap 0
      · subst hswap0
        simp only [scanOps]
        by_cases hc : (2 ≤ (peelSetIns rest).1.length &&
            mcheck false mboundary (revPre.length + 1) revPre.reverse minit) = true
        · simp only [hc, ite_true]
          by_cases hlt : (emitBatched (groupAtoms (peelSetIns rest).1).length
              (groupAtoms (peelSetIns rest).1)).length < 4 * (peelSetIns rest).1.length
          · simp only [hlt, ite_true]
            right
            have hp := peelSetIns_spec rest.length rest (Nat.le_refl _)
            rw [Bool.and_eq_true] at hc
            refine ⟨revPre.reverse, (peelSetIns rest).1, (peelSetIns rest).2, ?_, ?_, hp.2,
              by simpa [List.length_reverse] using hc.2, of_decide_eq_true hc.1⟩
            · simp only [List.append_assoc, List.cons_append]
              exact congrArg (revPre.reverse ++ .swap 0 :: ·) hp.1
            · rw [groupAtoms_length]
          · simp only [hlt, ite_false]
            have ih := scanOps_spec rest (.swap 0 :: revPre)
            rw [List.reverse_cons, List.append_assoc] at ih; exact ih
        · simp only [hc, Bool.false_eq_true, ite_false]
          have ih := scanOps_spec rest (.swap 0 :: revPre)
          rw [List.reverse_cons, List.append_assoc] at ih; exact ih
      · have hscan : scanOps revPre (op :: rest) = scanOps (op :: revPre) rest := by
          cases op with
          | swap n => cases n with | zero => exact absurd rfl hswap0 | succ _ => rfl
          | _ => rfl
        rw [hscan]
        have ih := scanOps_spec rest (op :: revPre)
        rw [List.reverse_cons, List.append_assoc] at ih; exact ih

private theorem swap0_spec (p : Prims) (env : Env) :
    Exec.request p env [.swap 0] = some [.swap 0] ∧
    (Exec.request p env [.swap 0]).bind (List.mapM Op.toR) = some [.swap 0] ∧
    (ledgerGroups p env true [.swap 0]).isSome = true ∧
    (ledgerGroups p env false [.swap 0]).isSome = true ∧
    popeqAligns [.swap 0] = [] := by
  refine ⟨by simp [Exec.request, Op.mapM, Exec.blank], ?_, ?_, ?_, rfl⟩
  · simp [Exec.request, Op.mapM, Exec.blank, Op.toR]
  all_goals simp [ledgerGroups, Op.encode, Expr.evalList, Expr.eval]

private theorem exec_swap0_eff (H : Hooks) (st eff ctx : Entry) (c0 : Cache) (rd0 : List AV) :
    (ROp.swap 0).exec H ⟨[st, eff, ctx], c0, rd0⟩ = some (⟨[eff, st, ctx], c0, rd0⟩, 0) := by
  simp [ROp.exec, ROp.stackReq]

private theorem batchOps_spec (ops : List (Op Expr)) :
    ((batchOps ops).isEmpty = ops.isEmpty) ∧
    (∀ p env, (Exec.request p env (batchOps ops)).isSome = (Exec.request p env ops).isSome) ∧
    (∀ p env act, (ledgerGroups p env act (batchOps ops)).isSome = (ledgerGroups p env act ops).isSome) ∧
    (∀ p env H q, q.WF →
      ((Exec.request p env (batchOps ops)).bind (ledgerOracle H · q)) =
        ((Exec.request p env ops).bind (ledgerOracle H · q))) := by
  unfold batchOps
  split
  · next hcond =>
    have hnj : LedgerBatchPath.noJumps ops = true := (Bool.and_eq_true ..).mp hcond |>.2
    rcases scanOps_spec ops [] with hsame | ⟨pre, atoms, after, horig, hnew, hok, hm, hlen2⟩
    · exact ⟨by simp [hsame], fun _ _ => by simp [hsame], fun _ _ _ => by simp [hsame],
        fun _ _ _ _ _ => by simp [hsame]⟩
    · simp only [List.reverse_nil, List.nil_append] at horig hnew
      have hnj_orig : LedgerBatchPath.noJumps (pre ++ .swap 0 :: atoms.flatMap SetInsAtom.ops ++ after) = true := by
        rw [← horig]; exact hnj
      simp only [List.append_assoc, noJumps_append, Bool.and_eq_true] at hnj_orig
      have hnj_pre : LedgerBatchPath.noJumps pre = true := hnj_orig.1
      have hemp : (scanOps [] ops).isEmpty = ops.isEmpty := by
        rw [hnew, horig]
        cases pre <;> simp
      have hperm_mapM : ∀ p env,
          (atoms.mapM fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)).isSome =
            ((groupAtoms atoms).mapM fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)).isSome := by
        intro p env
        cases h1 : atoms.mapM (fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)) <;>
          cases h2 : (groupAtoms atoms).mapM (fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env))
        · rfl
        · exfalso
          have hs : (atoms.mapM fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)).isSome = true := by
            rw [mapM_isSome_iff_forall]; intro x hx
            have h2s : ((groupAtoms atoms).mapM fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)).isSome = true := by
              rw [h2]; rfl
            exact (mapM_isSome_iff_forall _ _).mp h2s x ((groupAtoms_mem_iff atoms x).mpr hx)
          rw [h1] at hs; cases hs
        · exfalso
          have hs : ((groupAtoms atoms).mapM fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)).isSome = true := by
            rw [mapM_isSome_iff_forall]; intro x hx
            have h1s : (atoms.mapM fun (a : SetInsAtom) => a.key.mapM (Expr.eval p env)).isSome = true := by
              rw [h1]; rfl
            exact (mapM_isSome_iff_forall _ _).mp h1s x ((groupAtoms_mem_iff atoms x).mp hx)
          rw [h2] at hs; cases hs
        · rfl
      refine ⟨hemp, ?_, ?_, ?_⟩
      · intro p env
        rw [hnew, horig]
        have heq_atoms := (atoms_ops_props p env atoms hok).1
        have heq_batch := (emitBatched_spec p env atoms.length (groupAtoms atoms)
          (Nat.le_of_eq (groupAtoms_length atoms)) (groupAtoms_equiv hok).1).1
        rw [show pre ++ .swap 0 :: emitBatched atoms.length (groupAtoms atoms) ++ after =
            pre ++ ([.swap 0] ++ (emitBatched atoms.length (groupAtoms atoms) ++ after)) by simp [List.append_assoc]]
        rw [show pre ++ .swap 0 :: atoms.flatMap SetInsAtom.ops ++ after =
            pre ++ ([.swap 0] ++ (atoms.flatMap SetInsAtom.ops ++ after)) by simp [List.append_assoc]]
        rw [request_isSome_append, request_isSome_append, request_isSome_append,
          request_isSome_append, request_isSome_append, request_isSome_append]
        rw [heq_atoms, heq_batch, hperm_mapM p env]
      · intro p env act
        rw [hnew, horig]
        have heq_atoms := (atoms_ops_props p env atoms hok).2.1 act
        have heq_batch := (emitBatched_spec p env atoms.length (groupAtoms atoms)
          (Nat.le_of_eq (groupAtoms_length atoms)) (groupAtoms_equiv hok).1).2.1 act
        rw [show pre ++ .swap 0 :: emitBatched atoms.length (groupAtoms atoms) ++ after =
            pre ++ ([.swap 0] ++ (emitBatched atoms.length (groupAtoms atoms) ++ after)) by simp [List.append_assoc]]
        rw [show pre ++ .swap 0 :: atoms.flatMap SetInsAtom.ops ++ after =
            pre ++ ([.swap 0] ++ (atoms.flatMap SetInsAtom.ops ++ after)) by simp [List.append_assoc]]
        rw [ledgerGroups_append_isSome, ledgerGroups_append_isSome, ledgerGroups_append_isSome,
          ledgerGroups_append_isSome, ledgerGroups_append_isSome, ledgerGroups_append_isSome]
        rw [heq_atoms, heq_batch, hperm_mapM p env]
      · intro p env H q hq
        rw [hnew, horig]
        have hbat := emitBatched_spec p env atoms.length (groupAtoms atoms)
          (Nat.le_of_eq (groupAtoms_length atoms)) (groupAtoms_equiv hok).1
        have hatm := atoms_ops_props p env atoms hok
        have heq_atoms_keys := (groupAtoms_equiv hok).2.2 p env
        cases hreq_pre : Exec.request p env pre with
        | none =>
            rw [show pre ++ .swap 0 :: emitBatched atoms.length (groupAtoms atoms) ++ after =
                pre ++ (.swap 0 :: emitBatched atoms.length (groupAtoms atoms) ++ after) by simp [List.append_assoc]]
            rw [show pre ++ .swap 0 :: atoms.flatMap SetInsAtom.ops ++ after =
                pre ++ (.swap 0 :: atoms.flatMap SetInsAtom.ops ++ after) by simp [List.append_assoc]]
            simp [lm_request_append, hreq_pre]
        | some req_pre =>
            cases hreq_after : Exec.request p env after with
            | none =>
                rw [show pre ++ .swap 0 :: emitBatched atoms.length (groupAtoms atoms) ++ after =
                    (pre ++ .swap 0 :: emitBatched atoms.length (groupAtoms atoms)) ++ after from rfl]
                rw [show pre ++ .swap 0 :: atoms.flatMap SetInsAtom.ops ++ after =
                    (pre ++ .swap 0 :: atoms.flatMap SetInsAtom.ops) ++ after from rfl]
                simp only [lm_request_append, hreq_after, Option.map_none]
                cases Exec.request p env (pre ++ .swap 0 :: emitBatched atoms.length (groupAtoms atoms)) <;>
                  cases Exec.request p env (pre ++ .swap 0 :: atoms.flatMap SetInsAtom.ops) <;> simp
            | some req_after =>
                rw [show pre ++ .swap 0 :: emitBatched atoms.length (groupAtoms atoms) ++ after =
                    pre ++ [.swap 0] ++ emitBatched atoms.length (groupAtoms atoms) ++ after by simp [List.append_assoc]]
                rw [show pre ++ .swap 0 :: atoms.flatMap SetInsAtom.ops ++ after =
                    pre ++ [.swap 0] ++ atoms.flatMap SetInsAtom.ops ++ after by simp [List.append_assoc]]
                have hsw := swap0_spec p env
                rw [lm_request_append, lm_request_append, lm_request_append, hreq_pre, hsw.1, hreq_after]
                rw [lm_request_append, lm_request_append, lm_request_append, hreq_pre, hsw.1, hreq_after]
                simp only [Option.bind_some, Option.map_some, ledgerOracle, Option.bind_eq_bind]
                cases hreq_bat : Exec.request p env (emitBatched atoms.length (groupAtoms atoms)) <;>
                  cases hreq_atm : Exec.request p env (atoms.flatMap SetInsAtom.ops)
                · rfl
                · exfalso
                  have h1 := hbat.1; have h2 := hatm.1
                  rw [hreq_bat] at h1; rw [hreq_atm] at h2
                  rw [hperm_mapM p env, ← h1] at h2; cases h2
                · exfalso
                  have h1 := hbat.1; have h2 := hatm.1
                  rw [hreq_bat] at h1; rw [hreq_atm] at h2
                  rw [hperm_mapM p env, ← h1] at h2; cases h2
                · rename_i req_bat req_atm
                  simp only [Option.bind_some, Option.map_some, List.mapM_append, Option.bind_eq_bind]
                  have hpeq_eq : popeqAligns ((req_pre ++ [.swap 0] ++ req_bat) ++ req_after) =
                      popeqAligns ((req_pre ++ [.swap 0] ++ req_atm) ++ req_after) := by
                    rw [popeqAligns_append, popeqAligns_append, popeqAligns_append, popeqAligns_append,
                      popeqAligns_append, popeqAligns_append,
                      hbat.2.2.2.1 req_bat hreq_bat, hatm.2.2.2.1 req_atm hreq_atm]
                  cases ht_pre : req_pre.mapM Op.toR with
                  | none => simp
                  | some r_pre =>
                      simp only [Option.bind_some]
                      have ht_sw : ([Op.swap 0].mapM Op.toR) = some [ROp.swap 0] := by simp [Op.toR]
                      cases ht_after : req_after.mapM Op.toR with
                      | none =>
                          cases req_bat.mapM Op.toR <;> cases req_atm.mapM Op.toR <;>
                            simp [ht_sw, query]
                      | some r_after =>
                          cases hev_bat : evalAtomKeys p env (groupAtoms atoms) <;>
                            cases hev_atm : evalAtomKeys p env atoms
                          · have hbnone : req_bat.mapM Op.toR = none := by
                              have h := hbat.2.2.1
                              rw [hreq_bat, Option.bind_some, hev_bat] at h
                              cases htr : req_bat.mapM Op.toR <;> simp_all
                            have hanone : req_atm.mapM Op.toR = none := by
                              have h := hatm.2.2.1
                              rw [hreq_atm, Option.bind_some, hev_atm] at h
                              cases htr : req_atm.mapM Op.toR <;> simp_all
                            simp [ht_sw, hbnone, hanone]
                          · rw [hev_bat, hev_atm] at heq_atoms_keys; cases heq_atoms_keys.1
                          · rw [hev_bat, hev_atm] at heq_atoms_keys; cases heq_atoms_keys.1
                          · rename_i ps_bat ps_atm
                            have hbsome : (req_bat.mapM Op.toR).isSome = true := by
                              have h := hbat.2.2.1
                              rw [hreq_bat, Option.bind_some, hev_bat] at h
                              exact h
                            obtain ⟨r_bat, hr_bat⟩ := Option.isSome_iff_exists.mp hbsome
                            have hasome : req_atm.mapM Op.toR = some (ps_atm.flatMap fun pr => atomROps pr.1 pr.2) := by
                              have h := hatm.2.2.1
                              rw [hreq_atm, Option.bind_some, hev_atm] at h
                              exact h
                            simp only [ht_sw, hr_bat, hasome, Option.bind_some, Option.pure_def,
                              query, Option.bind_eq_bind]
                            have hms := mcheck_sound (qV q) H (pre.length + 1) pre r_pre minit q.vm hm
                              (request_allEval hreq_pre ht_pre) (minit_ok q hq)
                            have hj_pre : jclosed r_pre := noJumps_rops hnj_pre hreq_pre ht_pre
                            have hj_sw : jclosed [ROp.swap 0] := ⟨by simp [ROp.skipMax], trivial⟩
                            have hj_bat : jclosed r_bat := noJumps_rops hbat.2.2.2.2.1 hreq_bat hr_bat
                            have hj_atm : jclosed (ps_atm.flatMap fun pr => atomROps pr.1 pr.2) :=
                              noJumps_rops hatm.2.2.2.2 hreq_atm hasome
                            simp only [List.append_assoc]
                            rw [runR_append_noJumps_s H _ r_pre hj_pre]
                            rw [runR_append_noJumps_s H _ r_pre hj_pre]
                            cases hsb : runR H r_pre q.vm with
                            | none => simp
                            | some sb =>
                                simp only [Option.bind_some]
                                obtain ⟨tb, hfin, hab⟩ := hms.2.2 sb hsb
                                obtain ⟨stt, efft, ctxt, rfl⟩ : ∃ x y z, tb = [x, y, z] := by
                                  unfold mboundary at hfin; split at hfin
                                  · exact ⟨_, _, _, rfl⟩
                                  · simp at hfin
                                obtain ⟨st, eff, ctx, hstk⟩ : ∃ x y z, sb.stack = [x, y, z] := by
                                  have hl := hab.length
                                  match h : sb.stack, hl with
                                  | [x, y, z], _ => exact ⟨x, y, z, rfl⟩
                                simp only [mboundary, Bool.and_eq_true, beq_iff_eq] at hfin
                                rw [hstk] at hab
                                obtain ⟨⟨⟨⟨⟨⟨_, hev⟩, hes⟩, hefc⟩, _⟩, _⟩, _⟩ := hfin
                                have hdec : decodeEffects eff.val = some eff.val := by
                                  have := hab.2.1.1; rw [hev] at this; exact this
                                obtain ⟨es, hes_arr⟩ := decodeEffects_isArray hdec
                                have heff_s : eff.strong = false := hab.2.1.2.1 false hes
                                have heff_fc : sb.cache.get eff.key = .full := hab.2.1.2.2.1 hefc
                                rw [runR_append_noJumps_s H _ [ROp.swap 0] hj_sw]
                                rw [runR_append_noJumps_s H _ [ROp.swap 0] hj_sw]
                                have hsb_eq : sb = ⟨[st, eff, ctx], sb.cache, sb.reads⟩ := by
                                  cases sb; simp at hstk; subst hstk; rfl
                                rw [hsb_eq, runR_step_noSkip H (ROp.swap 0) [] _ _ (exec_swap0_eff H st eff ctx _ _)
                                  (by simp [maxStackHeight])]
                                simp only [runR, Option.bind_some]
                                simp only [runR_append_noJumps_s H r_after r_bat hj_bat,
                                  runR_append_noJumps_s H r_after _ hj_atm]
                                have hbat_nil : groupAtoms atoms ≠ [] := by
                                  intro hnil; have hl := groupAtoms_length atoms; rw [hnil] at hl; simp at hl; omega
                                have hbat_run := hbat.2.2.2.2.2 H sb.cache sb.reads eff [st, ctx] es ps_bat r_bat
                                  hes_arr heff_s heff_fc (fun h => absurd h hbat_nil)
                                  (by simp [maxStackHeight]) hev_bat (by simp [hreq_bat, hr_bat])
                                have hatm_run : runR H (ps_atm.flatMap fun pr => atomROps pr.1 pr.2)
                                    ⟨eff :: [st, ctx], sb.cache, sb.reads⟩ =
                                    (runAtomsSV (.array es) ps_atm).map fun v' =>
                                      ⟨⟨v', false, none⟩ :: [st, ctx], sb.cache, sb.reads⟩ := by
                                  cases hpa : ps_atm with
                                  | nil =>
                                      have hlen_p := evalAtomKeys_length p env atoms ps_atm hev_atm
                                      rw [hpa] at hlen_p; simp at hlen_p; omega
                                  | cons p1 ptl =>
                                      rw [← hes_arr]
                                      exact runPairsR_eq H p1 ptl sb.cache sb.reads eff [st, ctx]
                                        heff_s heff_fc (by simp [maxStackHeight])
                                have hsv_eq : runAtomsSV (.array es) ps_bat = runAtomsSV (.array es) ps_atm :=
                                  heq_atoms_keys.2 ps_bat ps_atm es hev_bat hev_atm
                                rw [hbat_run, hatm_run, hsv_eq]
                                cases runAtomsSV (.array es) ps_atm with
                                | none => rfl
                                | some v_end =>
                                    simp only [Option.map_some, Option.bind_some]
                                    cases runR H r_after ⟨⟨v_end, false, none⟩ :: [st, ctx], sb.cache, sb.reads⟩ with
                                    | none => rfl
                                    | some s_fin =>
                                        simp only [Option.bind_some]
                                        simp only [List.append_assoc] at hpeq_eq ⊢
                                        rw [hpeq_eq]
  · exact ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

private theorem varsList_emitRunKeys_sub :
    ∀ ks : List (Aligned Expr), ∀ v,
      v ∈ (emitRunKeys ks).flatMap (fun (op : Op Expr) => Expr.varsList (op.blank.encode Expr.const)) →
      ∃ k ∈ ks, v ∈ Expr.varsList (Op.blank (Op.push false k) |>.encode Expr.const)
  | [], _, hv => by simp [emitRunKeys] at hv
  | [k], v, hv => by
      simp only [emitRunKeys, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hv
      rcases hv with hv | hv | hv
      · exact ⟨k, by simp, hv⟩
      · simp [Op.blank, Op.encode, Expr.varsList, Expr.vars] at hv
      · simp [Op.blank, Op.encode, Expr.varsList, Expr.vars] at hv
  | k1 :: k2 :: ks, v, hv => by
      simp only [emitRunKeys, List.flatMap_cons, List.mem_append] at hv
      rcases hv with hv | hv | hv | hv
      · exact ⟨k1, by simp, hv⟩
      · simp [Op.blank, Op.encode, Expr.varsList, Expr.vars] at hv
      · simp [Op.blank, Op.encode, Expr.varsList, Expr.vars] at hv
      · obtain ⟨k, hk1, hk2⟩ := varsList_emitRunKeys_sub (k2 :: ks) v hv
        exact ⟨k, by simp [hk1], hk2⟩

private theorem varsList_idx_constSlot {slot : Aligned Expr} {sAV : AV} (hc : constAV slot = some sAV)
    (v : Var) :
    v ∉ Expr.varsList ((Op.idx true true [slot]).blank.encode Expr.const) := by
  have hspec := idx_constKey_spec
    { transientHash := fun _ => 0, persistentHash := fun _ _ => none, transientCommit := fun _ _ => 0 }
    (fun _ => 0) hc
  have hnil := hspec.choose_spec.2.2.2.2
  intro hv
  have heq : Op.blank (Op.idx true true [slot]) = Op.idx true true [slot] := rfl
  rw [heq, hnil] at hv
  cases hv

private theorem varsList_atom_push {a : SetInsAtom} {v : Var}
    (hv : v ∈ Expr.varsList ((Op.push false a.key).blank.encode Expr.const)) :
    v ∈ (a.ops).flatMap (fun (op : Op Expr) => Expr.varsList (op.blank.encode Expr.const)) := by
  simp only [SetInsAtom.ops, List.flatMap_cons, List.mem_append]
  right; left; exact hv

private theorem varsList_emitBatched_sub :
    ∀ (fuel : Nat) (atoms : List SetInsAtom), atomsSlotsOk atoms →
      ∀ v, v ∈ (emitBatched fuel atoms).flatMap (fun (op : Op Expr) => Expr.varsList (op.blank.encode Expr.const)) →
      ∃ a ∈ atoms, v ∈ (a.ops).flatMap (fun (op : Op Expr) => Expr.varsList (op.blank.encode Expr.const))
  | 0, _, _, _, hv => by simp [emitBatched] at hv
  | _ + 1, [], _, _, hv => by simp [emitBatched] at hv
  | fuel + 1, a :: rest, hok, v, hv => by
      have ha := hok a (by simp)
      obtain ⟨h1, _, pref, hsplit, _, _⟩ := takeSameSlot_spec a.slotAV rest
      have hrem_ok : atomsSlotsOk (takeSameSlot a.slotAV rest).2 := fun x hx => by
        apply hok x; rw [List.mem_cons]; right; rw [hsplit]; simp [hx]
      simp only [emitBatched, List.flatMap_append, List.flatMap_cons, List.mem_append] at hv
      rcases hv with (hv | hv) | hv
      · exact absurd hv (varsList_idx_constSlot ha.2 v)
      · obtain ⟨k, hk1, hk2⟩ := varsList_emitRunKeys_sub _ v hv
        rcases List.mem_cons.mp hk1 with rfl | hk1
        · exact ⟨a, by simp, varsList_atom_push hk2⟩
        · obtain ⟨b, hb1, rfl, _⟩ := h1 k hk1
          exact ⟨b, by simp [hb1], varsList_atom_push hk2⟩
      · obtain ⟨b, hb1, hb2⟩ := varsList_emitBatched_sub fuel (takeSameSlot a.slotAV rest).2 hrem_ok v hv
        refine ⟨b, ?_, hb2⟩
        rw [List.mem_cons]; right; rw [hsplit]; simp [hb1]

private theorem allResults_append : ∀ a b : List (Op Expr),
    allResults (a ++ b) = allResults a ++ allResults b
  | [], _ => rfl
  | op :: a, b => by
      cases op <;> simp [allResults] <;> simp [allResults_append a b]

private theorem allResults_emitRunKeys : ∀ ks : List (Aligned Expr), allResults (emitRunKeys ks) = []
  | [] => rfl
  | [_] => rfl
  | _ :: k2 :: ks => by
      simp only [emitRunKeys, allResults]
      exact allResults_emitRunKeys (k2 :: ks)

private theorem allResults_emitBatched : ∀ fuel atoms, allResults (emitBatched fuel atoms) = []
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | fuel + 1, a :: rest => by
      rw [show emitBatched (fuel + 1) (a :: rest) =
          ([Op.idx true true [a.slot]] ++ emitRunKeys (a.key :: (takeSameSlot a.slotAV rest).1)) ++
            emitBatched fuel (takeSameSlot a.slotAV rest).2 from rfl]
      rw [allResults_append, allResults_append]
      change allResults [Op.idx true true [a.slot]] ++
          allResults (emitRunKeys (a.key :: (takeSameSlot a.slotAV rest).1)) ++
          allResults (emitBatched fuel (takeSameSlot a.slotAV rest).2) = []
      rw [allResults_emitRunKeys]
      exact allResults_emitBatched fuel (takeSameSlot a.slotAV rest).2

private theorem allResults_atoms : ∀ atoms : List SetInsAtom,
    allResults (atoms.flatMap SetInsAtom.ops) = []
  | [] => rfl
  | a :: atoms => by
      rw [List.flatMap_cons, allResults_append]
      simp only [SetInsAtom.ops, allResults]
      exact allResults_atoms atoms

private def SameObs {ω σ : Type} (s₁ s₂ : Exec.State ω σ) : Prop :=
  s₁.env = s₂.env ∧ s₁.priv = s₂.priv ∧ s₁.pub = s₂.pub ∧
    s₁.private_ = s₂.private_ ∧ s₁.ledger = s₂.ledger

private theorem batchStmt_step {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    (st : Stmt) {s₁ s₂ : Exec.State ω LedgerState} (hs : SameObs s₁ s₂) (hwf : s₂.ledger.WF) :
    match Exec.step p (oracles H w) s₁ (batchStmt st), Exec.step p (oracles H w) s₂ st with
    | none, none => True
    | some s₁', some s₂' => SameObs s₁' s₂'
    | _, _ => False := by
  obtain ⟨henv, hpriv, hpub, hprv, hled⟩ := hs
  cases st with
  | bind v _ e =>
      simp only [batchStmt, Exec.step, Option.bind_eq_bind, henv]
      cases he : e.eval p s₂.env <;> simp [SameObs, hpriv, hpub, hprv, hled]
  | assert c _ =>
      simp only [batchStmt, Exec.step, Option.bind_eq_bind, henv]
      cases hc : c.eval p s₂.env with
      | none => simp
      | some v => cases hb : asBool v with
        | none => simp [hb]
        | some b => cases b <;> simp [hb, SameObs, henv, hpriv, hpub, hprv, hled]
  | constrain e r =>
      simp only [batchStmt, Exec.step, Option.bind_eq_bind, henv]
      cases he : e.eval p s₂.env with
      | none => simp
      | some v => by_cases hr : r.holds v <;> simp [hr, SameObs, henv, hpriv, hpub, hprv, hled]
  | witness g name args outs _ =>
      simp only [batchStmt, Exec.step, Option.bind_eq_bind, henv, hprv, hled, oracles]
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
                    | some res => cases hre : res.1.isEmpty <;> simp_all [SameObs]
              · simp [hg, SameObs, henv, hpriv, hpub, hprv, hled]
          | false =>
              simp only [Bool.false_eq_true, ite_false]
              cases hb : asBool gv with
              | none => simp [hb]
              | some b =>
                  cases b with
                  | false =>
                      cases hass : assign s₂.env outs (outs.map fun _ => 0) with
                      | none => simp [hb]
                      | some _ => simp [hb, SameObs, hpriv, hpub]
                  | true =>
                      cases ha : Expr.evalList p s₂.env args with
                      | none => simp [hb]
                      | some avs =>
                          cases hw : w name avs s₂.private_ s₂.ledger with
                          | none => simp [hb, hw]
                          | some res =>
                              cases hass : assign s₂.env outs res.1 with
                              | none => simp [hb, hw, hass]
                              | some _ => simp [hb, hw, hass, SameObs, hpriv, hpub]
  | ledger g rs ops =>
      have hbs := batchOps_spec ops
      simp only [batchStmt, Exec.step, Option.bind_eq_bind, henv, hled, hbs.1]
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
                          simp only [Option.bind_some]
                          have hl := hbs.2.2.1 p env' false
                          cases h1 : ledgerGroups p env' false (batchOps ops) <;>
                            cases h2 : ledgerGroups p env' false ops <;>
                            simp_all [SameObs]
                  | true =>
                      simp only [hb, Option.bind_some, ite_true, oracles]
                      have hor := hbs.2.2.2 p s₂.env H s₂.ledger hwf
                      simp only [← Option.bind_assoc, hor]
                      cases ho : (Exec.request p s₂.env ops).bind (ledgerOracle H · s₂.ledger) with
                      | none => simp
                      | some res =>
                          simp only [Option.bind_some]
                          cases hass : assign s₂.env (rs.map fun v => (v, none)) res.1 with
                          | none => simp
                          | some env' =>
                              simp only [Option.bind_some]
                              have hl := hbs.2.2.1 p env' true
                              cases h1 : ledgerGroups p env' true (batchOps ops) <;>
                                cases h2 : ledgerGroups p env' true ops <;>
                                simp_all [SameObs]

private theorem batchStmts_steps {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    (hw : WitnessesOK w) :
    ∀ (l : List Stmt) {s₁ s₂ : Exec.State ω LedgerState}, SameObs s₁ s₂ → s₂.ledger.WF →
      match Exec.steps p (oracles H w) (l.map batchStmt) s₁, Exec.steps p (oracles H w) l s₂ with
      | none, none => True
      | some s₁', some s₂' => SameObs s₁' s₂'
      | _, _ => False
  | [], _, _, hs, _ => hs
  | st :: ss, s₁, s₂, hs, hwf => by
      simp only [List.map_cons, Exec.steps, Option.bind_eq_bind]
      have h1 := batchStmt_step H p w st hs hwf
      cases hB : Exec.step p (oracles H w) s₁ (batchStmt st) <;>
        cases hO : Exec.step p (oracles H w) s₂ st <;> rw [hB, hO] at h1
      · simp [Option.bind_none]
      · cases h1
      · cases h1
      · exact batchStmts_steps H p w hw ss h1 (LedgerSink.step_preserves_wf H p w hw hO hwf)

private theorem batchStmt_ledgerProblem {s : Stmt} (h : s.ledgerProblem = none) :
    (batchStmt s).ledgerProblem = none := by
  cases s with
  | bind _ _ _ | assert _ _ | constrain _ _ | witness _ _ _ _ _ => exact h
  | ledger g rs ops =>
      by_cases hcond : (decide (ops.length ≤ 10000) && LedgerBatchPath.noJumps ops) = true
      · simp only [batchStmt, batchOps, hcond, ite_true]
        rcases scanOps_spec ops [] with hsame | ⟨pre, atoms, after, horig, hnew, hok, _⟩
        · simp only [hsame, List.reverse_nil, List.nil_append]; exact h
        · simp only [List.reverse_nil, List.nil_append] at horig hnew
          rw [hnew]
          rw [horig] at h
          have hall : allResults (pre ++ .swap 0 :: emitBatched atoms.length (groupAtoms atoms) ++ after) =
              allResults (pre ++ .swap 0 :: atoms.flatMap SetInsAtom.ops ++ after) := by
            simp only [allResults_append]
            rw [show .swap 0 :: emitBatched atoms.length (groupAtoms atoms) =
                [.swap 0] ++ emitBatched atoms.length (groupAtoms atoms) from rfl]
            rw [show .swap 0 :: atoms.flatMap SetInsAtom.ops =
                [.swap 0] ++ atoms.flatMap SetInsAtom.ops from rfl]
            rw [allResults_append, allResults_append, allResults_emitBatched, allResults_atoms]
          have hsub : ∀ v, v ∈ (pre ++ .swap 0 :: emitBatched atoms.length (groupAtoms atoms) ++ after).flatMap
                (fun (op : Op Expr) => Expr.varsList (op.blank.encode Expr.const)) →
              v ∈ (pre ++ .swap 0 :: atoms.flatMap SetInsAtom.ops ++ after).flatMap
                (fun (op : Op Expr) => Expr.varsList (op.blank.encode Expr.const)) := by
            intro v hv
            simp only [List.flatMap_append, List.flatMap_cons, List.mem_append] at hv ⊢
            rcases hv with (hv | hv | hv) | hv
            · left; left; exact hv
            · left; right; left; exact hv
            · left; right; right
              obtain ⟨b, hb1, hb2⟩ := varsList_emitBatched_sub atoms.length (groupAtoms atoms)
                (groupAtoms_equiv hok).1 v hv
              obtain ⟨op, hop1, hop2⟩ := List.mem_flatMap.mp hb2
              have hb_in : b ∈ atoms := (groupAtoms_mem_iff atoms b).mp hb1
              exact List.mem_flatMap.mpr ⟨op, List.mem_flatMap.mpr ⟨b, hb_in, hop1⟩, hop2⟩
            · right; exact hv
          simp only [Stmt.ledgerProblem, ledgerProblem, hall] at h ⊢
          by_cases ha : (!(allResults (pre ++ .swap 0 :: atoms.flatMap SetInsAtom.ops ++ after) == rs.map Expr.var)) = true
          · rw [ha] at h; simp at h
          · simp only [ha, Bool.false_eq_true, ite_false] at h ⊢
            by_cases hn : (!decide rs.Nodup) = true
            · simp [hn] at h
            · simp only [hn, Bool.false_eq_true, ite_false] at h ⊢
              cases hf : List.find? rs.contains ((pre ++ .swap 0 :: emitBatched atoms.length (groupAtoms atoms) ++ after).flatMap
                  fun op => Expr.varsList (op.blank.encode Expr.const)) with
              | none => rfl
              | some w =>
                  exfalso
                  have hmem := List.mem_of_find?_eq_some hf
                  have hw := List.find?_some hf
                  have hsubw := hsub w hmem
                  cases hf0 : List.find? rs.contains ((pre ++ .swap 0 :: atoms.flatMap SetInsAtom.ops ++ after).flatMap
                      fun op => Expr.varsList (op.blank.encode Expr.const)) with
                  | none =>
                      have hno := List.find?_eq_none.mp hf0 w hsubw
                      exact absurd hw hno
                  | some _ => rw [hf0] at h; cases h
      · simp only [batchStmt, batchOps, hcond, Bool.false_eq_true, ite_false]
        exact h

end LedgerEffectsBatch

/-- `Circuit.ledgerEffectsBatch` is sound against the modelled ledger (`Pass.SoundLedger`). -/
theorem Circuit.ledgerEffectsBatch_soundLedger : Pass.SoundLedger Circuit.ledgerEffectsBatch := by
  refine ⟨fun H p w hw c inputs private_ σ hσ => ?_⟩
  simp only [Exec.run, Circuit.ledgerEffectsBatch, List.toList_toArray, Option.bind_eq_bind]
  cases bindInputs (fun _ => 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      have hs := LedgerEffectsBatch.batchStmts_steps H p w hw c.body.toList
        (s₁ := ⟨env0, [], [], [], private_, σ⟩) (s₂ := ⟨env0, [], [], [], private_, σ⟩)
        ⟨rfl, rfl, rfl, rfl, rfl⟩ hσ
      cases h1 : Exec.steps p (oracles H w) (c.body.toList.map LedgerEffectsBatch.batchStmt)
          ⟨env0, [], [], [], private_, σ⟩ with
      | none =>
          cases h2 : Exec.steps p (oracles H w) c.body.toList ⟨env0, [], [], [], private_, σ⟩ with
          | none => rfl
          | some _ => rw [h1, h2] at hs; cases hs
      | some r1 =>
          cases h2 : Exec.steps p (oracles H w) c.body.toList ⟨env0, [], [], [], private_, σ⟩ with
          | none => rw [h1, h2] at hs; cases hs
          | some r2 =>
              rw [h1, h2] at hs
              obtain ⟨henv, hpriv, _, hprv, hled⟩ := hs
              simp only [Option.bind_some, henv]
              cases ho : Expr.evalList p r2.env c.outputs with
              | none => simp
              | some _ => simp [Exec.Result.ledgerObservable, hpriv, hprv, hled]

/-- `Circuit.ledgerEffectsBatch` keeps ledger statements well formed (`Pass.KeepsLedger`). -/
theorem Circuit.ledgerEffectsBatch_checkLedger : Pass.KeepsLedger Circuit.ledgerEffectsBatch := fun c h => by
  simp only [Circuit.checkLedger, Circuit.ledgerEffectsBatch, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  intro s hs
  obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
  exact LedgerEffectsBatch.batchStmt_ledgerProblem (h s0 hs0)

end Damp.IR
