/-
Soundness and ledger well-formedness of `Circuit.ledgerDupRead`
(`Damp/Optimize/LedgerDupRead.lean`, `Pass.SoundLedger` and `Pass.KeepsLedger`).
-/
import Damp.Optimize.LedgerDupRead
import Damp.Proofs.Optimize.LedgerMerge
import Damp.Proofs.Optimize.LedgerCompMerge
import Damp.Proofs.Optimize.LedgerSound
import Damp.Proofs.Ledger.OptMerge

namespace Damp.IR
open Damp.Zkir (Prims Group AlignAtom)
open Damp.Impact Damp.Exec Damp.Ledger

namespace LedgerDupRead

/-! ## Cache idempotency and `idxWalk` replay -/

private theorem assocSet_self' {κ ν : Type} [DecidableEq κ] (k : κ) (v : ν) :
    ∀ m : List (κ × ν), assocGet k m = some v → assocSet k v m = m
  | [], h => by simp [assocGet] at h
  | (k', v') :: xs, h => by
      simp only [assocGet] at h
      by_cases hk : k' = k
      · subst hk
        simp only [ite_true, Option.some.injEq] at h
        subst h
        simp [assocSet]
      · simp only [hk, ite_false] at h
        simp [assocSet, hk, assocSet_self' k v xs h]

private theorem list_set_self' {α : Type} :
    ∀ (l : List α) (n : Nat) (x : α), l[n]? = some x → l.set n x = l
  | [], _, _, h => by simp at h
  | _ :: xs, 0, x, h => by simp at h; subst h; rfl
  | y :: xs, n + 1, x, h => by
      simp only [List.getElem?_cons_succ] at h
      simp [List.set_cons_succ, list_set_self' xs n x h]

private theorem ctree_visit_of_contains : ∀ (t : CTree) (p : List AV),
    t.contains p = true → t.visit p = (t, true)
  | .full, p, _ => by cases p <;> rfl
  | .part _, [], _ => rfl
  | .part cs, k :: ks, h => by
      simp only [CTree.contains] at h
      cases hk : assocGet k cs with
      | none => simp [hk] at h
      | some c =>
          simp only [hk] at h
          have hv := ctree_visit_of_contains c ks h
          simp only [CTree.visit, hk, hv, assocSet_self' k c cs hk]

private theorem cache_visit_of_contains (c : Cache) (k : CKey) (h : c.contains k = true) :
    c.visit k = (c, true) := by
  cases k with
  | none => rfl
  | some np =>
      obtain ⟨n, p⟩ := np
      simp only [Cache.contains] at h
      cases hn : c[n]? with
      | none => simp [hn] at h
      | some t =>
          simp only [hn] at h
          have hv := ctree_visit_of_contains t p h
          simp only [Cache.visit, hn, hv, list_set_self' c n t hn]

private theorem cache_visit_length (c : Cache) (k : CKey) : (c.visit k).1.length = c.length := by
  cases k with
  | none => rfl
  | some np =>
      cases hn : c[np.1]? with
      | none => simp [Cache.visit, hn]
      | some t => simp [Cache.visit, hn]

private theorem cache_visit_replay {c₀ c₁ c₂ : Cache} {k : CKey} {hit₁ : Bool}
    (hle12 : CacheLe c₁ c₂) (hlen12 : c₂.length = c₁.length)
    (hv : c₀.visit k = (c₁, hit₁)) :
    (c₂.visit k).1 = c₂ ∧ (hit₁ = true → c₂.visit k = (c₂, true)) := by
  have hlen01 : c₁.length = c₀.length := by
    have := cache_visit_length c₀ k; rw [hv] at this; exact this
  cases k with
  | none =>
      simp only [Cache.visit] at hv ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
      simp
  | some np =>
      obtain ⟨n, p⟩ := np
      by_cases hlt : n < c₀.length
      · have hc1 : c₁.contains (some (n, p)) = true := by
          cases hn0 : c₀[n]? with
          | none => exact absurd (List.getElem?_eq_none_iff.mp hn0) (Nat.not_le_of_lt hlt)
          | some t0 =>
              simp only [Cache.visit, hn0] at hv
              obtain ⟨rfl, _⟩ := Prod.mk.inj hv
              simp only [Cache.contains]
              rw [list_set_getElem? c₀ n n (t0.visit p).fst]
              simp [hlt, CTree.visit_contains_self]
        have hc2 : c₂.contains (some (n, p)) = true := hle12.2.1 _ hc1
        have hv2 := cache_visit_of_contains c₂ (some (n, p)) hc2
        rw [hv2]; exact ⟨rfl, fun _ => rfl⟩
      · have hn0 : c₀[n]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
        have hn2 : c₂[n]? = none := List.getElem?_eq_none (by omega)
        simp only [Cache.visit, hn0] at hv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
        simp [Cache.visit, hn2]

private theorem idxOne_replay {c₀ c₁ c₂ : Cache} {curr next : Entry} {kv : AV} {cached : Bool}
    (hle12 : CacheLe c₁ c₂) (hlen12 : c₂.length = c₁.length)
    (h1 : idxOne c₀ curr kv cached = some (c₁, next)) :
    CacheLe c₀ c₁ ∧ c₁.length = c₀.length ∧ idxOne c₂ curr kv cached = some (c₂, next) := by
  unfold idxOne at h1 ⊢
  cases hv0 : c₀.visit (curr.key.push kv) with
  | mk c' hit =>
      simp only [hv0] at h1
      by_cases hfail : (cached && !hit) = true
      · simp [hfail] at h1
      · simp only [hfail, Bool.false_eq_true, ite_false] at h1
        have hle0' : CacheLe c₀ c' := by
          have := Cache.visit_le c₀ (curr.key.push kv); rw [hv0] at this; exact this
        have hlen0' : c'.length = c₀.length := by
          have := cache_visit_length c₀ (curr.key.push kv); rw [hv0] at this; exact this
        cases hcurr : curr.val with
        | null | cell _ => simp [hcurr] at h1
        | array es =>
            simp only [hcurr, Option.bind_eq_bind] at h1 ⊢
            cases hi : kv.toU8 with
            | none => simp [hi] at h1
            | some i =>
                cases hget : es[i]? with
                | none => simp [hi, hget] at h1
                | some ch =>
                    simp only [hi, hget, Option.bind_some, Option.pure_def, Option.some.injEq] at h1
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
                    have hvr := cache_visit_replay hle12 hlen12 hv0
                    refine ⟨hle0', hlen0', ?_⟩
                    by_cases hc : cached = true
                    · subst hc; have hhit : hit = true := by simp at hfail; exact hfail
                      simp [hvr.2 hhit, hget]
                    · have hc' : cached = false := Bool.eq_false_iff.mpr hc; subst hc'
                      cases hv2 : c₂.visit (curr.key.push kv) with
                      | mk c2' hit2 =>
                          have hc2eq : c2' = c₂ := by have := hvr.1; rw [hv2] at this; exact this
                          subst hc2eq; simp [hget]
        | map m =>
            simp only [hcurr, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.some.injEq] at h1 ⊢
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
            have hvr := cache_visit_replay hle12 hlen12 hv0
            refine ⟨hle0', hlen0', ?_⟩
            by_cases hc : cached = true
            · subst hc; have hhit : hit = true := by simp at hfail; exact hfail
              simp [hvr.2 hhit]
            · have hc' : cached = false := Bool.eq_false_iff.mpr hc; subst hc'
              cases hv2 : c₂.visit (curr.key.push kv) with
              | mk c2' hit2 =>
                  have hc2eq : c2' = c₂ := by have := hvr.1; rw [hv2] at this; exact this
                  subst hc2eq; rfl
        | bmt h leaves =>
            simp only [hcurr, Option.bind_eq_bind] at h1 ⊢
            cases hi : kv.toU64 with
            | none => simp [hi] at h1
            | some i =>
                by_cases hbd : h < 64 ∧ 2 ^ h ≤ i
                · simp [hi, hbd] at h1
                · simp only [hi, hbd, ite_false, Option.bind_some, Option.pure_def,
                    Option.some.injEq] at h1 ⊢
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
                  have hvr := cache_visit_replay hle12 hlen12 hv0
                  refine ⟨hle0', hlen0', ?_⟩
                  by_cases hc : cached = true
                  · subst hc; have hhit : hit = true := by simp at hfail; exact hfail
                    simp [hvr.2 hhit]
                  · have hc' : cached = false := Bool.eq_false_iff.mpr hc; subst hc'
                    cases hv2 : c₂.visit (curr.key.push kv) with
                    | mk c2' hit2 =>
                        have hc2eq : c2' = c₂ := by have := hvr.1; rw [hv2] at this; exact this
                        subst hc2eq; rfl

private theorem idxWalk_false_replay (cached : Bool) :
    ∀ (refined stk : List Entry) (c₀ : Cache) (r₀ : List AV) (curr : Entry) (sFin : VmState),
      idxWalk cached false refined { stack := stk, cache := c₀, reads := r₀, ckpts := lg } curr = some sFin →
      ∃ eFin : Entry,
        sFin.stack = eFin :: stk ∧
        sFin.reads = r₀ ∧
        CacheLe c₀ sFin.cache ∧
        sFin.cache.length = c₀.length ∧
        ∀ (stk2 : List Entry) (c₂ : Cache) (r₂ : List AV),
          CacheLe sFin.cache c₂ → c₂.length = sFin.cache.length →
          idxWalk cached false refined { stack := stk2, cache := c₂, reads := r₂, ckpts := lg } curr =
            some { stack := eFin :: stk2, cache := c₂, reads := r₂, ckpts := lg }
  | [], stk, c₀, r₀, curr, sFin, h => by
      simp only [idxWalk, Option.some.injEq] at h
      subst h
      exact ⟨curr, rfl, rfl, CacheLe.refl _, rfl, fun _ _ _ _ _ => rfl⟩
  | keyE :: rest, stk, c₀, r₀, curr, sFin, h => by
      simp only [idxWalk, Option.bind_eq_bind, Bool.false_eq_true, ite_false] at h
      cases hcell : keyE.val.asCell with
      | none => simp [hcell] at h
      | some kv =>
          simp only [hcell, Option.bind_some] at h
          cases h1 : idxOne c₀ curr kv cached with
          | none => simp [h1] at h
          | some p =>
              obtain ⟨c₁, next⟩ := p
              simp only [h1, Option.bind_some] at h
              obtain ⟨eFin, hstk, hrds, hle1, hlen1, hrep⟩ :=
                idxWalk_false_replay cached rest stk c₁ r₀ next sFin h
              have ⟨hle01, hlen01, _⟩ := idxOne_replay hle1 hlen1 h1
              refine ⟨eFin, hstk, hrds, CacheLe.trans hle01 hle1, hlen1.trans hlen01, ?_⟩
              intro stk2 c₂ r₂ hle2 hlen2
              have hle12 := CacheLe.trans hle1 hle2
              have hlen12 : c₂.length = c₁.length := hlen2.trans hlen1
              have ⟨_, _, h12⟩ := idxOne_replay hle12 hlen12 h1
              simp only [idxWalk, Option.bind_eq_bind, Bool.false_eq_true, ite_false,
                hcell, Option.bind_some, h12]
              exact hrep stk2 c₂ r₂ hle2 hlen2

private theorem filter_key_value_stack (kvs : List AV) (f : Key → Bool) (hf : ∀ v, f (.value v) = false) :
    (kvs.map Key.value).filter f = [] := by
  induction kvs with | nil => rfl | cons v vs ih => simp [hf v, ih]

private theorem foldl_key_value (kvs : List AV) (init : List Entry × List Entry)
    (g : List Entry × List Entry → Key → List Entry × List Entry)
    (hg : ∀ acc v, g acc (.value v) = (acc.1 ++ [{ val := .cell v, strong := false, key := none }], acc.2)) :
    ((kvs.map Key.value).foldl g init).1 = init.1 ++ kvs.map (fun v => { val := .cell v, strong := false, key := none }) := by
  induction kvs generalizing init with
  | nil => simp
  | cons v vs ih => simp [List.foldl_cons, hg, ih, List.append_assoc]

/-! ## Single-step top-of-stack execution lemmas -/

private theorem exec_pop2_push1 (fn : Option SV) (topTail base : List Entry)
    (c₀ : Cache) (r₀ : List AV) :
    ∀ (s' : VmState) (skip : Nat),
      (fn.map fun v => (({ stack := topTail ++ base, cache := c₀, reads := r₀, ckpts := lg } : VmState).pushNew v, 0)) =
        some (s', skip) →
      skip = 0 ∧
      ∃ (top' : List Entry),
        s'.stack = top' ++ base ∧
        top'.length = topTail.length + 1 ∧
        s'.reads = r₀ ∧
        CacheLe c₀ s'.cache ∧
        s'.cache.length = c₀.length ∧
        ∀ (c₂ : Cache) (r₂ : List AV),
          CacheLe s'.cache c₂ → c₂.length = s'.cache.length →
          (fn.map fun v => (({ stack := topTail ++ base, cache := c₂, reads := r₂, ckpts := lg } : VmState).pushNew v, 0)) =
            some ({ stack := top' ++ base, cache := c₂, reads := r₂, ckpts := lg }, 0) := by
  intro s' skip hex
  cases fn with
  | none => cases hex
  | some v =>
      simp only [Option.map_some, VmState.pushNew, VmState.push, Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex
      exact ⟨rfl, { val := v, strong := true, key := none } :: topTail, rfl, by simp, rfl,
        CacheLe.refl c₀, rfl, fun _ _ _ _ => rfl⟩

private theorem exec_pop1_push1 {fn : Option SV} {topTail base : List Entry}
    {c₀ : Cache} {r₀ : List AV} :
    ∀ (s' : VmState) (skip : Nat),
      (fn.map fun v => (({ stack := topTail ++ base, cache := c₀, reads := r₀, ckpts := lg } : VmState).pushNew v, 0)) =
        some (s', skip) →
      skip = 0 ∧
      ∃ (top' : List Entry),
        s'.stack = top' ++ base ∧
        top'.length = topTail.length + 1 ∧
        s'.reads = r₀ ∧
        CacheLe c₀ s'.cache ∧
        s'.cache.length = c₀.length ∧
        ∀ (c₂ : Cache) (r₂ : List AV),
          CacheLe s'.cache c₂ → c₂.length = s'.cache.length →
          (fn.map fun v => (({ stack := topTail ++ base, cache := c₂, reads := r₂, ckpts := lg } : VmState).pushNew v, 0)) =
            some ({ stack := top' ++ base, cache := c₂, reads := r₂, ckpts := lg }, 0) :=
  exec_pop2_push1 fn topTail base c₀ r₀

private theorem pureOp_props {op : Op Expr} {req : Nat} {delta : Int}
    (hp : pureOpEffect op = some (req, delta)) :
    opSkip op = 0 ∧
    (∀ (p : Prims) (env : Env) (op' : Op Fr) (r : ROp),
      op.mapM (Expr.eval p env) = some op' →
      Op.toR (Exec.blank op') = some r →
      r.skipMax = 0 ∧
      ∀ (H : Hooks) (top base : List Entry) (c₀ : Cache) (r₀ : List AV),
        req ≤ top.length → (0 : Int) ≤ (top.length : Int) + delta →
        ∀ (s' : VmState) (skip : Nat),
          r.exec H { stack := top ++ base, cache := c₀, reads := r₀, ckpts := lg } = some (s', skip) →
          skip = 0 ∧
          ∃ (top' : List Entry),
            s'.stack = top' ++ base ∧
            top'.length = ((top.length : Int) + delta).toNat ∧
            s'.reads = r₀ ∧
            CacheLe c₀ s'.cache ∧
            s'.cache.length = c₀.length ∧
            ∀ (c₂ : Cache) (r₂ : List AV),
              CacheLe s'.cache c₂ → c₂.length = s'.cache.length →
              r.exec H { stack := top ++ base, cache := c₂, reads := r₂, ckpts := lg } =
                some ({ stack := top' ++ base, cache := c₂, reads := r₂, ckpts := lg }, 0)) := by
  cases op with
  | dup n =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
      simp only [Exec.blank, Op.toR, Option.some.injEq] at hr; subst hr
      refine ⟨rfl, fun H top base c₀ r₀ hreq _ s' skip hex => ?_⟩
      have hget : (top ++ base)[n]? = top[n]? := List.getElem?_append_left hreq
      have ⟨e, he⟩ : ∃ e, top[n]? = some e := ⟨top[n], List.getElem?_eq_getElem hreq⟩
      simp only [ROp.exec, ROp.stackReq, List.length_append,
        show ¬ (top.length + base.length < n + 1) by omega, ite_false, Option.bind_eq_bind,
        hget, he, Option.bind_some, VmState.push, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex
      refine ⟨rfl, e :: top, rfl, by simp only [List.length_cons]; omega, rfl, CacheLe.refl c₀, rfl, fun c₂ r₂ _ _ => ?_⟩
      simp [ROp.exec, ROp.stackReq, show ¬ (top.length + base.length < n + 1) by omega, hget, he, VmState.push]
  | swap n =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
      simp only [Exec.blank, Op.toR, Option.some.injEq] at hr; subst hr
      refine ⟨rfl, fun H top base c₀ r₀ hreq _ s' skip hex => ?_⟩
      have hg0 : (top ++ base)[0]? = top[0]? := List.getElem?_append_left (by omega)
      have hgn : (top ++ base)[n + 1]? = top[n + 1]? := List.getElem?_append_left (by omega)
      have ⟨e0, he0⟩ : ∃ e0, top[0]? = some e0 := ⟨top[0]'(by omega), List.getElem?_eq_getElem (by omega)⟩
      have ⟨en, hen⟩ : ∃ en, top[n + 1]? = some en := ⟨top[n + 1]'(by omega), List.getElem?_eq_getElem (by omega)⟩
      have hset : ((top ++ base).set 0 en).set (n + 1) e0 = ((top.set 0 en).set (n + 1) e0) ++ base := by
        rw [List.set_append_left _ _ (by omega), List.set_append_left _ _ (by simp; omega)]
      simp only [ROp.exec, ROp.stackReq, List.length_append,
        show ¬ (top.length + base.length < n + 2) by omega, ite_false, Option.bind_eq_bind,
        hg0, he0, hgn, hen, Option.bind_some, Option.pure_def, hset, Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex
      refine ⟨rfl, (top.set 0 en).set (n + 1) e0, rfl, by simp, rfl, CacheLe.refl c₀, rfl,
        fun c₂ r₂ _ _ => ?_⟩
      simp [ROp.exec, ROp.stackReq, show ¬ (top.length + base.length < n + 2) by omega, hg0, he0, hgn, hen, hset]
  | idx cached pp path =>
      cases pp
      · simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        refine ⟨rfl, fun p env op' r hm hr => ?_⟩
        simp only [Op.mapM, Option.bind_eq_bind] at hm
        cases hpm : path.mapM (Aligned.mapM (Expr.eval p env)) with
        | none => simp [hpm] at hm
        | some p' =>
            simp only [hpm, Option.pure_def, Option.bind_some, Option.some.injEq] at hm; subst hm
            simp only [Exec.blank, Op.toR, Option.bind_eq_bind] at hr
            cases hav : p'.mapM AV.ofAligned with
            | none => simp [hav] at hr
            | some kvs =>
                simp only [hav, Option.pure_def, Option.bind_some, Option.some.injEq] at hr; subst hr
                refine ⟨rfl, fun H top base c₀ r₀ hreq _ s' skip hex => ?_⟩
                rcases top with _ | ⟨curr, topTail⟩
                · simp at hreq
                · have hfilt : ∀ (f : Key → Bool), (∀ v, f (.value v) = false) → (kvs.map Key.value).filter f = [] :=
                    filter_key_value_stack kvs
                  have hfold : ∀ (g : List Entry × List Entry → Key → List Entry × List Entry),
                      (∀ acc v, g acc (.value v) = (acc.1 ++ [{ val := .cell v, strong := false, key := none }], acc.2)) →
                      ((kvs.map Key.value).foldl g ([], [])).1 = kvs.map (fun v => { val := .cell v, strong := false, key := none }) :=
                    fun g hg => by simpa using foldl_key_value kvs ([], []) g hg
                  simp only [ROp.exec, ROp.stackReq, List.cons_append, List.length_cons, List.length_append] at hex
                  rw [hfilt _ (fun _ => rfl)] at hex
                  simp only [List.length_nil, Nat.zero_add,
                    show ¬ (topTail.length + base.length + 1 < 1) by omega, ite_false,
                    List.drop_zero, List.take_zero, VmState.pop, Option.bind_eq_bind] at hex
                  rw [hfold _ (fun _ _ => rfl)] at hex
                  change (Option.bind (idxWalk cached false (kvs.map fun v => { val := .cell v, strong := false, key := none })
                      { stack := topTail ++ base, cache := c₀, reads := r₀, ckpts := lg } curr) fun s => some (s, 0)) = some (s', skip) at hex
                  cases hw : idxWalk cached false (kvs.map fun v => { val := .cell v, strong := false, key := none })
                      { stack := topTail ++ base, cache := c₀, reads := r₀, ckpts := lg } curr with
                  | none => rw [hw] at hex; simp at hex
                  | some s1 =>
                      rw [hw] at hex
                      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hex
                      obtain ⟨rfl, rfl⟩ := hex
                      have ⟨eFin, hstk, hrds, hle1, hlen1, hrep⟩ := idxWalk_false_replay cached _ _ _ _ _ _ hw
                      refine ⟨rfl, eFin :: topTail, hstk, by simp, hrds, hle1, hlen1, fun c₂ r₂ hle2 hlen2 => ?_⟩
                      simp only [ROp.exec, ROp.stackReq, List.cons_append, List.length_cons, List.length_append]
                      rw [hfilt _ (fun _ => rfl)]
                      simp only [List.length_nil, Nat.zero_add,
                        show ¬ (topTail.length + base.length + 1 < 1) by omega, ite_false,
                        List.drop_zero, List.take_zero, VmState.pop, Option.bind_eq_bind, Option.bind_some]
                      rw [hfold _ (fun _ _ => rfl)]
                      change (Option.bind (idxWalk cached false (kvs.map fun v => { val := .cell v, strong := false, key := none })
                        { stack := topTail ++ base, cache := c₂, reads := r₂, ckpts := lg } curr) fun s => some (s, 0)) =
                        some ({ stack := eFin :: topTail ++ base, cache := c₂, reads := r₂, ckpts := lg }, 0)
                      rw [hrep (topTail ++ base) c₂ r₂ hle2 hlen2]; rfl
      · simp [pureOpEffect] at hp
  | push storage k =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.bind_eq_bind] at hm
      cases hkm : k.mapM (Expr.eval p env) with
      | none => simp [hkm] at hm
      | some kf =>
          simp only [hkm, Option.pure_def, Option.bind_some, Option.some.injEq] at hm; subst hm
          simp only [Exec.blank, Op.toR, Option.bind_eq_bind] at hr
          cases hav : AV.ofAligned kf with
          | none => simp [hav] at hr
          | some kv =>
              simp only [hav, Option.pure_def, Option.bind_some, Option.some.injEq] at hr; subst hr
              refine ⟨rfl, fun H top base c₀ r₀ _ _ s' skip hex => ?_⟩
              simp only [ROp.exec, ROp.stackReq, List.length_append, Nat.not_lt_zero, ite_false,
                VmState.push] at hex
              obtain ⟨rfl, rfl⟩ := hex
              refine ⟨rfl, { val := .cell kv, strong := storage, key := none } :: top, rfl, by simp,
                rfl, CacheLe.refl c₀, rfl, fun c₂ r₂ _ _ => ?_⟩
              simp [ROp.exec, ROp.stackReq, VmState.push]
  | pushNull storage =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
      simp only [Exec.blank, Op.toR, Option.some.injEq] at hr; subst hr
      refine ⟨rfl, fun H top base c₀ r₀ _ _ s' skip hex => ?_⟩
      simp only [ROp.exec, ROp.stackReq, List.length_append, Nat.not_lt_zero, ite_false,
        VmState.push] at hex
      obtain ⟨rfl, rfl⟩ := hex
      refine ⟨rfl, { val := .null, strong := storage, key := none } :: top, rfl, by simp,
        rfl, CacheLe.refl c₀, rfl, fun c₂ r₂ _ _ => ?_⟩
      simp [ROp.exec, ROp.stackReq, VmState.push]
  | pop =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
      simp only [Exec.blank, Op.toR, Option.some.injEq] at hr; subst hr
      refine ⟨rfl, fun H top base c₀ r₀ hreq _ s' skip hex => ?_⟩
      rcases top with _ | ⟨e₁, topTail⟩
      · simp at hreq
      · simp only [ROp.exec, ROp.stackReq, List.cons_append, List.length_cons, List.length_append,
          show ¬ (topTail.length + base.length + 1 < 1) by omega, ite_false, VmState.pop,
          Option.bind_eq_bind] at hex
        obtain ⟨rfl, rfl⟩ := hex
        refine ⟨rfl, topTail, rfl, by simp; omega, rfl, CacheLe.refl c₀, rfl, fun c₂ r₂ _ _ => ?_⟩
        simp [ROp.exec, ROp.stackReq, VmState.pop]
  | type =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
      simp only [Exec.blank, Op.toR, Option.some.injEq] at hr; subst hr
      refine ⟨rfl, fun H top base c₀ r₀ hreq _ s' skip hex => ?_⟩
      rcases top with _ | ⟨e₁, topTail⟩
      · simp at hreq
      · let fn : Option SV := (typeTag e₁.val).map (fun t => SV.cell (AV.ofU8 t))
        have hfn : ∀ (c : Cache) (rds : List AV),
            ROp.exec H { stack := e₁ :: topTail ++ base, cache := c, reads := rds, ckpts := lg } .type =
              fn.map fun v => (({ stack := topTail ++ base, cache := c, reads := rds, ckpts := lg } : VmState).pushNew v, 0) := by
          intro c rds
          cases htt : typeTag e₁.val <;> simp [fn, htt, ROp.exec, ROp.stackReq, VmState.pop,
            Option.map_eq_bind, Function.comp_def, Option.bind_eq_bind]
        rw [hfn c₀ r₀] at hex
        obtain ⟨hs, top', hstk, hlen, hrds, hle, hclen, hrep⟩ := exec_pop1_push1 s' skip hex
        refine ⟨hs, top', hstk, by simp [hlen], hrds, hle, hclen, fun c₂ r₂ hle2 hlen2 => ?_⟩
        rw [hfn c₂ r₂]; exact hrep c₂ r₂ hle2 hlen2
  | size =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
      simp only [Exec.blank, Op.toR, Option.some.injEq] at hr; subst hr
      refine ⟨rfl, fun H top base c₀ r₀ hreq _ s' skip hex => ?_⟩
      rcases top with _ | ⟨e₁, topTail⟩
      · simp at hreq
      · rcases e₁ with ⟨ev₁, est₁, ek₁⟩
        let fn : Option SV := match ev₁ with
          | .map m => some (.cell (AV.ofU64 m.length))
          | .bmt h _ => some (.cell (AV.ofU64 h))
          | .array es => some (.cell (AV.ofU64 es.length))
          | _ => none
        have hfn : ∀ (c : Cache) (rds : List AV),
            ROp.exec H { stack := ⟨ev₁, est₁, ek₁⟩ :: topTail ++ base, cache := c, reads := rds, ckpts := lg } .size =
              fn.map fun v => (({ stack := topTail ++ base, cache := c, reads := rds, ckpts := lg } : VmState).pushNew v, 0) := by
          intro c rds
          cases ev₁ <;> simp [fn, ROp.exec, ROp.stackReq,
            VmState.pop]
        rw [hfn c₀ r₀] at hex
        obtain ⟨hs, top', hstk, hlen, hrds, hle, hclen, hrep⟩ := exec_pop1_push1 s' skip hex
        refine ⟨hs, top', hstk, by simp [hlen], hrds, hle, hclen, fun c₂ r₂ hle2 hlen2 => ?_⟩
        rw [hfn c₂ r₂]; exact hrep c₂ r₂ hle2 hlen2
  | neg =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
      simp only [Exec.blank, Op.toR, Option.some.injEq] at hr; subst hr
      refine ⟨rfl, fun H top base c₀ r₀ hreq _ s' skip hex => ?_⟩
      rcases top with _ | ⟨e₁, topTail⟩
      · simp at hreq
      · rcases e₁ with ⟨ev₁, est₁, ek₁⟩
        let fn : Option SV := (ev₁.asCell.bind AV.toBool).map (fun b => SV.cell (AV.ofBool !b))
        have hfn : ∀ (c : Cache) (rds : List AV),
            ROp.exec H { stack := ⟨ev₁, est₁, ek₁⟩ :: topTail ++ base, cache := c, reads := rds, ckpts := lg } .neg =
              fn.map fun v => (({ stack := topTail ++ base, cache := c, reads := rds, ckpts := lg } : VmState).pushNew v, 0) := by
          intro c rds
          cases ev₁ with
          | cell cv => cases htb : cv.toBool <;> simp [fn, htb, ROp.exec, ROp.stackReq,
              VmState.popBool, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind, Option.map_eq_bind]
          | _ => simp [fn, ROp.exec, ROp.stackReq,
              VmState.popBool, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
        rw [hfn c₀ r₀] at hex
        obtain ⟨hs, top', hstk, hlen, hrds, hle, hclen, hrep⟩ := exec_pop1_push1 s' skip hex
        refine ⟨hs, top', hstk, by simp [hlen], hrds, hle, hclen, fun c₂ r₂ hle2 hlen2 => ?_⟩
        rw [hfn c₂ r₂]; exact hrep c₂ r₂ hle2 hlen2
  | root =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
      simp only [Exec.blank, Op.toR, Option.some.injEq] at hr; subst hr
      refine ⟨rfl, fun H top base c₀ r₀ hreq _ s' skip hex => ?_⟩
      rcases top with _ | ⟨e₁, topTail⟩
      · simp at hreq
      · rcases e₁ with ⟨ev₁, est₁, ek₁⟩
        let fn : Option SV := match ev₁ with | .bmt h leaves => (H.root h leaves).map SV.cell | _ => none
        have hfn : ∀ (c : Cache) (rds : List AV),
            ROp.exec H { stack := ⟨ev₁, est₁, ek₁⟩ :: topTail ++ base, cache := c, reads := rds, ckpts := lg } .root =
              fn.map fun v => (({ stack := topTail ++ base, cache := c, reads := rds, ckpts := lg } : VmState).pushNew v, 0) := by
          intro c rds
          cases ev₁ with
          | bmt h leaves => cases hr0 : H.root h leaves <;> simp [fn, hr0, ROp.exec, ROp.stackReq,
              VmState.pop]
          | _ => simp [fn, ROp.exec, ROp.stackReq, VmState.pop]
        rw [hfn c₀ r₀] at hex
        obtain ⟨hs, top', hstk, hlen, hrds, hle, hclen, hrep⟩ := exec_pop1_push1 s' skip hex
        refine ⟨hs, top', hstk, by simp [hlen], hrds, hle, hclen, fun c₂ r₂ hle2 hlen2 => ?_⟩
        rw [hfn c₂ r₂]; exact hrep c₂ r₂ hle2 hlen2
  | addi i =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.bind_eq_bind] at hm
      cases hi : i.eval p env with
      | none => simp [hi] at hm
      | some iv =>
          simp only [hi, Option.pure_def, Option.bind_some, Option.some.injEq] at hm; subst hm
          simp only [Exec.blank, Op.toR, Option.bind_eq_bind] at hr
          cases himm : immOf iv with
          | none => simp [himm] at hr
          | some imm =>
              simp only [himm, Option.pure_def, Option.bind_some, Option.some.injEq] at hr; subst hr
              refine ⟨rfl, fun H top base c₀ r₀ hreq _ s' skip hex => ?_⟩
              rcases top with _ | ⟨e₁, topTail⟩
              · simp at hreq
              · rcases e₁ with ⟨ev₁, est₁, ek₁⟩
                let fn : Option SV := (ev₁.asCell.bind AV.toU64).bind fun a =>
                  if a + imm < 2 ^ 64 then some (.cell (AV.ofU64 (a + imm))) else none
                have hfn : ∀ (c : Cache) (rds : List AV),
                    ROp.exec H { stack := ⟨ev₁, est₁, ek₁⟩ :: topTail ++ base, cache := c, reads := rds, ckpts := lg } (.addi imm) =
                      fn.map fun v => (({ stack := topTail ++ base, cache := c, reads := rds, ckpts := lg } : VmState).pushNew v, 0) := by
                  intro c rds
                  cases ev₁ with
                  | cell cv =>
                      cases htu : cv.toU64 with
                      | none => simp [fn, ROp.exec, ROp.stackReq,
                          VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind, htu]
                      | some a =>
                          by_cases hlt : a + imm < 2 ^ 64 <;>
                            simp [fn, ROp.exec, ROp.stackReq,
                              VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind, htu, hlt]
                  | _ => simp [fn, ROp.exec, ROp.stackReq,
                      VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
                rw [hfn c₀ r₀] at hex
                obtain ⟨hs, top', hstk, hlen, hrds, hle, hclen, hrep⟩ := exec_pop1_push1 s' skip hex
                refine ⟨hs, top', hstk, by simp [hlen], hrds, hle, hclen, fun c₂ r₂ hle2 hlen2 => ?_⟩
                rw [hfn c₂ r₂]; exact hrep c₂ r₂ hle2 hlen2
  | subi i =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.bind_eq_bind] at hm
      cases hi : i.eval p env with
      | none => simp [hi] at hm
      | some iv =>
          simp only [hi, Option.pure_def, Option.bind_some, Option.some.injEq] at hm; subst hm
          simp only [Exec.blank, Op.toR, Option.bind_eq_bind] at hr
          cases himm : immOf iv with
          | none => simp [himm] at hr
          | some imm =>
              simp only [himm, Option.pure_def, Option.bind_some, Option.some.injEq] at hr; subst hr
              refine ⟨rfl, fun H top base c₀ r₀ hreq _ s' skip hex => ?_⟩
              rcases top with _ | ⟨e₁, topTail⟩
              · simp at hreq
              · rcases e₁ with ⟨ev₁, est₁, ek₁⟩
                let fn : Option SV := (ev₁.asCell.bind AV.toU64).bind fun a =>
                  if imm ≤ a then some (.cell (AV.ofU64 (a - imm))) else none
                have hfn : ∀ (c : Cache) (rds : List AV),
                    ROp.exec H { stack := ⟨ev₁, est₁, ek₁⟩ :: topTail ++ base, cache := c, reads := rds, ckpts := lg } (.subi imm) =
                      fn.map fun v => (({ stack := topTail ++ base, cache := c, reads := rds, ckpts := lg } : VmState).pushNew v, 0) := by
                  intro c rds
                  cases ev₁ with
                  | cell cv =>
                      cases htu : cv.toU64 with
                      | none => simp [fn, ROp.exec, ROp.stackReq,
                          VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind, htu]
                      | some a =>
                          by_cases hle : imm ≤ a <;>
                            simp [fn, ROp.exec, ROp.stackReq,
                              VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind, htu, hle]
                  | _ => simp [fn, ROp.exec, ROp.stackReq,
                      VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
                rw [hfn c₀ r₀] at hex
                obtain ⟨hs, top', hstk, hlen, hrds, hle, hclen, hrep⟩ := exec_pop1_push1 s' skip hex
                refine ⟨hs, top', hstk, by simp [hlen], hrds, hle, hclen, fun c₂ r₂ hle2 hlen2 => ?_⟩
                rw [hfn c₂ r₂]; exact hrep c₂ r₂ hle2 hlen2
  | lt =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
      simp only [Exec.blank, Op.toR, Option.some.injEq] at hr; subst hr
      refine ⟨rfl, fun H top base c₀ r₀ hreq _ s' skip hex => ?_⟩
      rcases top with _ | ⟨e₁, _ | ⟨e₂, topTail⟩⟩ <;> try (simp at hreq; done)
      · rcases e₁ with ⟨ev₁, est₁, ek₁⟩; rcases e₂ with ⟨ev₂, est₂, ek₂⟩
        let fn : Option SV := (ev₁.asCell.bind AV.toU64).bind fun b =>
          (ev₂.asCell.bind AV.toU64).map fun a => .cell (AV.ofBool (decide (a < b)))
        have hfn : ∀ (c : Cache) (rds : List AV),
            ROp.exec H { stack := ⟨ev₁, est₁, ek₁⟩ :: ⟨ev₂, est₂, ek₂⟩ :: topTail ++ base, cache := c, reads := rds, ckpts := lg } .lt =
              fn.map fun v => (({ stack := topTail ++ base, cache := c, reads := rds, ckpts := lg } : VmState).pushNew v, 0) := by
          intro c rds
          cases ev₁ with
          | cell c1 =>
              cases htu1 : c1.toU64 with
              | none =>
                  cases ev₂ <;> simp [fn, htu1, ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
              | some _ =>
                  cases ev₂ with
                  | cell c2 =>
                      cases htu2 : c2.toU64 <;> simp [fn, htu1, htu2, ROp.exec, ROp.stackReq,
                        VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind, Option.map_eq_bind]
                  | _ => simp [fn, htu1, ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
          | _ => simp [fn, ROp.exec, ROp.stackReq,
              VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
        rw [hfn c₀ r₀] at hex
        obtain ⟨hs, top', hstk, hlen, hrds, hle, hclen, hrep⟩ := exec_pop2_push1 fn topTail base c₀ r₀ s' skip hex
        refine ⟨hs, top', hstk, by simp [hlen]; omega, hrds, hle, hclen, fun c₂ r₂ hle2 hlen2 => ?_⟩
        rw [hfn c₂ r₂]; exact hrep c₂ r₂ hle2 hlen2
  | add =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
      simp only [Exec.blank, Op.toR, Option.some.injEq] at hr; subst hr
      refine ⟨rfl, fun H top base c₀ r₀ hreq _ s' skip hex => ?_⟩
      rcases top with _ | ⟨e₁, _ | ⟨e₂, topTail⟩⟩ <;> try (simp at hreq; done)
      · rcases e₁ with ⟨ev₁, est₁, ek₁⟩; rcases e₂ with ⟨ev₂, est₂, ek₂⟩
        let fn : Option SV := (ev₁.asCell.bind AV.toU64).bind fun a =>
          (ev₂.asCell.bind AV.toU64).bind fun b =>
            if a + b < 2 ^ 64 then some (.cell (AV.ofU64 (a + b))) else none
        have hfn : ∀ (c : Cache) (rds : List AV),
            ROp.exec H { stack := ⟨ev₁, est₁, ek₁⟩ :: ⟨ev₂, est₂, ek₂⟩ :: topTail ++ base, cache := c, reads := rds, ckpts := lg } .add =
              fn.map fun v => (({ stack := topTail ++ base, cache := c, reads := rds, ckpts := lg } : VmState).pushNew v, 0) := by
          intro c rds
          cases ev₁ with
          | cell c1 =>
              cases htu1 : c1.toU64 with
              | none =>
                  cases ev₂ <;> simp [fn, htu1, ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
              | some a =>
                  cases ev₂ with
                  | cell c2 =>
                      cases htu2 : c2.toU64 with
                      | none => simp [fn, htu1, htu2, ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
                      | some b => by_cases hlt : a + b < 2 ^ 64 <;> simp [fn, htu1, htu2, hlt, ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
                  | _ => simp [fn, htu1, ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
          | _ => simp [fn, ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
        rw [hfn c₀ r₀] at hex
        obtain ⟨hs, top', hstk, hlen, hrds, hle, hclen, hrep⟩ := exec_pop2_push1 fn topTail base c₀ r₀ s' skip hex
        refine ⟨hs, top', hstk, by simp [hlen]; omega, hrds, hle, hclen, fun c₂ r₂ hle2 hlen2 => ?_⟩
        rw [hfn c₂ r₂]; exact hrep c₂ r₂ hle2 hlen2
  | sub =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
      simp only [Exec.blank, Op.toR, Option.some.injEq] at hr; subst hr
      refine ⟨rfl, fun H top base c₀ r₀ hreq _ s' skip hex => ?_⟩
      rcases top with _ | ⟨e₁, _ | ⟨e₂, topTail⟩⟩ <;> try (simp at hreq; done)
      · rcases e₁ with ⟨ev₁, est₁, ek₁⟩; rcases e₂ with ⟨ev₂, est₂, ek₂⟩
        let fn : Option SV := (ev₁.asCell.bind AV.toU64).bind fun a =>
          (ev₂.asCell.bind AV.toU64).bind fun b =>
            if a ≤ b then some (.cell (AV.ofU64 (b - a))) else none
        have hfn : ∀ (c : Cache) (rds : List AV),
            ROp.exec H { stack := ⟨ev₁, est₁, ek₁⟩ :: ⟨ev₂, est₂, ek₂⟩ :: topTail ++ base, cache := c, reads := rds, ckpts := lg } .sub =
              fn.map fun v => (({ stack := topTail ++ base, cache := c, reads := rds, ckpts := lg } : VmState).pushNew v, 0) := by
          intro c rds
          cases ev₁ with
          | cell c1 =>
              cases htu1 : c1.toU64 with
              | none =>
                  cases ev₂ <;> simp [fn, htu1, ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
              | some a =>
                  cases ev₂ with
                  | cell c2 =>
                      cases htu2 : c2.toU64 with
                      | none => simp [fn, htu1, htu2, ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
                      | some b => by_cases hle : a ≤ b <;> simp [fn, htu1, htu2, hle, ROp.exec, ROp.stackReq,
                          VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
                  | _ => simp [fn, htu1, ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
          | _ => simp [fn, ROp.exec, ROp.stackReq,
              VmState.popU64, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
        rw [hfn c₀ r₀] at hex
        obtain ⟨hs, top', hstk, hlen, hrds, hle, hclen, hrep⟩ := exec_pop2_push1 fn topTail base c₀ r₀ s' skip hex
        refine ⟨hs, top', hstk, by simp [hlen]; omega, hrds, hle, hclen, fun c₂ r₂ hle2 hlen2 => ?_⟩
        rw [hfn c₂ r₂]; exact hrep c₂ r₂ hle2 hlen2
  | eq =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
      simp only [Exec.blank, Op.toR, Option.some.injEq] at hr; subst hr
      refine ⟨rfl, fun H top base c₀ r₀ hreq _ s' skip hex => ?_⟩
      rcases top with _ | ⟨e₁, _ | ⟨e₂, topTail⟩⟩ <;> try (simp at hreq; done)
      · rcases e₁ with ⟨ev₁, est₁, ek₁⟩; rcases e₂ with ⟨ev₂, est₂, ek₂⟩
        let fn : Option SV := ev₁.asCell.bind fun a => ev₂.asCell.bind fun b =>
          match decide (a.size ≤ 64), decide (b.size ≤ 64) with
          | false, false => none | true, true => some (.cell (AV.ofBool (decide (a = b))))
          | _, _ => some (.cell (AV.ofBool false))
        have hfn : ∀ (c : Cache) (rds : List AV),
            ROp.exec H { stack := ⟨ev₁, est₁, ek₁⟩ :: ⟨ev₂, est₂, ek₂⟩ :: topTail ++ base, cache := c, reads := rds, ckpts := lg } .eq =
              fn.map fun v => (({ stack := topTail ++ base, cache := c, reads := rds, ckpts := lg } : VmState).pushNew v, 0) := by
          intro c rds
          cases ev₁ with
          | cell a =>
              cases ev₂ with
              | cell b =>
                  by_cases ha : a.size ≤ 64 <;> by_cases hb : b.size ≤ 64 <;>
                    simp [fn, ha, hb, ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
              | _ => simp [fn, ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
          | _ => simp [fn, ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
        rw [hfn c₀ r₀] at hex
        obtain ⟨hs, top', hstk, hlen, hrds, hle, hclen, hrep⟩ := exec_pop2_push1 fn topTail base c₀ r₀ s' skip hex
        refine ⟨hs, top', hstk, by simp [hlen]; omega, hrds, hle, hclen, fun c₂ r₂ hle2 hlen2 => ?_⟩
        rw [hfn c₂ r₂]; exact hrep c₂ r₂ hle2 hlen2
  | and =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
      simp only [Exec.blank, Op.toR, Option.some.injEq] at hr; subst hr
      refine ⟨rfl, fun H top base c₀ r₀ hreq _ s' skip hex => ?_⟩
      rcases top with _ | ⟨e₁, _ | ⟨e₂, topTail⟩⟩ <;> try (simp at hreq; done)
      · rcases e₁ with ⟨ev₁, est₁, ek₁⟩; rcases e₂ with ⟨ev₂, est₂, ek₂⟩
        let fn : Option SV := (ev₁.asCell.bind AV.toBool).bind fun a =>
          (ev₂.asCell.bind AV.toBool).map fun b => .cell (AV.ofBool (a && b))
        have hfn : ∀ (c : Cache) (rds : List AV),
            ROp.exec H { stack := ⟨ev₁, est₁, ek₁⟩ :: ⟨ev₂, est₂, ek₂⟩ :: topTail ++ base, cache := c, reads := rds, ckpts := lg } .and =
              fn.map fun v => (({ stack := topTail ++ base, cache := c, reads := rds, ckpts := lg } : VmState).pushNew v, 0) := by
          intro c rds
          cases ev₁ with
          | cell c1 =>
              cases htb1 : c1.toBool with
              | none =>
                  cases ev₂ <;> simp [fn, htb1, ROp.exec, ROp.stackReq, VmState.popBool, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
              | some _ =>
                  cases ev₂ with
                  | cell c2 =>
                      cases htb2 : c2.toBool <;> simp [fn, htb1, htb2, ROp.exec, ROp.stackReq,
                        VmState.popBool, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind, Option.map_eq_bind]
                  | _ => simp [fn, htb1, ROp.exec, ROp.stackReq, VmState.popBool, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
          | _ => simp [fn, ROp.exec, ROp.stackReq,
              VmState.popBool, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
        rw [hfn c₀ r₀] at hex
        obtain ⟨hs, top', hstk, hlen, hrds, hle, hclen, hrep⟩ := exec_pop2_push1 fn topTail base c₀ r₀ s' skip hex
        refine ⟨hs, top', hstk, by simp [hlen]; omega, hrds, hle, hclen, fun c₂ r₂ hle2 hlen2 => ?_⟩
        rw [hfn c₂ r₂]; exact hrep c₂ r₂ hle2 hlen2
  | or =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
      simp only [Exec.blank, Op.toR, Option.some.injEq] at hr; subst hr
      refine ⟨rfl, fun H top base c₀ r₀ hreq _ s' skip hex => ?_⟩
      rcases top with _ | ⟨e₁, _ | ⟨e₂, topTail⟩⟩ <;> try (simp at hreq; done)
      · rcases e₁ with ⟨ev₁, est₁, ek₁⟩; rcases e₂ with ⟨ev₂, est₂, ek₂⟩
        let fn : Option SV := (ev₁.asCell.bind AV.toBool).bind fun a =>
          (ev₂.asCell.bind AV.toBool).map fun b => .cell (AV.ofBool (a || b))
        have hfn : ∀ (c : Cache) (rds : List AV),
            ROp.exec H { stack := ⟨ev₁, est₁, ek₁⟩ :: ⟨ev₂, est₂, ek₂⟩ :: topTail ++ base, cache := c, reads := rds, ckpts := lg } .or =
              fn.map fun v => (({ stack := topTail ++ base, cache := c, reads := rds, ckpts := lg } : VmState).pushNew v, 0) := by
          intro c rds
          cases ev₁ with
          | cell c1 =>
              cases htb1 : c1.toBool with
              | none =>
                  cases ev₂ <;> simp [fn, htb1, ROp.exec, ROp.stackReq, VmState.popBool, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
              | some _ =>
                  cases ev₂ with
                  | cell c2 =>
                      cases htb2 : c2.toBool <;> simp [fn, htb1, htb2, ROp.exec, ROp.stackReq,
                        VmState.popBool, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind, Option.map_eq_bind]
                  | _ => simp [fn, htb1, ROp.exec, ROp.stackReq, VmState.popBool, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
          | _ => simp [fn, ROp.exec, ROp.stackReq,
              VmState.popBool, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
        rw [hfn c₀ r₀] at hex
        obtain ⟨hs, top', hstk, hlen, hrds, hle, hclen, hrep⟩ := exec_pop2_push1 fn topTail base c₀ r₀ s' skip hex
        refine ⟨hs, top', hstk, by simp [hlen]; omega, hrds, hle, hclen, fun c₂ r₂ hle2 hlen2 => ?_⟩
        rw [hfn c₂ r₂]; exact hrep c₂ r₂ hle2 hlen2
  | member =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
      simp only [Exec.blank, Op.toR, Option.some.injEq] at hr; subst hr
      refine ⟨rfl, fun H top base c₀ r₀ hreq _ s' skip hex => ?_⟩
      rcases top with _ | ⟨e₁, _ | ⟨e₂, topTail⟩⟩ <;> try (simp at hreq; done)
      · rcases e₁ with ⟨ev₁, est₁, ek₁⟩; rcases e₂ with ⟨ev₂, est₂, ek₂⟩
        let fn : Option SV := ev₁.asCell.bind fun k => match ev₂ with
          | .map m => some (.cell (AV.ofBool (assocGet k m).isSome)) | _ => none
        have hfn : ∀ (c : Cache) (rds : List AV),
            ROp.exec H { stack := ⟨ev₁, est₁, ek₁⟩ :: ⟨ev₂, est₂, ek₂⟩ :: topTail ++ base, cache := c, reads := rds, ckpts := lg } .member =
              fn.map fun v => (({ stack := topTail ++ base, cache := c, reads := rds, ckpts := lg } : VmState).pushNew v, 0) := by
          intro c rds
          cases ev₁ <;> cases ev₂ <;> simp [fn, ROp.exec, ROp.stackReq,
              VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
        rw [hfn c₀ r₀] at hex
        obtain ⟨hs, top', hstk, hlen, hrds, hle, hclen, hrep⟩ := exec_pop2_push1 fn topTail base c₀ r₀ s' skip hex
        refine ⟨hs, top', hstk, by simp [hlen]; omega, hrds, hle, hclen, fun c₂ r₂ hle2 hlen2 => ?_⟩
        rw [hfn c₂ r₂]; exact hrep c₂ r₂ hle2 hlen2
  | concat n =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
      simp only [Exec.blank, Op.toR, Option.some.injEq] at hr; subst hr
      refine ⟨rfl, fun H top base c₀ r₀ hreq _ s' skip hex => ?_⟩
      rcases top with _ | ⟨e₁, _ | ⟨e₂, topTail⟩⟩ <;> try (simp at hreq; done)
      · rcases e₁ with ⟨ev₁, est₁, ek₁⟩; rcases e₂ with ⟨ev₂, est₂, ek₂⟩
        let fn : Option SV := if n > cellBound then none else
          ev₁.asCell.bind fun a => ev₂.asCell.bind fun b =>
            if a.size + b.size ≤ n then some (.cell ⟨b.align ++ a.align, b.atoms ++ a.atoms⟩) else none
        have hfn : ∀ (c : Cache) (rds : List AV),
            ROp.exec H { stack := ⟨ev₁, est₁, ek₁⟩ :: ⟨ev₂, est₂, ek₂⟩ :: topTail ++ base, cache := c, reads := rds, ckpts := lg } (.concat false n) =
              fn.map fun v => (({ stack := topTail ++ base, cache := c, reads := rds, ckpts := lg } : VmState).pushNew v, 0) := by
          intro c rds
          by_cases hcb : n > cellBound
          · simp [fn, hcb, ROp.exec, ROp.stackReq]
          · cases ev₁ with
            | cell a =>
                cases ev₂ with
                | cell b =>
                    by_cases hsz : a.size + b.size ≤ n <;> simp [fn, hcb, hsz, ROp.exec, ROp.stackReq,
                      VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
                | _ => simp [fn, hcb, ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
            | _ => simp [fn, hcb, ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
        rw [hfn c₀ r₀] at hex
        obtain ⟨hs, top', hstk, hlen, hrds, hle, hclen, hrep⟩ := exec_pop2_push1 fn topTail base c₀ r₀ s' skip hex
        refine ⟨hs, top', hstk, by simp [hlen]; omega, hrds, hle, hclen, fun c₂ r₂ hle2 hlen2 => ?_⟩
        rw [hfn c₂ r₂]; exact hrep c₂ r₂ hle2 hlen2
  | concatCached n =>
      simp only [pureOpEffect, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun p env op' r hm hr => ?_⟩
      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at hm; subst hm
      simp only [Exec.blank, Op.toR, Option.some.injEq] at hr; subst hr
      refine ⟨rfl, fun H top base c₀ r₀ hreq _ s' skip hex => ?_⟩
      rcases top with _ | ⟨e₁, _ | ⟨e₂, topTail⟩⟩ <;> try (simp at hreq; done)
      · rcases e₁ with ⟨ev₁, est₁, ek₁⟩; rcases e₂ with ⟨ev₂, est₂, ek₂⟩
        let fn : Option SV := if n > cellBound then none else
          ev₁.asCell.bind fun a => ev₂.asCell.bind fun b =>
            if a.size + b.size ≤ n then some (.cell ⟨b.align ++ a.align, b.atoms ++ a.atoms⟩) else none
        have hfn : ∀ (c : Cache) (rds : List AV),
            ROp.exec H { stack := ⟨ev₁, est₁, ek₁⟩ :: ⟨ev₂, est₂, ek₂⟩ :: topTail ++ base, cache := c, reads := rds, ckpts := lg } (.concat true n) =
              fn.map fun v => (({ stack := topTail ++ base, cache := c, reads := rds, ckpts := lg } : VmState).pushNew v, 0) := by
          intro c rds
          by_cases hcb : n > cellBound
          · simp [fn, hcb, ROp.exec, ROp.stackReq]
          · cases ev₁ with
            | cell a =>
                cases ev₂ with
                | cell b =>
                    by_cases hsz : a.size + b.size ≤ n <;> simp [fn, hcb, hsz, ROp.exec, ROp.stackReq,
                      VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
                | _ => simp [fn, hcb, ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
            | _ => simp [fn, hcb, ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, SV.asCell, Option.bind_eq_bind]
        rw [hfn c₀ r₀] at hex
        obtain ⟨hs, top', hstk, hlen, hrds, hle, hclen, hrep⟩ := exec_pop2_push1 fn topTail base c₀ r₀ s' skip hex
        refine ⟨hs, top', hstk, by simp [hlen]; omega, hrds, hle, hclen, fun c₂ r₂ hle2 hlen2 => ?_⟩
        rw [hfn c₂ r₂]; exact hrep c₂ r₂ hle2 hlen2
  | popeq _ _ _ | rem _ | ins _ _ | ckpt | pushState _ _ | branch _ | jmp _ | log | idxStack _ =>
      simp [pureOpEffect] at hp

/-! ## Structured `body` execution and cache-idempotent replay -/

private theorem option_mapM_length' {α β : Type} (f : α → Option β) :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length
  | [], _, h => by simp at h; subst h; rfl
  | x :: xs, _, h => by
      simp only [List.mapM_cons, Option.bind_eq_bind] at h
      cases hx : f x <;> simp [hx] at h
      cases hxs : xs.mapM f <;> simp [hxs] at h
      subst h
      simp [option_mapM_length' f hxs]

private def execReq (p : Prims) (env : Env) (ops : List (Op Expr)) : Option (List ROp) :=
  (Exec.request p env ops).bind (List.mapM Op.toR)

private theorem execReq_length {p : Prims} {env : Env} {ops : List (Op Expr)} {r : List ROp}
    (h : execReq p env ops = some r) : r.length = ops.length := by
  unfold execReq at h
  cases h1 : Exec.request p env ops with
  | none => simp [h1] at h
  | some req =>
      simp only [h1, Option.bind_some] at h
      have hlen1 : req.length = ops.length := by
        clear h r
        induction ops generalizing req with
        | nil => simp [Exec.request] at h1; subst h1; rfl
        | cons op rest ih =>
            simp only [Exec.request, Option.bind_eq_bind] at h1
            cases hm : op.mapM (Expr.eval p env) <;> simp [hm] at h1
            cases hr : Exec.request p env rest <;> simp [hr] at h1
            subst h1; simp [ih _ hr]
      exact (option_mapM_length' Op.toR h).trans hlen1

private theorem list_drop_cons {α : Type} {l : List α} {i : Nat} (hi : i < l.length) :
    l.drop i = l[i] :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => cases hi
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem request_at {p : Prims} {env : Env} :
    ∀ {ops : List (Op Expr)} {req : List (Op Fr)} {rops : List ROp} {i : Nat},
      Exec.request p env ops = some req →
      req.mapM Op.toR = some rops →
      (hi : i < ops.length) →
      ∃ op' : Op Fr,
        ops[i].mapM (Expr.eval p env) = some op' ∧
        (∃ (hro : i < rops.length), Op.toR (Exec.blank op') = some rops[i])
  | [], _, _, _, _, _, hi => by cases hi
  | op :: rest, req, rops, i, hreq, hto, hi => by
      simp only [Exec.request, Option.bind_eq_bind] at hreq
      cases hm : op.mapM (Expr.eval p env) with
      | none => simp [hm] at hreq
      | some op1 =>
          simp only [hm, Option.bind_some] at hreq
          cases hrr : Exec.request p env rest with
          | none => simp [hrr] at hreq
          | some reqRest =>
              simp only [hrr, Option.bind_some, Option.pure_def, Option.some.injEq] at hreq
              subst hreq
              simp only [List.mapM_cons, Option.bind_eq_bind] at hto
              cases ht1 : Op.toR (Exec.blank op1) with
              | none => simp [ht1] at hto
              | some r1 =>
                  simp only [ht1, Option.bind_some] at hto
                  cases htr : reqRest.mapM Op.toR with
                  | none => simp [htr] at hto
                  | some rRest =>
                      simp only [htr, Option.bind_some, Option.pure_def, Option.some.injEq] at hto
                      subst hto
                      cases i with
                      | zero => exact ⟨op1, hm, by simp, ht1⟩
                      | succ j => simpa using request_at hrr htr (Nat.lt_of_succ_lt_succ hi)

private theorem validOpsFrom_get : ∀ (start : Nat) (l : List (Op Expr)) (ds : List (Option Nat)) (len j : Nat),
    validOpsFrom len ds start l = true → (hj : j < l.length) →
    validOpAt len ds (start + j) l[j] = true
  | _, [], _, _, _, _, hj => by cases hj
  | start, op :: rest, ds, len, 0, hv, _ => by
      simp only [validOpsFrom, Bool.and_eq_true] at hv
      simpa using hv.1
  | start, op :: rest, ds, len, j + 1, hv, hj => by
      simp only [validOpsFrom, Bool.and_eq_true] at hv
      have h := validOpsFrom_get (start + 1) rest ds len j hv.2 (Nat.lt_of_succ_lt_succ hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h

private theorem validOpAt_pure {len idx d : Nat} {ds : List (Option Nat)} {op : Op Expr}
    (hb : ∀ s, op ≠ .branch s) (hj : ∀ s, op ≠ .jmp s)
    (hd : ds[idx]? = some (some d)) (hv : validOpAt len ds idx op = true) :
    ∃ req delta,
      pureOpEffect op = some (req, delta) ∧
      req ≤ d ∧
      (0 : Int) ≤ (d : Int) + delta ∧
      ds[idx + 1]? = some (some ((d : Int) + delta).toNat) := by
  cases op with
  | branch s => exact absurd rfl (hb s)
  | jmp s => exact absurd rfl (hj s)
  | idx cached pp path =>
      cases pp
      · simp only [validOpAt, hd, pureOpEffect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
        exact ⟨1, 0, rfl, hv.1.1, hv.1.2, hv.2⟩
      · simp [validOpAt, hd, pureOpEffect] at hv
  | popeq _ _ _ | rem _ | ins _ _ | ckpt | pushState _ _ | log | idxStack _ =>
      simp [validOpAt, hd, pureOpEffect] at hv
  | dup _ | swap _ | push _ _ | pushNull _ | pop | type | size | neg | root | addi _ | subi _ | lt | eq | and | or | add | sub | member | concat _ | concatCached _ =>
      simp only [validOpAt, hd, pureOpEffect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
      exact ⟨_, _, rfl, hv.1.1, hv.1.2, hv.2⟩

private theorem readBody_run_and_replay (p : Prims) (env : Env) (H : Hooks)
    (body : List (Op Expr)) (ds : List (Option Nat)) (reqBody : List (Op Fr)) (rops : List ROp)
    (hval : validDepths body ds = true)
    (hreq : Exec.request p env body = some reqBody) (hto : reqBody.mapM Op.toR = some rops) :
    ∀ (k i : Nat) (top base : List Entry) (c₀ : Cache) (r₀ : List AV) (tail : List ROp),
      body.length - i ≤ k → i ≤ body.length →
      ds[i]? = some (some top.length) →
      top.length + base.length ≤ maxStackHeight →
      (runR H (rops.drop i) { stack := top ++ base, cache := c₀, reads := r₀, ckpts := lg } = none →
        runR H (rops.drop i ++ tail) { stack := top ++ base, cache := c₀, reads := r₀, ckpts := lg } = none) ∧
      (∀ s1 : VmState,
        runR H (rops.drop i) { stack := top ++ base, cache := c₀, reads := r₀, ckpts := lg } = some s1 →
        ∃ eFin : Entry,
          s1.stack = [eFin] ++ base ∧
          s1.reads = r₀ ∧
          CacheLe c₀ s1.cache ∧
          s1.cache.length = c₀.length ∧
          runR H (rops.drop i ++ tail) { stack := top ++ base, cache := c₀, reads := r₀, ckpts := lg } =
            runR H tail { stack := [eFin] ++ base, cache := s1.cache, reads := r₀, ckpts := lg } ∧
          ∀ (c₂ : Cache) (r₂ : List AV),
            CacheLe s1.cache c₂ → c₂.length = s1.cache.length →
            runR H (rops.drop i) { stack := top ++ base, cache := c₂, reads := r₂, ckpts := lg } =
              some { stack := [eFin] ++ base, cache := c₂, reads := r₂, ckpts := lg } ∧
            runR H (rops.drop i ++ tail) { stack := top ++ base, cache := c₂, reads := r₂, ckpts := lg } =
              runR H tail { stack := [eFin] ++ base, cache := c₂, reads := r₂, ckpts := lg })
  | k, i, top, base, c₀, r₀, tail, hk, hi, hdi, hmx => by
      have hlenR : rops.length = body.length := execReq_length (p := p) (env := env) (by simp [execReq, hreq, hto])
      by_cases hdone : i = body.length
      · subst hdone
        have hdend : ds[body.length]? = some (some 1) := by
          simp only [validDepths, Bool.and_eq_true, beq_iff_eq] at hval
          exact hval.1.2
        have htop1 : top.length = 1 := by
          rw [hdend] at hdi; simpa using hdi.symm
        rcases top with _ | ⟨eFin, _ | _⟩ <;> simp at htop1
        rw [List.drop_of_length_le (Nat.le_of_eq hlenR)]
        simp only [List.nil_append, List.singleton_append]
        have hr0 : ∀ s, runR H [] s = some s := fun _ => by unfold runR; rfl
        rw [hr0]
        refine ⟨(fun h => nomatch h), fun s1 hs1 => ?_⟩
        simp only [Option.some.injEq] at hs1; subst hs1
        exact ⟨eFin, rfl, rfl, CacheLe.refl c₀, rfl, rfl, fun c₂ r₂ _ _ => ⟨hr0 _, rfl⟩⟩
      · have hilt : i < body.length := Nat.lt_of_le_of_ne hi hdone
        have hkm : 1 ≤ k := by omega
        rcases k with _ | k'
        · omega
        · have hvops : validOpsFrom body.length ds 0 body = true := by
            simp only [validDepths, Bool.and_eq_true] at hval; exact hval.2
          have hvop := validOpsFrom_get 0 body ds body.length i hvops hilt
          simp only [Nat.zero_add] at hvop
          obtain ⟨op', hopm, hro, hrop⟩ := request_at hreq hto hilt
          have hdrop : rops.drop i = rops[i] :: rops.drop (i + 1) := list_drop_cons hro
          rw [hdrop, List.cons_append]
          by_cases hbr : ∃ skip, body[i] = .branch skip
          · obtain ⟨skip, hbi⟩ := hbr
            simp only [validOpAt, hdi, hbi, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvop
            obtain ⟨⟨⟨h1d, hjb⟩, hd1⟩, hdj⟩ := hvop
            simp only [hbi, Op.mapM, Option.pure_def, Option.some.injEq] at hopm; subst hopm
            simp only [Exec.blank, Op.toR, Option.some.injEq] at hrop
            rw [← hrop]
            rcases top with _ | ⟨condE, topTail⟩
            · simp at h1d
            · have hstackLen : ¬ (condE :: (topTail ++ base)).length < 1 := by simp
              simp only [runR, ROp.exec, ROp.stackReq, List.cons_append, hstackLen, ite_false,
                VmState.popCell, VmState.pop, Option.bind_eq_bind]
              cases hcell : condE.val with
              | null | array _ | map _ | bmt _ _ =>
                  simp [hcell, SV.asCell, Option.bind_none]
              | cell cv =>
                  simp only [hcell, SV.asCell, Option.bind_some, Option.pure_def]
                  by_cases hat : cv.atoms = [0]
                  · have hmx' : topTail.length + base.length ≤ maxStackHeight := by simp at hmx; omega
                    have hmxGt : ¬ (topTail.length + base.length > maxStackHeight) := by omega
                    simp only [hat, ite_true,
                      Nat.not_lt_zero, ite_false, List.length_append, hmxGt, List.drop_zero]
                    have ih := readBody_run_and_replay (lg := lg) p env H body ds reqBody rops hval hreq hto k' (i + 1)
                      topTail base c₀ r₀ tail (by omega) hilt (by simpa using hd1) hmx'
                    refine ⟨fun hn => ih.1 hn, fun s1 hs1 => ?_⟩
                    obtain ⟨eFin, hstk, hrds, hle1, hlen1, htail, hrep⟩ := ih.2 s1 hs1
                    refine ⟨eFin, hstk, hrds, hle1, hlen1, htail, fun c₂ r₂ hle2 hlen2 => ?_⟩
                    exact hrep c₂ r₂ hle2 hlen2
                  · have hle_r : ¬ (skip > (rops.drop (i + 1)).length) := by
                      simp only [List.length_drop]; omega
                    have hle_t : ¬ (skip > (rops.drop (i + 1)).length + tail.length) := by
                      simp only [List.length_drop]; omega
                    have hmx' : topTail.length + base.length ≤ maxStackHeight := by simp at hmx; omega
                    have hmxGt : ¬ (topTail.length + base.length > maxStackHeight) := by omega
                    have hdrop1 : (rops.drop (i + 1)).drop skip = rops.drop (i + 1 + skip) := List.drop_drop
                    have hdrop2 : (rops.drop (i + 1) ++ tail).drop skip = rops.drop (i + 1 + skip) ++ tail := by
                      rw [List.drop_append_of_le_length (by simp [List.length_drop]; omega), hdrop1]
                    simp only [hat, ite_false,
                      hle_r, hle_t, List.length_append, hmxGt, hdrop1, hdrop2]
                    have ih := readBody_run_and_replay (lg := lg) p env H body ds reqBody rops hval hreq hto k' (i + 1 + skip)
                      topTail base c₀ r₀ tail (by omega) hjb (by simpa using hdj) hmx'
                    refine ⟨fun hn => ih.1 hn, fun s1 hs1 => ?_⟩
                    obtain ⟨eFin, hstk, hrds, hle1, hlen1, htail, hrep⟩ := ih.2 s1 hs1
                    refine ⟨eFin, hstk, hrds, hle1, hlen1, htail, fun c₂ r₂ hle2 hlen2 => ?_⟩
                    exact hrep c₂ r₂ hle2 hlen2
          · by_cases hjm : ∃ skip, body[i] = .jmp skip
            · obtain ⟨skip, hbi⟩ := hjm
              simp only [validOpAt, hdi, hbi, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvop
              obtain ⟨hjb, hdj⟩ := hvop
              simp only [hbi, Op.mapM, Option.pure_def, Option.some.injEq] at hopm; subst hopm
              simp only [Exec.blank, Op.toR, Option.some.injEq] at hrop
              rw [← hrop]
              have hle_r : ¬ (skip > (rops.drop (i + 1)).length) := by
                simp only [List.length_drop]; omega
              have hle_t : ¬ (skip > (rops.drop (i + 1)).length + tail.length) := by
                simp only [List.length_drop]; omega
              have hmxGt : ¬ (top.length + base.length > maxStackHeight) := by omega
              have hdrop1 : (rops.drop (i + 1)).drop skip = rops.drop (i + 1 + skip) := List.drop_drop
              have hdrop2 : (rops.drop (i + 1) ++ tail).drop skip = rops.drop (i + 1 + skip) ++ tail := by
                rw [List.drop_append_of_le_length (by simp [List.length_drop]; omega), hdrop1]
              simp only [runR, ROp.exec, ROp.stackReq, List.length_append, Nat.not_lt_zero, ite_false,
                Option.pure_def, Option.bind_eq_bind, Option.bind_some, hle_r, hle_t, hmxGt, hdrop1, hdrop2]
              have ih := readBody_run_and_replay (lg := lg) p env H body ds reqBody rops hval hreq hto k' (i + 1 + skip)
                top base c₀ r₀ tail (by omega) hjb hdj hmx
              refine ⟨fun hn => ih.1 hn, fun s1 hs1 => ?_⟩
              obtain ⟨eFin, hstk, hrds, hle1, hlen1, htail, hrep⟩ := ih.2 s1 hs1
              refine ⟨eFin, hstk, hrds, hle1, hlen1, htail, fun c₂ r₂ hle2 hlen2 => ?_⟩
              exact hrep c₂ r₂ hle2 hlen2
            · -- All other instructions come from `pureOpEffect`
              obtain ⟨req, delta, hpe, hreqLen, hnonneg, hdnext⟩ :=
                validOpAt_pure (fun s hs => hbr ⟨s, hs⟩)
                  (fun s hs => hjm ⟨s, hs⟩) hdi hvop
              have ⟨_, hspec⟩ := pureOp_props (lg := lg) hpe
              have ⟨hskMax, hstep⟩ := hspec p env op' rops[i] hopm hrop
              have hst := hstep H top base c₀ r₀ hreqLen hnonneg
              rw [runR]
              cases hx : rops[i].exec H { stack := top ++ base, cache := c₀, reads := r₀, ckpts := lg } with
              | none =>
                  refine ⟨fun _ => by rw [runR]; simp [hx], fun s1 hs1 => by simp at hs1⟩
              | some sk =>
                  obtain ⟨s', skip⟩ := sk
                  obtain ⟨rfl, top', hstk', hlen', hrds', hle0', hlen0', hrep1⟩ := hst s' skip hx
                  by_cases hmx' : maxStackHeight < top'.length + base.length
                  · have hmxs : s'.stack.length > maxStackHeight := by simp [hstk', hmx']
                    refine ⟨fun _ => by rw [runR]; simp [hx, hmxs], fun s1 hs1 => by simp [hmxs] at hs1⟩
                  · have hmxOk : top'.length + base.length ≤ maxStackHeight := Nat.le_of_not_lt hmx'
                    have hmxs : ¬ (top'.length + base.length > maxStackHeight) := by omega
                    have hdz : (rops.drop (i + 1)).drop 0 = rops.drop (i + 1) := List.drop_zero
                    have hdzt : (rops.drop (i + 1) ++ tail).drop 0 = rops.drop (i + 1) ++ tail := List.drop_zero
                    -- a pure instruction is not `ckpt`: the checkpoint log is as it was
                    have hlg' : s'.ckpts = lg := exec_ckpts_eq H (fun e => by
                      have hop := toR_ckpt hopm (e ▸ hrop)
                      rw [hop] at hpe; simp [pureOpEffect] at hpe) hx
                    rcases s' with ⟨s'stk, s'c, s'r, s'l⟩
                    simp only at hstk' hrds' hle0' hlen0' hrep1 hlg'
                    subst s'stk; subst s'r; subst s'l
                    simp only [Option.bind_eq_bind, Option.bind_some, Nat.not_lt_zero, ite_false,
                      List.length_append, hmxs, hdz]
                    have ih := readBody_run_and_replay (lg := lg) p env H body ds reqBody rops hval hreq hto k' (i + 1)
                      top' base s'c r₀ tail (by omega) (by omega) (by simpa [hlen'] using hdnext) hmxOk
                    refine ⟨fun hn => by rw [runR]; simp [hx, hmxs, hdzt, ih.1 hn], fun s1 hs1 => ?_⟩
                    obtain ⟨eFin, hstk1, hrds1, hle1, hlen1, htail, hrep⟩ := ih.2 s1 hs1
                    refine ⟨eFin, hstk1, hrds1, CacheLe.trans hle0' hle1, hlen1.trans hlen0', ?_, ?_⟩
                    · rw [runR]; simp [hx, hmxs, hdzt, htail]
                    · intro c₂ r₂ hle2 hlen2
                      have hle'2 := CacheLe.trans hle1 hle2
                      have hlen'2 : c₂.length = s'c.length := hlen2.trans hlen1
                      have hr2 := hrep1 c₂ r₂ hle'2 hlen'2
                      have hmxs2 : ¬ (top'.length + base.length > maxStackHeight) := by omega
                      have ⟨ha, hb⟩ := hrep c₂ r₂ hle2 hlen2
                      constructor
                      · rw [runR]; simp [hr2, hmxs2, ha]
                      · rw [runR]; simp [hr2, hmxs2, hdzt, hb]

/-! ## Section 4: `reads` generalization, read-count bounds, and `dupReadBlock_collapse` -/

private theorem idxWalk_reads_gen (cached pushPath : Bool) :
    ∀ (keys : List Entry) (stk : List Entry) (c : Cache) (r₁ r₂ : List AV) (curr : Entry),
      (idxWalk cached pushPath keys { stack := stk, cache := c, reads := r₁, ckpts := lg } curr = none →
        idxWalk cached pushPath keys { stack := stk, cache := c, reads := r₂, ckpts := lg } curr = none) ∧
      (∀ s' : VmState,
        idxWalk cached pushPath keys { stack := stk, cache := c, reads := r₁, ckpts := lg } curr = some s' →
        s'.reads = r₁ ∧
        idxWalk cached pushPath keys { stack := stk, cache := c, reads := r₂, ckpts := lg } curr =
          some { stack := s'.stack, cache := s'.cache, reads := r₂, ckpts := s'.ckpts })
  | [], stk, c, r₁, r₂, curr => by
      simp only [idxWalk, VmState.push, Option.some.injEq]
      refine ⟨(fun h => nomatch h), fun s' hs => ?_⟩
      subst hs; exact ⟨rfl, rfl⟩
  | key :: rest, stk, c, r₁, r₂, curr => by
      simp only [idxWalk, Option.bind_eq_bind]
      cases hcell : key.val.asCell with
      | none => simp
      | some kv =>
          simp only [Option.bind_some]
          let stk' := if pushPath = true then { val := key.val, strong := key.strong, key := none } :: curr :: stk else stk
          have hstk1 : (if pushPath = true then ({ stack := stk, cache := c, reads := r₁, ckpts := lg } : VmState).push curr |>.push { val := key.val, strong := key.strong, key := none } else { stack := stk, cache := c, reads := r₁, ckpts := lg }) =
              { stack := stk', cache := c, reads := r₁, ckpts := lg } := by
            by_cases hp : pushPath = true <;> simp [stk', hp, VmState.push]
          have hstk2 : (if pushPath = true then ({ stack := stk, cache := c, reads := r₂, ckpts := lg } : VmState).push curr |>.push { val := key.val, strong := key.strong, key := none } else { stack := stk, cache := c, reads := r₂, ckpts := lg }) =
              { stack := stk', cache := c, reads := r₂, ckpts := lg } := by
            by_cases hp : pushPath = true <;> simp [stk', hp, VmState.push]
          rw [hstk1, hstk2]
          dsimp only
          cases h1 : idxOne c curr kv cached with
          | none => simp
          | some p =>
              obtain ⟨c₁, next⟩ := p
              simp only [Option.bind_some]
              exact idxWalk_reads_gen cached pushPath rest stk' c₁ r₁ r₂ next

private theorem idxWalk_bind_reads_gen (cached pp : Bool) (p : List Entry) (stk : List Entry) (c : Cache)
    (r₁ r₂ : List AV) (e : Entry) :
    ((idxWalk cached pp p { stack := stk, cache := c, reads := r₁, ckpts := lg } e).bind (fun s => some (s, 0)) = none →
      (idxWalk cached pp p { stack := stk, cache := c, reads := r₂, ckpts := lg } e).bind (fun s => some (s, 0)) = none) ∧
    (∀ s' skip,
      (idxWalk cached pp p { stack := stk, cache := c, reads := r₁, ckpts := lg } e).bind (fun s => some (s, 0)) = some (s', skip) →
      ∃ delta : List AV, delta.length = 0 ∧ s'.reads = r₁ ++ delta ∧
        (idxWalk cached pp p { stack := stk, cache := c, reads := r₂, ckpts := lg } e).bind (fun s => some (s, 0)) =
          some ({ stack := s'.stack, cache := s'.cache, reads := r₂ ++ delta, ckpts := s'.ckpts }, skip)) := by
  have h12 := idxWalk_reads_gen (lg := lg) cached pp p stk c r₁ r₂ e
  constructor
  · intro hn
    cases hres : idxWalk cached pp p { stack := stk, cache := c, reads := r₁, ckpts := lg } e with
    | none => rw [h12.1 hres]; rfl
    | some _ => simp [hres] at hn
  · intro s' skip hex
    cases hres : idxWalk cached pp p { stack := stk, cache := c, reads := r₁, ckpts := lg } e with
    | none => simp [hres] at hex
    | some s1 =>
        simp only [hres, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hex
        obtain ⟨rfl, rfl⟩ := hex
        obtain ⟨hrd, h2⟩ := h12.2 s1 hres
        exact ⟨[], rfl, by simp [hrd], by rw [h2]; simp⟩

private theorem insLoop_reads_gen (cached : Bool) :
    ∀ (n : Nat) (stk : List Entry) (c : Cache) (r₁ r₂ : List AV) (curr : Entry) (cc : CTree),
      (insLoop cached n { stack := stk, cache := c, reads := r₁, ckpts := lg } curr cc = none →
        insLoop cached n { stack := stk, cache := c, reads := r₂, ckpts := lg } curr cc = none) ∧
      (∀ (s' : VmState) (curr' : Entry) (cc' : CTree),
        insLoop cached n { stack := stk, cache := c, reads := r₁, ckpts := lg } curr cc = some (s', curr', cc') →
        s'.reads = r₁ ∧
        insLoop cached n { stack := stk, cache := c, reads := r₂, ckpts := lg } curr cc =
          some ({ stack := s'.stack, cache := s'.cache, reads := r₂, ckpts := s'.ckpts }, curr', cc'))
  | 0, stk, c, r₁, r₂, curr, cc => by
      simp only [insLoop, Option.some.injEq, Prod.mk.injEq]
      refine ⟨(fun h => nomatch h), fun s' curr' cc' hs => ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | n + 1, stk, c, r₁, r₂, curr, cc => by
      rcases stk with _ | ⟨kE, _ | ⟨contE, stkRest⟩⟩
      · simp [insLoop, VmState.pop]
      · simp [insLoop, VmState.pop]
      · simp only [insLoop, VmState.pop, Option.bind_eq_bind, Option.bind_some]
        cases hk : kE.val.asCell with
        | none => simp
        | some kv =>
            simp only [Option.bind_some]
            cases contE.val with
            | array es =>
                simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
                cases hi : kv.toU8 with
                | none => simp
                | some i =>
                    by_cases hlt : i < es.length
                    · simp only [hlt, ite_true, Option.bind_some]
                      exact insLoop_reads_gen cached n stkRest c r₁ r₂
                        { val := .array (es.set i curr.val), strong := curr.strong && contE.strong, key := curr.key }
                        (insCache (c.get contE.key) kv cc)
                    · simp [hlt]
            | map m =>
                by_cases hmiss : (cached && !c.contains (contE.key.push kv)) = true
                · simp only [Bool.not_false, Bool.and_true, hmiss, ite_true]
                  dsimp only [Option.bind]
                  exact ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩
                · simp only [Bool.not_false, Bool.and_true, hmiss, Bool.false_eq_true, ite_false]
                  exact insLoop_reads_gen cached n stkRest c r₁ r₂
                    { val := .map (assocSet kv curr.val m), strong := curr.strong && contE.strong, key := curr.key }
                    (insCache (c.get contE.key) kv cc)
            | bmt h leaves =>
                by_cases hmiss : (cached && !c.contains (contE.key.push kv)) = true
                · simp only [Bool.not_false, Bool.and_true, hmiss, ite_true]
                  dsimp only [Option.bind]
                  exact ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩
                · simp only [Bool.not_false, Bool.and_true, hmiss, Bool.false_eq_true, ite_false]
                  cases hi : kv.toU64 with
                  | none => simp
                  | some i =>
                      by_cases hbd : h < 64 ∧ 2 ^ h ≤ i
                      · simp [hbd]
                      · simp only [ite_eq_right hbd, Option.bind_some]
                        cases hcc : curr.val.asCell with
                        | none => dsimp only [Option.bind]; exact ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩
                        | some cv =>
                            simp only [Option.bind_some]
                            cases hsh : cv.toHash with
                            | none => dsimp only [Option.bind]; exact ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩
                            | some hash =>
                                simp only [Option.bind_some]
                                exact insLoop_reads_gen cached n stkRest c r₁ r₂
                                  { val := .bmt h (assocSet i hash leaves), strong := curr.strong && contE.strong, key := curr.key }
                                  (insCache (c.get contE.key) kv cc)
            | null | cell _ =>
                by_cases hmiss : (cached && !c.contains (contE.key.push kv)) = true
                · simp only [Bool.not_false, Bool.and_true, hmiss, ite_true]
                  dsimp only [Option.bind]
                  exact ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩
                · simp only [Bool.not_false, Bool.and_true, hmiss, Bool.false_eq_true, ite_false]
                  dsimp only [Option.bind]
                  exact ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩

private def isPopeqR : ROp → Nat
  | .popeq _ => 1
  | _ => 0

private theorem rop_exec_reads_gen (H : Hooks) (r : ROp) (stk : List Entry) (c : Cache) (r₁ r₂ : List AV) :
    (r.exec H { stack := stk, cache := c, reads := r₁, ckpts := lg } = none →
      r.exec H { stack := stk, cache := c, reads := r₂, ckpts := lg } = none) ∧
    (∀ s' skip,
      r.exec H { stack := stk, cache := c, reads := r₁, ckpts := lg } = some (s', skip) →
      ∃ delta : List AV,
        delta.length = isPopeqR r ∧
        s'.reads = r₁ ++ delta ∧
        r.exec H { stack := stk, cache := c, reads := r₂, ckpts := lg } =
          some ({ stack := s'.stack, cache := s'.cache, reads := r₂ ++ delta, ckpts := s'.ckpts }, skip)) := by
  cases r with
  | popeq cb =>
      by_cases hs : stk.length < (ROp.popeq cb).stackReq
      · simp [ROp.exec, hs]
      · rcases stk with _ | ⟨e, es⟩
        · simp [ROp.stackReq] at hs
        · cases hc : e.val.asCell with
          | none => simp [ROp.exec, VmState.popCell, VmState.pop, hc, Option.bind_eq_bind]
          | some v =>
              simp only [ROp.exec, hs, ite_false, VmState.popCell, VmState.pop, hc,
                Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
              refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
              obtain ⟨rfl, rfl⟩ := hex
              exact ⟨[v], rfl, rfl, rfl, rfl⟩
  | idx cached pp path =>
      by_cases hs : stk.length < (ROp.idx cached pp path).stackReq
      · simp [ROp.exec, hs]
      · simp only [ROp.exec, hs, ite_false, VmState.pop, Option.bind_eq_bind]
        split
        · rename_i _ e es _
          simp only [Option.bind_some, Option.pure_def]
          exact idxWalk_bind_reads_gen cached pp _ es c r₁ r₂ e
        · simp
  | ins cached n =>
      by_cases hs : stk.length < (ROp.ins cached n).stackReq
      · simp [ROp.exec, hs]
      · rcases stk with _ | ⟨e, es⟩
        · simp [ROp.stackReq] at hs
        · simp only [ROp.exec, hs, ite_false, VmState.pop, Option.bind_eq_bind, Option.bind_some]
          have hins := insLoop_reads_gen (lg := lg) cached n es c r₁ r₂ e (c.get e.key)
          constructor
          · intro hn
            cases hres : insLoop cached n { stack := es, cache := c, reads := r₁, ckpts := lg } e (c.get e.key) with
            | none => rw [hins.1 hres]; rfl
            | some _ => simp [hres] at hn
          · intro s' skip hex
            cases hres : insLoop cached n { stack := es, cache := c, reads := r₁, ckpts := lg } e (c.get e.key) with
            | none => simp [hres] at hex
            | some p =>
                obtain ⟨s1, curr1, t1⟩ := p
                simp only [hres, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hex
                obtain ⟨rfl, rfl⟩ := hex
                obtain ⟨hrd, h2⟩ := hins.2 s1 curr1 t1 hres
                refine ⟨[], rfl, by simp [hrd], ?_⟩
                simp [h2]
  | rem cb =>
      by_cases hs : stk.length < (ROp.rem cb).stackReq
      · simp [ROp.exec, hs]
      · rcases stk with _ | ⟨kE, _ | ⟨contE, es⟩⟩
        · simp [ROp.stackReq] at hs
        · simp [ROp.stackReq] at hs
        · simp only [ROp.exec, hs, ite_false, VmState.popCell, VmState.pop, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
          cases hkc : kE.val.asCell with
          | none => simp
          | some kv =>
              simp only [Option.bind_some]
              by_cases hc : (cb && !c.contains (contE.key.push kv)) = true
              · simp only [hc, ite_true]
                dsimp only [Option.bind]
                exact ⟨fun _ => rfl, fun _ _ h => by cases h⟩
              · simp only [hc, Bool.false_eq_true, ite_false]
                cases contE.val with
                | map m =>
                    simp only [VmState.push, Option.some.injEq, Prod.mk.injEq]
                    refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
                    obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
                | bmt h leaves =>
                    cases hi : kv.toU64 with
                    | none => simp
                    | some i =>
                        by_cases hbd : h < 64 ∧ 2 ^ h ≤ i
                        · simp [hbd]
                        · simp only [ite_eq_right hbd, Option.bind_some, VmState.push, Option.some.injEq, Prod.mk.injEq]
                          refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
                          obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
                | null | cell _ | array _ => simp
  | ckpt =>
      by_cases hs : stk.length < ROp.ckpt.stackReq
      · simp [ROp.exec, hs]
      · simp only [ROp.exec, hs, ite_false, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
        refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
        obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp [VmState.snapshot]⟩
  | push st v =>
      by_cases hs : stk.length < (ROp.push st v).stackReq
      · simp [ROp.exec, hs]
      · simp only [ROp.exec, hs, ite_false, VmState.push, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
        refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
        obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
  | jmp skip =>
      by_cases hs : stk.length < (ROp.jmp skip).stackReq
      · simp [ROp.exec, hs]
      · simp only [ROp.exec, hs, ite_false, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
        refine ⟨(fun h => nomatch h), fun s' skip' hex => ?_⟩
        obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
  | dup n =>
      by_cases hs : stk.length < (ROp.dup n).stackReq
      · simp [ROp.exec, hs]
      · cases hg : stk[n]? with
        | none => simp [ROp.exec, hs, hg, Option.bind_eq_bind]
        | some e =>
            simp only [ROp.exec, hs, ite_false, hg, Option.bind_eq_bind, Option.bind_some,
              VmState.push, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
            refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
            obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
  | swap n =>
      by_cases hs : stk.length < (ROp.swap n).stackReq
      · simp [ROp.exec, hs]
      · cases hg0 : stk[0]? with
        | none => simp [ROp.exec, hs, hg0, Option.bind_eq_bind]
        | some a =>
            cases hgn : stk[n + 1]? with
            | none => simp [ROp.exec, hs, hg0, hgn, Option.bind_eq_bind]
            | some b =>
                simp only [ROp.exec, hs, ite_false, hg0, hgn, Option.bind_eq_bind, Option.bind_some,
                  Option.pure_def, Option.some.injEq, Prod.mk.injEq]
                refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
                obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
  | pop =>
      by_cases hs : stk.length < ROp.pop.stackReq
      · simp [ROp.exec, hs]
      · rcases stk with _ | ⟨e, es⟩
        · simp [ROp.stackReq] at hs
        · simp only [ROp.exec, hs, ite_false, VmState.pop, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, Option.some.injEq, Prod.mk.injEq]
          refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
          obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
  | log =>
      by_cases hs : stk.length < ROp.log.stackReq
      · simp [ROp.exec, hs]
      · rcases stk with _ | ⟨e, es⟩
        · simp [ROp.stackReq] at hs
        · simp only [ROp.exec, hs, ite_false, VmState.pop, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, Option.some.injEq, Prod.mk.injEq]
          refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
          obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
  | branch skip =>
      by_cases hs : stk.length < (ROp.branch skip).stackReq
      · simp [ROp.exec, hs]
      · rcases stk with _ | ⟨e, es⟩
        · simp [ROp.stackReq] at hs
        · cases hc : e.val.asCell with
          | none => simp [ROp.exec, VmState.popCell, VmState.pop, hc, Option.bind_eq_bind]
          | some cv =>
              simp only [ROp.exec, hs, ite_false, VmState.popCell, VmState.pop, hc,
                Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
              refine ⟨(fun h => nomatch h), fun s' skip' hex => ?_⟩
              obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
  | type =>
      by_cases hs : stk.length < ROp.type.stackReq
      · simp [ROp.exec, hs]
      · rcases stk with _ | ⟨e, es⟩
        · simp [ROp.stackReq] at hs
        · simp only [ROp.exec, hs, ite_false, VmState.pop, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          cases ht : typeTag e.val with
          | none => simp
          | some t =>
              simp only [Option.bind_some, VmState.pushNew, VmState.push, Option.some.injEq, Prod.mk.injEq]
              refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
              obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
  | size =>
      by_cases hs : stk.length < ROp.size.stackReq
      · simp [ROp.exec, hs]
      · rcases stk with _ | ⟨e, es⟩
        · simp [ROp.stackReq] at hs
        · simp only [ROp.exec, hs, ite_false, VmState.pop, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          cases e.val with
          | map m =>
              simp only [VmState.pushNew, VmState.push, Option.some.injEq, Prod.mk.injEq]
              refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
              obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
          | bmt h leaves =>
              simp only [VmState.pushNew, VmState.push, Option.some.injEq, Prod.mk.injEq]
              refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
              obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
          | array es' =>
              simp only [VmState.pushNew, VmState.push, Option.some.injEq, Prod.mk.injEq]
              refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
              obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
          | null | cell _ => simp
  | neg =>
      by_cases hs : stk.length < ROp.neg.stackReq
      · simp [ROp.exec, hs]
      · rcases stk with _ | ⟨e, es⟩
        · simp [ROp.stackReq] at hs
        · simp only [ROp.exec, hs, ite_false, VmState.popBool, VmState.popCell, VmState.pop,
            Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          cases e.val.asCell with
          | none => simp
          | some cv =>
              simp only [Option.bind_some]
              cases cv.toBool with
              | none => simp
              | some b =>
                  simp only [Option.bind_some, VmState.pushNew, VmState.push]
                  refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at hex
                  obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
  | root =>
      by_cases hs : stk.length < ROp.root.stackReq
      · simp [ROp.exec, hs]
      · rcases stk with _ | ⟨e, es⟩
        · simp [ROp.stackReq] at hs
        · simp only [ROp.exec, hs, ite_false, VmState.pop, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          cases e.val with
          | bmt h leaves =>
              cases hrt : H.root h leaves with
              | none => simp [hrt]
              | some r =>
                  simp only [hrt, Option.bind_some, VmState.pushNew, VmState.push]
                  refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at hex
                  obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
          | _ => dsimp only [Option.bind]; exact ⟨fun _ => rfl, fun _ _ h => by cases h⟩
  | addi imm =>
      by_cases hs : stk.length < (ROp.addi imm).stackReq
      · simp [ROp.exec, hs]
      · rcases stk with _ | ⟨e, es⟩
        · simp [ROp.stackReq] at hs
        · simp only [ROp.exec, hs, ite_false, VmState.popU64, VmState.popCell, VmState.pop,
            Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          cases e.val.asCell with
          | none => simp
          | some cv =>
              simp only [Option.bind_some]
              cases cv.toU64 with
              | none => simp
              | some a =>
                  simp only [Option.bind_some]
                  by_cases hlt : a + imm < 2 ^ 64
                  · simp only [hlt, ite_true, VmState.pushNew, VmState.push]
                    refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
                    simp only [Option.some.injEq, Prod.mk.injEq] at hex
                    obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
                  · simp [hlt]
  | subi imm =>
      by_cases hs : stk.length < (ROp.subi imm).stackReq
      · simp [ROp.exec, hs]
      · rcases stk with _ | ⟨e, es⟩
        · simp [ROp.stackReq] at hs
        · simp only [ROp.exec, hs, ite_false, VmState.popU64, VmState.popCell, VmState.pop,
            Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          cases e.val.asCell with
          | none => simp
          | some cv =>
              simp only [Option.bind_some]
              cases cv.toU64 with
              | none => simp
              | some a =>
                  simp only [Option.bind_some]
                  by_cases hle : imm ≤ a
                  · simp only [hle, ite_true, VmState.pushNew, VmState.push]
                    refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
                    simp only [Option.some.injEq, Prod.mk.injEq] at hex
                    obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
                  · simp [hle]
  | eq =>
      by_cases hs : stk.length < ROp.eq.stackReq
      · simp [ROp.exec, hs]
      · rcases stk with _ | ⟨e₁, _ | ⟨e₂, es⟩⟩
        · simp [ROp.stackReq] at hs
        · simp [ROp.stackReq] at hs
        · simp only [ROp.exec, hs, ite_false, VmState.popCell, VmState.pop,
            Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          cases e₁.val.asCell with
          | none => simp
          | some a =>
              simp only [Option.bind_some]
              cases e₂.val.asCell with
              | none => simp
              | some b =>
                  simp only [Option.bind_some]
                  cases decide (a.size ≤ 64) <;> cases decide (b.size ≤ 64)
                  · dsimp only [Option.bind]; exact ⟨fun _ => rfl, fun _ _ h => by cases h⟩
                  · simp only [VmState.pushNew, VmState.push]
                    refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
                    simp only [Option.some.injEq, Prod.mk.injEq] at hex
                    obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
                  · simp only [VmState.pushNew, VmState.push]
                    refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
                    simp only [Option.some.injEq, Prod.mk.injEq] at hex
                    obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
                  · simp only [VmState.pushNew, VmState.push]
                    refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
                    simp only [Option.some.injEq, Prod.mk.injEq] at hex
                    obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
  | lt | add | sub =>
      by_cases hs : stk.length < 2
      · simp [ROp.exec, ROp.stackReq, hs]
      · rcases stk with _ | ⟨e₁, _ | ⟨e₂, es⟩⟩
        · simp at hs
        · simp at hs
        · simp only [ROp.exec, ROp.stackReq, hs, ite_false, VmState.popU64, VmState.popCell, VmState.pop,
            Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          cases e₁.val.asCell with
          | none => simp
          | some c1 =>
              simp only [Option.bind_some]
              cases c1.toU64 with
              | none => simp
              | some a =>
                  simp only [Option.bind_some]
                  cases e₂.val.asCell with
                  | none => simp
                  | some c2 =>
                      simp only [Option.bind_some]
                      cases c2.toU64 with
                      | none => simp
                      | some b =>
                          simp only [Option.bind_some, VmState.pushNew, VmState.push]
                          try split
                          all_goals
                            first
                            | exact ⟨(fun _ => rfl), fun _ _ h => by cases h⟩
                            | exact ⟨(fun h => nomatch h), fun s' skip hex => by
                                simp only [Option.some.injEq, Prod.mk.injEq] at hex
                                obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩⟩
  | and | or =>
      by_cases hs : stk.length < 2
      · simp [ROp.exec, ROp.stackReq, hs]
      · rcases stk with _ | ⟨e₁, _ | ⟨e₂, es⟩⟩
        · simp at hs
        · simp at hs
        · simp only [ROp.exec, ROp.stackReq, hs, ite_false, VmState.popBool, VmState.popCell, VmState.pop,
            Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          cases e₁.val.asCell with
          | none => simp
          | some c1 =>
              simp only [Option.bind_some]
              cases c1.toBool with
              | none => simp
              | some a =>
                  simp only [Option.bind_some]
                  cases e₂.val.asCell with
                  | none => simp
                  | some c2 =>
                      simp only [Option.bind_some]
                      cases c2.toBool with
                      | none => simp
                      | some b =>
                          simp only [Option.bind_some, VmState.pushNew, VmState.push]
                          refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
                          simp only [Option.some.injEq, Prod.mk.injEq] at hex
                          obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
  | member =>
      by_cases hs : stk.length < ROp.member.stackReq
      · simp [ROp.exec, hs]
      · rcases stk with _ | ⟨e₁, _ | ⟨e₂, es⟩⟩
        · simp [ROp.stackReq] at hs
        · simp [ROp.stackReq] at hs
        · simp only [ROp.exec, hs, ite_false, VmState.popCell, VmState.pop,
            Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          cases e₁.val.asCell with
          | none => simp
          | some k =>
              simp only [Option.bind_some]
              cases e₂.val with
              | map m =>
                  simp only [VmState.pushNew, VmState.push]
                  refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at hex
                  obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
              | _ => dsimp only [Option.bind]; exact ⟨fun _ => rfl, fun _ _ h => by cases h⟩
  | concat _ n =>
      by_cases hs : stk.length < 2
      · simp [ROp.exec, ROp.stackReq, hs]
      · rcases stk with _ | ⟨e₁, _ | ⟨e₂, es⟩⟩
        · simp at hs
        · simp at hs
        · simp only [ROp.exec, ROp.stackReq, hs, ite_false, VmState.popCell, VmState.pop,
            Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          by_cases hbd : n > cellBound
          · simp [hbd]
          · simp only [ite_eq_right hbd]
            cases e₁.val.asCell with
            | none => simp
            | some a =>
                simp only [Option.bind_some]
                cases e₂.val.asCell with
                | none => simp
                | some b =>
                    simp only [Option.bind_some]
                    by_cases hsz : a.size + b.size ≤ n
                    · simp only [hsz, ite_true, VmState.pushNew, VmState.push]
                      refine ⟨(fun h => nomatch h), fun s' skip hex => ?_⟩
                      simp only [Option.some.injEq, Prod.mk.injEq] at hex
                      obtain ⟨rfl, rfl⟩ := hex; exact ⟨[], rfl, by simp, by simp⟩
                    · simp [hsz]

private def countPopeq : List ROp → Nat
  | [] => 0
  | r :: rs => isPopeqR r + countPopeq rs

private theorem countPopeq_append (a b : List ROp) :
    countPopeq (a ++ b) = countPopeq a + countPopeq b := by
  induction a with | nil => simp [countPopeq] | cons x xs ih => simp [countPopeq, ih, Nat.add_assoc]

private theorem countPopeq_drop (n : Nat) : ∀ (l : List ROp), countPopeq (l.drop n) ≤ countPopeq l
  | [] => by simp [countPopeq]
  | x :: xs => by
      cases n with
      | zero => simp [countPopeq]
      | succ k => have := countPopeq_drop k xs; simp [countPopeq]; omega

private theorem runR_reads_gen (H : Hooks) :
    ∀ (k : Nat) (rops : List ROp) (stk : List Entry) (c : Cache) (r₁ r₂ : List AV),
      rops.length ≤ k →
      (runR H rops { stack := stk, cache := c, reads := r₁, ckpts := lg } = none →
        runR H rops { stack := stk, cache := c, reads := r₂, ckpts := lg } = none) ∧
      (∀ s' : VmState,
        runR H rops { stack := stk, cache := c, reads := r₁, ckpts := lg } = some s' →
        ∃ delta : List AV,
          delta.length ≤ countPopeq rops ∧
          s'.reads = r₁ ++ delta ∧
          runR H rops { stack := stk, cache := c, reads := r₂, ckpts := lg } =
            some { stack := s'.stack, cache := s'.cache, reads := r₂ ++ delta, ckpts := s'.ckpts })
  | k, [], stk, c, r₁, r₂, _ => by
      have hr0 : ∀ s, runR H [] s = some s := fun _ => by unfold runR; rfl
      rw [hr0, hr0]
      refine ⟨(fun h => nomatch h), fun s' hs => ?_⟩
      simp only [Option.some.injEq] at hs; subst hs
      exact ⟨[], by simp, by simp, by simp⟩
  | 0, _ :: _, _, _, _, _, hk => by simp at hk
  | k + 1, op :: rest, stk, c, r₁, r₂, hk => by
      have h1 := rop_exec_reads_gen (lg := lg) H op stk c r₁ r₂
      rw [runR, runR]
      cases hx : op.exec H { stack := stk, cache := c, reads := r₁, ckpts := lg } with
      | none =>
          rw [h1.1 hx]
          simp
      | some sk =>
          obtain ⟨s', skip⟩ := sk
          obtain ⟨d1, hd1len, hrds', hx2⟩ := h1.2 s' skip hx
          rw [hx2]
          simp only [Option.bind_eq_bind, Option.bind_some]
          by_cases hlen : skip > rest.length
          · simp [hlen]
          · by_cases hmx : s'.stack.length > maxStackHeight
            · simp [hlen, hmx]
            · simp only [hlen, ite_false, hmx]
              have hlenDrop : (rest.drop skip).length ≤ k := by simp; simp at hk; omega
              have ih := runR_reads_gen (lg := s'.ckpts) H k (rest.drop skip) s'.stack s'.cache (r₁ ++ d1) (r₂ ++ d1) hlenDrop
              rw [show s' = { stack := s'.stack, cache := s'.cache, reads := r₁ ++ d1, ckpts := s'.ckpts } from by
                cases s'; simp at hrds'; simp [hrds']]
              refine ⟨fun hn => ih.1 hn, fun sFin hsFin => ?_⟩
              obtain ⟨d2, hd2len, hrds2, h2⟩ := ih.2 sFin hsFin
              have hcd := countPopeq_drop skip rest
              refine ⟨d1 ++ d2, ?_, ?_, ?_⟩
              · simp [countPopeq]; omega
              · simpa [List.append_assoc] using hrds2
              · simpa [List.append_assoc] using h2

private theorem popeqAligns_append (a b : List (Op Fr)) :
    popeqAligns (a ++ b) = popeqAligns a ++ popeqAligns b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      cases x <;> simp [popeqAligns, ih, List.cons_append]

private theorem op_toR_isPopeq :
    ∀ {op : Op Fr} {r : ROp}, Op.toR op = some r → isPopeqR r = (match op with | .popeq _ _ _ => 1 | _ => 0)
  | .addi iv, _, h => by
      simp only [Op.toR, Option.bind_eq_bind] at h
      cases h1 : immOf iv <;> simp [h1] at h; subst h; rfl
  | .subi iv, _, h => by
      simp only [Op.toR, Option.bind_eq_bind] at h
      cases h1 : immOf iv <;> simp [h1] at h; subst h; rfl
  | .push _ kv, _, h => by
      simp only [Op.toR, Option.bind_eq_bind] at h
      cases h1 : AV.ofAligned kv <;> simp [h1] at h; subst h; rfl
  | .idx _ _ path, _, h => by
      simp only [Op.toR, Option.bind_eq_bind] at h
      cases h1 : List.mapM AV.ofAligned path <;> simp [h1] at h; subst h; rfl
  | .pushState _ lv, _, h => by
      simp only [Op.toR, Option.bind_eq_bind] at h
      cases h1 : SV.ofLit lv <;> simp [h1] at h; subst h; rfl
  | .idxStack pre, _, h => by
      simp only [Op.toR, Option.bind_eq_bind] at h
      cases h1 : List.mapM AV.ofAligned pre <;> simp [h1] at h; subst h; rfl
  | .lt, _, h | .eq, _, h | .type, _, h | .size, _, h | .and, _, h | .or, _, h | .neg, _, h
  | .log, _, h | .root, _, h | .pop, _, h | .add, _, h | .sub, _, h | .member, _, h | .ckpt, _, h
  | .popeq _ _ _, _, h | .pushNull _, _, h | .rem _, _, h | .dup _, _, h | .swap _, _, h
  | .ins _ _, _, h | .branch _, _, h | .jmp _, _, h | .concat _, _, h | .concatCached _, _, h => by
      simp [Op.toR] at h; subst h; rfl

private theorem countPopeq_eq_popeqAligns :
    ∀ {req : List (Op Fr)} {rops : List ROp},
      req.mapM Op.toR = some rops → countPopeq rops = (popeqAligns req).length
  | [], _, h => by simp at h; subst h; rfl
  | op :: rest, rops, h => by
      simp only [List.mapM_cons, Option.bind_eq_bind] at h
      cases ht : Op.toR op with
      | none => simp [ht] at h
      | some r =>
          simp only [ht, Option.bind_some] at h
          cases hr : rest.mapM Op.toR with
          | none => simp [hr] at h
          | some rs =>
              simp only [hr, Option.bind_some, Option.pure_def, Option.some.injEq] at h
              subst h
              have ih := countPopeq_eq_popeqAligns hr
              have hpop := op_toR_isPopeq ht
              cases op <;> simp [countPopeq, hpop, popeqAligns, ih, Nat.add_comm]

private theorem readBack_length_eq :
    ∀ {as : List (List AlignAtom)} {vs : List AV} {f : List Fr},
      readBack as vs = some f → as.length = vs.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [readBack] at h
  | _ :: _, [], _, h => by simp [readBack] at h
  | a :: as, v :: vs, f, h => by
      rw [readBack.eq_2] at h
      simp only [Option.bind_eq_bind] at h
      cases hf : fieldsOf a v.atoms with
      | none => simp [hf] at h
      | some f1 =>
          simp only [hf, Option.bind_some] at h
          cases hr : readBack as vs with
          | none => simp [hr] at h
          | some f2 => simp [readBack_length_eq hr]

private theorem readBack_append :
    ∀ {as₁ as₂ : List (List AlignAtom)} {vs₁ vs₂ : List AV},
      as₁.length = vs₁.length →
      readBack (as₁ ++ as₂) (vs₁ ++ vs₂) =
        (readBack as₁ vs₁).bind fun f₁ => (readBack as₂ vs₂).map fun f₂ => f₁ ++ f₂
  | [], as₂, [], vs₂, _ => by simp [readBack.eq_1]
  | a :: as₁, as₂, v :: vs₁, vs₂, hlen => by
      simp only [List.cons_append, readBack.eq_2, Option.bind_eq_bind]
      have ih := readBack_append (as₂ := as₂) (vs₂ := vs₂) (by simp at hlen; exact hlen)
      cases hf : fieldsOf a v.atoms with
      | none => simp
      | some f1 =>
          simp only [Option.bind_some, Option.pure_def, ih]
          cases readBack as₁ vs₁ with
          | none => simp
          | some rest1 =>
              cases readBack as₂ vs₂ with
              | none => simp
              | some rest2 => simp [List.append_assoc]

private theorem dupReadBlock_collapse (p : Prims) (env : Env) (H : Hooks)
    (body : List (Op Expr)) (ds : List (Option Nat)) (reqBody : List (Op Fr)) (rbody : List ROp)
    (hval : validDepths body ds = true)
    (hreq : Exec.request p env body = some reqBody) (hto : reqBody.mapM Op.toR = some rbody)
    (c₁ c₂ : Bool) (rtail : List ROp) (s : VmState) :
    let rblk₁ := .dup 0 :: rbody ++ [.popeq c₁]
    let rblk₂ := .dup 0 :: rbody ++ [.popeq c₂]
    (runR H (rblk₁ ++ rblk₂ ++ rtail) s = none ↔ runR H (rblk₁ ++ rtail) s = none) ∧
    (∀ s₁ s₂ : VmState,
      runR H (rblk₁ ++ rblk₂ ++ rtail) s = some s₁ →
      runR H (rblk₁ ++ rtail) s = some s₂ →
      ∃ (vFin : AV) (delta : List AV),
        delta.length ≤ countPopeq rtail ∧
        s₁.stack = s₂.stack ∧
        s₁.cache = s₂.cache ∧
        s₁.reads = s.reads ++ [vFin, vFin] ++ delta ∧
        s₂.reads = s.reads ++ [vFin] ++ delta ∧
        s₁.ckpts = s₂.ckpts) := by
  intro rblk₁ rblk₂
  have hd0 : ds[0]? = some (some 1) := by
    simp only [validDepths, Bool.and_eq_true, beq_iff_eq] at hval; exact hval.1.1.2
  have hlenBody : rbody.length = body.length := execReq_length (p := p) (env := env) (by simp [execReq, hreq, hto])
  have hpopEq : ∀ (st : VmState), ROp.exec H st (.popeq c₂) = ROp.exec H st (.popeq c₁) := fun _ => rfl
  rcases hs : s with ⟨stk, c₀, r₀, lg⟩
  rcases stk with _ | ⟨top0, rest⟩
  · -- Empty stack fails on `.dup 0`
    have hn : ROp.exec H { stack := [], cache := c₀, reads := r₀, ckpts := lg } (.dup 0) = none := by
      simp [ROp.exec, ROp.stackReq]
    have hl1 : runR H (rblk₁ ++ rblk₂ ++ rtail) { stack := [], cache := c₀, reads := r₀, ckpts := lg } = none := by
      simp only [rblk₁, List.cons_append]; rw [runR]; simp [hn]
    have hl2 : runR H (rblk₁ ++ rtail) { stack := [], cache := c₀, reads := r₀, ckpts := lg } = none := by
      simp only [rblk₁, List.cons_append]; rw [runR]; simp [hn]
    rw [hl1, hl2]
    exact ⟨Iff.rfl, fun _ _ h _ => by cases h⟩
  · by_cases hmx : (top0 :: top0 :: rest).length > maxStackHeight
    · have hex0 : ROp.exec H { stack := top0 :: rest, cache := c₀, reads := r₀, ckpts := lg } (.dup 0) =
          some ({ stack := top0 :: top0 :: rest, cache := c₀, reads := r₀, ckpts := lg }, 0) := by
        simp [ROp.exec, ROp.stackReq, VmState.push]
      have hmxGt : rest.length + 1 + 1 > maxStackHeight := by
        simp only [List.length_cons] at hmx; omega
      have hl1 : runR H (rblk₁ ++ rblk₂ ++ rtail) { stack := top0 :: rest, cache := c₀, reads := r₀, ckpts := lg } = none := by
        simp only [rblk₁, List.cons_append]; rw [runR]; simp [hex0, hmxGt]
      have hl2 : runR H (rblk₁ ++ rtail) { stack := top0 :: rest, cache := c₀, reads := r₀, ckpts := lg } = none := by
        simp only [rblk₁, List.cons_append]; rw [runR]; simp [hex0, hmxGt]
      rw [hl1, hl2]
      exact ⟨Iff.rfl, fun _ _ h _ => by cases h⟩
    · have hmxOk : [top0].length + (top0 :: rest).length ≤ maxStackHeight := by
        simp only [List.length_cons, List.length_nil] at hmx ⊢; omega
      have hmx' : ¬ (rest.length + 1 + 1 > maxStackHeight) := by
        simp only [List.length_cons] at hmx; omega
      have hstep0 : ∀ (tail : List ROp) (c : Cache) (rds : List AV),
          runR H (.dup 0 :: (rbody ++ tail)) { stack := top0 :: rest, cache := c, reads := rds, ckpts := lg } =
            runR H (rbody ++ tail) { stack := [top0] ++ (top0 :: rest), cache := c, reads := rds, ckpts := lg } := by
        intro tail c rds
        rw [runR]
        simp [ROp.exec, ROp.stackReq, VmState.push, hmx']
      have hr1eq : rblk₁ ++ rblk₂ ++ rtail = .dup 0 :: (rbody ++ ([.popeq c₁] ++ rblk₂ ++ rtail)) := by
        simp [rblk₁, List.append_assoc]
      have hr2eq : rblk₁ ++ rtail = .dup 0 :: (rbody ++ ([.popeq c₁] ++ rtail)) := by
        simp [rblk₁, List.append_assoc]
      rw [hr1eq, hr2eq, hstep0, hstep0]
      have hdrop0 : rbody.drop 0 = rbody := List.drop_zero
      have hb1 := readBody_run_and_replay (lg := lg) p env H body ds reqBody rbody hval hreq hto body.length 0
        [top0] (top0 :: rest) c₀ r₀ ([.popeq c₁] ++ rblk₂ ++ rtail) (by omega) (Nat.zero_le _) hd0 hmxOk
      have hb2 := readBody_run_and_replay (lg := lg) p env H body ds reqBody rbody hval hreq hto body.length 0
        [top0] (top0 :: rest) c₀ r₀ ([.popeq c₁] ++ rtail) (by omega) (Nat.zero_le _) hd0 hmxOk
      have hb3 := readBody_run_and_replay (lg := lg) p env H body ds reqBody rbody hval hreq hto body.length 0
        [top0] (top0 :: rest) c₀ r₀ ([.popeq c₂] ++ rtail) (by omega) (Nat.zero_le _) hd0 hmxOk
      rw [hdrop0] at hb1 hb2 hb3
      cases hrunB : runR H rbody { stack := [top0] ++ (top0 :: rest), cache := c₀, reads := r₀, ckpts := lg } with
      | none =>
          rw [hb1.1 hrunB, hb2.1 hrunB]
          exact ⟨Iff.rfl, fun _ _ h _ => by cases h⟩
      | some sB =>
          obtain ⟨eFin, hstkB1, _, hleB, hlenB, htail1, _⟩ := hb1.2 sB hrunB
          obtain ⟨eFin2, hstkB2, _, _, _, htail2, _⟩ := hb2.2 sB hrunB
          obtain ⟨eFin3, hstkB3, _, _, _, _, hrep3⟩ := hb3.2 sB hrunB
          have heq2 : eFin2 = eFin := by rw [hstkB1] at hstkB2; simpa using hstkB2.symm
          have heq3 : eFin3 = eFin := by rw [hstkB1] at hstkB3; simpa using hstkB3.symm
          subst eFin2
          subst eFin3
          rw [htail1, htail2]
          cases hce : eFin.val.asCell with
          | none =>
              have hpe1 : ∀ tail, runR H ([.popeq c₁] ++ tail) { stack := [eFin] ++ (top0 :: rest), cache := sB.cache, reads := r₀, ckpts := lg } = none := by
                intro tail
                rw [List.singleton_append, runR]
                simp [ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, hce, Option.bind_eq_bind]
              rw [List.append_assoc [.popeq c₁] rblk₂ rtail, hpe1 (rblk₂ ++ rtail), hpe1 rtail]
              exact ⟨Iff.rfl, fun _ _ h _ => by cases h⟩
          | some vFin =>
              have hstkOk : ¬ (rest.length + 1 > maxStackHeight) := by simp only [List.length_cons] at hmx; omega
              have hpeStep : ∀ (cb : Bool) (c : Cache) (rds : List AV) (tail : List ROp),
                  runR H ([.popeq cb] ++ tail) { stack := [eFin] ++ (top0 :: rest), cache := c, reads := rds, ckpts := lg } =
                    runR H tail { stack := top0 :: rest, cache := c, reads := rds ++ [vFin], ckpts := lg } := by
                intro cb c rds tail
                rw [List.singleton_append, runR]
                simp [ROp.exec, ROp.stackReq, VmState.popCell, VmState.pop, hce, hstkOk, Option.bind_eq_bind]
              rw [List.append_assoc [.popeq c₁] rblk₂ rtail, hpeStep c₁ sB.cache r₀ (rblk₂ ++ rtail), hpeStep c₁ sB.cache r₀ rtail]
              have hblk2eq : rblk₂ ++ rtail = .dup 0 :: (rbody ++ ([ROp.popeq c₂] ++ rtail)) := by
                simp [rblk₂, List.append_assoc]
              have hs2 := hstep0 ([ROp.popeq c₂] ++ rtail) sB.cache (r₀ ++ [vFin])
              rw [hblk2eq, hs2]
              have hrepB := (hrep3 sB.cache (r₀ ++ [vFin]) (CacheLe.refl _) rfl).2
              rw [hrepB, hpeStep c₂ sB.cache (r₀ ++ [vFin]) rtail, List.append_assoc]
              have htailGen := runR_reads_gen (lg := lg) H rtail.length rtail (top0 :: rest) sB.cache
                (r₀ ++ [vFin, vFin]) (r₀ ++ [vFin]) (Nat.le_refl _)
              have htailGenSym := runR_reads_gen (lg := lg) H rtail.length rtail (top0 :: rest) sB.cache
                (r₀ ++ [vFin]) (r₀ ++ [vFin, vFin]) (Nat.le_refl _)
              constructor
              · exact ⟨fun hn => htailGen.1 hn, fun hn => htailGenSym.1 hn⟩
              · intro s₁ s₂ hs₁ hs₂
                obtain ⟨delta, hdlen, hrds1, h2eq⟩ := htailGen.2 s₁ hs₁
                rw [h2eq] at hs₂
                simp only [Option.some.injEq] at hs₂
                subst hs₂
                exact ⟨vFin, delta, hdlen, rfl, rfl, by simpa [List.append_assoc] using hrds1, by simp [List.append_assoc],
                  rfl⟩

/-! ## Section 5: Structural specs, jump-bounded splitting, single-collapse & multi-step soundness -/

private theorem samePath_eq : ∀ {a b : List (Aligned Expr)}, LedgerCompMerge.samePath a b = true → a = b
  | [], [], _ => rfl
  | ⟨aa, av⟩ :: xs, ⟨ba, bv⟩ :: ys, h => by
      simp only [LedgerCompMerge.samePath, alignedSame, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hxy⟩ := h
      rw [samePath_eq hxy]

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
      rcases v with ⟨va, vv⟩; rcases v' with ⟨va', vv'⟩
      simp only [LedgerCompMerge.sameOp, alignedSame, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | .pushNull s, .pushNull s', h => by
      simp only [LedgerCompMerge.sameOp, beq_iff_eq] at h; subst h; rfl
  | .rem c, .rem c', h => by
      simp only [LedgerCompMerge.sameOp, beq_iff_eq] at h; subst h; rfl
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

private theorem sameOps_eq : ∀ {a b : List (Op Expr)}, LedgerCompMerge.sameOps a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [LedgerCompMerge.sameOps, Bool.and_eq_true] at h
      rw [sameOp_eq h.1, sameOps_eq h.2]

private theorem splitAtPopeq_spec :
    ∀ {ops body tail : List (Op Expr)} {c : Bool} {al : List AlignAtom} {es : List Expr},
      splitAtPopeq ops = some (body, c, al, es, tail) →
      ops = body ++ [.popeq c al es] ++ tail ∧
      (∀ op ∈ body, ∀ c' al' es', op ≠ .popeq c' al' es')
  | [], _, _, _, _, _, h => by simp [splitAtPopeq] at h
  | op :: rest, body, tail, c, al, es, h => by
      cases op with
      | popeq c0 al0 es0 =>
          simp only [splitAtPopeq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          exact ⟨rfl, fun _ hm => by cases hm⟩
      | _ =>
          simp only [splitAtPopeq] at h
          cases hs : splitAtPopeq rest with
          | none => simp [hs] at h
          | some p =>
              obtain ⟨b0, c0, al0, es0, t0⟩ := p
              rw [hs] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
              obtain ⟨hrest, hno⟩ := splitAtPopeq_spec hs
              refine ⟨by rw [hrest]; rfl, fun o ho c' al' es' hpe => ?_⟩
              rcases List.mem_cons.mp ho with rfl | hm
              · exact nomatch hpe
              · exact hno o hm c' al' es' hpe

private theorem splitAtPopeq_unique :
    ∀ (p_rem : List (Op Expr)) {tail : List (Op Expr)} {c : Bool} {al : List AlignAtom} {es : List Expr},
      (∀ op ∈ p_rem, ∀ c' al' es', op ≠ .popeq c' al' es') →
      splitAtPopeq (p_rem ++ [.popeq c al es] ++ tail) = some (p_rem, c, al, es, tail)
  | [], tail, c, al, es, _ => by simp [splitAtPopeq]
  | op :: p_rem, tail, c, al, es, hno => by
      have hne : ∀ c' al' es', op ≠ .popeq c' al' es' := fun c' al' es' => hno op (by simp) c' al' es'
      have hrest := splitAtPopeq_unique p_rem (tail := tail) (c := c) (al := al) (es := es) fun o ho => hno o (by simp [ho])
      cases op with
      | popeq => exact False.elim (hne _ _ _ rfl)
      | _ => simp only [List.cons_append, splitAtPopeq, hrest]

private theorem exprVars?_spec : ∀ {es : List Expr} {vs : List Var},
    exprVars? es = some vs → es = vs.map Expr.var
  | [], vs, h => by simp [exprVars?] at h; subst h; rfl
  | e :: es, vs, h => by
      cases e with
      | var v =>
          simp only [exprVars?, Option.map_eq_some_iff] at h
          obtain ⟨vs', hvs', rfl⟩ := h
          simp [exprVars?_spec hvs']
      | _ => simp [exprVars?] at h

private theorem matchDupBlock_spec {ops opsNext : List (Op Expr)} {dropped : List Var} {copies : List (Var × Var)}
    (hm : matchDupBlock ops = some (opsNext, dropped, copies)) :
    ∃ (body : List (Op Expr)) (c₁ c₂ : Bool) (al : List AlignAtom)
      (vs₁ vs₂ : List Var) (after₂ : List (Op Expr)) (ds : List (Option Nat)),
      ops = (.dup 0 :: body ++ [.popeq c₁ al (vs₁.map Expr.var)]) ++
            (.dup 0 :: body ++ [.popeq c₂ al (vs₂.map Expr.var)]) ++ after₂ ∧
      opsNext = (.dup 0 :: body ++ [.popeq c₁ al (vs₁.map Expr.var)]) ++ after₂ ∧
      dropped = vs₂ ∧ copies = vs₁.zip vs₂ ∧
      validDepths body ds = true ∧ vs₁.length = alignWidth al ∧ vs₂.length = alignWidth al ∧
      (∀ op ∈ body, ∀ c' al' es', op ≠ .popeq c' al' es') := by
  unfold matchDupBlock at hm
  rcases ops with _ | ⟨o0, rest₁⟩
  · cases hm
  · cases o0 with
    | dup k0 =>
      cases k0 with
      | zero =>
        simp only at hm
        cases hs1 : splitAtPopeq rest₁ with
        | none => simp [hs1] at hm
        | some p1 =>
          obtain ⟨body₁, c₁, al₁, es₁, tail₁⟩ := p1
          simp only [hs1] at hm
          rcases tail₁ with _ | ⟨o1, rest₂⟩
          · cases hm
          · cases o1 with
            | dup k1 =>
              cases k1 with
              | zero =>
                simp only at hm
                cases hs2 : splitAtPopeq rest₂ with
                | none => simp [hs2] at hm
                | some p2 =>
                  obtain ⟨body₂, c₂, al₂, es₂, after₂⟩ := p2
                  simp only [hs2] at hm
                  by_cases hcond : (LedgerCompMerge.sameOps body₁ body₂ && (al₁ == al₂) && (checkReadBody body₁).isSome &&
                      noCkpt body₁) = true
                  · simp only [hcond, ite_true] at hm
                    simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hcond
                    obtain ⟨⟨⟨hsame, rfl⟩, ⟨ds, hds⟩⟩, -⟩ := hcond
                    have hbody := sameOps_eq hsame; subst hbody
                    simp only [checkReadBody] at hds
                    cases hcomp : computeDepths body₁ with
                    | none => simp [hcomp] at hds
                    | some ds0 =>
                      simp only [hcomp] at hds
                      by_cases hval : validDepths body₁ ds0 = true
                      · simp only [hval, ite_true, Option.some.injEq] at hds
                        subst hds
                        cases he1 : exprVars? es₁ with
                        | none => simp [he1] at hm
                        | some vs₁ =>
                          cases he2 : exprVars? es₂ with
                          | none => simp [he1, he2] at hm
                          | some vs₂ =>
                            simp only [he1, he2] at hm
                            by_cases hlen : (vs₁.length == alignWidth al₁ && vs₂.length == alignWidth al₁) = true
                            · simp only [hlen, ite_true, Option.some.injEq, Prod.mk.injEq] at hm
                              obtain ⟨rfl, rfl, rfl⟩ := hm
                              simp only [Bool.and_eq_true, beq_iff_eq] at hlen
                              obtain ⟨hsp1, hno⟩ := splitAtPopeq_spec hs1
                              obtain ⟨hsp2, _⟩ := splitAtPopeq_spec hs2
                              have hes1 := exprVars?_spec he1
                              have hes2 := exprVars?_spec he2
                              subst hes1 hes2
                              refine ⟨body₁, c₁, c₂, al₁, vs₁, vs₂, after₂, ds0, ?_, rfl, rfl, rfl, hval, hlen.1, hlen.2, hno⟩
                              calc Op.dup 0 :: rest₁
                                  = Op.dup 0 :: (body₁ ++ [Op.popeq c₁ al₁ (List.map Expr.var vs₁)] ++ Op.dup 0 :: rest₂) := by rw [hsp1]
                                _ = Op.dup 0 :: (body₁ ++ [Op.popeq c₁ al₁ (List.map Expr.var vs₁)] ++
                                      Op.dup 0 :: (body₁ ++ [Op.popeq c₂ al₁ (List.map Expr.var vs₂)] ++ after₂)) := by rw [hsp2]
                                _ = (Op.dup 0 :: body₁ ++ [Op.popeq c₁ al₁ (List.map Expr.var vs₁)]) ++
                                      (Op.dup 0 :: body₁ ++ [Op.popeq c₂ al₁ (List.map Expr.var vs₂)]) ++ after₂ := by
                                    simp [List.append_assoc]
                            · simp [hlen] at hm
                      · simp [hval] at hds
                  · simp [hcond] at hm
              | succ => cases hm
            | _ => cases hm
      | succ => cases hm
    | _ => cases hm

/-! ### Jump-bounded prefix splitting (`endSkip` / `endSkipR`) -/

private def endSkip (rem : Nat) : List (Op Expr) → Nat
  | [] => rem
  | op :: rest => endSkip (max (rem - 1) (opSkip op)) rest

private def ropSkip : ROp → Nat
  | .branch n | .jmp n => n
  | _ => 0

private def endSkipR (rem : Nat) : List ROp → Nat
  | [] => rem
  | r :: rest => endSkipR (max (rem - 1) (ropSkip r)) rest

private theorem endSkip_append (pre ops : List (Op Expr)) (rem : Nat) :
    endSkip rem (pre ++ ops) = endSkip (endSkip rem pre) ops := by
  induction pre generalizing rem with
  | nil => rfl
  | cons op pre ih => simp [List.cons_append, endSkip, ih]

private theorem endSkipR_mono : ∀ {r₁ r₂ : Nat} (l : List ROp), r₁ ≤ r₂ → endSkipR r₁ l ≤ endSkipR r₂ l
  | _, _, [], h => h
  | _, _, r :: rest, h => endSkipR_mono rest (by omega)

private theorem endSkipR_ge : ∀ {r : Nat} {l : List ROp}, endSkipR r l = 0 → r ≤ l.length
  | 0, _, _ => Nat.zero_le _
  | _ + 1, [], h => by simp [endSkipR] at h
  | r + 1, op :: l, h => by
      simp only [endSkipR, Nat.add_sub_cancel] at h
      have h1 : endSkipR r l ≤ endSkipR (max r (ropSkip op)) l :=
        endSkipR_mono l (Nat.le_max_left r (ropSkip op))
      have h2 := endSkipR_ge (by omega : endSkipR r l = 0)
      simp only [List.length_cons]; omega

private theorem endSkipR_drop_le : ∀ (k : Nat) {r : Nat} {l : List ROp},
    k ≤ r → endSkipR r l = 0 → endSkipR (r - k) (l.drop k) = 0
  | 0, r, l, _, h => by simpa using h
  | k + 1, r, [], hle, h => by
      have := endSkipR_ge h
      simp at this; omega
  | k + 1, r, op :: l, hle, h => by
      simp only [List.drop_succ_cons]
      simp only [endSkipR] at h
      have hm : r - 1 ≤ max (r - 1) (ropSkip op) := Nat.le_max_left _ _
      have h0 : endSkipR (r - 1) l = 0 := by
        have := endSkipR_mono l hm; omega
      have hdrop := endSkipR_drop_le k (r := r - 1) (l := l) (by omega) h0
      have heq : r - (k + 1) = (r - 1) - k := by omega
      rw [heq]; exact hdrop

private theorem rop_exec_skip_le (H : Hooks) {r : ROp} {s s' : VmState} {k : Nat}
    (hex : r.exec H s = some (s', k)) : k ≤ ropSkip r := by
  have h : r.skipMax = ropSkip r := by cases r <;> rfl
  rw [← h]
  exact exec_skip H hex

private theorem op_skip_toR {p : Prims} {env : Env} {op : Op Expr} {q : Op Fr} {r : ROp}
    (hm : op.mapM (Expr.eval p env) = some q) (ht : Op.toR (Exec.blank q) = some r) :
    opSkip op = ropSkip r := by
  cases op <;> simp only [Op.mapM, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at hm
  all_goals
    first
    | (cases hm; simp only [Exec.blank, Op.toR, Option.some.injEq] at ht; cases ht; rfl)
    | (obtain ⟨_, _, h2⟩ := hm;
       first
       | (cases h2; simp only [Exec.blank, Op.toR, Option.some.injEq] at ht; cases ht; rfl)
        | (obtain ⟨_, _, rfl⟩ := h2; simp only [Exec.blank, Op.toR, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht;
           first | (cases ht; rfl) | (obtain ⟨_, _, h3⟩ := ht; cases h3; rfl) | (obtain ⟨_, _, _, _, rfl⟩ := ht; rfl)))

private theorem execReq_endSkip {p : Prims} {env : Env} :
    ∀ {pre : List (Op Expr)} {req : List (Op Fr)} {rpre : List ROp} (rem : Nat),
      Exec.request p env pre = some req → req.mapM Op.toR = some rpre →
      endSkip rem pre = endSkipR rem rpre
  | [], req, rpre, rem, hq, ht => by
      simp [Exec.request] at hq; subst hq; simp at ht; subst ht; rfl
  | op :: pre, req, rpre, rem, hq, ht => by
      simp only [Exec.request, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hq
      obtain ⟨q, hqm, rq, hrq, hreq⟩ := hq
      cases hreq
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at ht
      obtain ⟨r, hr, rtail, hrt, htEq⟩ := ht
      rw [Option.some.injEq] at htEq
      subst htEq
      rw [endSkip, endSkipR, op_skip_toR hqm hr]
      exact execReq_endSkip _ hrq hrt

private theorem runR_split_endSkip (H : Hooks) :
    ∀ (k : Nat) (rpre rtail : List ROp) (rem : Nat) (s : VmState),
      rpre.length ≤ k →
      endSkipR rem rpre = 0 →
      (runR H rpre s = none → runR H (rpre ++ rtail) s = none) ∧
      (∀ sPre, runR H rpre s = some sPre → runR H (rpre ++ rtail) s = runR H rtail sPre)
  | _, [], rtail, rem, s, _, he => by
      have h0 : rem = 0 := he
      subst h0
      constructor
      · intro h; simp [runR] at h
      · intro sPre hs; simp [runR] at hs; subst hs; rfl
  | k + 1, r :: rpre, rtail, rem, s, hlen, he => by
      simp only [List.cons_append]
      rw [runR, runR]
      simp only [Option.bind_eq_bind]
      cases hex : r.exec H s with
      | none =>
          dsimp only [Option.bind]
          exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      | some p =>
          obtain ⟨s', skip⟩ := p
          simp only [Option.bind_some]
          have hskLe := rop_exec_skip_le H hex
          simp only [endSkipR] at he
          have hm : endSkipR (ropSkip r) rpre = 0 := by
            have := endSkipR_mono rpre (Nat.le_max_right (rem - 1) (ropSkip r)); omega
          have hskipLe : skip ≤ rpre.length :=
            Nat.le_trans hskLe (Nat.le_trans (endSkipR_ge hm) (Nat.le_refl _))
          have hk1 : ¬ (skip > rpre.length) := Nat.not_lt_of_le hskipLe
          have hk2 : ¬ (skip > (rpre ++ rtail).length) := by simp only [List.length_append]; omega
          by_cases hmx : s'.stack.length > maxStackHeight
          · simp only [hk1, hk2, hmx, ite_true, ite_false]
            dsimp only [Option.bind]
            exact ⟨fun _ => rfl, fun _ h => by cases h⟩
          · simp only [hk1, hk2, hmx, ite_false]
            have hrem0 : endSkipR (ropSkip r - skip) (rpre.drop skip) = 0 :=
              endSkipR_drop_le skip hskLe hm
            have hdropLen : (rpre.drop skip).length ≤ k := by
              simp only [List.length_drop]; simp only [List.length_cons] at hlen; omega
            have hda : (rpre ++ rtail).drop skip = rpre.drop skip ++ rtail :=
              List.drop_append_of_le_length hskipLe
            rw [hda]
            exact runR_split_endSkip H k (rpre.drop skip) rtail (ropSkip r - skip) s' hdropLen hrem0

/-! ### `readBack` and `execLedger` collapse -/

private theorem request_dupBlock_eq (p : Prims) (env : Env)
    (pre body : List (Op Expr)) (c₁ c₂ : Bool) (al : List AlignAtom)
    (vs₁ vs₂ : List Var) (after₂ : List (Op Expr))
    (hnat : ∀ v ∈ vs₁ ++ vs₂, ∃ x, env v = .native x) :
    let blk₁ := .dup 0 :: body ++ [.popeq c₁ al (vs₁.map Expr.var)]
    let blk₂ := .dup 0 :: body ++ [.popeq c₂ al (vs₂.map Expr.var)]
    (Exec.request p env (pre ++ blk₁ ++ blk₂ ++ after₂) = none ↔
      Exec.request p env (pre ++ blk₁ ++ after₂) = none) ∧
    (∀ req, Exec.request p env (pre ++ blk₁ ++ blk₂ ++ after₂) = some req →
      ∃ reqPre reqBody reqAfter,
        Exec.request p env pre = some reqPre ∧
        Exec.request p env body = some reqBody ∧
        Exec.request p env after₂ = some reqAfter ∧
        req = reqPre ++ (.dup 0 :: reqBody ++ [.popeq c₁ al []]) ++
              (.dup 0 :: reqBody ++ [.popeq c₂ al []]) ++ reqAfter ∧
        Exec.request p env (pre ++ blk₁ ++ after₂) =
          some (reqPre ++ (.dup 0 :: reqBody ++ [.popeq c₁ al []]) ++ reqAfter)) := by
  intro blk₁ blk₂
  have hevVars : ∀ (vs : List Var), (∀ v ∈ vs, ∃ x, env v = .native x) →
      ∃ xs, (vs.map Expr.var).mapM (Expr.eval p env) = some xs := by
    intro vs hvs
    induction vs with
    | nil => exact ⟨[], rfl⟩
    | cons v vs ih =>
        obtain ⟨x, hx⟩ := hvs v (by simp)
        obtain ⟨xs, hxs⟩ := ih fun u hu => hvs u (by simp [hu])
        exact ⟨x :: xs, by simp [hx, hxs]⟩
  obtain ⟨xs₁, hx₁⟩ := hevVars vs₁ fun v hv => hnat v (by simp [hv])
  obtain ⟨xs₂, hx₂⟩ := hevVars vs₂ fun v hv => hnat v (by simp [hv])
  have hpe1 : (Op.popeq c₁ al (vs₁.map Expr.var)).mapM (Expr.eval p env) = some (Op.popeq c₁ al xs₁) := by
    simp [Op.mapM, hx₁]
  have hpe2 : (Op.popeq c₂ al (vs₂.map Expr.var)).mapM (Expr.eval p env) = some (Op.popeq c₂ al xs₂) := by
    simp [Op.mapM, hx₂]
  have hb1 : Exec.request p env blk₁ = (Exec.request p env body).map fun rb => .dup 0 :: rb ++ [.popeq c₁ al []] := by
    simp only [blk₁, List.cons_append, Exec.request, Op.mapM, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    rw [lm_request_append]
    cases Exec.request p env body with
    | none => rfl
    | some rb => simp [Exec.request, hpe1, Exec.blank]
  have hb2 : Exec.request p env blk₂ = (Exec.request p env body).map fun rb => .dup 0 :: rb ++ [.popeq c₂ al []] := by
    simp only [blk₂, List.cons_append, Exec.request, Op.mapM, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    rw [lm_request_append]
    cases Exec.request p env body with
    | none => rfl
    | some rb => simp [Exec.request, hpe2, Exec.blank]
  simp only [lm_request_append, hb1, hb2]
  cases hqp : Exec.request p env pre <;> cases hqb : Exec.request p env body <;> cases hqa : Exec.request p env after₂ <;>
    simp [List.append_assoc]

private theorem op_mapM_not_popeq {α β : Type} (f : α → Option β) {op : Op α} {q : Op β}
    (hq : op.mapM f = some q) (hne : ∀ c al r, op ≠ .popeq c al r) :
    ∀ c al r, q ≠ .popeq c al r := by
  rintro c al r rfl
  cases op <;> simp [Op.mapM, Option.bind_eq_some_iff] at hq
  exact hne _ _ _ rfl

private theorem popeqAligns_popeq_free {p : Prims} {env : Env} :
    ∀ {body : List (Op Expr)} {req : List (Op Fr)},
      (∀ op ∈ body, ∀ c' al' es', op ≠ .popeq c' al' es') →
      Exec.request p env body = some req →
      popeqAligns req = []
  | [], req, _, h => by simp [Exec.request] at h; subst h; rfl
  | op :: body, req, hno, h => by
      simp only [Exec.request, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
      obtain ⟨q, hqm, rq, hrq, hreq⟩ := h
      cases hreq
      have ih := popeqAligns_popeq_free (fun o ho => hno o (by simp [ho])) hrq
      have hne : ∀ c' al' es', op ≠ .popeq c' al' es' := fun c' al' es' => hno op (by simp) c' al' es'
      have hqne := op_mapM_not_popeq (Expr.eval p env) hqm hne
      cases hqb : q <;> simp [Exec.blank, popeqAligns, ih]
      exact hqne _ _ _ hqb

private theorem allResults_append (a b : List (Op Expr)) :
    allResults (a ++ b) = allResults a ++ allResults b :=
  List.flatMap_append

private theorem allResults_popeq_free :
    ∀ {body : List (Op Expr)},
      (∀ op ∈ body, ∀ c' al' es', op ≠ .popeq c' al' es') →
      allResults body = []
  | [], _ => rfl
  | op :: body, hno => by
      have ih := allResults_popeq_free (fun o ho => hno o (List.mem_cons_of_mem op ho))
      have hne : ∀ c' al' es', op ≠ .popeq c' al' es' := fun c' al' es' => hno op (by simp) c' al' es'
      have hop : op.results = [] := by
        cases op <;> try rfl
        exact False.elim (hne _ _ _ rfl)
      rw [allResults, List.flatMap_cons, hop, List.nil_append]
      exact ih

private theorem popeqWidthsOk_append (a b : List (Op Expr)) :
    popeqWidthsOk (a ++ b) = (popeqWidthsOk a && popeqWidthsOk b) := by
  simp [popeqWidthsOk, List.all_append]

private theorem popeqWidthsOk_collapse {pre blk₁ blk₂ after₂ : List (Op Expr)}
    (h : popeqWidthsOk (pre ++ blk₁ ++ blk₂ ++ after₂) = true) :
    popeqWidthsOk (pre ++ blk₁ ++ after₂) = true := by
  simp only [popeqWidthsOk_append, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1.1, h.1.1.2⟩, h.2⟩

private theorem popeqWidthsOk_width {p : Prims} {env : Env} :
    ∀ {ops : List (Op Expr)} {req : List (Op Fr)},
      popeqWidthsOk ops = true →
      Exec.request p env ops = some req →
      ((popeqAligns req).map fun a => (a.map atomWidth).sum).sum = (allResults ops).length
  | [], req, _, hq => by simp [Exec.request] at hq; subst hq; rfl
  | op :: ops, req, hw, hq => by
      simp only [popeqWidthsOk, List.all_cons, Bool.and_eq_true] at hw
      simp only [Exec.request, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hq
      obtain ⟨q, hqm, rq, hrq, hreq⟩ := hq
      cases hreq
      have ih := popeqWidthsOk_width hw.2 hrq
      by_cases hp : ∃ c al res, op = Op.popeq c al res
      · obtain ⟨c, al, res, rfl⟩ := hp
        simp only [Op.mapM, Option.pure_def, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.some.injEq] at hqm
        obtain ⟨_, _, rfl⟩ := hqm
        have hrl : res.length = alignWidth al := by simpa [popeqWidthsOk] using hw.1
        have hal : (allResults (Op.popeq c al res :: ops)).length = res.length + (allResults ops).length := by
          simp [allResults, Op.results]
        rw [hal]
        simp only [Exec.blank, popeqAligns, List.map_cons, List.sum_cons]
        rw [← ih, hrl]; rfl
      · have hne : ∀ c' al' es', op ≠ Op.popeq c' al' es' := fun c' al' es' heq => hp ⟨c', al', es', heq⟩
        have hqne := op_mapM_not_popeq (Expr.eval p env) hqm hne
        have hopRes : op.results = [] := by cases op <;> first | rfl | exact False.elim (hne _ _ _ rfl)
        have har : (allResults (op :: ops)).length = (allResults ops).length := by
          simp [allResults, hopRes]
        rw [har, ← ih]
        cases hqb : q <;> simp [Exec.blank, popeqAligns]
        exact False.elim (hqne _ _ _ hqb)

private theorem toR_dup0 : Op.toR (.dup 0) = some (.dup 0) := rfl
private theorem toR_popeq (c : Bool) (al : List AlignAtom) : Op.toR (.popeq c al []) = some (.popeq c) := rfl

private theorem list_mapM_append {α β : Type} (f : α → Option β) :
    ∀ (a b : List α), (a ++ b).mapM f = (a.mapM f).bind fun x => (b.mapM f).map (x ++ ·)
  | [], b => by simp
  | x :: xs, b => by
      simp only [List.cons_append, List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
      cases f x with
      | none => rfl
      | some y =>
          simp only [Option.bind_some]
          rw [list_mapM_append f xs b]
          cases xs.mapM f <;> cases b.mapM f <;> simp

private theorem popeqAligns_append_local : ∀ a b : List (Op Fr), popeqAligns (a ++ b) = popeqAligns a ++ popeqAligns b
  | [], _ => rfl
  | op :: a, b => by cases op <;> simp [popeqAligns, popeqAligns_append_local a b]

private theorem execLedger_collapse {H : Hooks} {p : Prims} {env : Env}
    {pre body : List (Op Expr)} {c₁ c₂ : Bool} {al : List AlignAtom}
    {vs₁ vs₂ : List Var} {after₂ : List (Op Expr)} {ds : List (Option Nat)}
    (hend : endSkip 0 pre = 0)
    (hval : validDepths body ds = true)
    (hno : ∀ op ∈ body, ∀ c' al' es', op ≠ .popeq c' al' es')
    (_hl1 : vs₁.length = alignWidth al)
    (_hl2 : vs₂.length = alignWidth al)
    (hwok : popeqWidthsOk (pre ++ (.dup 0 :: body ++ [.popeq c₁ al (vs₁.map Expr.var)]) ++
      (.dup 0 :: body ++ [.popeq c₂ al (vs₂.map Expr.var)]) ++ after₂) = true)
    (hnat : ∀ v ∈ vs₁ ++ vs₂, ∃ x, env v = .native x)
    (σ : LedgerState) :
    let blk₁ := .dup 0 :: body ++ [.popeq c₁ al (vs₁.map Expr.var)]
    let blk₂ := .dup 0 :: body ++ [.popeq c₂ al (vs₂.map Expr.var)]
    let ops := pre ++ blk₁ ++ blk₂ ++ after₂
    let ops' := pre ++ blk₁ ++ after₂
    ((Exec.request p env ops).bind (fun req => ledgerOracle H req σ) = none ↔
      (Exec.request p env ops').bind (fun req => ledgerOracle H req σ) = none) ∧
    (∀ req req' xs xs' σ₁ σ₂,
      Exec.request p env ops = some req →
      Exec.request p env ops' = some req' →
      ledgerOracle H req σ = some (xs, σ₁) →
      ledgerOracle H req' σ = some (xs', σ₂) →
      σ₁ = σ₂ ∧
      ∃ (fPre fBlk fAfter : List Fr),
        fPre.length = (allResults pre).length ∧
        fBlk.length = alignWidth al ∧
        fAfter.length = (allResults after₂).length ∧
        xs = fPre ++ fBlk ++ fBlk ++ fAfter ∧
        xs' = fPre ++ fBlk ++ fAfter) := by
  intro blk₁ blk₂ ops ops'
  have hreqs := request_dupBlock_eq p env pre body c₁ c₂ al vs₁ vs₂ after₂ hnat
  have hwok_parts := hwok
  simp only [popeqWidthsOk_append, Bool.and_eq_true] at hwok_parts
  have hwPre : popeqWidthsOk pre = true := hwok_parts.1.1.1
  have hwAfter : popeqWidthsOk after₂ = true := hwok_parts.2
  -- Helper for any two requests splitting cleanly
  have hBodyMain : ∀ (reqPre reqBody reqAfter : List (Op Fr)),
      Exec.request p env pre = some reqPre →
      Exec.request p env body = some reqBody →
      Exec.request p env after₂ = some reqAfter →
      let req := reqPre ++ (.dup 0 :: reqBody ++ [.popeq c₁ al []]) ++
                 (.dup 0 :: reqBody ++ [.popeq c₂ al []]) ++ reqAfter
      let req' := reqPre ++ (.dup 0 :: reqBody ++ [.popeq c₁ al []]) ++ reqAfter
      (ledgerOracle H req σ = none ↔ ledgerOracle H req' σ = none) ∧
      (∀ xs xs' σ₁ σ₂,
        ledgerOracle H req σ = some (xs, σ₁) →
        ledgerOracle H req' σ = some (xs', σ₂) →
        σ₁ = σ₂ ∧
        ∃ fPre fBlk fAfter : List Fr,
          fPre.length = (allResults pre).length ∧
          fBlk.length = alignWidth al ∧
          fAfter.length = (allResults after₂).length ∧
          xs = fPre ++ fBlk ++ fBlk ++ fAfter ∧
          xs' = fPre ++ fBlk ++ fAfter) := by
    intro reqPre reqBody reqAfter hqp hqb hqa req req'
    have hpaBody : popeqAligns reqBody = [] := popeqAligns_popeq_free hno hqb
    have hpa1 : popeqAligns (.dup 0 :: reqBody ++ [.popeq c₁ al []]) = [al] := by
      simp only [List.cons_append]; simp [popeqAligns, popeqAligns_append_local, hpaBody]
    have hpa2 : popeqAligns (.dup 0 :: reqBody ++ [.popeq c₂ al []]) = [al] := by
      simp only [List.cons_append]; simp [popeqAligns, popeqAligns_append_local, hpaBody]
    have hpaReq : popeqAligns req = popeqAligns reqPre ++ [al, al] ++ popeqAligns reqAfter := by
      simp only [req]
      rw [popeqAligns_append_local, popeqAligns_append_local, popeqAligns_append_local, hpa1, hpa2]
      simp [List.append_assoc]
    have hpaReq' : popeqAligns req' = popeqAligns reqPre ++ [al] ++ popeqAligns reqAfter := by
      simp only [req']
      rw [popeqAligns_append_local, popeqAligns_append_local, hpa1]
    have hmapReq : req.mapM Op.toR =
        (reqPre.mapM Op.toR).bind fun rp =>
        (reqBody.mapM Op.toR).bind fun rb =>
        (reqAfter.mapM Op.toR).map fun ra =>
          rp ++ .dup 0 :: (rb ++ .popeq c₁ :: .dup 0 :: (rb ++ .popeq c₂ :: ra)) := by
      simp only [req, list_mapM_append, List.mapM_cons, toR_dup0, toR_popeq, List.mapM_nil,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      cases reqPre.mapM Op.toR <;> cases reqBody.mapM Op.toR <;> cases reqAfter.mapM Op.toR <;>
        simp [List.append_assoc]
    have hmapReq' : req'.mapM Op.toR =
        (reqPre.mapM Op.toR).bind fun rp =>
        (reqBody.mapM Op.toR).bind fun rb =>
        (reqAfter.mapM Op.toR).map fun ra =>
          rp ++ .dup 0 :: (rb ++ .popeq c₁ :: ra) := by
      simp only [req', list_mapM_append, List.mapM_cons, toR_dup0, toR_popeq, List.mapM_nil,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      cases reqPre.mapM Op.toR <;> cases reqBody.mapM Op.toR <;> cases reqAfter.mapM Op.toR <;>
        simp [List.append_assoc]
    rw [ledgerOracle, ledgerOracle, hmapReq, hmapReq']
    cases htp : reqPre.mapM Op.toR with
    | none =>
        simp only [Option.bind_eq_bind]; dsimp only [Option.bind]; exact ⟨Iff.rfl, fun _ _ _ _ h => by cases h⟩
    | some rpre =>
      cases htb : reqBody.mapM Op.toR with
      | none =>
          simp only [Option.bind_some, Option.bind_eq_bind]; dsimp only [Option.bind]
          exact ⟨Iff.rfl, fun _ _ _ _ h => by cases h⟩
      | some rbody =>
        cases hta : reqAfter.mapM Op.toR with
        | none =>
            simp only [Option.bind_some, Option.map_none, Option.bind_eq_bind]; dsimp only [Option.bind]
            exact ⟨Iff.rfl, fun _ _ _ _ h => by cases h⟩
        | some rtail =>
          simp only [Option.bind_some, Option.map_some, Option.bind_eq_bind]
          have hendR : endSkipR 0 rpre = 0 := by rw [← execReq_endSkip 0 hqp htp]; exact hend
          have hsp1 := runR_split_endSkip H rpre.length rpre
            (.dup 0 :: (rbody ++ .popeq c₁ :: .dup 0 :: (rbody ++ .popeq c₂ :: rtail))) 0 σ.vm (Nat.le_refl _) hendR
          have hsp2 := runR_split_endSkip H rpre.length rpre
            (.dup 0 :: (rbody ++ .popeq c₁ :: rtail)) 0 σ.vm (Nat.le_refl _) hendR
          simp only [query, Option.bind_eq_bind]
          cases hrpre : runR H rpre σ.vm with
          | none =>
              rw [hsp1.1 hrpre, hsp2.1 hrpre]
              dsimp only [Option.bind]
              exact ⟨Iff.rfl, fun _ _ _ _ h => by cases h⟩
          | some sPre =>
              have hrp1 := hsp1.2 sPre hrpre
              have hrp2 := hsp2.2 sPre hrpre
              have hpreReads : ∃ d0 : List AV, d0.length ≤ countPopeq rpre ∧ sPre.reads = σ.vm.reads ++ d0 := by
                obtain ⟨d0, hd0, hrd0, _⟩ := (runR_reads_gen H rpre.length rpre σ.vm.stack σ.vm.cache σ.vm.reads σ.vm.reads (Nat.le_refl _)).2 sPre hrpre
                exact ⟨d0, hd0, hrd0⟩
              obtain ⟨d0, hd0len, hd0eq⟩ := hpreReads
              have hvmreads : σ.vm.reads = [] := rfl
              have hsPreReadsLen : sPre.reads.length ≤ (popeqAligns reqPre).length := by
                rw [hd0eq, hvmreads, List.nil_append, ← countPopeq_eq_popeqAligns htp]; exact hd0len
              have hdup := dupReadBlock_collapse p env H body ds reqBody rbody hval hqb htb c₁ c₂ rtail sPre
              simp only [List.append_assoc] at hdup
              rw [hrp1, hrp2]
              cases hc1 : runR H (ROp.dup 0 :: (rbody ++ ROp.popeq c₁ :: (ROp.dup 0 :: (rbody ++ ROp.popeq c₂ :: rtail)))) sPre with
              | none =>
                  have hc2 : runR H (ROp.dup 0 :: (rbody ++ ROp.popeq c₁ :: rtail)) sPre = none := by
                    simpa [List.append_assoc] using hdup.1.mp hc1
                  rw [hc2]
                  dsimp only [Option.bind]
                  exact ⟨Iff.rfl, fun _ _ _ _ h => by cases h⟩
              | some s₁ =>
                  have hc2_ne : runR H (ROp.dup 0 :: (rbody ++ ROp.popeq c₁ :: rtail)) sPre ≠ none := fun hn => by
                    have hnone := hdup.1.mpr (by simpa [List.append_assoc] using hn)
                    have hc1' : runR H (ROp.dup 0 :: rbody ++ ([ROp.popeq c₁] ++ (ROp.dup 0 :: rbody ++ ([ROp.popeq c₂] ++ rtail)))) sPre = some s₁ := by
                      simpa [List.append_assoc] using hc1
                    rw [hc1'] at hnone; cases hnone
                  cases hc2 : runR H (ROp.dup 0 :: (rbody ++ ROp.popeq c₁ :: rtail)) sPre with
                  | none => exact False.elim (hc2_ne hc2)
                  | some s₂ =>
                      obtain ⟨vFin, delta, hdtailLen, hstk, _, hrd1, hrd2, hlg12⟩ :=
                        hdup.2 s₁ s₂ (by simpa [List.append_assoc] using hc1) (by simpa [List.append_assoc] using hc2)
                      have htailReadsLen : delta.length ≤ (popeqAligns reqAfter).length := by
                        rw [← countPopeq_eq_popeqAligns hta]; exact hdtailLen
                      simp only [Option.bind_some]
                      rw [← hstk]
                      cases hst : s₁.stack with
                      | nil =>
                          dsimp only [Option.bind]
                          exact ⟨Iff.rfl, fun _ _ _ _ h => by cases h⟩
                      | cons st1 stk1 =>
                        cases stk1 with
                        | nil =>
                            dsimp only [Option.bind]
                            exact ⟨Iff.rfl, fun _ _ _ _ h => by cases h⟩
                        | cons eff1 stk2 =>
                          cases stk2 with
                          | cons _ restStk =>
                              cases restStk with
                              | cons _ _ =>
                                  dsimp only [Option.bind]
                                  exact ⟨Iff.rfl, fun _ _ _ _ h => by cases h⟩
                              | nil =>
                                  by_cases hstrong : st1.strong = true
                                  · simp only [hstrong, ite_true]
                                    cases hdec : decodeEffects eff1.val with
                                    | none =>
                                        dsimp only [Option.bind]
                                        exact ⟨Iff.rfl, fun _ _ _ _ h => by cases h⟩
                                    | some effects =>
                                        simp only [Option.bind_some, Option.pure_def, hpaReq, hpaReq', hrd1, hrd2, hlg12]
                                        have hlenSplit : ∀ (xs : List Fr),
                                            (readBack (popeqAligns reqPre ++ [al, al] ++ popeqAligns reqAfter) (sPre.reads ++ [vFin, vFin] ++ delta) = some xs ∨
                                             readBack (popeqAligns reqPre ++ [al] ++ popeqAligns reqAfter) (sPre.reads ++ [vFin] ++ delta) = some xs) →
                                            sPre.reads.length = (popeqAligns reqPre).length ∧ delta.length = (popeqAligns reqAfter).length := by
                                          intro xs hrb
                                          rcases hrb with hrb1 | hrb2
                                          · have hrl := readBack_length hrb1
                                            simp only [List.length_append, List.length_cons, List.length_nil] at hrl
                                            omega
                                          · have hrl := readBack_length hrb2
                                            simp only [List.length_append, List.length_cons, List.length_nil] at hrl
                                            omega
                                        constructor
                                        · constructor
                                          · intro hn
                                            cases hrb2 : readBack (popeqAligns reqPre ++ ([al] ++ popeqAligns reqAfter)) (sPre.reads ++ ([vFin] ++ delta)) with
                                            | none =>
                                                rw [← List.append_assoc (popeqAligns reqPre)] at hrb2
                                                rw [hrb2]; rfl
                                            | some xs' =>
                                                have hrb2' : readBack (popeqAligns reqPre ++ [al] ++ popeqAligns reqAfter) (sPre.reads ++ [vFin] ++ delta) = some xs' := by
                                                  simpa [List.append_assoc] using hrb2
                                                obtain ⟨hlp, _⟩ := hlenSplit xs' (Or.inr hrb2')
                                                rw [readBack_append (as₁ := popeqAligns reqPre) (as₂ := [al] ++ popeqAligns reqAfter)
                                                  (vs₁ := sPre.reads) (vs₂ := [vFin] ++ delta) hlp.symm] at hrb2
                                                cases hbp : readBack (popeqAligns reqPre) sPre.reads with
                                                | none => simp [hbp] at hrb2
                                                | some fPre =>
                                                    simp only [hbp, Option.bind_some] at hrb2
                                                    rw [readBack_append (as₁ := [al]) (as₂ := popeqAligns reqAfter) (vs₁ := [vFin]) (vs₂ := delta) rfl] at hrb2
                                                    cases hbb : readBack [al] [vFin] with
                                                    | none => simp [hbb] at hrb2
                                                    | some fBlk =>
                                                        simp only [hbb, Option.bind_some] at hrb2
                                                        cases hba : readBack (popeqAligns reqAfter) delta with
                                                        | none => simp [hba] at hrb2
                                                        | some fAfter =>
                                                            have hrb1 : readBack (popeqAligns reqPre ++ [al, al] ++ popeqAligns reqAfter) (sPre.reads ++ [vFin, vFin] ++ delta) =
                                                                some (fPre ++ fBlk ++ fBlk ++ fAfter) := by
                                                              rw [List.append_assoc (popeqAligns reqPre) [al, al] (popeqAligns reqAfter),
                                                                List.append_assoc sPre.reads [vFin, vFin] delta,
                                                                readBack_append (as₁ := popeqAligns reqPre) (vs₁ := sPre.reads) hlp.symm, hbp, Option.bind_some]
                                                              have h2 : readBack [al, al] [vFin, vFin] = some (fBlk ++ fBlk) := by
                                                                change readBack ([al] ++ [al]) ([vFin] ++ [vFin]) = _
                                                                rw [readBack_append (as₁ := [al]) (as₂ := [al]) (vs₁ := [vFin]) (vs₂ := [vFin]) rfl, hbb]; simp
                                                              rw [readBack_append (as₁ := [al, al]) (as₂ := popeqAligns reqAfter) (vs₁ := [vFin, vFin]) (vs₂ := delta) rfl,
                                                                h2, Option.bind_some, hba]
                                                              simp [List.append_assoc]
                                                            rw [← List.append_assoc sPre.reads [vFin, vFin] delta, hrb1] at hn
                                                            simp at hn
                                          · intro hn
                                            cases hrb1 : readBack (popeqAligns reqPre ++ ([al, al] ++ popeqAligns reqAfter)) (sPre.reads ++ ([vFin, vFin] ++ delta)) with
                                            | none =>
                                                rw [← List.append_assoc (popeqAligns reqPre)] at hrb1
                                                rw [hrb1]; rfl
                                            | some xs =>
                                                have hrb1' : readBack (popeqAligns reqPre ++ [al, al] ++ popeqAligns reqAfter) (sPre.reads ++ [vFin, vFin] ++ delta) = some xs := by
                                                  simpa [List.append_assoc] using hrb1
                                                obtain ⟨hlp, _⟩ := hlenSplit xs (Or.inl hrb1')
                                                rw [readBack_append (as₁ := popeqAligns reqPre) (as₂ := [al, al] ++ popeqAligns reqAfter)
                                                  (vs₁ := sPre.reads) (vs₂ := [vFin, vFin] ++ delta) hlp.symm] at hrb1
                                                cases hbp : readBack (popeqAligns reqPre) sPre.reads with
                                                | none => simp [hbp] at hrb1
                                                | some fPre =>
                                                    simp only [hbp, Option.bind_some] at hrb1
                                                    rw [readBack_append (as₁ := [al, al]) (as₂ := popeqAligns reqAfter) (vs₁ := [vFin, vFin]) (vs₂ := delta) rfl] at hrb1
                                                    cases hbb2 : readBack [al, al] [vFin, vFin] with
                                                    | none => simp [hbb2] at hrb1
                                                    | some fBlk2 =>
                                                        simp only [hbb2, Option.bind_some] at hrb1
                                                        cases hba : readBack (popeqAligns reqAfter) delta with
                                                        | none => simp [hba] at hrb1
                                                        | some fAfter =>
                                                            have hbb : ∃ fBlk, readBack [al] [vFin] = some fBlk := by
                                                              change readBack ([al] ++ [al]) ([vFin] ++ [vFin]) = some fBlk2 at hbb2
                                                              rw [readBack_append (as₁ := [al]) (as₂ := [al]) (vs₁ := [vFin]) (vs₂ := [vFin]) rfl] at hbb2
                                                              cases hb1 : readBack [al] [vFin] with
                                                              | none => simp [hb1] at hbb2
                                                              | some fb => exact ⟨fb, rfl⟩
                                                            obtain ⟨fBlk, hbb⟩ := hbb
                                                            have hrb2 : readBack (popeqAligns reqPre ++ [al] ++ popeqAligns reqAfter) (sPre.reads ++ [vFin] ++ delta) =
                                                                some (fPre ++ fBlk ++ fAfter) := by
                                                              rw [List.append_assoc (popeqAligns reqPre) [al] (popeqAligns reqAfter),
                                                                List.append_assoc sPre.reads [vFin] delta,
                                                                readBack_append (as₁ := popeqAligns reqPre) (vs₁ := sPre.reads) hlp.symm, hbp, Option.bind_some,
                                                                readBack_append (as₁ := [al]) (as₂ := popeqAligns reqAfter) (vs₁ := [vFin]) (vs₂ := delta) rfl, hbb, Option.bind_some, hba]
                                                              simp [List.append_assoc]
                                                            rw [← List.append_assoc sPre.reads [vFin] delta, hrb2] at hn
                                                            simp at hn
                                        · intro xs xs' σ₁ σ₂ hs1 hs2
                                          cases hrb1 : readBack (popeqAligns reqPre ++ [al, al] ++ popeqAligns reqAfter) (sPre.reads ++ [vFin, vFin] ++ delta) with
                                          | none =>
                                              rw [← List.append_assoc sPre.reads [vFin, vFin] delta, hrb1] at hs1
                                              cases hs1
                                          | some xs0 =>
                                              rw [← List.append_assoc sPre.reads [vFin, vFin] delta, hrb1] at hs1
                                              simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hs1
                                              obtain ⟨rfl, rfl⟩ := hs1
                                              obtain ⟨hlp, _⟩ := hlenSplit xs0 (Or.inl hrb1)
                                              rw [List.append_assoc (popeqAligns reqPre) [al, al] (popeqAligns reqAfter),
                                                List.append_assoc sPre.reads [vFin, vFin] delta,
                                                readBack_append (as₁ := popeqAligns reqPre) (vs₁ := sPre.reads) hlp.symm] at hrb1
                                              cases hbp : readBack (popeqAligns reqPre) sPre.reads with
                                              | none => simp [hbp] at hrb1
                                              | some fPre =>
                                                  simp only [hbp, Option.bind_some] at hrb1
                                                  rw [readBack_append (as₁ := [al, al]) (as₂ := popeqAligns reqAfter) (vs₁ := [vFin, vFin]) (vs₂ := delta) rfl] at hrb1
                                                  cases hbb2' : readBack [al, al] [vFin, vFin] with
                                                  | none => simp [hbb2'] at hrb1
                                                  | some fBlk2 =>
                                                      have hbb : ∃ fBlk, readBack [al] [vFin] = some fBlk ∧ readBack [al, al] [vFin, vFin] = some (fBlk ++ fBlk) := by
                                                        have hbb2'' : readBack ([al] ++ [al]) ([vFin] ++ [vFin]) = some fBlk2 := hbb2'
                                                        rw [readBack_append (as₁ := [al]) (as₂ := [al]) (vs₁ := [vFin]) (vs₂ := [vFin]) rfl] at hbb2''
                                                        cases h1 : readBack [al] [vFin] with
                                                        | none => simp [h1] at hbb2''
                                                        | some fb =>
                                                            simp only [h1, Option.bind_some, Option.map_some, Option.some.injEq] at hbb2''
                                                            subst hbb2''
                                                            exact ⟨fb, rfl, by
                                                              change readBack ([al] ++ [al]) ([vFin] ++ [vFin]) = _
                                                              rw [readBack_append (as₁ := [al]) (as₂ := [al]) (vs₁ := [vFin]) (vs₂ := [vFin]) rfl, h1]
                                                              rfl⟩
                                                      obtain ⟨fBlk, hbb1, hbb2⟩ := hbb
                                                      rw [hbb2, Option.bind_some] at hrb1
                                                      cases hba : readBack (popeqAligns reqAfter) delta with
                                                      | none => simp [hba] at hrb1
                                                      | some fAfter =>
                                                          simp only [hba, Option.map_some, Option.some.injEq] at hrb1
                                                          subst hrb1
                                                          have hrb2 : readBack (popeqAligns reqPre ++ [al] ++ popeqAligns reqAfter) (sPre.reads ++ [vFin] ++ delta) =
                                                              some (fPre ++ fBlk ++ fAfter) := by
                                                            rw [List.append_assoc (popeqAligns reqPre) [al] (popeqAligns reqAfter),
                                                              List.append_assoc sPre.reads [vFin] delta,
                                                              readBack_append (as₁ := popeqAligns reqPre) (vs₁ := sPre.reads) hlp.symm, hbp, Option.bind_some,
                                                              readBack_append (as₁ := [al]) (as₂ := popeqAligns reqAfter) (vs₁ := [vFin]) (vs₂ := delta) rfl, hbb1, Option.bind_some, hba]
                                                            simp [List.append_assoc]
                                                          rw [← List.append_assoc sPre.reads [vFin] delta, hrb2] at hs2
                                                          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hs2
                                                          obtain ⟨rfl, rfl⟩ := hs2
                                                          refine ⟨rfl, fPre, fBlk, fAfter, ?_, ?_, ?_, by simp [List.append_assoc], by simp [List.append_assoc]⟩
                                                          · rw [readBack_width hbp, popeqWidthsOk_width hwPre hqp]
                                                          · rw [readBack_width hbb1]; simp [alignWidth]
                                                          · rw [readBack_width hba, popeqWidthsOk_width hwAfter hqa]
                                  · simp only [hstrong, Bool.false_eq_true, ite_false, Option.bind_none]
                                    refine ⟨by simp, fun _ _ _ _ h => by cases h⟩
                            | nil =>
                                simp only [Option.bind_none]
                                refine ⟨by simp, fun _ _ _ _ h => by cases h⟩
  constructor
  · by_cases hqn : Exec.request p env ops = none
    · have hqn' : Exec.request p env ops' = none := hreqs.1.mp hqn
      simp [hqn, hqn']
    · cases hq : Exec.request p env ops with
      | none => exact False.elim (hqn hq)
      | some req =>
          obtain ⟨reqPre, reqBody, reqAfter, hqp, hqb, hqa, rfl, hq'⟩ := hreqs.2 req hq
          rw [hq']
          simp only [Option.bind_some]
          exact (hBodyMain reqPre reqBody reqAfter hqp hqb hqa).1
  · intro req req' xs xs' σ₁ σ₂ hq hq' ho1 ho2
    obtain ⟨reqPre, reqBody, reqAfter, hqp, hqb, hqa, rfl, hqEq⟩ := hreqs.2 req hq
    rw [hqEq] at hq'
    cases hq'
    exact (hBodyMain reqPre reqBody reqAfter hqp hqb hqa).2 xs xs' σ₁ σ₂ ho1 ho2

/-! ### Environment, `bindStmts`, `ledgerGroups`, and single-collapse soundness -/

private def bindStmts (copies : List (Var × Var)) : List Stmt :=
  copies.map fun (v₁, v₂) => .bind v₂ "" (.var v₁)

private def lookupVar {α : Type} : List (Var × α) → Var → Option α
  | [], _ => none
  | (k, v) :: rest, w => if w == k then some v else lookupVar rest w

private theorem lookupVar_append {α : Type} (a b : List (Var × α)) (w : Var) :
    lookupVar (a ++ b) w = (lookupVar a w).or (lookupVar b w) := by
  induction a with
  | nil => rfl
  | cons kv a ih =>
      rcases kv with ⟨k, v⟩
      simp only [List.cons_append, lookupVar]
      split
      · rfl
      · exact ih

private theorem lookupVar_none_of_not_mem {α : Type} : ∀ (l : List (Var × α)) (w : Var),
    w ∉ l.map Prod.fst → lookupVar l w = none
  | [], _, _ => rfl
  | (k, v) :: l, w, hw => by
      simp only [List.map_cons, List.mem_cons, not_or] at hw
      simp only [lookupVar, beq_iff_eq, hw.1, ite_false]
      exact lookupVar_none_of_not_mem l w hw.2

private theorem lookupVar_zip_eq_fst {α : Type} : ∀ {l : List (Var × α)} {w : Var},
    (lookupVar l w).isSome ↔ w ∈ l.map Prod.fst
  | [], _ => by simp [lookupVar]
  | (k, v) :: l, w => by
      simp only [lookupVar, List.map_cons, List.mem_cons, beq_iff_eq]
      by_cases h : w = k
      · simp [h]
      · simp [h, lookupVar_zip_eq_fst]

private theorem assign_lookup (env : Env) :
    ∀ {rs : List Var} {xs : List Fr} {env' : Env},
      rs.Nodup →
      Exec.assign env (rs.map fun v => (v, none)) xs = some env' →
      ∀ w, env' w = ((lookupVar (rs.zip xs) w).map Zkir.Value.native).getD (env w)
  | [], [], env', _, h, w => by simp [Exec.assign] at h; subst h; rfl
  | [], _ :: _, _, _, h, _ => by simp [Exec.assign] at h
  | _ :: _, [], _, _, h, _ => by simp [Exec.assign] at h
  | r :: rs, x :: xs, env', hnd, h, w => by
      simp only [List.map_cons, Exec.assign] at h
      have hnd' := List.nodup_cons.mp hnd
      have ih := assign_lookup (env.set r x) hnd'.2 h w
      rw [ih]
      simp only [List.zip_cons_cons, lookupVar, beq_iff_eq]
      by_cases hwr : w = r
      · subst hwr
        have hnone := lookupVar_none_of_not_mem (rs.zip xs) w (by
          intro hm
          apply hnd'.1
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hm
          exact (List.of_mem_zip hab).1)
        rw [hnone]
        simp [Env.set, Env.setVal]
      · simp [hwr, Env.set, Env.setVal]

private theorem lookupVar_zip_map {α β : Type} (f : α → β) :
    ∀ (a : List Var) (b : List α) (w : Var), lookupVar (a.zip (b.map f)) w = (lookupVar (a.zip b) w).map f
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | k :: a, x :: b, w => by
      simp only [List.map_cons, List.zip_cons_cons, lookupVar]
      split
      · rfl
      · exact lookupVar_zip_map f a b w

/-- After a successful plain `assign`, every assigned variable holds a native value. -/
private theorem assign_native_of_mem : ∀ {env env' : Env} {rs : List Var} {xs : List Fr},
    Exec.assign env (rs.map fun v => (v, none)) xs = some env' →
    ∀ v, (v ∈ rs ∨ ∃ x, env v = .native x) → ∃ x, env' v = .native x
  | env, env', [], xs, h, v, hv => by
      cases xs <;> simp [Exec.assign] at h
      subst h
      rcases hv with hv | hv
      · cases hv
      · exact hv
  | _, _, _ :: _, [], h, _, _ => by simp [Exec.assign] at h
  | env, env', r :: rs, x :: xs, h, v, hv => by
      simp only [List.map_cons, Exec.assign] at h
      refine assign_native_of_mem h v ?_
      by_cases hvr : v = r
      · subst hvr; exact Or.inr ⟨x, by simp [Env.set, Env.setVal]⟩
      · rcases hv with hv | ⟨y, hy⟩
        · exact Or.inl ((List.mem_cons.mp hv).resolve_left hvr)
        · exact Or.inr ⟨y, by simp [Env.set, Env.setVal, hvr, hy]⟩

/-- A successful `.ledger` step leaves every read variable native. -/
private theorem step_ledger_natives {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) {s r : Exec.State ω σ}
    {g : Expr} {rs : List Var} {ops : List (Op Expr)} (h : Exec.step p O s (.ledger g rs ops) = some r) :
    ∀ v ∈ rs, ∃ x, r.env v = .native x := by
  intro v hv
  rcases step_ledger_cases p O h with ⟨he, -⟩ | ⟨gv, -, ⟨-, -, ha, -⟩ | ⟨-, req, xs, -, -, ha, -⟩⟩
  · simp only [Bool.and_eq_true, List.isEmpty_iff] at he
    simp [he.1] at hv
  · exact assign_native_of_mem ha v (Or.inl hv)
  · exact assign_native_of_mem ha v (Or.inl hv)

private abbrev VarsDisjoint (a b : List Var) : Prop := ∀ x, x ∈ a → x ∉ b

private theorem filter_const_true {α : Type} (l : List α) : l.filter (fun _ => true) = l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem steps_bindStmts {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (cps : List (Var × Var)) (s : Exec.State ω σ),
      VarsDisjoint (cps.map Prod.fst) (cps.map Prod.snd) →
      (cps.map Prod.snd).Nodup →
      (∀ v ∈ cps.map Prod.fst, ∃ x, s.env v = .native x) →
      ∃ s', Exec.steps p O (bindStmts cps) s = some s' ∧
        s'.priv = s.priv ∧ s'.pub = s.pub ∧ s'.groups = s.groups ∧
        s'.private_ = s.private_ ∧ s'.ledger = s.ledger ∧
        (∀ w, s'.env w = (lookupVar ((cps.map Prod.snd).zip ((cps.map Prod.fst).map s.env)) w).getD (s.env w))
  | [], s, _, _, _ => ⟨s, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | (v₁, v₂) :: cps, s, hdis, hnd, hnat => by
      have hnd' := List.nodup_cons.mp hnd
      have hdisRest : VarsDisjoint (cps.map Prod.fst) (cps.map Prod.snd) := by
        intro x hx1 hx2; exact hdis x (by simp [hx1]) (by simp [hx2])
      have hv2_notin_fst : v₂ ∉ cps.map Prod.fst := fun hm => hdis v₂ (by simp [hm]) (by simp)
      obtain ⟨x₁, hx₁⟩ := hnat v₁ (by simp)
      have hset : s.env.set v₂ x₁ = s.env.setVal v₂ (s.env v₁) := by rw [hx₁]; rfl
      simp only [bindStmts, List.map_cons, Exec.steps, Exec.step, Expr.eval_var, hx₁,
        Value.asNative_native, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      rw [hset]
      have hnatRest : ∀ v ∈ cps.map Prod.fst, ∃ x, (s.env.setVal v₂ (s.env v₁)) v = .native x := by
        intro v hv
        have hne : v ≠ v₂ := fun heq => hv2_notin_fst (heq ▸ hv)
        simpa [Env.setVal, hne] using hnat v (by simp [hv])
      obtain ⟨s', hs', hpr, hpu, hgr, hprv, hled, henv⟩ :=
        steps_bindStmts p O cps { s with env := s.env.setVal v₂ (s.env v₁) } hdisRest hnd'.2 hnatRest
      refine ⟨s', hs', hpr, hpu, hgr, hprv, hled, fun w => ?_⟩
      rw [henv w]
      have hmap : List.map (s.env.setVal v₂ (s.env v₁)) (cps.map Prod.fst) = List.map s.env (cps.map Prod.fst) := by
        simp only [List.map_map]
        apply List.map_congr_left
        intro cp hcp
        have hne : cp.1 ≠ v₂ := fun heq => hv2_notin_fst (by rw [← heq]; exact List.mem_map_of_mem hcp)
        simp [Function.comp, Env.setVal, hne]
      dsimp only
      rw [hmap]
      simp only [List.zip_cons_cons, lookupVar, beq_iff_eq]
      by_cases hw : w = v₂
      · subst hw
        have hnone := lookupVar_none_of_not_mem
          ((cps.map Prod.snd).zip (List.map s.env (cps.map Prod.fst))) w
          (by
            intro hm
            apply hnd'.1
            obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hm
            exact (List.of_mem_zip hab).1)
        rw [hnone]
        simp [Env.setVal, hx₁]
      · simp [hw, Env.setVal]

private theorem zip_map_fst_snd {α β : Type} (a : List α) (b : List β) (h : a.length = b.length) :
    (a.zip b).map Prod.fst = a ∧ (a.zip b).map Prod.snd = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
      cases b with
      | nil => simp at h
      | cons y b =>
          have ih' := ih b (by simpa using h)
          simp [ih'.1, ih'.2]

private theorem split_reads_of_allResults :
    ∀ (ops₁ ops₂ : List (Op Expr)) (rs : List Var),
      allResults (ops₁ ++ ops₂) = rs.map Expr.var →
      ∃ rs₁ rs₂ : List Var,
        rs = rs₁ ++ rs₂ ∧
        allResults ops₁ = rs₁.map Expr.var ∧
        allResults ops₂ = rs₂.map Expr.var
  | ops₁, ops₂, rs, h => by
      rw [allResults_append] at h
      refine ⟨rs.take (allResults ops₁).length, rs.drop (allResults ops₁).length, (List.take_append_drop _ _).symm, ?_, ?_⟩
      · have h1 := congrArg (List.take (allResults ops₁).length) h
        rw [List.take_left' rfl, ← List.map_take] at h1
        exact h1
      · have h2 := congrArg (List.drop (allResults ops₁).length) h
        rw [List.drop_left' rfl, ← List.map_drop] at h2
        exact h2

private theorem var_map_inj : ∀ {a b : List Var}, a.map Expr.var = b.map Expr.var → a = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
      simp only [List.map_cons, List.cons.injEq, Expr.var.injEq] at h
      rw [h.1, var_map_inj h.2]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem ledgerGroups_eval_popeq_vars (p : Prims) (env : Env) (active c : Bool)
    (al : List AlignAtom) (vs : List Var) (hvs : ∀ v ∈ vs, ∃ x, env v = .native x) :
    (ledgerGroups p env active [.popeq c al (vs.map Expr.var)]).isSome = true := by
  have hev : ∀ es : List Var, (∀ v ∈ es, ∃ x, env v = .native x) →
      ∃ xs : List Fr, Expr.evalList p env (es.map Expr.var) = some xs := by
    intro es hes; induction es with
    | nil => exact ⟨[], rfl⟩
    | cons v es ih =>
        obtain ⟨xs, hxs⟩ := ih fun u hu => hes u (by simp [hu])
        obtain ⟨x, hx⟩ := hes v (by simp)
        exact ⟨x :: xs, by simp [Expr.evalList, hx, hxs]⟩
  obtain ⟨xs, hxs⟩ := hev vs hvs
  simp only [ledgerGroups, Op.encode]
  have hlist : ∃ vals, Expr.evalList p env (Op.encode Expr.const (Op.popeq c al (vs.map Expr.var))) = some vals := by
    simp only [Op.encode]
    have hc : ∀ ks : List Int, ∃ ys, Expr.evalList p env (ks.map Expr.const) = some ys := by
      intro ks; induction ks with
      | nil => exact ⟨[], rfl⟩
      | cons k ks ihk => obtain ⟨ys, hys⟩ := ihk; exact ⟨Fr.ofInt k :: ys, by simp [Expr.evalList, hys]⟩
    have happ : ∀ a b : List Expr, (∃ x, Expr.evalList p env a = some x) → (∃ y, Expr.evalList p env b = some y) →
        ∃ z, Expr.evalList p env (a ++ b) = some z := by
      intro a b ⟨x, hx⟩ ⟨y, hy⟩
      induction a generalizing x with
      | nil => simp [Expr.evalList] at hx; subst hx; exact ⟨y, hy⟩
      | cons e a iha =>
          simp only [List.cons_append, Expr.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hx ⊢
          obtain ⟨v, hv, xr, hxr, hxEq⟩ := hx
          rw [Option.some.injEq] at hxEq; subst hxEq
          obtain ⟨z, hz⟩ := iha xr hxr
          exact ⟨v :: z, v, hv, z, hz, rfl⟩
    have h1 : ∃ z1, Expr.evalList p env [Expr.const (if c then 13 else 12), Expr.const al.length] = some z1 :=
      ⟨[Fr.ofInt (if c then 13 else 12), Fr.ofInt al.length], by simp [Expr.evalList]⟩
    have h2 : ∃ z2, Expr.evalList p env (List.map (fun a => Expr.const (atomCode a)) al) = some z2 := by
      obtain ⟨ys, hys⟩ := hc (al.map atomCode)
      rw [List.map_map] at hys
      exact ⟨ys, hys⟩
    have h12 := happ _ _ h1 h2
    have h3 : ∃ z3, Expr.evalList p env (List.map Expr.var vs) = some z3 := ⟨xs, hxs⟩
    have h123 := happ _ _ h12 h3
    simpa [List.cons_append, List.append_assoc] using h123
  obtain ⟨vals, hvals⟩ := hlist
  simp only [Op.encode] at hvals
  rw [hvals]
  rfl

private theorem ledgerGroups_dup0_isSome (p : Prims) (env : Env) (active : Bool) :
    (ledgerGroups p env active [.dup 0]).isSome = true := by
  simp [ledgerGroups, Op.encode, Expr.evalList]

private theorem opsVars_append (a b : List (Op Expr)) :
    opsVars (a ++ b) = opsVars a ++ opsVars b := by
  simp [opsVars, List.flatMap_append]

private theorem ledgerGroups_isSome_append (p : Prims) (env : Env) (active : Bool) (a b : List (Op Expr)) :
    (ledgerGroups p env active (a ++ b)).isSome =
      ((ledgerGroups p env active a).isSome && (ledgerGroups p env active b).isSome) := by
  rw [lm_ledgerGroups_append]
  cases ledgerGroups p env active a <;> cases ledgerGroups p env active b <;> simp

private theorem filter_notin_nodup {rsPre vs₁ vs₂ rsTail : List Var}
    (hnd : (rsPre ++ vs₁ ++ vs₂ ++ rsTail).Nodup) :
    (rsPre ++ vs₁ ++ vs₂ ++ rsTail).filter (fun v => !vs₂.contains v) = rsPre ++ vs₁ ++ rsTail := by
  have hf : ∀ (l : List Var), (∀ v ∈ l, v ∉ vs₂) → l.filter (fun v => !vs₂.contains v) = l := by
    intro l hl
    exact List.filter_eq_self.mpr fun v hv => by simp [hl v hv]
  have hf2 : vs₂.filter (fun v => !vs₂.contains v) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv; simp [hv]
  simp only [List.filter_append]
  have hm1 : (rsPre ++ vs₁ ++ vs₂).Nodup := (List.nodup_append.mp hnd).1
  have hp1 : ∀ v ∈ rsPre, v ∉ vs₂ := fun v hv1 hv2 =>
    (List.nodup_append.mp hm1).2.2 v (List.mem_append.mpr (Or.inl hv1)) v hv2 rfl
  have hp2 : ∀ v ∈ vs₁, v ∉ vs₂ := fun v hv1 hv2 =>
    (List.nodup_append.mp hm1).2.2 v (List.mem_append.mpr (Or.inr hv1)) v hv2 rfl
  have hp3 : ∀ v ∈ rsTail, v ∉ vs₂ := fun v hv1 hv2 =>
    (List.nodup_append.mp hnd).2.2 v (List.mem_append.mpr (Or.inr hv2)) v hv1 rfl
  rw [hf rsPre hp1, hf vs₁ hp2, hf2, hf rsTail hp3]
  simp [List.append_assoc]

private theorem step_collapse_one {ω : Type} (H : Hooks) (p : Prims) (w : Exec.WitnessOracle ω LedgerState)
    {g : Expr} {rs : List Var} {pre body : List (Op Expr)} {c₁ c₂ : Bool} {al : List AlignAtom}
    {vs₁ vs₂ : List Var} {after₂ : List (Op Expr)} {ds : List (Option Nat)}
    (hprob : IR.ledgerProblem rs (pre ++ (.dup 0 :: body ++ [.popeq c₁ al (vs₁.map Expr.var)]) ++
      (.dup 0 :: body ++ [.popeq c₂ al (vs₂.map Expr.var)]) ++ after₂) = none)
    (hwok : popeqWidthsOk (pre ++ (.dup 0 :: body ++ [.popeq c₁ al (vs₁.map Expr.var)]) ++
      (.dup 0 :: body ++ [.popeq c₂ al (vs₂.map Expr.var)]) ++ after₂) = true)
    (hend : endSkip 0 pre = 0)
    (hval : validDepths body ds = true)
    (hno : ∀ op ∈ body, ∀ c' al' es', op ≠ .popeq c' al' es')
    (hl1 : vs₁.length = alignWidth al)
    (hl2 : vs₂.length = alignWidth al)
    (s : Exec.State ω LedgerState)
    (hnat : ∀ v ∈ vs₁ ++ vs₂, ∃ x, s.env v = .native x) :
    let blk₁ := .dup 0 :: body ++ [.popeq c₁ al (vs₁.map Expr.var)]
    let blk₂ := .dup 0 :: body ++ [.popeq c₂ al (vs₂.map Expr.var)]
    let ops := pre ++ blk₁ ++ blk₂ ++ after₂
    let ops' := pre ++ blk₁ ++ after₂
    (Exec.steps p (oracles H w) [.ledger g rs ops] s).map Exec.State.obs =
      (Exec.steps p (oracles H w) (.ledger g (rs.filter fun v => !vs₂.contains v) ops' :: bindStmts (vs₁.zip vs₂)) s).map Exec.State.obs := by
  intro blk₁ blk₂ ops ops'
  have hprob' := hprob
  rw [LedgerWF.ledgerProblem_none_iff] at hprob'
  obtain ⟨hAllRes, hNodup, hNoBlank⟩ := hprob'
  -- Split rs into rsPre ++ vs₁ ++ vs₂ ++ rsTail
  have hno1 := allResults_popeq_free hno
  have har_blk1 : allResults blk₁ = vs₁.map Expr.var := by
    simp only [blk₁, allResults, List.flatMap_cons, List.flatMap_append, Op.results,
      List.nil_append]
    simpa [allResults] using hno1
  have har_blk2 : allResults blk₂ = vs₂.map Expr.var := by
    simp only [blk₂, allResults, List.flatMap_cons, List.flatMap_append, Op.results,
      List.nil_append]
    simpa [allResults] using hno1
  obtain ⟨rs123, rsTail, hrs_eq, h123, har_tail⟩ := split_reads_of_allResults (pre ++ blk₁ ++ blk₂) after₂ rs (by simpa [blk₁, blk₂, List.append_assoc] using hAllRes)
  obtain ⟨rs12, rs_v2, h12_eq, h12, hv2_map⟩ := split_reads_of_allResults (pre ++ blk₁) blk₂ rs123 h123
  obtain ⟨rsPre, rs_v1, h1_eq, har_pre, hv1_map⟩ := split_reads_of_allResults pre blk₁ rs12 h12
  rw [har_blk1] at hv1_map
  rw [har_blk2] at hv2_map
  obtain rfl : vs₁ = rs_v1 := var_map_inj hv1_map
  obtain rfl : vs₂ = rs_v2 := var_map_inj hv2_map
  subst h1_eq h12_eq hrs_eq
  let rs' := (rsPre ++ vs₁ ++ vs₂ ++ rsTail).filter fun v => !vs₂.contains v
  have hrs'_eq : rs' = rsPre ++ vs₁ ++ rsTail := filter_notin_nodup hNodup
  have hzipEq := zip_map_fst_snd vs₁ vs₂ (by omega)
  have hnd12 : (rsPre ++ vs₁ ++ vs₂).Nodup := (List.nodup_append.mp hNodup).1
  have hdis12 : VarsDisjoint vs₁ vs₂ := fun x hx1 hx2 =>
    (List.nodup_append.mp hnd12).2.2 x (List.mem_append.mpr (Or.inr hx1)) x hx2 rfl
  have hndV2 : vs₂.Nodup := (List.nodup_append.mp hnd12).2.1
  have hdisBinds : VarsDisjoint ((vs₁.zip vs₂).map Prod.fst) ((vs₁.zip vs₂).map Prod.snd) := by
    rw [hzipEq.1, hzipEq.2]; exact hdis12
  have hndBinds : ((vs₁.zip vs₂).map Prod.snd).Nodup := by
    rw [hzipEq.2]; exact hndV2
  -- Helper: no variable mentioned in `ops'` belongs to `vs₂`
  have hNoV2_ops' : ∀ v ∈ opsVars ops', v ∉ vs₂ := by
    intro v hv hm2
    simp only [opsVars, List.mem_flatMap] at hv
    obtain ⟨op, hop, x, hx, hxv⟩ := hv
    have hopIn : op ∈ ops := by
      simp only [ops, ops', List.mem_append] at hop ⊢
      rcases hop with (h1 | h2) | h3
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inr h3
    by_cases hres : x ∈ op.results
    · have hres' : x ∈ allResults ops' := List.mem_flatMap.mpr ⟨op, hop, hres⟩
      have har' : allResults ops' = (rsPre ++ vs₁ ++ rsTail).map Expr.var := by
        simp [ops', allResults_append, har_pre, har_blk1, har_tail, List.map_append]
      rw [har', List.mem_map] at hres'
      obtain ⟨u, hu, rfl⟩ := hres'
      have hvu : v = u := by simpa [Expr.vars] using hxv
      subst hvu
      have hdis1 := (List.nodup_append.mp hnd12).2.2
      have hdis2 := (List.nodup_append.mp hNodup).2.2
      rcases List.mem_append.mp hu with h12 | ht
      · exact hdis1 v h12 v hm2 rfl
      · exact hdis2 v (List.mem_append.mpr (Or.inr hm2)) v ht rfl
    · have hblank : x ∈ op.blank.encode Expr.const := by
        cases op <;> simp only [Op.encode, Op.blank, Op.results] at hx hres ⊢
        all_goals
          first
          | exact hx
          | (simp only [List.append_nil] at ⊢; rcases List.mem_append.mp hx with h1 | h2; exact h1; exact False.elim (hres h2))
      have hvBlank : v ∈ Expr.varsList (ops.flatMap fun op => op.blank.encode Expr.const) := by
        rw [Damp.Emit.varsList_eq_flatMap, List.mem_flatMap]
        exact ⟨x, List.mem_flatMap.mpr ⟨op, hopIn, hblank⟩, hxv⟩
      exact hNoBlank v hvBlank (by simp [hm2])
  -- Compare Exec.steps directly via step_ledger_nf
  have hneOps : ops ≠ [] := by simp [ops, blk₁]
  have hneOps' : ops' ≠ [] := by simp [ops', blk₁]
  simp only [Exec.steps, Option.bind_eq_bind]
  rw [step_ledger_nf p (oracles H w) s g (rsPre ++ vs₁ ++ vs₂ ++ rsTail) ops hneOps,
      step_ledger_nf p (oracles H w) s g rs' ops' hneOps']
  cases hg : g.eval p s.env with
  | none => simp [Option.bind_none]
  | some gv =>
    simp only [Option.bind_some]
    cases hb : asBool gv with
    | none => simp [Option.bind_none]
    | some b =>
      simp only [Option.bind_some]
      have hagreeEnv : ∀ (fPre fBlk fAfter : List Fr) (env1 env2 : Env),
          fPre.length = rsPre.length →
          fBlk.length = vs₁.length →
          fAfter.length = rsTail.length →
          Exec.assign s.env ((rsPre ++ vs₁ ++ vs₂ ++ rsTail).map fun v => (v, none))
            (fPre ++ fBlk ++ fBlk ++ fAfter) = some env1 →
          Exec.assign s.env ((rsPre ++ vs₁ ++ rsTail).map fun v => (v, none))
            (fPre ++ fBlk ++ fAfter) = some env2 →
          env1 = (fun w => (lookupVar (vs₂.zip (vs₁.map env2)) w).getD (env2 w)) := by
        intro fPre fBlk fAfter env1 env2 hlPre hlBlk hlAfter ha1 ha2
        funext u
        rw [assign_lookup s.env hNodup ha1 u]
        have hnd2 : (rsPre ++ vs₁ ++ rsTail).Nodup := by
          have := hNodup
          rw [List.nodup_append] at this
          have hm := List.nodup_append.mp this.1
          rw [List.nodup_append]
          refine ⟨hm.1, this.2.1, fun a ha b hb hab => this.2.2 a (List.mem_append.mpr (Or.inl ha)) b hb hab⟩
        rw [assign_lookup s.env hnd2 ha2 u]
        have hz1 : (rsPre ++ vs₁ ++ vs₂ ++ rsTail).zip (fPre ++ fBlk ++ fBlk ++ fAfter) =
            (rsPre.zip fPre ++ vs₁.zip fBlk) ++ vs₂.zip fBlk ++ rsTail.zip fAfter := by
          have : vs₁.length = vs₂.length := by omega
          simp [List.zip_append, hlPre, hlBlk, this, List.append_assoc]
        have hz2 : (rsPre ++ vs₁ ++ rsTail).zip (fPre ++ fBlk ++ fAfter) =
            (rsPre.zip fPre ++ vs₁.zip fBlk) ++ rsTail.zip fAfter := by
          simp [List.zip_append, hlPre, hlBlk, List.append_assoc]
        have hreads2 : vs₁.map env2 = fBlk.map Zkir.Value.native := by
          have hm := assign_reads hnd2 ha2
          have := congrArg (List.drop rsPre.length) hm
          rw [List.map_append, List.map_append] at this
          have ht := congrArg (List.take vs₁.length) this
          simpa [hlPre, hlBlk] using ht
        rw [hreads2, lookupVar_zip_map, hz1, hz2, lookupVar_append, lookupVar_append, lookupVar_append]
        rw [lookupVar_append (rsPre.zip fPre ++ vs₁.zip fBlk) (rsTail.zip fAfter) u,
            lookupVar_append (rsPre.zip fPre) (vs₁.zip fBlk) u]
        by_cases hu2 : u ∈ vs₂
        · have hnPre : lookupVar (rsPre.zip fPre) u = none := by
            apply lookupVar_none_of_not_mem
            rw [zip_map_fst_snd rsPre fPre hlPre.symm |>.1]
            intro hm; exact (List.nodup_append.mp hnd12).2.2 u (List.mem_append.mpr (Or.inl hm)) u hu2 rfl
          have hnV1 : lookupVar (vs₁.zip fBlk) u = none := by
            apply lookupVar_none_of_not_mem
            rw [zip_map_fst_snd vs₁ fBlk hlBlk.symm |>.1]
            intro hm; exact (List.nodup_append.mp hnd12).2.2 u (List.mem_append.mpr (Or.inr hm)) u hu2 rfl
          have hnTail : lookupVar (rsTail.zip fAfter) u = none := by
            apply lookupVar_none_of_not_mem
            rw [zip_map_fst_snd rsTail fAfter hlAfter.symm |>.1]
            intro hm; exact (List.nodup_append.mp hNodup).2.2 u (List.mem_append.mpr (Or.inr hu2)) u hm rfl
          rw [hnPre, hnV1, hnTail]
          cases lookupVar (vs₂.zip fBlk) u <;> rfl
        · have hn2 : lookupVar (vs₂.zip fBlk) u = none := by
            apply lookupVar_none_of_not_mem
            rw [zip_map_fst_snd vs₂ fBlk (by omega) |>.1]
            exact hu2
          rw [hn2]
          cases lookupVar (rsPre.zip fPre) u <;>
            cases lookupVar (vs₁.zip fBlk) u <;>
            cases lookupVar (rsTail.zip fAfter) u <;> rfl
      have hGroups : ∀ (active : Bool) (fPre fBlk fAfter : List Fr) (env1 env2 : Env),
          fPre.length = rsPre.length →
          fBlk.length = vs₁.length →
          fAfter.length = rsTail.length →
          Exec.assign s.env ((rsPre ++ vs₁ ++ vs₂ ++ rsTail).map fun v => (v, none))
            (fPre ++ fBlk ++ fBlk ++ fAfter) = some env1 →
          Exec.assign s.env ((rsPre ++ vs₁ ++ rsTail).map fun v => (v, none))
            (fPre ++ fBlk ++ fAfter) = some env2 →
          (ledgerGroups p env1 active ops).isSome = (ledgerGroups p env2 active ops').isSome := by
        intro active fPre fBlk fAfter env1 env2 hlPre hlBlk hlAfter ha1 ha2
        have heq_on_env : ∀ (v : Var), v ∉ vs₂ → env1 v = env2 v := by
          intro v hv2
          rw [hagreeEnv fPre fBlk fAfter env1 env2 hlPre hlBlk hlAfter ha1 ha2]
          dsimp only
          have hnone : lookupVar (vs₂.zip (vs₁.map env2)) v = none := by
            apply lookupVar_none_of_not_mem
            rw [zip_map_fst_snd vs₂ (vs₁.map env2) (by simp; omega) |>.1]
            exact hv2
          rw [hnone]; rfl
        have hcongr_ops' : ledgerGroups p env1 active ops' = ledgerGroups p env2 active ops' :=
          ledgerGroups_congr' p active ops' fun v hv => heq_on_env v (hNoV2_ops' v hv)
        rw [← hcongr_ops']
        have hpq1 := ledgerGroups_eval_popeq_vars p env1 active c₁ al vs₁
          fun v hv => assign_native_of_mem ha1 v (Or.inl (by simp [hv]))
        have hpq2 := ledgerGroups_eval_popeq_vars p env1 active c₂ al vs₂
          fun v hv => assign_native_of_mem ha1 v (Or.inl (by simp [hv]))
        simp only [ops, ops', blk₁, blk₂]
        simp only [ledgerGroups_isSome_append, hpq1, hpq2, Bool.and_true]
        cases (ledgerGroups p env1 active pre).isSome <;>
          cases (ledgerGroups p env1 active (.dup 0 :: body)).isSome <;>
          cases (ledgerGroups p env1 active after₂).isSome <;> rfl
      cases b
      · -- b = false
        simp only [Bool.false_eq_true, ite_false]
        obtain ⟨env1, ha1⟩ := assign_zeros s.env (rsPre ++ vs₁ ++ vs₂ ++ rsTail)
        rw [hrs'_eq]
        obtain ⟨env2, ha2⟩ := assign_zeros s.env (rsPre ++ vs₁ ++ rsTail)
        rw [ha1, ha2]
        simp only [Option.bind_some]
        have ha1' : Exec.assign s.env ((rsPre ++ vs₁ ++ vs₂ ++ rsTail).map fun v => (v, none))
            ((rsPre.map fun _ => (0 : Fr)) ++ (vs₁.map fun _ => 0) ++ (vs₁.map fun _ => 0) ++ (rsTail.map fun _ => 0)) = some env1 := by
          have hvs : (vs₂.map fun _ => (0 : Fr)) = vs₁.map fun _ => 0 := by
            apply List.ext_getElem
            · simp; omega
            · intro _ _ _; simp
          simpa [List.map_append, hvs, List.append_assoc] using ha1
        have ha2' : Exec.assign s.env ((rsPre ++ vs₁ ++ rsTail).map fun v => (v, none))
            ((rsPre.map fun _ => (0 : Fr)) ++ (vs₁.map fun _ => 0) ++ (rsTail.map fun _ => 0)) = some env2 := by
          simpa [List.map_append, List.append_assoc] using ha2
        have hgs := hGroups false _ _ _ env1 env2 (by simp) (by simp) (by simp) ha1' ha2'
        cases hl1g : ledgerGroups p env1 false ops with
        | none =>
            have hl2g : ledgerGroups p env2 false ops' = none := by
              rw [hl1g] at hgs; cases h2 : ledgerGroups p env2 false ops' <;> simp_all
            simp [hl2g]
        | some gs₁ =>
            have hl2_ne : ledgerGroups p env2 false ops' ≠ none := fun hn => by
              rw [hl1g, hn] at hgs; simp at hgs
            cases hl2g : ledgerGroups p env2 false ops' with
            | none => exact False.elim (hl2_ne hl2g)
            | some gs₂ =>
                simp only [Option.map_some, Option.bind_some]
                obtain ⟨sf, hsf, hpr, _, _, hprv, hled, henvf⟩ :=
                  steps_bindStmts p (oracles H w) (vs₁.zip vs₂) { s with env := env2, groups := s.groups ++ gs₂ } hdisBinds hndBinds
                    fun v hv => assign_native_of_mem ha2 v (Or.inl (by rw [hzipEq.1] at hv; simp [hv]))
                rw [hsf]
                simp only [Option.map_some, Option.some.injEq, Exec.State.obs, Prod.mk.injEq]
                refine ⟨?_, hpr.symm, hprv.symm, hled.symm⟩
                funext u
                rw [hagreeEnv (rsPre.map fun _ => 0) (vs₁.map fun _ => 0) (rsTail.map fun _ => 0)
                  env1 env2 (by simp) (by simp) (by simp) ha1' ha2']
                rw [henvf u, hzipEq.1, hzipEq.2]
      · -- b = true
        simp only [ite_true]
        have hcol := execLedger_collapse (H := H) (p := p) (env := s.env) hend hval hno hl1 hl2 hwok hnat s.ledger
        cases hq1 : Exec.request p s.env ops with
        | none =>
            have hq2 : (Exec.request p s.env ops').bind (fun req => (oracles H w).ledger req s.ledger) = none := by
              have : (Exec.request p s.env ops).bind (fun req => ledgerOracle H req s.ledger) = none := by simp [hq1]
              exact hcol.1.mp this
            rw [hrs'_eq] at ⊢
            simp only [Option.bind_none, Option.map_none]
            cases hq2' : Exec.request p s.env ops' with
            | none => rfl
            | some req' =>
                rw [hq2'] at hq2; simp only [Option.bind_some] at hq2
                have hl2n : (oracles H w).ledger req' s.ledger = none := hq2
                simp [Option.bind_some, hl2n]
        | some req =>
            have hreqs := request_dupBlock_eq p s.env pre body c₁ c₂ al vs₁ vs₂ after₂ hnat
            have hreq'ne : Exec.request p s.env ops' ≠ none := by
              obtain ⟨_, _, _, _, _, _, _, hq'⟩ := hreqs.2 req hq1
              intro hn; dsimp only [ops', blk₁] at hn; rw [hn] at hq'; cases hq'
            cases hq2 : Exec.request p s.env ops' with
            | none => exact False.elim (hreq'ne hq2)
            | some req' =>
              simp only [Option.bind_some]
              cases hl1o : (oracles H w).ledger req s.ledger with
              | none =>
                  have hl2o : (oracles H w).ledger req' s.ledger = none := by
                    have h1 : (Exec.request p s.env ops).bind (fun req => ledgerOracle H req s.ledger) = none := by
                      rw [hq1]; exact hl1o
                    have h2 := hcol.1.mp h1
                    rw [hq2] at h2; exact h2
                  simp [hl2o]
              | some r1 =>
                  have hl2o_ne : (oracles H w).ledger req' s.ledger ≠ none := fun hn => by
                    have h1 : (Exec.request p s.env ops').bind (fun req => ledgerOracle H req s.ledger) = none := by
                      rw [hq2]; exact hn
                    have h2 := hcol.1.mpr h1
                    rw [hq1] at h2
                    simp only [Option.bind_some] at h2
                    change (oracles H w).ledger req s.ledger = none at h2
                    rw [hl1o] at h2; cases h2
                  cases hl2o : (oracles H w).ledger req' s.ledger with
                  | none => exact False.elim (hl2o_ne hl2o)
                  | some r2 =>
                      obtain ⟨hStEq, fPre, fBlk, fAfter, hfpL, hfbL, hfaL, hxs1, hxs2⟩ :=
                        hcol.2 req req' r1.1 r2.1 r1.2 r2.2 hq1 hq2 hl1o hl2o
                      have hlenPre : fPre.length = rsPre.length := by
                        have := congrArg List.length har_pre
                        simpa using hfpL.trans this
                      have hlenBlk : fBlk.length = vs₁.length := hfbL.trans hl1.symm
                      have hlenAfter : fAfter.length = rsTail.length := by
                        have := congrArg List.length har_tail
                        simpa using hfaL.trans this
                      have hnd2 : (rsPre ++ vs₁ ++ rsTail).Nodup := by
                        have := hNodup
                        rw [List.nodup_append] at this
                        have hm := List.nodup_append.mp this.1
                        rw [List.nodup_append]
                        refine ⟨hm.1, this.2.1, fun a ha b hb hab => this.2.2 a (List.mem_append.mpr (Or.inl ha)) b hb hab⟩
                      have hlTotal1 : r1.1.length = (rsPre ++ vs₁ ++ vs₂ ++ rsTail).length := by
                        rw [hxs1]; simp [hlenPre, hlenBlk, hlenAfter, hl1, hl2]
                      have hlTotal2 : r2.1.length = (rsPre ++ vs₁ ++ rsTail).length := by
                        rw [hxs2]; simp [hlenPre, hlenBlk, hlenAfter]
                      obtain ⟨env1, ha1⟩ := assign_plain s.env (rsPre ++ vs₁ ++ vs₂ ++ rsTail) r1.1 hlTotal1
                      obtain ⟨env2, ha2⟩ := assign_plain s.env (rsPre ++ vs₁ ++ rsTail) r2.1 hlTotal2
                      simp only [Option.bind_some]
                      rw [hrs'_eq, ha1, ha2]
                      simp only [Option.bind_some]
                      rw [hxs1] at ha1
                      rw [hxs2] at ha2
                      have hgs := hGroups true fPre fBlk fAfter env1 env2 hlenPre hlenBlk hlenAfter ha1 ha2
                      cases hl1g : ledgerGroups p env1 true ops with
                      | none =>
                          have hl2g : ledgerGroups p env2 true ops' = none := by
                            rw [hl1g] at hgs; cases h2 : ledgerGroups p env2 true ops' <;> simp_all
                          simp [hl2g]
                      | some gs₁ =>
                          have hl2_ne : ledgerGroups p env2 true ops' ≠ none := fun hn => by
                            rw [hl1g, hn] at hgs; simp at hgs
                          cases hl2g : ledgerGroups p env2 true ops' with
                          | none => exact False.elim (hl2_ne hl2g)
                          | some gs₂ =>
                              simp only [Option.map_some, Option.bind_some]
                              obtain ⟨sf, hsf, hpr, _, _, hprv, hled, henvf⟩ :=
                                steps_bindStmts p (oracles H w) (vs₁.zip vs₂)
                                  { s with env := env2, ledger := r2.2, pub := s.pub ++ r2.1, groups := s.groups ++ gs₂ }
                                  hdisBinds hndBinds
                                  fun v hv => assign_native_of_mem ha2 v (Or.inl (by rw [hzipEq.1] at hv; simp [hv]))
                              rw [hsf]
                              simp only [Option.map_some, Option.some.injEq, Exec.State.obs, Prod.mk.injEq]
                              refine ⟨?_, hpr.symm, hprv.symm, hStEq.trans hled.symm⟩
                              funext u
                              rw [hagreeEnv fPre fBlk fAfter env1 env2 hlenPre hlenBlk hlenAfter ha1 ha2, henvf u, hzipEq.1, hzipEq.2]

private theorem ledgerProblem_collapse_one {rs : List Var} {pre body : List (Op Expr)}
    {c₁ c₂ : Bool} {al : List AlignAtom} {vs₁ vs₂ : List Var} {after₂ : List (Op Expr)}
    (hno : ∀ op ∈ body, ∀ c' al' es', op ≠ .popeq c' al' es')
    (hprob : IR.ledgerProblem rs (pre ++ (.dup 0 :: body ++ [.popeq c₁ al (vs₁.map Expr.var)]) ++
      (.dup 0 :: body ++ [.popeq c₂ al (vs₂.map Expr.var)]) ++ after₂) = none) :
    IR.ledgerProblem (rs.filter fun v => !vs₂.contains v)
      (pre ++ (.dup 0 :: body ++ [.popeq c₁ al (vs₁.map Expr.var)]) ++ after₂) = none := by
  let blk₁ := .dup 0 :: body ++ [.popeq c₁ al (vs₁.map Expr.var)]
  let blk₂ := .dup 0 :: body ++ [.popeq c₂ al (vs₂.map Expr.var)]
  change IR.ledgerProblem (rs.filter fun v => !vs₂.contains v) (pre ++ blk₁ ++ after₂) = none
  rw [LedgerWF.ledgerProblem_none_iff] at hprob ⊢
  obtain ⟨hAllRes, hNodup, hNoBlank⟩ := hprob
  have hno1 := allResults_popeq_free hno
  have har_blk1 : allResults blk₁ = vs₁.map Expr.var := by
    simp only [blk₁, allResults, List.flatMap_cons, List.flatMap_append, Op.results,
      List.nil_append]
    simpa [allResults] using hno1
  have har_blk2 : allResults blk₂ = vs₂.map Expr.var := by
    simp only [blk₂, allResults, List.flatMap_cons, List.flatMap_append, Op.results,
      List.nil_append]
    simpa [allResults] using hno1
  obtain ⟨rs123, rsTail, hrs_eq, h123, har_tail⟩ :=
    split_reads_of_allResults (pre ++ blk₁ ++ blk₂) after₂ rs (by simpa [blk₁, blk₂, List.append_assoc] using hAllRes)
  obtain ⟨rs12, rs_v2, h12_eq, h12, hv2_map⟩ :=
    split_reads_of_allResults (pre ++ blk₁) blk₂ rs123 h123
  obtain ⟨rsPre, rs_v1, h1_eq, har_pre, hv1_map⟩ :=
    split_reads_of_allResults pre blk₁ rs12 h12
  rw [har_blk1] at hv1_map
  rw [har_blk2] at hv2_map
  obtain rfl : vs₁ = rs_v1 := var_map_inj hv1_map
  obtain rfl : vs₂ = rs_v2 := var_map_inj hv2_map
  subst h1_eq h12_eq hrs_eq
  rw [filter_notin_nodup hNodup]
  refine ⟨?_, ?_, ?_⟩
  · simp [allResults_append, har_pre, har_blk1, har_tail, List.map_append]
  · have := hNodup
    rw [List.nodup_append] at this
    have hm := List.nodup_append.mp this.1
    rw [List.nodup_append]
    exact ⟨hm.1, this.2.1, fun a ha b hb hab => this.2.2 a (List.mem_append.mpr (Or.inl ha)) b hb hab⟩
  · intro v hv hm'
    apply hNoBlank v
    · rw [Damp.Emit.varsList_eq_flatMap, List.mem_flatMap] at hv ⊢
      obtain ⟨x, hx, hxv⟩ := hv
      obtain ⟨op, hop, hxb⟩ := List.mem_flatMap.mp hx
      have hopIn : op ∈ pre ++ blk₁ ++ blk₂ ++ after₂ := by
        simp only [List.mem_append] at hop ⊢
        rcases hop with (h1 | h2) | h3
        · exact Or.inl (Or.inl (Or.inl h1))
        · exact Or.inl (Or.inl (Or.inr h2))
        · exact Or.inr h3
      exact ⟨x, List.mem_flatMap.mpr ⟨op, hopIn, hxb⟩, hxv⟩
    · simp only [List.mem_append] at hm' ⊢
      rcases hm' with (h1 | h2) | h3
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inr h3

/-! ### Multi-step `dedupOps` induction, commutation, and circuit soundness -/

private theorem dedupOps_mem :
    ∀ (fuel rem : Nat) (ops ops' : List (Op Expr)) (dropped : List Var) (copies : List (Var × Var)),
      dedupOps rem fuel ops = (ops', dropped, copies) →
      (∀ v ∈ dropped, Expr.var v ∈ allResults ops) ∧
      (∀ cp ∈ copies, Expr.var cp.1 ∈ allResults ops ∧ Expr.var cp.2 ∈ allResults ops) ∧
      copies.map Prod.snd = dropped
  | 0, rem, ops, ops', dropped, copies, h => by
      simp only [dedupOps, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨?_, ?_, rfl⟩
      · intro _ hm; cases hm
      · intro _ hm; cases hm
  | fuel + 1, rem, [], ops', dropped, copies, h => by
      simp only [dedupOps, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨?_, ?_, rfl⟩
      · intro _ hm; cases hm
      · intro _ hm; cases hm
  | fuel + 1, rem, op :: opsRest, ops', dropped, copies, h => by
      cases rem with
      | zero =>
          simp only [dedupOps] at h
          cases hm : matchDupBlock (op :: opsRest) with
          | some p =>
              obtain ⟨opsNext, drp, cps⟩ := p
              rw [hm] at h; dsimp only at h
              cases hd : dedupOps 0 fuel opsNext with
              | mk opsFinal pair =>
                  obtain ⟨drpMore, cpsMore⟩ := pair
                  rw [hd] at h
                  simp only [Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl, rfl⟩ := h
                  obtain ⟨body, c₁, c₂, al, vs₁, vs₂, after₂, _, heqOps, heqNext, rfl, rfl, _, hl1, hl2, hno⟩ :=
                    matchDupBlock_spec hm
                  have ih := dedupOps_mem fuel 0 opsNext opsFinal drpMore cpsMore hd
                  have hno1 := allResults_popeq_free hno
                  have hsub : ∀ x ∈ allResults opsNext, x ∈ allResults (op :: opsRest) := by
                    intro x hx
                    rw [heqOps,
                      allResults_append _ after₂,
                      allResults_append (Op.dup 0 :: body ++ [Op.popeq c₁ al (vs₁.map Expr.var)]) _]
                    rw [heqNext, allResults_append _ after₂] at hx
                    rcases List.mem_append.mp hx with h1 | h2
                    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h1)))
                    · exact List.mem_append.mpr (Or.inr h2)
                  have har_b1 : allResults (Op.dup 0 :: body ++ [Op.popeq c₁ al (vs₁.map Expr.var)]) = vs₁.map Expr.var := by
                    simp only [allResults, List.flatMap_cons, List.flatMap_append, Op.results, List.nil_append]
                    simpa [allResults] using hno1
                  have har_b2 : allResults (Op.dup 0 :: body ++ [Op.popeq c₂ al (drp.map Expr.var)]) = drp.map Expr.var := by
                    simp only [allResults, List.flatMap_cons, List.flatMap_append, Op.results, List.nil_append]
                    simpa [allResults] using hno1
                  have hzipEq := zip_map_fst_snd vs₁ drp (by omega)
                  refine ⟨fun v hv => ?_, fun cp hcp => ?_, ?_⟩
                  · rcases List.mem_append.mp hv with h1 | h2
                    · rw [heqOps,
                        allResults_append _ after₂,
                        allResults_append (Op.dup 0 :: body ++ [Op.popeq c₁ al (vs₁.map Expr.var)]) _,
                        har_b2]
                      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map_of_mem h1))))
                    · exact hsub _ (ih.1 v h2)
                  · rcases List.mem_append.mp hcp with h1 | h2
                    · have hf : cp.1 ∈ vs₁ := hzipEq.1 ▸ List.mem_map_of_mem h1
                      have hs : cp.2 ∈ drp := hzipEq.2 ▸ List.mem_map_of_mem h1
                      rw [heqOps,
                        allResults_append _ after₂,
                        allResults_append (Op.dup 0 :: body ++ [Op.popeq c₁ al (vs₁.map Expr.var)]) _,
                        har_b1, har_b2]
                      exact ⟨List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map_of_mem hf)))),
                        List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map_of_mem hs))))⟩
                    · exact ⟨hsub _ (ih.2.1 cp h2).1, hsub _ (ih.2.1 cp h2).2⟩
                  · simp [List.map_append, hzipEq.2, ih.2.2]
          | none =>
              rw [hm] at h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              have ih := dedupOps_mem fuel (opSkip op) opsRest _ _ _ rfl
              refine ⟨fun v hv => ?_, fun cp hcp => ?_, ih.2.2⟩
              · simp only [allResults, List.flatMap_cons, List.mem_append]
                exact Or.inr (ih.1 v hv)
              · simp only [allResults, List.flatMap_cons, List.mem_append]
                exact ⟨Or.inr (ih.2.1 cp hcp).1, Or.inr (ih.2.1 cp hcp).2⟩
      | succ r0 =>
          simp only [dedupOps, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have ih := dedupOps_mem fuel (max r0 (opSkip op)) opsRest _ _ _ rfl
          refine ⟨fun v hv => ?_, fun cp hcp => ?_, ih.2.2⟩
          · simp only [allResults, List.flatMap_cons, List.mem_append]
            exact Or.inr (ih.1 v hv)
          · simp only [allResults, List.flatMap_cons, List.mem_append]
            exact ⟨Or.inr (ih.2.1 cp hcp).1, Or.inr (ih.2.1 cp hcp).2⟩

private theorem dedupOps_popeq_free_prefix_keeps :
    ∀ (fuel rem : Nat) (p_rem : List (Op Expr)) (c : Bool) (al : List AlignAtom) (es : List Expr)
      (tail ops' : List (Op Expr)) (dropped : List Var) (copies : List (Var × Var)),
      (∀ op ∈ p_rem, ∀ c' al' es', op ≠ .popeq c' al' es') →
      dedupOps rem fuel (p_rem ++ [.popeq c al es] ++ tail) = (ops', dropped, copies) →
      ∀ v ∈ dropped, Expr.var v ∈ allResults tail
  | 0, _, _, _, _, _, _, _, _, _, _, h => by
      simp only [dedupOps, Prod.mk.injEq] at h
      obtain ⟨_, rfl, _⟩ := h; intro _ hm; cases hm
  | fuel + 1, rem, p_rem, c, al, es, tail, ops', dropped, copies, hno, h => by
      cases rem with
      | zero =>
          cases p_rem with
          | nil =>
              have hmm : matchDupBlock (.popeq c al es :: tail) = none := by
                simp [matchDupBlock]
              simp only [List.nil_append, List.cons_append, dedupOps, hmm, Prod.mk.injEq] at h
              obtain ⟨_, rfl, _⟩ := h
              exact (dedupOps_mem fuel (opSkip (.popeq c al es)) tail _ _ _ rfl).1
          | cons op p_rest =>
              have hnoRest : ∀ o ∈ p_rest, ∀ c' al' es', o ≠ .popeq c' al' es' := fun o ho => hno o (by simp [ho])
              simp only [List.cons_append, dedupOps] at h
              cases hm : matchDupBlock (op :: (p_rest ++ [.popeq c al es] ++ tail)) with
              | some p =>
                  obtain ⟨opsNext, drp, cps⟩ := p
                  rw [hm] at h; dsimp only at h
                  cases hd : dedupOps 0 fuel opsNext with
                  | mk opsFinal pair =>
                      obtain ⟨drpMore, cpsMore⟩ := pair
                      rw [hd] at h
                      simp only [Prod.mk.injEq] at h
                      obtain ⟨_, rfl, _⟩ := h
                      obtain ⟨body, c₁, c₂, al₁, vs₁, vs₂, after₂, _, heqOps, heqNext, rfl, _, _, _, _, hnoBody⟩ :=
                        matchDupBlock_spec hm
                      have htailEq : tail = .dup 0 :: body ++ [.popeq c₂ al₁ (drp.map Expr.var)] ++ after₂ ∧
                          p_rest = body ∧ c = c₁ ∧ al = al₁ ∧ es = vs₁.map Expr.var := by
                        simp only [List.cons_append, List.append_assoc] at heqOps
                        have hcons := List.cons.inj heqOps
                        have heqMid : p_rest ++ ([.popeq c al es] ++ tail) =
                            body ++ ([.popeq c₁ al₁ (vs₁.map Expr.var)] ++
                              (.dup 0 :: (body ++ ([.popeq c₂ al₁ (drp.map Expr.var)] ++ after₂)))) := hcons.2
                        have hsp := congrArg splitAtPopeq heqMid
                        have hsp1 := splitAtPopeq_unique p_rest (tail := tail) (c := c) (al := al) (es := es) hnoRest
                        have hsp2 := splitAtPopeq_unique body
                          (tail := .dup 0 :: (body ++ ([.popeq c₂ al₁ (drp.map Expr.var)] ++ after₂)))
                          (c := c₁) (al := al₁) (es := vs₁.map Expr.var) hnoBody
                        simp only [List.append_assoc] at hsp1 hsp2
                        rw [hsp1, hsp2, Option.some.injEq, Prod.mk.injEq] at hsp
                        rcases hsp with ⟨rfl, rfl, rfl, rfl, rfl⟩
                        exact ⟨by simp [List.append_assoc], rfl, rfl, rfl, rfl⟩
                      obtain ⟨htail, hb, rfl, rfl, rfl⟩ := htailEq
                      subst hb
                      have hkeeps := dedupOps_popeq_free_prefix_keeps fuel 0 (.dup 0 :: p_rest) c al (vs₁.map Expr.var) after₂
                        opsFinal drpMore cpsMore
                        (fun o ho c' al' es' => by
                          rcases List.mem_cons.mp ho with rfl | hb
                          · exact fun he => nomatch he
                          · exact hnoBody o hb c' al' es')
                        (by simpa [heqNext, List.append_assoc] using hd)
                      intro v hv
                      rw [htail, allResults_append, allResults_append]
                      simp only [allResults, List.flatMap_cons, Op.results, List.nil_append, List.mem_append] at hv ⊢
                      rcases hv with h1 | h2
                      · exact Or.inl (Or.inr (Or.inl (List.mem_map_of_mem h1)))
                      · exact Or.inr (hkeeps v h2)
              | none =>
                  rw [hm] at h
                  simp only [Prod.mk.injEq] at h
                  obtain ⟨_, rfl, _⟩ := h
                  exact dedupOps_popeq_free_prefix_keeps fuel (opSkip op) p_rest c al es tail _ _ _ hnoRest rfl
      | succ r0 =>
          cases p_rem with
          | nil =>
              simp only [List.nil_append, List.cons_append, dedupOps, Prod.mk.injEq] at h
              obtain ⟨_, rfl, _⟩ := h
              exact (dedupOps_mem fuel (max r0 (opSkip (.popeq c al es))) tail _ _ _ rfl).1
          | cons op p_rest =>
              have hnoRest : ∀ o ∈ p_rest, ∀ c' al' es', o ≠ .popeq c' al' es' := fun o ho => hno o (by simp [ho])
              simp only [List.cons_append, dedupOps, Prod.mk.injEq] at h
              obtain ⟨_, rfl, _⟩ := h
              exact dedupOps_popeq_free_prefix_keeps fuel (max r0 (opSkip op)) p_rest c al es tail _ _ _ hnoRest rfl

private theorem steps_binds_comm {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (c₁ c₂ : List (Var × Var)) (s : Exec.State ω σ)
    (h12_dis : VarsDisjoint (c₁.map Prod.snd) (c₂.map Prod.fst))
    (h12_nod : VarsDisjoint (c₁.map Prod.snd) (c₂.map Prod.snd))
    (h21_dis : VarsDisjoint (c₂.map Prod.snd) (c₁.map Prod.fst))
    (hd1 : VarsDisjoint (c₁.map Prod.fst) (c₁.map Prod.snd))
    (hd2 : VarsDisjoint (c₂.map Prod.fst) (c₂.map Prod.snd))
    (hn1 : (c₁.map Prod.snd).Nodup)
    (hn2 : (c₂.map Prod.snd).Nodup)
    (hf : ∀ v ∈ c₁.map Prod.fst ++ c₂.map Prod.fst, ∃ x, s.env v = .native x) :
    Exec.steps p O (bindStmts c₂ ++ bindStmts c₁) s =
      Exec.steps p O (bindStmts c₁ ++ bindStmts c₂) s := by
  have happ : ∀ a b (s0 : Exec.State ω σ),
      Exec.steps p O (a ++ b) s0 = (Exec.steps p O a s0).bind (Exec.steps p O b) := by
    intro a b s0
    induction a generalizing s0 with
    | nil => rfl
    | cons x a ih =>
        simp only [List.cons_append, Exec.steps, Option.bind_eq_bind]
        cases Exec.step p O s0 x <;> simp [ih]
  rw [happ, happ]
  have hkeep : ∀ (cps : List (Var × Var)) (t : Exec.State ω σ),
      (∀ w, t.env w = (lookupVar ((cps.map Prod.snd).zip ((cps.map Prod.fst).map s.env)) w).getD (s.env w)) →
      ∀ v, v ∉ cps.map Prod.snd → t.env v = s.env v := by
    intro cps t henv v hv
    rw [henv v, lookupVar_none_of_not_mem _ _ (by rw [(zip_map_fst_snd _ _ (by simp)).1]; exact hv)]
    rfl
  obtain ⟨s2, hs2, hpr2, hpu2, hgr2, hprv2, hled2, henv2⟩ :=
    steps_bindStmts p O c₂ s hd2 hn2 fun v hv => hf v (by simp [hv])
  obtain ⟨s21, hs21, hpr21, hpu21, hgr21, hprv21, hled21, henv21⟩ :=
    steps_bindStmts p O c₁ s2 hd1 hn1 fun v hv => by
      rw [hkeep c₂ s2 henv2 v (fun h => h21_dis v h hv)]; exact hf v (by simp [hv])
  obtain ⟨s1, hs1, hpr1, hpu1, hgr1, hprv1, hled1, henv1⟩ :=
    steps_bindStmts p O c₁ s hd1 hn1 fun v hv => hf v (by simp [hv])
  obtain ⟨s12, hs12, hpr12, hpu12, hgr12, hprv12, hled12, henv12⟩ :=
    steps_bindStmts p O c₂ s1 hd2 hn2 fun v hv => by
      rw [hkeep c₁ s1 henv1 v (fun h => h12_dis v h hv)]; exact hf v (by simp [hv])
  rw [hs2, Option.bind_some, hs21, hs1, Option.bind_some, hs12]
  have hs21_env : s21.env = s12.env := by
    funext u
    rw [henv21 u, henv12 u]
    have hmap1 : List.map s2.env (c₁.map Prod.fst) = List.map s.env (c₁.map Prod.fst) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro cp hcp
      dsimp only [Function.comp]
      rw [henv2 cp.1]
      have hnone : lookupVar ((c₂.map Prod.snd).zip ((c₂.map Prod.fst).map s.env)) cp.1 = none := by
        apply lookupVar_none_of_not_mem
        rw [zip_map_fst_snd (c₂.map Prod.snd) ((c₂.map Prod.fst).map s.env) (by simp) |>.1]
        exact fun hm => h21_dis cp.1 hm (List.mem_map_of_mem hcp)
      rw [hnone]; rfl
    have hmap2 : List.map s1.env (c₂.map Prod.fst) = List.map s.env (c₂.map Prod.fst) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro cp hcp
      dsimp only [Function.comp]
      rw [henv1 cp.1]
      have hnone : lookupVar ((c₁.map Prod.snd).zip ((c₁.map Prod.fst).map s.env)) cp.1 = none := by
        apply lookupVar_none_of_not_mem
        rw [zip_map_fst_snd (c₁.map Prod.snd) ((c₁.map Prod.fst).map s.env) (by simp) |>.1]
        exact fun hm => h12_dis cp.1 hm (List.mem_map_of_mem hcp)
      rw [hnone]; rfl
    rw [hmap1, hmap2, henv2 u, henv1 u]
    by_cases hu1 : u ∈ c₁.map Prod.snd
    · have hnone2 : lookupVar ((c₂.map Prod.snd).zip ((c₂.map Prod.fst).map s.env)) u = none := by
        apply lookupVar_none_of_not_mem
        rw [zip_map_fst_snd (c₂.map Prod.snd) ((c₂.map Prod.fst).map s.env) (by simp) |>.1]
        exact h12_nod u hu1
      rw [hnone2]
      cases lookupVar ((c₁.map Prod.snd).zip ((c₁.map Prod.fst).map s.env)) u <;> simp
    · have hnone1 : lookupVar ((c₁.map Prod.snd).zip ((c₁.map Prod.fst).map s.env)) u = none := by
        apply lookupVar_none_of_not_mem
        rw [zip_map_fst_snd (c₁.map Prod.snd) ((c₁.map Prod.fst).map s.env) (by simp) |>.1]
        exact hu1
      rw [hnone1]
      cases lookupVar ((c₂.map Prod.snd).zip ((c₂.map Prod.fst).map s.env)) u <;> simp
  have hs21_eq : s21 = s12 := by
    cases s; cases s21; cases s12
    simp only [Exec.State.mk.injEq] at hpr2 hpu2 hgr2 hprv2 hled2 hpr21 hpu21 hgr21 hprv21 hled21 hpr1 hpu1 hgr1 hprv1 hled1 hpr12 hpu12 hgr12 hprv12 hled12 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext u; exact congrFun hs21_env u
    · rw [hpr21, hpr2, ← hpr1, ← hpr12]
    · rw [hpu21, hpu2, ← hpu1, ← hpu12]
    · rw [hgr21, hgr2, ← hgr1, ← hgr12]
    · rw [hprv21, hprv2, ← hprv1, ← hprv12]
    · rw [hled21, hled2, ← hled1, ← hled12]
  rw [hs21_eq]

private theorem dedupOps_sound {ω : Type} (H : Hooks) (p : Prims) (w : Exec.WitnessOracle ω LedgerState) :
    ∀ (fuel rem : Nat) (pre ops : List (Op Expr)) (g : Expr) (rs : List Var)
      (ops' : List (Op Expr)) (dropped : List Var) (copies : List (Var × Var)) (s : Exec.State ω LedgerState),
      IR.ledgerProblem rs (pre ++ ops) = none →
      popeqWidthsOk (pre ++ ops) = true →
      endSkip 0 pre = rem →
      dedupOps rem fuel ops = (ops', dropped, copies) →
      (∀ v ∈ dropped, ∃ x, s.env v = .native x) →
      (∀ v ∈ copies.map Prod.fst, ∃ x, s.env v = .native x) →
      ((Exec.steps p (oracles H w) [.ledger g rs (pre ++ ops)] s).map Exec.State.obs =
        (Exec.steps p (oracles H w) (.ledger g (rs.filter fun v => !dropped.contains v) (pre ++ ops') :: bindStmts copies) s).map Exec.State.obs) ∧
      IR.ledgerProblem (rs.filter fun v => !dropped.contains v) (pre ++ ops') = none ∧
      (copies.map Prod.snd).Nodup ∧
      VarsDisjoint (copies.map Prod.fst) (copies.map Prod.snd)
  | 0, _, pre, ops, g, rs, ops', dropped, copies, s, hprob, _, _, h, _, _ => by
      simp only [dedupOps, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [bindStmts, List.map_nil, List.contains_nil, Bool.not_false, filter_const_true]
      exact ⟨trivial, hprob, List.nodup_nil, fun _ hm => by cases hm⟩
  | fuel + 1, _, pre, [], g, rs, ops', dropped, copies, s, hprob, _, _, h, _, _ => by
      simp only [dedupOps, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [bindStmts, List.map_nil, List.contains_nil, Bool.not_false, filter_const_true]
      exact ⟨trivial, hprob, List.nodup_nil, fun _ hm => by cases hm⟩
  | fuel + 1, rem, pre, op :: opsRest, g, rs, ops', dropped, copies, s, hprob, hwok, hend, h, hD, hC => by
      cases rem with
      | zero =>
          simp only [dedupOps] at h
          cases hm : matchDupBlock (op :: opsRest) with
          | some p0 =>
              obtain ⟨opsNext, drp1, cps1⟩ := p0
              rw [hm] at h; dsimp only at h
              cases hd : dedupOps 0 fuel opsNext with
              | mk opsFinal tailPair =>
                  obtain ⟨drpMore, cpsMore⟩ := tailPair
                  rw [hd] at h
                  simp only [Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl, rfl⟩ := h
                  obtain ⟨body, c₁, c₂, al, vs₁, vs₂, after₂, ds, heqOps, heqNext, rfl, rfl, hval, hl1, hl2, hno⟩ :=
                    matchDupBlock_spec hm
                  have hprob1 : IR.ledgerProblem (rs.filter fun v => !drp1.contains v) (pre ++ opsNext) = none := by
                    rw [heqNext, ← List.append_assoc]
                    exact ledgerProblem_collapse_one hno (by simpa [heqOps, List.append_assoc] using hprob)
                  have hwok1 : popeqWidthsOk (pre ++ opsNext) = true := by
                    rw [heqNext, ← List.append_assoc]
                    exact popeqWidthsOk_collapse
                      (pre := pre)
                      (blk₁ := .dup 0 :: body ++ [.popeq c₁ al (vs₁.map Expr.var)])
                      (blk₂ := .dup 0 :: body ++ [.popeq c₂ al (drp1.map Expr.var)])
                      (after₂ := after₂)
                      (by simpa [heqOps, List.append_assoc] using hwok)
                  have ih := dedupOps_sound H p w fuel 0 pre opsNext g (rs.filter fun v => !drp1.contains v)
                    opsFinal drpMore cpsMore s hprob1 hwok1 hend hd (fun v hv => hD v (by simp [hv]))
                    (fun v hv => hC v (by simp [hv]))
                  obtain ⟨ihObs, ihProb, ihNod2, ihDis2⟩ := ih
                  have hstep1 := step_collapse_one H p w
                    (g := g) (rs := rs) (pre := pre) (body := body) (c₁ := c₁) (c₂ := c₂) (al := al)
                    (vs₁ := vs₁) (vs₂ := drp1) (after₂ := after₂) (ds := ds)
                    (by simpa [heqOps, List.append_assoc] using hprob)
                    (by simpa [heqOps, List.append_assoc] using hwok)
                    hend hval hno hl1 hl2 s fun v hv => (List.mem_append.mp hv).elim
                      (fun h1 => hC v (by
                        rw [List.map_append, (zip_map_fst_snd vs₁ drp1 (by omega)).1]
                        exact List.mem_append_left _ h1))
                      (fun h2 => hD v (List.mem_append_left _ h2))
                  have hfilter : ((rs.filter fun v => !drp1.contains v).filter fun v => !drpMore.contains v) =
                      rs.filter fun v => !(drp1 ++ drpMore).contains v := by
                    rw [List.filter_filter]
                    congr 1; funext v; simp [Bool.and_comm]
                  have hkeeps := dedupOps_popeq_free_prefix_keeps fuel 0 (.dup 0 :: body) c₁ al (vs₁.map Expr.var) after₂
                    opsFinal drpMore cpsMore (fun o ho c' al' es' => by
                      rcases List.mem_cons.mp ho with rfl | hb
                      · exact fun he => nomatch he
                      · exact hno o hb c' al' es')
                    (by simpa [heqNext, List.append_assoc] using hd)
                  have hmemMore := dedupOps_mem fuel 0 opsNext opsFinal drpMore cpsMore hd
                  have hprobOrig := hprob; rw [LedgerWF.ledgerProblem_none_iff] at hprobOrig
                  have hprob1' := hprob1; rw [LedgerWF.ledgerProblem_none_iff] at hprob1'
                  have hzipEq := zip_map_fst_snd vs₁ drp1 (by omega)
                  have hAllOrig := hprobOrig.1
                  rw [heqOps] at hAllOrig
                  have hno1 := allResults_popeq_free hno
                  have har_blk1 : allResults (.dup 0 :: body ++ [.popeq c₁ al (vs₁.map Expr.var)]) = vs₁.map Expr.var := by
                    simp only [allResults, List.flatMap_cons, List.flatMap_append, Op.results,
                      List.nil_append]
                    simpa [allResults] using hno1
                  have har_blk2 : allResults (.dup 0 :: body ++ [.popeq c₂ al (drp1.map Expr.var)]) = drp1.map Expr.var := by
                    simp only [allResults, List.flatMap_cons, List.flatMap_append, Op.results,
                      List.nil_append]
                    simpa [allResults] using hno1
                  obtain ⟨rs123, rsTail, hrs_eq, h123, har_tail⟩ :=
                    split_reads_of_allResults
                      (pre ++ (.dup 0 :: body ++ [.popeq c₁ al (vs₁.map Expr.var)]) ++
                        (.dup 0 :: body ++ [.popeq c₂ al (drp1.map Expr.var)]))
                      after₂ rs (by simpa [List.append_assoc] using hAllOrig)
                  obtain ⟨rs12, rs_v2, h12_eq, h12, hv2_map⟩ :=
                    split_reads_of_allResults
                      (pre ++ (.dup 0 :: body ++ [.popeq c₁ al (vs₁.map Expr.var)]))
                      (.dup 0 :: body ++ [.popeq c₂ al (drp1.map Expr.var)]) rs123 h123
                  obtain ⟨rsPre, rs_v1, h1_eq, har_pre, hv1_map⟩ :=
                    split_reads_of_allResults pre (.dup 0 :: body ++ [.popeq c₁ al (vs₁.map Expr.var)]) rs12 h12
                  rw [har_blk1] at hv1_map; rw [har_blk2] at hv2_map
                  obtain rfl : vs₁ = rs_v1 := var_map_inj hv1_map
                  obtain rfl : drp1 = rs_v2 := var_map_inj hv2_map
                  have hNodup := hprobOrig.2.1; subst h1_eq h12_eq hrs_eq
                  have hnd12 : (rsPre ++ vs₁ ++ drp1).Nodup := (List.nodup_append.mp hNodup).1
                  have hdis12 : VarsDisjoint vs₁ drp1 := fun x hx1 hx2 =>
                    (List.nodup_append.mp hnd12).2.2 x (List.mem_append.mpr (Or.inr hx1)) x hx2 rfl
                  have hndV2 : drp1.Nodup := (List.nodup_append.mp hnd12).2.1
                  have hd1 : VarsDisjoint ((vs₁.zip drp1).map Prod.fst) ((vs₁.zip drp1).map Prod.snd) := by
                    rw [hzipEq.1, hzipEq.2]; exact hdis12
                  have hn1 : ((vs₁.zip drp1).map Prod.snd).Nodup := by rw [hzipEq.2]; exact hndV2
                  have hSubTail : ∀ v ∈ drpMore, v ∈ rsTail := fun v hv => by
                    have := hkeeps v hv; rw [har_tail, List.mem_map] at this
                    obtain ⟨u, hu, heq⟩ := this; cases heq; exact hu
                  have hSubNext_snd : ∀ v ∈ cpsMore.map Prod.snd, v ∈ rsTail := fun v hv => by
                    rw [hmemMore.2.2] at hv; exact hSubTail v hv
                  have hSubNext_fst : ∀ v ∈ cpsMore.map Prod.fst, v ∉ drp1 := fun v hv hm2 => by
                    obtain ⟨cp, hcp, rfl⟩ := List.mem_map.mp hv
                    have hc := (hmemMore.2.1 cp hcp).1
                    have hc' : Expr.var cp.1 ∈ allResults (pre ++ opsNext) := by
                      rw [allResults_append]; exact List.mem_append.mpr (Or.inr hc)
                    rw [hprob1'.1, filter_notin_nodup hNodup, List.mem_map] at hc'
                    obtain ⟨u, hu, heq⟩ := hc'
                    cases heq
                    rcases List.mem_append.mp hu with h12u | htu
                    · exact (List.nodup_append.mp hnd12).2.2 cp.1 h12u cp.1 hm2 rfl
                    · exact (List.nodup_append.mp hNodup).2.2 cp.1 (List.mem_append.mpr (Or.inr hm2)) cp.1 htu rfl
                  have h12_dis : VarsDisjoint ((vs₁.zip drp1).map Prod.snd) (cpsMore.map Prod.fst) := by
                    rw [hzipEq.2]; intro v hv2 hvf; exact hSubNext_fst v hvf hv2
                  have h12_nod : VarsDisjoint ((vs₁.zip drp1).map Prod.snd) (cpsMore.map Prod.snd) := by
                    rw [hzipEq.2]; intro v hv2 hvs
                    exact (List.nodup_append.mp hNodup).2.2 v (List.mem_append.mpr (Or.inr hv2)) v (hSubNext_snd v hvs) rfl
                  have h21_dis : VarsDisjoint (cpsMore.map Prod.snd) ((vs₁.zip drp1).map Prod.fst) := by
                    rw [hzipEq.1]; intro v hvs hv1
                    exact (List.nodup_append.mp hNodup).2.2 v (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hv1)))) v (hSubNext_snd v hvs) rfl
                  -- Combine step_collapse_one with IH and commute bindStmts
                  have hhapp : ∀ (st : Stmt) (xs ys : List Stmt) (st0 : Exec.State ω LedgerState),
                      Exec.steps p (oracles H w) (st :: (xs ++ ys)) st0 =
                        (Exec.steps p (oracles H w) (st :: xs) st0).bind (Exec.steps p (oracles H w) ys) := by
                    intro st xs ys st0
                    simp only [Exec.steps, Option.bind_eq_bind]
                    cases Exec.step p (oracles H w) st0 st with
                    | none => rfl
                    | some r =>
                        induction xs generalizing r with
                        | nil => rfl
                        | cons x xs ihx =>
                            simp only [List.cons_append, Exec.steps, Option.bind_eq_bind, Option.bind_some]
                            cases Exec.step p (oracles H w) r x with
                            | none => rfl
                            | some q => exact ihx q
                  let rsAll := rsPre ++ vs₁ ++ drp1 ++ rsTail
                  have heqStep1 :
                      (Exec.steps p (oracles H w) (.ledger g (rsAll.filter fun v => !drp1.contains v) (pre ++ opsNext) ::
                          bindStmts (vs₁.zip drp1)) s).map Exec.State.obs =
                      (Exec.steps p (oracles H w) (.ledger g (rsAll.filter fun v => !(drp1 ++ drpMore).contains v)
                          (pre ++ opsFinal) :: bindStmts (vs₁.zip drp1 ++ cpsMore)) s).map Exec.State.obs := by
                    -- First lift ihObs through bindStmts (vs₁.zip drp1)
                    have hlhs := hhapp (.ledger g (rsAll.filter fun v => !drp1.contains v) (pre ++ opsNext)) [] (bindStmts (vs₁.zip drp1)) s
                    simp only [List.nil_append] at hlhs
                    have hrhs := hhapp (.ledger g ((rsAll.filter fun v => !drp1.contains v).filter fun v => !drpMore.contains v) (pre ++ opsFinal))
                      (bindStmts cpsMore) (bindStmts (vs₁.zip drp1)) s
                    have heqMidObs :
                        ((Exec.steps p (oracles H w) [.ledger g (rsAll.filter fun v => !drp1.contains v) (pre ++ opsNext)] s).bind
                          (Exec.steps p (oracles H w) (bindStmts (vs₁.zip drp1)))).map Exec.State.obs =
                        ((Exec.steps p (oracles H w) (.ledger g ((rsAll.filter fun v => !drp1.contains v).filter fun v => !drpMore.contains v)
                          (pre ++ opsFinal) :: bindStmts cpsMore) s).bind
                          (Exec.steps p (oracles H w) (bindStmts (vs₁.zip drp1)))).map Exec.State.obs := by
                      cases ha1 : Exec.steps p (oracles H w) [.ledger g (rsAll.filter fun v => !drp1.contains v) (pre ++ opsNext)] s with
                      | none =>
                          have ha2 : Exec.steps p (oracles H w) (.ledger g ((rsAll.filter fun v => !drp1.contains v).filter fun v => !drpMore.contains v)
                            (pre ++ opsFinal) :: bindStmts cpsMore) s = none := by
                            rw [ha1] at ihObs
                            cases h2 : Exec.steps p (oracles H w) _ s with
                            | none => rfl
                            | some sb => rw [h2] at ihObs; simp at ihObs
                          rw [ha2]
                      | some sa =>
                          have ha2_ne : Exec.steps p (oracles H w) (.ledger g ((rsAll.filter fun v => !drp1.contains v).filter fun v => !drpMore.contains v)
                            (pre ++ opsFinal) :: bindStmts cpsMore) s ≠ none := fun hn => by
                            rw [ha1, hn] at ihObs; simp at ihObs
                          cases ha2 : Exec.steps p (oracles H w) (.ledger g ((rsAll.filter fun v => !drp1.contains v).filter fun v => !drpMore.contains v)
                            (pre ++ opsFinal) :: bindStmts cpsMore) s with
                          | none => exact False.elim (ha2_ne ha2)
                          | some sb =>
                              rw [ha1, ha2] at ihObs
                              simp only [Option.map_some, Option.some.injEq] at ihObs
                              simp only [Option.bind_some]
                              exact steps_obs p (oracles H w) (bindStmts (vs₁.zip drp1)) ihObs
                    rw [← hlhs, ← hrhs] at heqMidObs
                    rw [heqMidObs, hfilter]
                    congr 1
                    simp only [Exec.steps, Option.bind_eq_bind, bindStmts, List.map_append]
                    cases hr : Exec.step p (oracles H w) s (.ledger g (rsAll.filter fun v => !(drp1 ++ drpMore).contains v) (pre ++ opsFinal)) with
                    | none => rfl
                    | some r =>
                        have hfst_mem : ∀ v ∈ cpsMore.map Prod.fst, v ∈ rsAll.filter fun v => !drp1.contains v := by
                          intro v hv
                          obtain ⟨cp, hcp, rfl⟩ := List.mem_map.mp hv
                          have hc' : Expr.var cp.1 ∈ allResults (pre ++ opsNext) := by
                            rw [allResults_append]; exact List.mem_append.mpr (Or.inr (hmemMore.2.1 cp hcp).1)
                          rw [hprob1'.1, List.mem_map] at hc'
                          obtain ⟨u, hu, heq⟩ := hc'
                          cases heq; exact hu
                        have hnat : ∀ v ∈ (vs₁.zip drp1).map Prod.fst ++ cpsMore.map Prod.fst, ∃ x, r.env v = .native x := by
                          intro v hv
                          refine step_ledger_natives p (oracles H w) hr v (List.mem_filter.mpr ⟨?_, ?_⟩)
                          · rcases List.mem_append.mp hv with h1 | h2
                            · rw [hzipEq.1] at h1; simp [rsAll, h1]
                            · exact (List.mem_filter.mp (hfst_mem v h2)).1
                          · have hnot : v ∉ drp1 ++ drpMore := by
                              rcases List.mem_append.mp hv with h1 | h2
                              · rw [hzipEq.1] at h1
                                intro hm
                                rcases List.mem_append.mp hm with hm | hm
                                · exact hdis12 v h1 hm
                                · exact (List.nodup_append.mp hNodup).2.2 v
                                    (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h1)))) v (hSubTail v hm) rfl
                              · intro hm
                                rcases List.mem_append.mp hm with hm | hm
                                · exact hSubNext_fst v h2 hm
                                · exact ihDis2 v h2 (by rw [hmemMore.2.2]; exact hm)
                            simpa using hnot
                        exact steps_binds_comm p (oracles H w) (vs₁.zip drp1) cpsMore r h12_dis h12_nod h21_dis hd1 ihDis2 hn1 ihNod2 hnat
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · have hstep1' :
                        (Exec.steps p (oracles H w) [.ledger g rsAll (pre ++ op :: opsRest)] s).map Exec.State.obs =
                        (Exec.steps p (oracles H w) (.ledger g (rsAll.filter fun v => !drp1.contains v) (pre ++ opsNext) ::
                          bindStmts (vs₁.zip drp1)) s).map Exec.State.obs := by
                      dsimp only [rsAll]
                      rw [heqOps, heqNext]
                      simpa only [List.append_assoc] using hstep1
                    exact hstep1'.trans heqStep1
                  · rwa [← hfilter]
                  · rw [List.map_append]
                    exact List.nodup_append.mpr ⟨hn1, ihNod2, fun x hx1 y hy2 heq => h12_nod x hx1 (heq ▸ hy2)⟩
                  · rw [List.map_append, List.map_append]
                    intro v hvF hvS
                    rcases List.mem_append.mp hvF with h1f | h2f <;>
                      rcases List.mem_append.mp hvS with h1s | h2s
                    · exact hd1 v h1f h1s
                    · exact h21_dis v h2s h1f
                    · exact h12_dis v h1s h2f
                    · exact ihDis2 v h2f h2s
          | none =>
              rw [hm] at h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              have hendNext : endSkip 0 (pre ++ [op]) = opSkip op := by
                rw [endSkip_append, hend]; simp [endSkip]
              have ih := dedupOps_sound H p w fuel (opSkip op) (pre ++ [op]) opsRest g rs _ _ _ s
                (by simpa [List.append_assoc] using hprob)
                (by simpa [List.append_assoc] using hwok)
                hendNext rfl hD hC
              simpa [List.append_assoc] using ih
      | succ r0 =>
          simp only [dedupOps, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hendNext : endSkip 0 (pre ++ [op]) = max r0 (opSkip op) := by
            rw [endSkip_append, hend]; simp [endSkip]
          have ih := dedupOps_sound H p w fuel (max r0 (opSkip op)) (pre ++ [op]) opsRest g rs _ _ _ s
            (by simpa [List.append_assoc] using hprob)
            (by simpa [List.append_assoc] using hwok)
            hendNext rfl hD hC
          simpa [List.append_assoc] using ih

private theorem dedupOps_ledgerProblem :
    ∀ (fuel rem : Nat) (pre ops : List (Op Expr)) (rs : List Var)
      (ops' : List (Op Expr)) (dropped : List Var) (copies : List (Var × Var)),
      IR.ledgerProblem rs (pre ++ ops) = none →
      dedupOps rem fuel ops = (ops', dropped, copies) →
      IR.ledgerProblem (rs.filter fun v => !dropped.contains v) (pre ++ ops') = none
  | 0, _, pre, ops, rs, ops', dropped, copies, hprob, h => by
      simp only [dedupOps, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [List.contains_nil, Bool.not_false, filter_const_true]
      exact hprob
  | fuel + 1, _, pre, [], rs, ops', dropped, copies, hprob, h => by
      simp only [dedupOps, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [List.contains_nil, Bool.not_false, filter_const_true, List.append_nil] at hprob ⊢
      exact hprob
  | fuel + 1, rem, pre, op :: opsRest, rs, ops', dropped, copies, hprob, h => by
      cases rem with
      | zero =>
          simp only [dedupOps] at h
          cases hm : matchDupBlock (op :: opsRest) with
          | some p0 =>
              obtain ⟨opsNext, drp1, cps1⟩ := p0
              rw [hm] at h; dsimp only at h
              cases hd : dedupOps 0 fuel opsNext with
              | mk opsFinal pair =>
                  obtain ⟨drpMore, cpsMore⟩ := pair
                  rw [hd] at h
                  simp only [Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl, rfl⟩ := h
                  obtain ⟨body, c₁, c₂, al, vs₁, vs₂, after₂, _, heqOps, heqNext, rfl, rfl, _, _, _, hno⟩ :=
                    matchDupBlock_spec hm
                  have hprob1 : IR.ledgerProblem (rs.filter fun v => !drp1.contains v) (pre ++ opsNext) = none := by
                    rw [heqNext, ← List.append_assoc]
                    exact ledgerProblem_collapse_one hno (by simpa [heqOps, List.append_assoc] using hprob)
                  have hw_filt : ((rs.filter fun v => !drp1.contains v).filter fun v => !drpMore.contains v) =
                      rs.filter fun v => !(drp1 ++ drpMore).contains v := by
                    rw [List.filter_filter]; congr 1; funext v; simp [Bool.and_comm]
                  rw [← hw_filt]
                  exact dedupOps_ledgerProblem fuel 0 pre opsNext _ opsFinal drpMore cpsMore hprob1 hd
          | none =>
              rw [hm] at h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              simpa [List.append_assoc] using
                dedupOps_ledgerProblem fuel (opSkip op) (pre ++ [op]) opsRest rs _ _ _
                  (by simpa [List.append_assoc] using hprob) rfl
      | succ r0 =>
          simp only [dedupOps, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simpa [List.append_assoc] using
            dedupOps_ledgerProblem fuel (max r0 (opSkip op)) (pre ++ [op]) opsRest rs _ _ _
              (by simpa [List.append_assoc] using hprob) rfl

private theorem dedupStmt_sound {ω : Type} (H : Hooks) (p : Prims) (w : Exec.WitnessOracle ω LedgerState)
    (typed : List Var) (st : Stmt) (s : Exec.State ω LedgerState) (hn : Env.NativesExcept s.env typed) :
    (Exec.steps p (oracles H w) (dedupStmt typed st) s).map Exec.State.obs =
      (Exec.steps p (oracles H w) [st] s).map Exec.State.obs := by
  cases st with
  | ledger g rs ops =>
      simp only [dedupStmt]
      by_cases hcond : ((IR.ledgerProblem rs ops).isNone && popeqWidthsOk ops) = true
      · simp only [hcond, ite_true]
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
        obtain ⟨hprob, hwok⟩ := hcond
        cases hd : dedupOps 0 ops.length ops with
        | mk ops' pair =>
            obtain ⟨dropped, copies⟩ := pair
            by_cases hemp : (dropped.isEmpty || !bindable typed dropped (copies.map fun (v₁, _) => Expr.var v₁)) = true
            · simp [hemp]
            · simp only [hemp, Bool.false_eq_true, ite_false]
              simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, bindable,
                Bool.and_eq_true] at hemp
              obtain ⟨-, hnt, hall⟩ := hemp
              have hD : ∀ v ∈ dropped, ∃ x, s.env v = .native x := fun v hv =>
                hn v fun ht => by simp [List.any_eq_false] at hnt; exact hnt v hv ht
              have hC : ∀ v ∈ copies.map Prod.fst, ∃ x, s.env v = .native x := fun v hv =>
                hn v fun ht => by
                  obtain ⟨cp, hcp, rfl⟩ := List.mem_map.mp hv
                  have := List.all_eq_true.mp hall _ (List.mem_map_of_mem (f := fun (x : Var × Var) => Expr.var x.1) hcp)
                  simp [Emit.isNative, ht] at this
              have hres := dedupOps_sound H p w ops.length 0 [] ops g rs ops' dropped copies s
                hprob hwok rfl hd hD hC
              exact hres.1.symm
      · simp [hcond]
  | _ => simp [dedupStmt]

private theorem dedupStmt_ledgerProblem (typed : List Var) :
    ∀ {st : Stmt}, st.ledgerProblem = none →
      ∀ s' ∈ dedupStmt typed st, s'.ledgerProblem = none
  | .ledger g rs ops, hprob, s', hs' => by
      simp only [dedupStmt] at hs'
      by_cases hcond : ((IR.ledgerProblem rs ops).isNone && popeqWidthsOk ops) = true
      · simp only [hcond, ite_true] at hs'
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
        cases hd : dedupOps 0 ops.length ops with
        | mk ops' pair =>
            obtain ⟨dropped, copies⟩ := pair
            rw [hd] at hs'
            by_cases hemp : (dropped.isEmpty || !bindable typed dropped (copies.map fun (v₁, _) => Expr.var v₁)) = true
            · simp only [hemp, ite_true, List.mem_singleton] at hs'
              subst hs'; exact hprob
            · simp only [hemp, Bool.false_eq_true, ite_false, List.mem_cons] at hs'
              rcases hs' with rfl | hmem
              · exact dedupOps_ledgerProblem ops.length 0 [] ops rs ops' dropped copies hcond.1 hd
              · obtain ⟨cp, _, rfl⟩ := List.mem_map.mp hmem
                rfl
      · simp only [hcond, Bool.false_eq_true, ite_false, List.mem_singleton] at hs'
        subst hs'; exact hprob
  | .bind _ _ _, h, s', hs' | .assert _ _, h, s', hs' | .constrain _ _, h, s', hs' | .witness _ _ _ _ _, h, s', hs'
  | .bindVal _ _ _, h, s', hs' | .constrainEq _ _, h, s', hs' | .unpack _ _ _, h, s', hs'
  | .witnessTyped _ _ _ _ _, h, s', hs' | .ledgerTyped _ _ _, h, s', hs' => by
      simp only [dedupStmt, List.mem_singleton] at hs'; subst hs'; exact h

private theorem dedupStmts_steps {ω : Type} (H : Hooks) (p : Prims) (w : Exec.WitnessOracle ω LedgerState)
    (typed : List Var) (stmts : List Stmt) (hsub : ∀ st ∈ stmts, ∀ v ∈ st.typedDefs, v ∈ typed)
    (s : Exec.State ω LedgerState) (hn : Env.NativesExcept s.env typed) :
    (Exec.steps p (oracles H w) (stmts.flatMap (dedupStmt typed)) s).map Exec.State.obs =
      (Exec.steps p (oracles H w) stmts s).map Exec.State.obs := by
  induction stmts generalizing s with
  | nil => rfl
  | cons st stmts ih =>
      have happ : ∀ a b (st0 : Exec.State ω LedgerState),
          Exec.steps p (oracles H w) (a ++ b) st0 =
            (Exec.steps p (oracles H w) a st0).bind (Exec.steps p (oracles H w) b) := by
        intro a b st0
        induction a generalizing st0 with
        | nil => rfl
        | cons x a iha =>
            simp only [List.cons_append, Exec.steps, Option.bind_eq_bind]
            cases Exec.step p (oracles H w) st0 x <;> simp [iha]
      simp only [List.flatMap_cons]
      rw [happ]
      have hd := dedupStmt_sound H p w typed st s hn
      simp only [Exec.steps, Option.bind_eq_bind]
      cases h1 : Exec.steps p (oracles H w) (dedupStmt typed st) s with
      | none =>
          have h2 : Exec.step p (oracles H w) s st = none := by
            rw [h1] at hd
            cases h2' : Exec.step p (oracles H w) s st with
            | none => rfl
            | some r2 => simp [Exec.steps, h2'] at hd
          simp [h2]
      | some s1 =>
          have h2_ne : Exec.step p (oracles H w) s st ≠ none := fun hn => by
            rw [h1] at hd; simp [Exec.steps, hn] at hd
          cases h2 : Exec.step p (oracles H w) s st with
          | none => exact False.elim (h2_ne h2)
          | some s2 =>
              simp only [Exec.steps, h2, Option.bind_eq_bind, Option.bind_some,
                h1, Option.map_some, Option.some.injEq] at hd ⊢
              have hn2 : Env.NativesExcept s2.env typed :=
                Exec.step_nativesExcept hn (hsub st (by simp)) h2
              have hn1 : Env.NativesExcept s1.env typed := by
                have he : s1.env = s2.env := congrArg (·.1) hd
                rw [he]; exact hn2
              rw [ih (fun st' hm => hsub st' (by simp [hm])) s1 hn1]
              exact steps_obs p (oracles H w) stmts hd

end LedgerDupRead

/-- `Circuit.ledgerDupRead` is sound against the modelled ledger (`Pass.SoundLedger`). -/
theorem Circuit.ledgerDupRead_soundLedger : Pass.SoundLedger Circuit.ledgerDupRead := by
  refine ⟨fun {ω} H p w _ c inputs pr σ _ => ?_⟩
  simp only [Exec.run, Circuit.ledgerDupRead, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      have hs := LedgerDupRead.dedupStmts_steps H p w c.typedVars c.body.toList c.typedDefs_typedVars
        ⟨env0, [], [], [], pr, σ⟩ (c.bindInputs_typedVars hb)
      cases h1 : Exec.steps p (oracles H w) (c.body.toList.flatMap (LedgerDupRead.dedupStmt c.typedVars))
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
              simp only [Option.map_some, Option.some.injEq, Exec.State.obs, Prod.mk.injEq] at hs
              obtain ⟨henv, hpriv, hprv, hled⟩ := hs
              simp only [Option.bind_some, henv]
              cases ho : evalOutputs p r2.env c.outputs with
              | none => simp
              | some outs =>
                  simp [Option.bind_some, Option.pure_def, Option.map_some,
                    Exec.Result.ledgerObservable, hpriv, hprv, hled]

/-- `Circuit.ledgerDupRead` keeps ledger statements well formed (`Pass.KeepsLedger`). -/
theorem Circuit.ledgerDupRead_checkLedger : Pass.KeepsLedger Circuit.ledgerDupRead := fun c h => by
  rw [LedgerWF.Circuit.checkLedger_ok_iff] at h ⊢
  intro s' hs
  simp only [Circuit.ledgerDupRead, List.toList_toArray, List.mem_flatMap] at hs
  obtain ⟨s0, hs0, hmem⟩ := hs
  exact LedgerDupRead.dedupStmt_ledgerProblem c.typedVars (h s0 hs0) s' hmem

end Damp.IR





