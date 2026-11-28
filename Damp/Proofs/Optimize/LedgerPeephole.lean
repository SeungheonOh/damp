/-
Soundness and ledger well-formedness of `Circuit.ledgerPeephole`
(`Damp/Optimize/LedgerPeephole.lean`, `Pass.SoundLedger`).
-/
import Damp.Optimize.LedgerPeephole
import Damp.Proofs.Optimize.LedgerBatchPath
import Damp.Proofs.Optimize.LedgerSound
import Damp.Proofs.Ledger.OptMerge
import Damp.Proofs.Optimize.LedgerCheck

namespace Damp.IR
open Damp.Impact Damp.Exec Damp.Ledger
open Damp.Zkir (Prims Group)

namespace LedgerPeephole

/-! ## Generic option, expression, and alignment helpers -/

private theorem bind_some_elim {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases hx : x with
  | none => simp [hx] at h
  | some a => simp only [hx, Option.bind_some] at h; exact ⟨a, rfl, h⟩

private theorem alignedSame_eq {a b : Aligned Expr} (h : alignedSame a b = true) : a = b := by
  simp only [alignedSame, Bool.and_eq_true] at h
  have h1 : a.align = b.align := eq_of_beq h.1
  have h2 : a.vals = b.vals := eq_of_beq h.2
  cases a; cases b; simp_all

private theorem isConst_vals_mapM (p : Prims) (env : Env) :
    ∀ (es : List Expr) (fs : List Fr),
      es.all (fun e => match e with | .const _ => true | _ => false) = true →
      es.mapM (fun | .const c => some (Fr.ofInt c) | _ => none) = some fs →
      es.mapM (Expr.eval p env) = some fs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | e :: es, fs, hc, hm => by
      simp only [List.all_cons, Bool.and_eq_true] at hc
      cases e with
      | const c =>
          simp only [List.mapM_cons, Option.bind_eq_bind] at hm ⊢
          obtain ⟨y, hy, hm'⟩ := bind_some_elim hm
          obtain ⟨ys, hys, hfin⟩ := bind_some_elim hm'
          simp only [Option.pure_def, Option.some.injEq] at hy hfin
          subst hy; subst hfin
          simp [Expr.eval, isConst_vals_mapM p env es ys hc.2 hys]
      | _ => simp at hc

private theorem isConst_evalList_const (p : Prims) (env : Env) :
    ∀ (es : List Expr),
      es.all (fun e => match e with | .const _ => true | _ => false) = true →
      (Expr.evalList p env es).isSome = true
  | [], _ => rfl
  | e :: es, hc => by
      simp only [List.all_cons, Bool.and_eq_true] at hc
      cases e with
      | const c =>
          simp only [Expr.evalList, Expr.eval, Option.bind_eq_bind, Option.bind_some]
          have ih := isConst_evalList_const p env es hc.2
          obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp ih
          simp [hys]
      | _ => simp at hc

private theorem isConst_varsList :
    ∀ (es : List Expr),
      es.all (fun e => match e with | .const _ => true | _ => false) = true →
      Expr.varsList es = []
  | [], _ => rfl
  | e :: es, hc => by
      simp only [List.all_cons, Bool.and_eq_true] at hc
      cases e with
      | const _ => simp [Expr.varsList, Expr.vars, isConst_varsList es hc.2]
      | _ => simp at hc

private theorem constAV_vals_aux :
    ∀ (es : List Expr) (vs : List Fr),
      es.mapM (fun | .const c => some (Fr.ofInt c) | _ => none) = some vs →
      es.all (fun e => match e with | .const _ => true | _ => false) = true
  | [], _, _ => rfl
  | e :: es, vs, h => by
      cases e with
      | const c =>
          simp only [List.mapM_cons, Option.bind_eq_bind] at h
          obtain ⟨_, _, h1⟩ := bind_some_elim h
          obtain ⟨ys, hys, _⟩ := bind_some_elim h1
          simp [List.all_cons, constAV_vals_aux es ys hys]
      | _ =>
          exfalso
          have hbad : Option.bind (none : Option Fr) (fun _ => none) = some vs := by
            simp [List.mapM_cons] at h
          cases hbad

private theorem constAV_vals_const {k : Aligned Expr} {kv : AV} (h : constAV k = some kv) :
    k.vals.all (fun e => match e with | .const _ => true | _ => false) = true := by
  unfold constAV at h
  obtain ⟨vs, hvs, _⟩ := bind_some_elim h
  exact constAV_vals_aux k.vals vs hvs

theorem constAV_spec (p : Prims) (env : Env) {k : Aligned Expr} {kv : AV}
    (h : constAV k = some kv) :
    ∃ kf,
      k.mapM (Expr.eval p env) = some kf ∧
      AV.ofAligned kf = some kv ∧
      k.vals.all (fun e => match e with | .const _ => true | _ => false) = true := by
  have hc := constAV_vals_const h
  unfold constAV at h
  obtain ⟨vs, hvs, hav⟩ := bind_some_elim h
  refine ⟨⟨k.align, vs⟩, ?_, hav, hc⟩
  simp only [Aligned.mapM, isConst_vals_mapM p env k.vals vs hc hvs]
  rfl

theorem push_const_spec (p : Prims) (env : Env) (st : Bool) {k : Aligned Expr} {kv : AV}
    (h : constAV k = some kv) :
    ∃ kf,
      Exec.request p env [.push st k] = some [.push st kf] ∧
      ((Exec.request p env [.push st k]).bind (List.mapM Op.toR)) = some [.push st (.cell kv)] ∧
      (ledgerGroups p env true [.push st k]).isSome = true ∧
      (ledgerGroups p env false [.push st k]).isSome = true ∧
      Expr.varsList ((Op.push st k).blank.encode Expr.const) = [] := by
  obtain ⟨kf, hkf, hav, hc⟩ := constAV_spec p env h
  have henc : (((Op.push st k).encode Expr.const).all fun e =>
      match e with | .const _ => true | _ => false) = true := by
    simp only [Op.encode, Aligned.encode, List.all_cons, List.all_append, Bool.true_and, Bool.and_eq_true]
    exact ⟨by simp [List.all_eq_true], hc⟩
  have hreq : Exec.request p env [.push st k] = some [.push st kf] := by
    simp [Exec.request, Op.mapM, hkf, Exec.blank]
  have htor : (Exec.request p env [.push st k]).bind (List.mapM Op.toR) = some [.push st (.cell kv)] := by
    simp [hreq, Op.toR, hav]
  refine ⟨kf, hreq, htor, ?_, ?_, ?_⟩
  · obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp (isConst_evalList_const p env _ henc)
    simp [ledgerGroups, hys]
  · obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp (isConst_evalList_const p env _ henc)
    simp [ledgerGroups, hys]
  · simpa [Op.blank] using isConst_varsList _ henc

private theorem ins_false1_spec (p : Prims) (env : Env) (c : Bool) (n : Nat) :
    Exec.request p env [.ins c n] = some [.ins c n] ∧
    (some [.ins c n] : Option (List (Op Fr))).bind (List.mapM Op.toR) = some [.ins c n] ∧
    (ledgerGroups p env true [.ins c n]).isSome = true ∧
    (ledgerGroups p env false [.ins c n]).isSome = true ∧
    Expr.varsList ((Op.ins c n).blank.encode Expr.const) = [] := by
  refine ⟨rfl, rfl, ?_, ?_, rfl⟩
  all_goals simp [ledgerGroups, Op.encode, Expr.evalList, Expr.eval]

private theorem request_append (p : Prims) (env : Env) :
    ∀ a b : List (Op Expr),
      Exec.request p env (a ++ b) = do
        let ra ← Exec.request p env a
        let rb ← Exec.request p env b
        pure (ra ++ rb)
  | [], b => by simp [Exec.request]
  | op :: a, b => by
      simp only [List.cons_append, Exec.request, Option.bind_eq_bind]
      cases op.mapM (Expr.eval p env) with
      | none => rfl
      | some op' =>
          simp only [Option.bind_some, request_append p env a b]
          cases Exec.request p env a <;> cases Exec.request p env b <;> simp

private theorem request_append_map_toR (p : Prims) (env : Env) (a b : List (Op Expr)) :
    (Exec.request p env (a ++ b)).bind (List.mapM Op.toR) =
      ((Exec.request p env a).bind (List.mapM Op.toR)).bind fun ra =>
        ((Exec.request p env b).bind (List.mapM Op.toR)).map (ra ++ ·) := by
  rw [request_append p env a b]
  cases ha : Exec.request p env a with
  | none => simp
  | some reqa =>
      cases hb : Exec.request p env b with
      | none => simp
      | some reqb =>
          simp only [Option.bind_some, Option.bind_eq_bind]
          cases hr1 : reqa.mapM Op.toR <;> cases hr2 : reqb.mapM Op.toR <;>
            simp [Option.map, hr1, hr2]

private theorem request_popeqAligns_append (a b : List (Op Fr)) :
    popeqAligns (a ++ b) = popeqAligns a ++ popeqAligns b := by
  induction a with
  | nil => rfl
  | cons op a ih =>
      cases op <;> simp [popeqAligns, ih]

private theorem ledgerGroups_append (p : Prims) (env : Env) (act : Bool) :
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
          have bind_cons_isSome : ∀ (x : Option (List Group)) (hd : Group),
              (x.bind fun rest => pure (hd :: rest)).isSome = x.isSome := by
            intro x hd; cases x <;> rfl
          rw [bind_cons_isSome, bind_cons_isSome]
          exact ledgerGroups_append p env act a b

/-! ## Cache-key and stack invariants -/

private def CacheKeysOk (s : VmState) : Prop :=
  ∀ e ∈ s.stack, ∀ n p, e.key = some (n, p) → n < s.cache.length

private theorem mem_of_mem_set {α : Type} : ∀ {l : List α} {i : Nat} {a u : α},
    u ∈ l.set i a → u ∈ l ∨ u = a
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, _, h => by
      simp only [List.set, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (Or.inr h)
  | _ :: xs, i + 1, a, u, h => by
      simp only [List.set, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · exact Or.inl (Or.inl rfl)
      · rcases mem_of_mem_set h with h1 | rfl
        · exact Or.inl (Or.inr h1)
        · exact Or.inr rfl

private theorem pop_cacheKeys {s s' : VmState} {e : Entry} (hs : CacheKeysOk s)
    (h : s.pop = some (e, s')) :
    CacheKeysOk s' ∧ s'.cache = s.cache ∧ (∀ n p, e.key = some (n, p) → n < s.cache.length) := by
  unfold VmState.pop at h
  cases hst : s.stack with
  | nil => simp [hst] at h
  | cons x xs =>
      simp only [hst, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun u hu => hs u (by simp [hst, hu]), rfl, fun n p hp => hs x (by simp [hst]) n p hp⟩

private theorem popCell_cacheKeys {s s' : VmState} {v : AV} (hs : CacheKeysOk s)
    (h : s.popCell = some (v, s')) :
    CacheKeysOk s' ∧ s'.cache = s.cache := by
  simp only [VmState.popCell, Option.bind_eq_bind] at h
  obtain ⟨⟨e, s1⟩, hp, h1⟩ := bind_some_elim h
  obtain ⟨hs1, hcs1, _⟩ := pop_cacheKeys hs hp
  obtain ⟨_, _, hf⟩ := bind_some_elim h1
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨-, rfl⟩ := hf
  exact ⟨hs1, hcs1⟩

private theorem popU64_cacheKeys {s s' : VmState} {x : Nat} (hs : CacheKeysOk s)
    (h : s.popU64 = some (x, s')) :
    CacheKeysOk s' ∧ s'.cache = s.cache := by
  simp only [VmState.popU64, Option.bind_eq_bind] at h
  obtain ⟨⟨v, s1⟩, hp, h1⟩ := bind_some_elim h
  obtain ⟨_, _, hf⟩ := bind_some_elim h1
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨-, rfl⟩ := hf
  exact popCell_cacheKeys hs hp

private theorem popBool_cacheKeys {s s' : VmState} {b : Bool} (hs : CacheKeysOk s)
    (h : s.popBool = some (b, s')) :
    CacheKeysOk s' ∧ s'.cache = s.cache := by
  simp only [VmState.popBool, Option.bind_eq_bind] at h
  obtain ⟨⟨v, s1⟩, hp, h1⟩ := bind_some_elim h
  obtain ⟨_, _, hf⟩ := bind_some_elim h1
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨-, rfl⟩ := hf
  exact popCell_cacheKeys hs hp

private theorem push_cacheKeys {s : VmState} (hs : CacheKeysOk s) {e : Entry}
    (he : ∀ n p, e.key = some (n, p) → n < s.cache.length) :
    CacheKeysOk (s.push e) := by
  intro u hu n p hn
  simp only [VmState.push, List.mem_cons] at hu
  rcases hu with rfl | hu
  · exact he n p hn
  · exact hs u hu n p hn

private theorem pushNew_cacheKeys {s : VmState} (hs : CacheKeysOk s) (v : SV) :
    CacheKeysOk (s.pushNew v) :=
  push_cacheKeys hs fun _ _ hn => by simp at hn

private theorem cache_visit_length (c : Cache) (k : CKey) : (c.visit k).1.length = c.length := by
  cases k with
  | none => rfl
  | some np =>
      rcases np with ⟨n, p⟩
      simp only [Cache.visit]
      cases c[n]? <;> simp

private theorem assocSet_get_same {κ ν : Type} [DecidableEq κ] (k : κ) (v : ν) :
    ∀ m : List (κ × ν), assocGet k (assocSet k v m) = some v
  | [] => by simp [assocSet, assocGet]
  | (k', v') :: rest => by
      simp only [assocSet]
      by_cases h : k' = k
      · subst h; simp [assocGet]
      · simp [h, assocGet, assocSet_get_same k v rest]

private theorem assocSet_get_ne {κ ν : Type} [DecidableEq κ] {k k' : κ} (hne : k' ≠ k) (v : ν) :
    ∀ m : List (κ × ν), assocGet k (assocSet k' v m) = assocGet k m
  | [] => by simp [assocSet, assocGet, hne]
  | (a, b) :: rest => by
      simp only [assocSet]
      by_cases h : a = k'
      · subst h; simp [assocGet, hne]
      · simp only [h, ite_false, assocGet]
        split <;> simp_all [assocSet_get_ne hne v rest]

private theorem assocSet_of_assocGet {κ ν : Type} [DecidableEq κ] {k : κ} {v : ν} :
    ∀ {m : List (κ × ν)}, assocGet k m = some v → assocSet k v m = m
  | [], h => by simp [assocGet] at h
  | (k', v') :: rest, h => by
      simp only [assocGet] at h
      simp only [assocSet]
      split at h
      · next heq => subst heq; cases h; simp
      · next hne => simp [hne, assocSet_of_assocGet h]

private theorem cache_visit_contains_of_ok (c : Cache) (k : CKey)
    (hk : ∀ n p, k = some (n, p) → n < c.length) :
    (c.visit k).1.contains k = true := by
  cases k with
  | none => rfl
  | some np =>
      rcases np with ⟨n, p⟩
      have hlen : n < c.length := hk n p rfl
      have hget : ∃ t, c[n]? = some t := Option.isSome_iff_exists.mp (by simp [hlen])
      rcases hget with ⟨t, ht⟩
      simp only [Cache.visit, Cache.contains, ht, list_set_getElem?, hlen, and_self, ite_true]
      have hct : ∀ t0 : CTree, ∀ p0 : List AV, (t0.visit p0).1.contains p0 = true := by
        intro t0 p0
        induction p0 generalizing t0 with
        | nil => cases t0 <;> simp [CTree.visit, CTree.contains]
        | cons a as ih =>
            cases t0 with
            | full => simp [CTree.visit, CTree.contains]
            | part cs =>
                simp only [CTree.visit]
                cases assocGet a cs with
                | none => simp [CTree.contains, assocSet_get_same, ih]
                | some c0 => simp [CTree.contains, assocSet_get_same, ih]
      exact hct t p

private theorem idxOne_cacheKeys {c : Cache} {curr : Entry} {kv : AV} {cached : Bool}
    {c' : Cache} {res : Entry}
    (hcurr : ∀ n p, curr.key = some (n, p) → n < c.length)
    (h : idxOne c curr kv cached = some (c', res)) :
    (c'.length = c.length) ∧
    (∀ n p, res.key = some (n, p) → n < c'.length) ∧
    c'.contains (curr.key.push kv) = true := by
  have hc : ∀ n p, (curr.key.push kv) = some (n, p) → n < c.length := by
    intro n p hp
    cases hk : curr.key with
    | none => simp [hk, CKey.push] at hp
    | some np =>
        rcases np with ⟨n0, p0⟩
        simp only [hk, CKey.push, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
        exact hp.1 ▸ hcurr n0 p0 hk
  have hconcl : ∀ rv : SV,
      (pure ((c.visit (curr.key.push kv)).1,
          { val := rv, strong := curr.strong, key := curr.key.push kv }) : Option (Cache × Entry)) =
        some (c', res) →
      (c'.length = c.length) ∧
      (∀ n p, res.key = some (n, p) → n < c'.length) ∧
      c'.contains (curr.key.push kv) = true := by
    intro rv hf
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    refine ⟨cache_visit_length c _, ?_, cache_visit_contains_of_ok c _ hc⟩
    intro n p hp
    rw [cache_visit_length]
    exact hc n p hp
  simp only [idxOne, Option.bind_eq_bind] at h
  cases hcv : curr.val <;> simp only [hcv] at h
  · simp at h
  · simp at h
  · split at h
    · simp at h
    · obtain ⟨rv, _, hf⟩ := bind_some_elim h
      exact hconcl rv hf
  · split at h
    · simp at h
    · obtain ⟨_, _, h1⟩ := bind_some_elim h
      obtain ⟨rv, _, hf⟩ := bind_some_elim h1
      exact hconcl rv hf
  · split at h
    · simp at h
    · obtain ⟨_, _, h1⟩ := bind_some_elim h
      split at h1
      · simp at h1
      · obtain ⟨rv, _, hf⟩ := bind_some_elim h1
        exact hconcl rv hf

private theorem idxWalk_cacheKeys (cached pushPath : Bool) :
    ∀ (keys : List Entry) (s : VmState) (curr : Entry) (s' : VmState),
      CacheKeysOk s →
      (∀ e ∈ keys, ∀ n p, e.key = some (n, p) → n < s.cache.length) →
      (∀ n p, curr.key = some (n, p) → n < s.cache.length) →
      idxWalk cached pushPath keys s curr = some s' →
      CacheKeysOk s' ∧ s.cache.length = s'.cache.length
  | [], s, curr, s', hs, _, hcurr, h => by
      simp only [idxWalk, Option.some.injEq] at h
      subst h
      exact ⟨push_cacheKeys hs hcurr, rfl⟩
  | k :: ks, s, curr, s', hs, hks, hcurr, h => by
      simp only [idxWalk, Option.bind_eq_bind] at h
      obtain ⟨av, _, h1⟩ := bind_some_elim h
      obtain ⟨⟨c1, curr1⟩, hi1, hrest⟩ := bind_some_elim h1
      have hsc : (if pushPath then (s.push curr).push { k with key := none } else s).cache = s.cache := by
        cases pushPath <;> rfl
      rw [hsc] at hi1
      obtain ⟨hlen1, hcurr1, _⟩ := idxOne_cacheKeys hcurr hi1
      let s1 : VmState := { (if pushPath then (s.push curr).push { k with key := none } else s) with cache := c1 }
      have hs1 : CacheKeysOk s1 := by
        intro e he n p hek
        change n < c1.length at *
        rw [hlen1]
        cases pushPath
        · exact hs e he n p hek
        · rcases List.mem_cons.mp he with rfl | he
          · simp at hek
          · rcases List.mem_cons.mp he with rfl | he
            · exact hcurr n p hek
            · exact hs e he n p hek
      have hks' : ∀ e ∈ ks, ∀ n p, e.key = some (n, p) → n < s1.cache.length := by
        intro e he; change ∀ n p, e.key = some (n, p) → n < c1.length; rw [hlen1]
        exact hks e (List.mem_cons_of_mem _ he)
      obtain ⟨hok, hlen2⟩ := idxWalk_cacheKeys cached pushPath ks s1 curr1 s' hs1 hks' hcurr1 hrest
      exact ⟨hok, hlen1.symm.trans hlen2⟩

private theorem insLoop_cacheKeys (cached : Bool) :
    ∀ (n : Nat) (s : VmState) (curr : Entry) (cc : CTree) (s' : VmState) (curr' : Entry) (cc' : CTree),
      CacheKeysOk s →
      (∀ m p, curr.key = some (m, p) → m < s.cache.length) →
      insLoop cached n s curr cc = some (s', curr', cc') →
      CacheKeysOk s' ∧ s'.cache = s.cache ∧ (∀ m p, curr'.key = some (m, p) → m < s.cache.length) := by
  intro n s curr cc s' curr' cc' hs hcurr h
  induction n generalizing s curr cc with
  | zero =>
      simp only [insLoop, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hs, rfl, hcurr⟩
  | succ n ih =>
      simp only [insLoop, Option.bind_eq_bind] at h
      obtain ⟨⟨key, s1⟩, hk, h1⟩ := bind_some_elim h
      obtain ⟨⟨cont, s2⟩, hc, h2⟩ := bind_some_elim h1
      obtain ⟨av, _, hbody⟩ := bind_some_elim h2
      obtain ⟨hs1, hcs1, _⟩ := pop_cacheKeys hs hk
      obtain ⟨hs2, hcs2, _⟩ := pop_cacheKeys hs1 hc
      have hcs : s2.cache = s.cache := hcs2.trans hcs1
      have hnext : ∃ next, insLoop cached n s2
          { val := next, strong := curr.strong && cont.strong, key := curr.key }
          (insCache (s2.cache.get cont.key) av cc) = some (s', curr', cc') := by
        cases hcv : cont.val <;> simp only [hcv] at hbody
        · split at hbody
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hbody; cases hbad
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hbody; cases hbad
        · split at hbody
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hbody; cases hbad
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hbody; cases hbad
        · split at hbody
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hbody; cases hbad
          · obtain ⟨next, _, hrec⟩ := bind_some_elim hbody; exact ⟨next, hrec⟩
        · split at hbody
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hbody; cases hbad
          · obtain ⟨i, _, h3⟩ := bind_some_elim hbody
            split at h3
            · obtain ⟨next, _, hrec⟩ := bind_some_elim h3; exact ⟨next, hrec⟩
            · obtain ⟨_, hbad, _⟩ := bind_some_elim h3; cases hbad
        · split at hbody
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hbody; cases hbad
          · obtain ⟨i, _, h3⟩ := bind_some_elim hbody
            split at h3
            · obtain ⟨_, hbad, _⟩ := bind_some_elim h3; cases hbad
            · obtain ⟨cv, _, h4⟩ := bind_some_elim h3
              obtain ⟨hv, _, h5⟩ := bind_some_elim h4
              obtain ⟨next, _, hrec⟩ := bind_some_elim h5
              exact ⟨next, hrec⟩
      obtain ⟨next, hrec⟩ := hnext
      obtain ⟨hs', hcs', hcurr'⟩ := ih s2 _ _ hs2 (by rw [hcs]; exact hcurr) hrec
      exact ⟨hs', hcs'.trans hcs, hcs ▸ hcurr'⟩

private theorem refine_keys_ok (path : List Key) :
    ∀ (acc keys : List Entry) (cLen : Nat),
      (∀ e ∈ acc, ∀ n p, e.key = some (n, p) → n < cLen) →
      (∀ e ∈ keys, ∀ n p, e.key = some (n, p) → n < cLen) →
      ∀ e ∈ (path.foldl (fun (a : List Entry × List Entry) k =>
        match k with
        | .stack => match a.2 with
          | e :: rest => (a.1 ++ [e], rest)
          | [] => (a.1, [])
        | .value v => (a.1 ++ [{ val := .cell v, strong := false, key := none }], a.2)) (acc, keys)).1,
        ∀ n p, e.key = some (n, p) → n < cLen := by
  induction path with
  | nil => intro acc keys _ ha _ e he; exact ha e he
  | cons k ks ih =>
      intro acc keys cLen ha hk e he
      simp only [List.foldl_cons] at he
      cases k with
      | value v =>
          refine ih _ keys cLen (fun u hu => ?_) hk e he
          simp only [List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl
          · exact ha u hu
          · intro _ _ hn; simp at hn
      | stack =>
          cases hks : keys with
          | nil => exact ih acc [] cLen ha (fun _ he => by cases he) e (by simpa [hks] using he)
          | cons sk rest =>
              have he' : e ∈ (ks.foldl (fun (a : List Entry × List Entry) k =>
                  match k with
                  | .stack => match a.2 with | e :: rest => (a.1 ++ [e], rest) | [] => (a.1, [])
                  | .value v => (a.1 ++ [{ val := .cell v, strong := false, key := none }], a.2))
                  (acc ++ [sk], rest)).1 := by simpa [hks] using he
              refine ih (acc ++ [sk]) rest cLen (fun u hu => ?_)
                (fun u hu => hk u (by simp [hks, hu])) e he'
              simp only [List.mem_append, List.mem_singleton] at hu
              rcases hu with hu | rfl
              · exact ha u hu
              · exact hk u (by simp [hks])

private theorem rop_exec_cacheKeys (H : Hooks) (op : ROp) (s s' : VmState) (k : Nat)
    (hs : CacheKeysOk s) (h : op.exec H s = some (s', k)) : CacheKeysOk s' := by
  unfold ROp.exec at h
  simp only [Option.bind_eq_bind] at h
  split at h
  · cases h
  · cases op with
    | lt =>
        obtain ⟨⟨_, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨⟨_, s2⟩, h2, hfin⟩ := bind_some_elim hrest
        obtain ⟨hs1, _⟩ := popU64_cacheKeys hs h1
        obtain ⟨hs2, _⟩ := popU64_cacheKeys hs1 h2
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        exact pushNew_cacheKeys hs2 _
    | add | sub =>
        obtain ⟨⟨_, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨⟨_, s2⟩, h2, hfin⟩ := bind_some_elim hrest
        obtain ⟨hs1, _⟩ := popU64_cacheKeys hs h1
        obtain ⟨hs2, _⟩ := popU64_cacheKeys hs1 h2
        split at hfin
        · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin
          exact pushNew_cacheKeys hs2 _
        · cases hfin
    | eq =>
        obtain ⟨⟨a, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨⟨b, s2⟩, h2, hrest⟩ := bind_some_elim hrest
        obtain ⟨hs1, _⟩ := popCell_cacheKeys hs h1
        obtain ⟨hs2, _⟩ := popCell_cacheKeys hs1 h2
        cases ha : decide (a.size ≤ 64) <;> cases hb : decide (b.size ≤ 64) <;>
          simp only [ha, hb] at hrest
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin; exact pushNew_cacheKeys hs2 _
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin; exact pushNew_cacheKeys hs2 _
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin; exact pushNew_cacheKeys hs2 _
    | and | or =>
        obtain ⟨⟨_, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨⟨_, s2⟩, h2, hfin⟩ := bind_some_elim hrest
        obtain ⟨hs1, _⟩ := popBool_cacheKeys hs h1
        obtain ⟨hs2, _⟩ := popBool_cacheKeys hs1 h2
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        exact pushNew_cacheKeys hs2 _
    | neg =>
        obtain ⟨⟨_, s1⟩, h1, hfin⟩ := bind_some_elim h
        obtain ⟨hs1, _⟩ := popBool_cacheKeys hs h1
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        exact pushNew_cacheKeys hs1 _
    | type =>
        obtain ⟨⟨e, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨hs1, _, _⟩ := pop_cacheKeys hs h1
        obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        exact pushNew_cacheKeys hs1 _
    | size =>
        obtain ⟨⟨e, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨hs1, _, _⟩ := pop_cacheKeys hs h1
        cases hev : e.val <;> simp only [hev] at hrest
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin; exact pushNew_cacheKeys hs1 _
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin; exact pushNew_cacheKeys hs1 _
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin; exact pushNew_cacheKeys hs1 _
    | root =>
        obtain ⟨⟨e, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨hs1, _, _⟩ := pop_cacheKeys hs h1
        cases hev : e.val <;> simp only [hev] at hrest
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin; exact pushNew_cacheKeys hs1 _
    | log | pop =>
        obtain ⟨⟨_, s1⟩, h1, hfin⟩ := bind_some_elim h
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        exact (pop_cacheKeys hs h1).1
    | popeq _ =>
        obtain ⟨⟨_, s1⟩, h1, hfin⟩ := bind_some_elim h
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        exact (popCell_cacheKeys hs h1).1
    | addi _ | subi _ =>
        obtain ⟨⟨_, s1⟩, h1, hfin⟩ := bind_some_elim h
        obtain ⟨hs1, _⟩ := popU64_cacheKeys hs h1
        split at hfin
        · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin
          exact pushNew_cacheKeys hs1 _
        · cases hfin
    | push st v =>
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact push_cacheKeys hs fun _ _ hn => by simp at hn
    | branch _ =>
        obtain ⟨⟨_, s1⟩, h1, hfin⟩ := bind_some_elim h
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        exact (popCell_cacheKeys hs h1).1
    | jmp _ | ckpt =>
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact hs
    | concat _ n =>
        dsimp only at h
        split at h
        · cases h
        · obtain ⟨⟨_, s1⟩, h1, hrest⟩ := bind_some_elim h
          obtain ⟨⟨_, s2⟩, h2, hfin⟩ := bind_some_elim hrest
          obtain ⟨hs1, _⟩ := popCell_cacheKeys hs h1
          obtain ⟨hs2, _⟩ := popCell_cacheKeys hs1 h2
          split at hfin
          · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
            obtain ⟨rfl, -⟩ := hfin
            exact pushNew_cacheKeys hs2 _
          · cases hfin
    | member =>
        obtain ⟨⟨_, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨⟨e, s2⟩, h2, hrest⟩ := bind_some_elim hrest
        obtain ⟨hs1, _⟩ := popCell_cacheKeys hs h1
        obtain ⟨hs2, _, _⟩ := pop_cacheKeys hs1 h2
        cases hev : e.val <;> simp only [hev] at hrest
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin; exact pushNew_cacheKeys hs2 _
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
    | rem cached =>
        obtain ⟨⟨_, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨⟨c, s2⟩, h2, hrest⟩ := bind_some_elim hrest
        obtain ⟨hs1, hcs1⟩ := popCell_cacheKeys hs h1
        obtain ⟨hs2, hcs2, hkc⟩ := pop_cacheKeys hs1 h2
        split at hrest
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · cases hcv : c.val <;> simp only [hcv] at hrest
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
          · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
            simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
            obtain ⟨rfl, -⟩ := hfin
            exact push_cacheKeys hs2 (by rw [hcs2]; exact hkc)
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
          · obtain ⟨_, _, h3⟩ := bind_some_elim hrest
            split at h3
            · obtain ⟨_, hbad, _⟩ := bind_some_elim h3; cases hbad
            · obtain ⟨_, _, hfin⟩ := bind_some_elim h3
              simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
              obtain ⟨rfl, -⟩ := hfin
              exact push_cacheKeys hs2 (by rw [hcs2]; exact hkc)
    | dup n =>
        obtain ⟨e, he, hfin⟩ := bind_some_elim h
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        exact push_cacheKeys hs (hs e (List.mem_of_getElem? he))
    | swap n =>
        obtain ⟨top, htop, hrest⟩ := bind_some_elim h
        obtain ⟨other, hother, hfin⟩ := bind_some_elim hrest
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        intro u hu m p hm
        change u ∈ (s.stack.set 0 other).set (n + 1) top at hu
        rcases mem_of_mem_set hu with hu1 | rfl
        · rcases mem_of_mem_set hu1 with hu2 | rfl
          · exact hs u hu2 m p hm
          · exact hs _ (List.mem_of_getElem? hother) m p hm
        · exact hs _ (List.mem_of_getElem? htop) m p hm
    | idx cached pushPath path =>
        dsimp only at h
        generalize (path.filter _).length = nStack at h
        let sDrop : VmState := { s with stack := s.stack.drop nStack }
        have hsDrop : CacheKeysOk sDrop := fun e he => hs e (List.mem_of_mem_drop he)
        have htake : ∀ e ∈ s.stack.take nStack, ∀ m p, e.key = some (m, p) → m < sDrop.cache.length :=
          fun e he => hs e (List.mem_of_mem_take he)
        have href := refine_keys_ok path [] (s.stack.take nStack) sDrop.cache.length (fun _ he => by cases he) htake
        obtain ⟨⟨curr, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨hs1, hcs1, hcurr⟩ := pop_cacheKeys hsDrop h1
        obtain ⟨sFin, hiw, hfin⟩ := bind_some_elim hrest
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        exact (idxWalk_cacheKeys cached pushPath _ s1 curr sFin hs1
          (fun e he => hcs1 ▸ href e he) (hcs1 ▸ hcurr) hiw).1
    | ins cached n =>
        obtain ⟨⟨curr, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨hs1, hcs1, hcurr⟩ := pop_cacheKeys hs h1
        obtain ⟨⟨s2, curr', cc'⟩, hl, hfin⟩ := bind_some_elim hrest
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        obtain ⟨hs2, _, _⟩ := insLoop_cacheKeys cached n s1 curr _ s2 curr' cc' hs1 (hcs1 ▸ hcurr) hl
        intro e he m p hm
        rcases List.mem_cons.mp he with rfl | he
        · cases hcc : cc' with
          | full => simp [Cache.keyFor, hcc] at hm
          | part t =>
              simp only [Cache.keyFor, hcc, Option.some.injEq, Prod.mk.injEq] at hm
              obtain ⟨rfl, _⟩ := hm
              simp [Cache.keyFor]
        · exact Nat.lt_of_lt_of_le (hs2 e he m p hm) (Cache.keyFor_le s2.cache cc').2.2

private theorem vm_init_cacheKeys (q : LedgerState) : CacheKeysOk q.vm := by
  rw [vm_eq]
  intro e he n p h
  simp only [initStack, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> simp at h <;> obtain ⟨rfl, -⟩ := h <;> simp

private theorem runR_cons (H : Hooks) (op : ROp) (rest : List ROp) (s : VmState) :
    runR H (op :: rest) s = (op.exec H s).bind fun x =>
      if x.2 > rest.length then none
      else if x.1.stack.length > maxStackHeight then none
      else runR H (rest.drop x.2) x.1 := by
  rw [runR]; simp only [Option.bind_eq_bind]; rfl

private theorem runR_zero_skip (H : Hooks) (op : ROp) (rest : List ROp) (s : VmState)
    (hskip : op.skipMax = 0) :
    runR H (op :: rest) s = (op.exec H s).bind fun x =>
      if x.1.stack.length > maxStackHeight then none
      else runR H rest x.1 := by
  rw [runR_cons]
  cases hx : op.exec H s with
  | none => rfl
  | some pk =>
      have hk : pk.2 = 0 := Nat.le_zero.mp (hskip ▸ exec_skip H hx)
      simp [hk]

/-! ## Stack-depth soundness of `stepDepth` -/

private theorem pop_length {s s' : VmState} {e : Entry} (h : s.pop = some (e, s')) :
    1 ≤ s.stack.length ∧ s'.stack.length + 1 = s.stack.length := by
  unfold VmState.pop at h
  cases hst : s.stack with
  | nil => simp [hst] at h
  | cons x xs =>
      simp only [hst, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp

private theorem popCell_length {s s' : VmState} {v : AV} (h : s.popCell = some (v, s')) :
    1 ≤ s.stack.length ∧ s'.stack.length + 1 = s.stack.length := by
  simp only [VmState.popCell, Option.bind_eq_bind] at h
  obtain ⟨⟨e, s1⟩, hp, h1⟩ := bind_some_elim h
  obtain ⟨_, _, hf⟩ := bind_some_elim h1
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨_, rfl⟩ := hf
  exact pop_length hp

private theorem popU64_length {s s' : VmState} {x : Nat} (h : s.popU64 = some (x, s')) :
    1 ≤ s.stack.length ∧ s'.stack.length + 1 = s.stack.length := by
  simp only [VmState.popU64, Option.bind_eq_bind] at h
  obtain ⟨⟨v, s1⟩, hp, h1⟩ := bind_some_elim h
  obtain ⟨_, _, hf⟩ := bind_some_elim h1
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨_, rfl⟩ := hf
  exact popCell_length hp

private theorem popBool_length {s s' : VmState} {b : Bool} (h : s.popBool = some (b, s')) :
    1 ≤ s.stack.length ∧ s'.stack.length + 1 = s.stack.length := by
  simp only [VmState.popBool, Option.bind_eq_bind] at h
  obtain ⟨⟨v, s1⟩, hp, h1⟩ := bind_some_elim h
  obtain ⟨_, _, hf⟩ := bind_some_elim h1
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨_, rfl⟩ := hf
  exact popCell_length hp

private theorem idxWalk_length (cached pushPath : Bool) :
    ∀ (keys : List Entry) (s : VmState) (curr : Entry) (s' : VmState),
      idxWalk cached pushPath keys s curr = some s' →
      s'.stack.length = s.stack.length + (if pushPath then 2 * keys.length else 0) + 1
  | [], s, curr, s', h => by
      simp only [idxWalk, Option.some.injEq] at h; subst h; cases pushPath <;> simp [VmState.push]
  | k :: ks, s, curr, s', h => by
      simp only [idxWalk, Option.bind_eq_bind] at h
      obtain ⟨_, _, h1⟩ := bind_some_elim h
      obtain ⟨⟨c1, curr1⟩, _, hrest⟩ := bind_some_elim h1
      have ih := idxWalk_length cached pushPath ks _ curr1 s' hrest
      cases pushPath <;> simp [VmState.push, List.length_cons] at ih ⊢ <;> omega

private theorem insLoop_length (cached : Bool) :
    ∀ (n : Nat) (s : VmState) (curr : Entry) (cc : CTree) (s' : VmState) (curr' : Entry) (cc' : CTree),
      insLoop cached n s curr cc = some (s', curr', cc') →
      2 * n ≤ s.stack.length ∧ s'.stack.length + 2 * n = s.stack.length := by
  intro n s curr cc s' curr' cc' h
  induction n generalizing s curr cc with
  | zero =>
      simp only [insLoop, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | succ n ih =>
      simp only [insLoop, Option.bind_eq_bind] at h
      obtain ⟨⟨_, s1⟩, hk, h1⟩ := bind_some_elim h
      obtain ⟨⟨cont, s2⟩, hc, h2⟩ := bind_some_elim h1
      obtain ⟨k, _, hbody⟩ := bind_some_elim h2
      obtain ⟨_, hl1⟩ := pop_length hk
      obtain ⟨_, hl2⟩ := pop_length hc
      dsimp only at hl1 hl2 hbody
      have hnext : ∃ next, insLoop cached n s2
          { val := next, strong := curr.strong && cont.strong, key := curr.key }
          (insCache (s2.cache.get cont.key) k cc) = some (s', curr', cc') := by
        cases hcv : cont.val with
        | cell _ | null =>
            simp only [hcv] at hbody
            split at hbody
            · simp at hbody
            · obtain ⟨_, hbad, _⟩ := bind_some_elim hbody; cases hbad
        | map _ =>
            simp only [hcv] at hbody
            split at hbody
            · simp at hbody
            · obtain ⟨next, _, hrec⟩ := bind_some_elim hbody; exact ⟨next, hrec⟩
        | array es =>
            simp only [hcv, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false] at hbody
            obtain ⟨i, _, h3⟩ := bind_some_elim hbody
            split at h3
            · obtain ⟨next, _, hrec⟩ := bind_some_elim h3; exact ⟨next, hrec⟩
            · obtain ⟨_, hbad, _⟩ := bind_some_elim h3; cases hbad
        | bmt h leaves =>
            simp only [hcv] at hbody
            split at hbody
            · simp at hbody
            · obtain ⟨i, _, h3⟩ := bind_some_elim hbody
              split at h3
              · obtain ⟨_, hbad, _⟩ := bind_some_elim h3; cases hbad
              · obtain ⟨cv, _, h4⟩ := bind_some_elim h3
                obtain ⟨hv, _, h5⟩ := bind_some_elim h4
                obtain ⟨next, _, hrec⟩ := bind_some_elim h5
                exact ⟨next, hrec⟩
      obtain ⟨next, hrec⟩ := hnext
      obtain ⟨ih1, ih2⟩ := ih s2 _ _ hrec
      omega

private theorem option_mapM_length {α β : Type} (f : α → Option β) :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l'.length = l.length
  | [], _, h => by simp at h; subst h; rfl
  | a :: as, l', h => by
      simp only [List.mapM_cons, Option.bind_eq_bind] at h
      obtain ⟨_, _, h1⟩ := bind_some_elim h
      obtain ⟨_, h2, h3⟩ := bind_some_elim h1
      simp only [Option.pure_def, Option.some.injEq] at h3
      subst h3
      simp [option_mapM_length f h2]

private theorem refine_values_length (kvs : List AV) (stk : List Entry) :
    ∀ acc : List Entry,
      ((kvs.map Key.value).foldl (fun (a : List Entry × List Entry) k =>
        match k with
        | .stack => match a.2 with | e :: rest => (a.1 ++ [e], rest) | [] => (a.1, [])
        | .value v => (a.1 ++ [{ val := .cell v, strong := false, key := none }], a.2)) (acc, stk)).1.length =
      acc.length + kvs.length := by
  induction kvs with
  | nil => intro acc; rfl
  | cons k ks ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons]
      have hrec := ih (acc ++ [({ val := SV.cell k, strong := false, key := none } : Entry)])
      rw [hrec]; simp; omega

private theorem filter_map_value (f : Key → Bool) (hf : ∀ v, f (.value v) = false) :
    ∀ kvs : List AV, (kvs.map Key.value).filter f = []
  | [] => rfl
  | k :: ks => by simp [hf k, filter_map_value f hf ks]

private theorem stepDepth_of_le {op : Op Expr} {d req : Nat} {delta : Int} {res : Nat}
    (hnj : LedgerBatchPath.noJumps [op] = true)
    (heff : opStackEffect op = (req, delta))
    (hreq : req ≤ d) (hnonneg : (0 : Int) ≤ (d : Int) + delta)
    (hres : (res : Int) = (d : Int) + delta) :
    stepDepth (some d) op = some res := by
  have h1 : ∀ c, op ≠ .branch c := by intro c h; subst h; simp [LedgerBatchPath.noJumps] at hnj
  have h2 : ∀ c, op ≠ .jmp c := by intro c h; subst h; simp [LedgerBatchPath.noJumps] at hnj
  cases op with
  | branch _ => exact absurd rfl (h1 _)
  | jmp _ => exact absurd rfl (h2 _)
  | _ =>
      simp only [stepDepth, heff, hreq, ite_true, hnonneg]
      congr 1; omega

theorem stepDepth_sound {p : Prims} {env : Env} {op : Op Expr} {op' : Op Fr} {r : ROp}
    (H : Hooks) {s s' : VmState} {k : Nat}
    (hnj : LedgerBatchPath.noJumps [op] = true) (hm : op.mapM (Expr.eval p env) = some op')
    (hr : Op.toR (Exec.blank op') = some r) (hx : r.exec H s = some (s', k)) :
    k = 0 ∧ stepDepth (some s.stack.length) op = some s'.stack.length := by
  have hk0 : k = 0 := by
    have hsk : r.skipMax = 0 := by
      rw [(toR_props hr).1, blank_skipN, mapM_skipN hm]
      cases op <;> simp [Op.skipN, LedgerBatchPath.noJumps] at hnj ⊢
    exact Nat.le_zero.mp (hsk ▸ exec_skip H hx)
  refine ⟨hk0, ?_⟩
  unfold ROp.exec at hx
  simp only [Option.bind_eq_bind] at hx
  split at hx
  · cases hx
  · next hreq =>
    have hreq' : r.stackReq ≤ s.stack.length := Nat.le_of_not_lt hreq
    cases op with
    | branch _ | jmp _ => simp [LedgerBatchPath.noJumps] at hnj
    | lt =>
        simp [Op.mapM] at hm; subst hm; simp [Exec.blank, Op.toR] at hr; subst hr
        change 2 ≤ s.stack.length at hreq'
        obtain ⟨⟨_, s1⟩, h1, hrest⟩ := bind_some_elim hx
        obtain ⟨⟨_, s2⟩, h2, hfin⟩ := bind_some_elim hrest
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
        obtain ⟨_, hl1⟩ := popU64_length h1; obtain ⟨_, hl2⟩ := popU64_length h2
        dsimp only at hl1 hl2
        exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp [VmState.pushNew, VmState.push]; omega)
    | add | sub =>
        simp [Op.mapM] at hm; subst hm; simp [Exec.blank, Op.toR] at hr; subst hr
        change 2 ≤ s.stack.length at hreq'
        obtain ⟨⟨_, s1⟩, h1, hrest⟩ := bind_some_elim hx
        obtain ⟨⟨_, s2⟩, h2, hfin⟩ := bind_some_elim hrest
        split at hfin <;> first
          | (simp at hfin; done)
          | (simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
             obtain ⟨rfl, -⟩ := hfin
             obtain ⟨_, hl1⟩ := popU64_length h1; obtain ⟨_, hl2⟩ := popU64_length h2
             dsimp only at hl1 hl2
             exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp [VmState.pushNew, VmState.push]; omega))
    | eq =>
        simp [Op.mapM] at hm; subst hm; simp [Exec.blank, Op.toR] at hr; subst hr
        change 2 ≤ s.stack.length at hreq'
        obtain ⟨⟨a, s1⟩, h1, hrest⟩ := bind_some_elim hx
        obtain ⟨⟨b, s2⟩, h2, hrest⟩ := bind_some_elim hrest
        cases ha : decide (a.size ≤ 64) <;> cases hb : decide (b.size ≤ 64) <;>
          simp only [ha, hb] at hrest
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
          obtain ⟨_, hl1⟩ := popCell_length h1; obtain ⟨_, hl2⟩ := popCell_length h2
          dsimp only at hl1 hl2
          exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp [VmState.pushNew, VmState.push]; omega)
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
          obtain ⟨_, hl1⟩ := popCell_length h1; obtain ⟨_, hl2⟩ := popCell_length h2
          dsimp only at hl1 hl2
          exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp [VmState.pushNew, VmState.push]; omega)
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
          obtain ⟨_, hl1⟩ := popCell_length h1; obtain ⟨_, hl2⟩ := popCell_length h2
          dsimp only at hl1 hl2
          exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp [VmState.pushNew, VmState.push]; omega)
    | and | or =>
        simp [Op.mapM] at hm; subst hm; simp [Exec.blank, Op.toR] at hr; subst hr
        change 2 ≤ s.stack.length at hreq'
        obtain ⟨⟨_, s1⟩, h1, hrest⟩ := bind_some_elim hx
        obtain ⟨⟨_, s2⟩, h2, hfin⟩ := bind_some_elim hrest
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
        obtain ⟨_, hl1⟩ := popBool_length h1; obtain ⟨_, hl2⟩ := popBool_length h2
        dsimp only at hl1 hl2
        exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp [VmState.pushNew, VmState.push]; omega)
    | neg =>
        simp [Op.mapM] at hm; subst hm; simp [Exec.blank, Op.toR] at hr; subst hr
        change 1 ≤ s.stack.length at hreq'
        obtain ⟨⟨_, s1⟩, h1, hfin⟩ := bind_some_elim hx
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
        obtain ⟨_, hl1⟩ := popBool_length h1
        exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp [VmState.pushNew, VmState.push]; omega)
    | type =>
        simp [Op.mapM] at hm; subst hm; simp [Exec.blank, Op.toR] at hr; subst hr
        change 1 ≤ s.stack.length at hreq'
        obtain ⟨⟨_, s1⟩, h1, hrest⟩ := bind_some_elim hx
        obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
        obtain ⟨_, hl1⟩ := pop_length h1
        exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp [VmState.pushNew, VmState.push]; omega)
    | size =>
        simp [Op.mapM] at hm; subst hm; simp [Exec.blank, Op.toR] at hr; subst hr
        change 1 ≤ s.stack.length at hreq'
        obtain ⟨⟨e, s1⟩, h1, hrest⟩ := bind_some_elim hx
        obtain ⟨_, hl1⟩ := pop_length h1
        cases hev : e.val <;> simp only [hev] at hrest
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
          exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp [VmState.pushNew, VmState.push]; omega)
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
          exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp [VmState.pushNew, VmState.push]; omega)
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
          exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp [VmState.pushNew, VmState.push]; omega)
    | root =>
        simp [Op.mapM] at hm; subst hm; simp [Exec.blank, Op.toR] at hr; subst hr
        change 1 ≤ s.stack.length at hreq'
        obtain ⟨⟨e, s1⟩, h1, hrest⟩ := bind_some_elim hx
        obtain ⟨_, hl1⟩ := pop_length h1
        cases hev : e.val <;> simp only [hev] at hrest
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
          exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp [VmState.pushNew, VmState.push]; omega)
    | log | pop =>
        simp [Op.mapM] at hm; subst hm; simp [Exec.blank, Op.toR] at hr; subst hr
        change 1 ≤ s.stack.length at hreq'
        obtain ⟨⟨_, s1⟩, h1, hfin⟩ := bind_some_elim hx
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
        obtain ⟨_, hl1⟩ := pop_length h1
        exact stepDepth_of_le hnj rfl hreq' (by omega) (by omega)
    | popeq _ _ _ =>
        obtain ⟨_, _, hm1⟩ := bind_some_elim hm
        simp only [Option.pure_def, Option.some.injEq] at hm1; subst hm1
        simp [Exec.blank, Op.toR] at hr; subst hr
        change 1 ≤ s.stack.length at hreq'
        obtain ⟨⟨_, s1⟩, h1, hfin⟩ := bind_some_elim hx
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
        obtain ⟨_, hl1⟩ := popCell_length h1
        exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp; omega)
    | addi _ | subi _ =>
        obtain ⟨_, _, hm1⟩ := bind_some_elim hm
        simp only [Option.pure_def, Option.some.injEq] at hm1; subst hm1
        simp only [Exec.blank, Op.toR, Option.bind_eq_bind] at hr
        obtain ⟨_, _, hr1⟩ := bind_some_elim hr
        simp only [Option.pure_def, Option.some.injEq] at hr1; subst hr1
        change 1 ≤ s.stack.length at hreq'
        obtain ⟨⟨_, s1⟩, h1, hfin⟩ := bind_some_elim hx
        split at hfin <;> first
          | (simp at hfin; done)
          | (simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
             obtain ⟨rfl, -⟩ := hfin
             obtain ⟨_, hl1⟩ := popU64_length h1
             exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp [VmState.pushNew, VmState.push]; omega))
    | push _ _ | pushState _ _ =>
        obtain ⟨_, _, hm1⟩ := bind_some_elim hm
        simp only [Option.pure_def, Option.some.injEq] at hm1; subst hm1
        simp only [Exec.blank, Op.toR, Option.bind_eq_bind] at hr
        obtain ⟨_, _, hr1⟩ := bind_some_elim hr
        simp only [Option.pure_def, Option.some.injEq] at hr1; subst hr1
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hx; obtain ⟨rfl, -⟩ := hx
        exact stepDepth_of_le hnj rfl (Nat.zero_le _) (by omega) (by simp [VmState.push])
    | pushNull _ =>
        simp [Op.mapM] at hm; subst hm; simp [Exec.blank, Op.toR] at hr; subst hr
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hx; obtain ⟨rfl, -⟩ := hx
        exact stepDepth_of_le hnj rfl (Nat.zero_le _) (by omega) (by simp [VmState.push])
    | ckpt =>
        simp [Op.mapM] at hm; subst hm; simp [Exec.blank, Op.toR] at hr; subst hr
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hx; obtain ⟨rfl, -⟩ := hx
        exact stepDepth_of_le hnj rfl (Nat.zero_le _) (by omega) rfl
    | concat _ | concatCached _ =>
        simp [Op.mapM] at hm; subst hm; simp [Exec.blank, Op.toR] at hr; subst hr
        change 2 ≤ s.stack.length at hreq'
        dsimp only at hx
        split at hx
        · cases hx
        · obtain ⟨_, h1, hr1⟩ := bind_some_elim hx
          obtain ⟨_, h2, hfin⟩ := bind_some_elim hr1
          split at hfin <;> first
            | (simp at hfin; done)
            | (simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
               obtain ⟨rfl, -⟩ := hfin
               obtain ⟨_, hl1⟩ := popCell_length h1
               obtain ⟨_, hl2⟩ := popCell_length h2
               exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp [VmState.pushNew, VmState.push]; omega))
    | member =>
        simp [Op.mapM] at hm; subst hm; simp [Exec.blank, Op.toR] at hr; subst hr
        change 2 ≤ s.stack.length at hreq'
        obtain ⟨_, h1, hr1⟩ := bind_some_elim hx
        obtain ⟨⟨e, _⟩, h2, hr2⟩ := bind_some_elim hr1
        obtain ⟨_, hl1⟩ := popCell_length h1
        obtain ⟨_, hl2⟩ := pop_length h2
        cases hev : e.val <;> simp only [hev] at hr2
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hr2; cases hbad
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hr2; cases hbad
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hr2
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
          exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp [VmState.pushNew, VmState.push]; omega)
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hr2; cases hbad
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hr2; cases hbad
    | rem _ =>
        simp [Op.mapM] at hm; subst hm; simp [Exec.blank, Op.toR] at hr; subst hr
        change 2 ≤ s.stack.length at hreq'
        obtain ⟨_, h1, hr1⟩ := bind_some_elim hx
        obtain ⟨⟨c, _⟩, h2, hr2⟩ := bind_some_elim hr1
        obtain ⟨_, hl1⟩ := popCell_length h1
        obtain ⟨_, hl2⟩ := pop_length h2
        split at hr2
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hr2; cases hbad
        · cases hcv : c.val <;> simp only [hcv] at hr2
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hr2; cases hbad
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hr2; cases hbad
          · obtain ⟨_, _, hfin⟩ := bind_some_elim hr2
            simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
            exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp [VmState.push]; omega)
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hr2; cases hbad
          · obtain ⟨_, _, h3⟩ := bind_some_elim hr2
            split at h3
            · obtain ⟨_, hbad, _⟩ := bind_some_elim h3; cases hbad
            · obtain ⟨_, _, hfin⟩ := bind_some_elim h3
              simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
              exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp [VmState.push]; omega)
    | dup n =>
        simp [Op.mapM] at hm; subst hm; simp [Exec.blank, Op.toR] at hr; subst hr
        change n + 1 ≤ s.stack.length at hreq'
        obtain ⟨_, _, hfin⟩ := bind_some_elim hx
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
        exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp [VmState.push])
    | swap n =>
        simp [Op.mapM] at hm; subst hm; simp [Exec.blank, Op.toR] at hr; subst hr
        change n + 2 ≤ s.stack.length at hreq'
        obtain ⟨_, _, h1⟩ := bind_some_elim hx
        obtain ⟨_, _, hfin⟩ := bind_some_elim h1
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
        exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp [List.length_set])
    | idx c pp path =>
        obtain ⟨ps, hps, hm1⟩ := bind_some_elim hm
        simp only [Option.pure_def, Option.some.injEq] at hm1; subst hm1
        simp only [Exec.blank, Op.toR, Option.bind_eq_bind] at hr
        obtain ⟨kvs, hkvs, hr1⟩ := bind_some_elim hr
        simp only [Option.pure_def, Option.some.injEq] at hr1; subst hr1
        have hlen : kvs.length = path.length :=
          (option_mapM_length AV.ofAligned hkvs).trans (option_mapM_length (·.mapM (Expr.eval p env)) hps)
        have hfl0 : ∀ f : Key → Bool, (∀ v, f (Key.value v) = false) →
            (List.filter f (List.map Key.value kvs)).length = 0 := by
          intro f hf
          rw [filter_map_value f hf kvs]
          rfl
        dsimp only at hx
        dsimp only [ROp.stackReq] at hreq'
        rw [hfl0 _ (fun _ => rfl)] at hx hreq'
        simp only [List.drop_zero, List.take_zero] at hx hreq'
        obtain ⟨⟨curr, s1⟩, h1, hrest⟩ := bind_some_elim hx
        obtain ⟨sFin, hiw, hfin⟩ := bind_some_elim hrest
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
        obtain ⟨_, hl1⟩ := pop_length h1
        dsimp only at hl1
        have hwl := idxWalk_length c pp _ s1 curr sFin hiw
        have hrlen := refine_values_length kvs [] []
        simp only [List.length_nil, Nat.zero_add] at hrlen
        erw [hrlen] at hwl
        rw [hlen] at hwl
        cases pp <;> simp at hwl
        · exact @stepDepth_of_le (.idx c false path) s.stack.length 1 0 sFin.stack.length
            hnj (by simp [opStackEffect]) hreq' (by omega) (by omega)
        · exact @stepDepth_of_le (.idx c true path) s.stack.length 1 (2 * path.length : Int) sFin.stack.length
            hnj (by simp [opStackEffect]) hreq' (by omega) (by omega)
    | idxStack pre =>
        obtain ⟨ps, _, hm1⟩ := bind_some_elim hm
        simp only [Option.pure_def, Option.some.injEq] at hm1; subst hm1
        simp only [Exec.blank, Op.toR, Option.bind_eq_bind] at hr
        obtain ⟨kvs, _, hr1⟩ := bind_some_elim hr
        simp only [Option.pure_def, Option.some.injEq] at hr1; subst hr1
        dsimp only at hx
        dsimp only [ROp.stackReq] at hreq'
        have hfl2 : ∀ f : Key → Bool, f Key.stack = true → (∀ v, f (Key.value v) = false) →
            (List.filter f (List.map Key.value kvs ++ [Key.stack])).length = 1 := by
          intro f hf1 hf2
          rw [List.filter_append, filter_map_value f hf2 kvs]
          simp [hf1]
        rw [hfl2 _ rfl (fun _ => rfl)] at hx hreq'
        obtain ⟨⟨curr, s1⟩, h1, hrest⟩ := bind_some_elim hx
        obtain ⟨sFin, hiw, hfin⟩ := bind_some_elim hrest
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
        obtain ⟨_, hl1⟩ := pop_length h1
        dsimp only [VmState.stack] at hl1
        rw [List.length_drop] at hl1
        have hwl := idxWalk_length true false _ s1 curr sFin hiw
        simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hwl
        exact stepDepth_of_le hnj rfl hreq' (by omega) (by omega)
    | ins c n =>
        simp [Op.mapM] at hm; subst hm; simp [Exec.blank, Op.toR] at hr; subst hr
        change 2 * n + 1 ≤ s.stack.length at hreq'
        obtain ⟨⟨curr, s1⟩, h1, hrest⟩ := bind_some_elim hx
        obtain ⟨⟨s2, curr', cc'⟩, hl, hfin⟩ := bind_some_elim hrest
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin; obtain ⟨rfl, -⟩ := hfin
        obtain ⟨_, hl1⟩ := pop_length h1
        obtain ⟨hl2a, hl2b⟩ := insLoop_length c n s1 curr _ s2 curr' cc' hl
        exact stepDepth_of_le hnj rfl hreq' (by omega) (by simp only [List.length_cons]; omega)

/-! ## Rule A: `push false k; push true k; ins c n` → `push true k; dup 0; ins c n` -/

private theorem ruleA_runR (H : Hooks) (c : Bool) (n : Nat) (hn : 1 ≤ n) (kv : AV)
    (rrest : List ROp) (s : VmState) :
    runR H (.push false (.cell kv) :: .push true (.cell kv) :: .ins c n :: rrest) s =
      runR H (.push true (.cell kv) :: .dup 0 :: .ins c n :: rrest) s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h0f : ¬ (s.stack.length < (ROp.push false (.cell kv)).stackReq) := by simp [ROp.stackReq]
  have h0t : ¬ (s.stack.length < (ROp.push true (.cell kv)).stackReq) := by simp [ROp.stackReq]
  rw [runR_zero_skip H (.push false (.cell kv)) _ s rfl,
      runR_zero_skip H (.push true (.cell kv)) _ s rfl]
  simp only [ROp.exec, h0f, h0t, ite_false, VmState.push, List.length_cons,
    Option.pure_def, Option.bind_some, Option.bind_eq_bind]
  by_cases hm1 : maxStackHeight < s.stack.length + 1
  · simp [hm1]
  · simp only [hm1, ite_false]
    rw [runR_zero_skip H (.push true (.cell kv)) _ _ rfl,
        runR_zero_skip H (.dup 0) _ _ rfl]
    have hex1 : (ROp.push true (.cell kv)).exec H { s with stack := ⟨.cell kv, false, none⟩ :: s.stack } =
        some ({ s with stack := ⟨.cell kv, true, none⟩ :: ⟨.cell kv, false, none⟩ :: s.stack }, 0) := by
      simp [ROp.exec, ROp.stackReq, VmState.push]
    have hex2 : (ROp.dup 0).exec H { s with stack := ⟨.cell kv, true, none⟩ :: s.stack } =
        some ({ s with stack := ⟨.cell kv, true, none⟩ :: ⟨.cell kv, true, none⟩ :: s.stack }, 0) := by
      simp [ROp.exec, ROp.stackReq, VmState.push]
    have hlen2a : ({ s with stack := ⟨.cell kv, true, none⟩ :: ⟨.cell kv, false, none⟩ :: s.stack } : VmState).stack.length =
        s.stack.length + 2 := by simp
    have hlen2b : ({ s with stack := ⟨.cell kv, true, none⟩ :: ⟨.cell kv, true, none⟩ :: s.stack } : VmState).stack.length =
        s.stack.length + 2 := by simp
    rw [hex1, hex2]
    simp only [Option.bind_some, hlen2a, hlen2b]
    by_cases hm2 : maxStackHeight < s.stack.length + 2
    · simp only [hm2, ite_true]
    · simp only [hm2, ite_false]
      rw [runR_zero_skip H (.ins c (m + 1)) rrest _ rfl,
          runR_zero_skip H (.ins c (m + 1)) rrest _ rfl]
      have hsame :
          (ROp.ins c (m + 1)).exec H { s with stack := ⟨.cell kv, true, none⟩ :: ⟨.cell kv, false, none⟩ :: s.stack } =
          (ROp.ins c (m + 1)).exec H { s with stack := ⟨.cell kv, true, none⟩ :: ⟨.cell kv, true, none⟩ :: s.stack } := by
        simp only [ROp.exec, ROp.stackReq, VmState.pop, List.length_cons, Option.bind_eq_bind]
        by_cases hl : s.stack.length + 1 + 1 < 2 * (m + 1) + 1
        · simp [hl]
        · simp only [hl, ite_false, insLoop, Option.bind_some, VmState.pop, SV.asCell, Cache.contains, CKey.push]
          rfl
      rw [hsame]

/-! ## Rule B: `swap 0; swap 0; rest` → `rest` (when depth ≥ 2) -/

private theorem ruleB_runR (H : Hooks) (rrest : List ROp) (s : VmState)
    (hd : 2 ≤ s.stack.length) (hm : s.stack.length ≤ maxStackHeight) :
    runR H (.swap 0 :: .swap 0 :: rrest) s = runR H rrest s := by
  rcases hs : s.stack with _ | ⟨a, _ | ⟨b, xs⟩⟩
  · simp [hs] at hd
  · simp [hs] at hd
  · have hm' : ¬ (maxStackHeight < xs.length + 2) := by simp [hs] at hm; omega
    have hex1 : (ROp.swap 0).exec H s = some ({ s with stack := b :: a :: xs }, 0) := by
      simp [ROp.exec, ROp.stackReq, hs]
    have hex2 : (ROp.swap 0).exec H { s with stack := b :: a :: xs } = some (s, 0) := by
      cases s; simp only at hs; subst hs; simp [ROp.exec, ROp.stackReq]
    rw [runR_zero_skip H (.swap 0) _ s rfl, hex1]
    simp only [Option.bind_some, List.length_cons]
    have hml : ¬ (maxStackHeight < xs.length + 1 + 1) := by omega
    simp only [hml, ite_false]
    rw [runR_zero_skip H (.swap 0) _ _ rfl, hex2]
    simp only [Option.bind_some, hs, List.length_cons, hml, ite_false]

/-! ## Rule C: `topCellEq`, child updates, and `ruleCTailSafe` -/

private def topCellEq (kv vv : AV) : SV → Prop
  | .array es => ∃ i, kv.toU8 = some i ∧ ∃ h : i < es.length, es[i] = .cell vv
  | .map m => assocGet kv m = some (.cell vv)
  | .bmt h leaves => ∃ i hash, kv.toU64 = some i ∧ ¬(h < 64 ∧ 2 ^ h ≤ i) ∧
      vv.toHash = some hash ∧ assocGet i leaves = some hash
  | _ => False

private theorem topCellEq_disjoint {kv kv' vv : AV} (hd : disjointKey kv' kv = true) :
    ∀ {sv sv' : SV} {k2 : SV},
      topCellEq kv vv sv →
      (match sv with
       | .array es => ∃ i', kv'.toU8 = some i' ∧ i' < es.length ∧ sv' = .array (es.set i' k2)
       | .map m => sv' = .map (assocSet kv' k2 m)
       | .bmt h leaves => ∃ i' hash', kv'.toU64 = some i' ∧ ¬(h < 64 ∧ 2 ^ h ≤ i') ∧
           k2.asCell.bind (·.toHash) = some hash' ∧ sv' = .bmt h (assocSet i' hash' leaves)
       | _ => False) →
      topCellEq kv vv sv' := by
  intro sv sv' k2 htop hstep
  simp only [disjointKey, Bool.and_eq_true, bne_iff_ne, ne_eq] at hd
  obtain ⟨⟨hne, hu8⟩, hu64⟩ := hd
  cases sv with
  | null | cell _ => cases htop
  | array es =>
      obtain ⟨i, hi, hil, heq⟩ := htop
      obtain ⟨i', hi', hi'l, rfl⟩ := hstep
      have hne8 : i' ≠ i := by
        simp only [hi', hi] at hu8
        exact bne_iff_ne.mp hu8
      refine ⟨i, hi, by simpa using hil, ?_⟩
      simpa [List.getElem_set_ne hne8] using heq
  | map m =>
      obtain rfl := hstep
      exact (assocSet_get_ne hne k2 m).trans htop
  | bmt h leaves =>
      obtain ⟨i, hash, hi, hbd, hhash, hget⟩ := htop
      obtain ⟨i', hash', hi', _, _, rfl⟩ := hstep
      have hne64 : i' ≠ i := by
        simp only [hi', hi] at hu64
        exact bne_iff_ne.mp hu64
      exact ⟨i, hash, hi, hbd, hhash, (assocSet_get_ne hne64 hash' leaves).trans hget⟩

private theorem cache_keyFor_lt (c : Cache) (t : CTree) {n : Nat} {p : List AV}
    (h : (c.keyFor t).2 = some (n, p)) : n < (c.keyFor t).1.length := by
  cases t <;> simp only [Cache.keyFor] at h ⊢
  · simp at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; simp

private theorem ruleC_step_exec (H : Hooks) (kv vv : AV) (e : Entry) (st : List Entry)
    (c : Cache) (rds : List AV) (hok : CacheKeysOk ⟨e :: st, c, rds⟩)
    (hm : st.length + 3 ≤ maxStackHeight) :
    let s : VmState := ⟨e :: st, c, rds⟩
    match runR H [.push false (.cell kv), .push true (.cell vv), .ins false 1] s with
    | none => ¬ topCellEq kv vv e.val
    | some s' =>
        ∃ e', s'.stack = e' :: st ∧ s'.reads = rds ∧ CacheKeysOk s' ∧
          e'.strong = e.strong ∧
          topCellEq kv vv e'.val ∧
          (topCellEq kv vv e.val → e'.val = e.val) ∧
          (∀ k2 v2, disjointKey kv k2 = true → topCellEq k2 v2 e.val → topCellEq k2 v2 e'.val) := by
  intro s
  have hm1 : ¬ (st.length + 1 + 1 > maxStackHeight) := by omega
  have hm2 : ¬ (st.length + 1 + 1 + 1 > maxStackHeight) := by omega
  have hm3 : ¬ (st.length + 1 > maxStackHeight) := by omega
  have hst3 : ¬ (st.length + 1 + 1 + 1 < 3) := by omega
  dsimp only [s]
  rw [runR_zero_skip H _ _ _ rfl]
  simp only [ROp.exec, ROp.stackReq, VmState.push, List.length_cons, Nat.not_lt_zero,
    ite_false, Option.pure_def, Option.bind_some, hm1]
  rw [runR_zero_skip H _ _ _ rfl]
  simp only [ROp.exec, ROp.stackReq, VmState.push, List.length_cons, Nat.not_lt_zero, ite_false,
    Option.pure_def, Option.bind_some, hm2]
  rw [runR_zero_skip H _ _ _ rfl]
  simp only [ROp.exec, ROp.stackReq, List.length_cons, hst3, ite_false, VmState.pop, insLoop,
    SV.asCell, Bool.false_and, Bool.false_eq_true, Option.bind_some, Option.bind_eq_bind]
  cases hev : e.val with
  | null | cell _ =>
      simp [topCellEq, Option.bind_none]
  | array es =>
      cases hk : kv.toU8 with
      | none => simp [topCellEq, hk]
      | some i =>
          by_cases hil : i < es.length
          · simp only [hil, ite_true, Option.pure_def, Option.bind_some, List.length_cons,
              hm3, ite_false, runR, Bool.true_and]
            refine ⟨_, rfl, by simp, ?_, by simp, ?_, ?_, ?_⟩
            · intro u hu n p hm'
              rcases List.mem_cons.mp hu with rfl | hu
              · exact cache_keyFor_lt c _ hm'
              · exact Nat.lt_of_lt_of_le (hok u (List.mem_cons_of_mem _ hu) n p hm')
                  (Cache.keyFor_le c _).2.2
            · exact ⟨i, hk, by simpa using hil, by simp⟩
            · intro ⟨i0, hk0, h0l, h0eq⟩
              simp [hk] at hk0; subst hk0
              dsimp only; congr 1
              rw [← h0eq]
              exact List.set_getElem_self hil
            · intro k2 v2 hdj h2
              exact topCellEq_disjoint hdj h2 ⟨i, hk, hil, rfl⟩
          · simp [hil, topCellEq, hk]
  | map m =>
      simp only [Option.pure_def, Option.bind_some, List.length_cons, hm3,
        ite_false, runR, Bool.true_and]
      refine ⟨_, rfl, by simp, ?_, by simp, ?_, ?_, ?_⟩
      · intro u hu n p hm'
        rcases List.mem_cons.mp hu with rfl | hu
        · exact cache_keyFor_lt c _ hm'
        · exact Nat.lt_of_lt_of_le (hok u (List.mem_cons_of_mem _ hu) n p hm')
            (Cache.keyFor_le c _).2.2
      · exact assocSet_get_same kv (.cell vv) m
      · intro htop; dsimp only; congr 1; exact assocSet_of_assocGet htop
      · intro k2 v2 hdj h2
        exact topCellEq_disjoint hdj h2 rfl
  | bmt h leaves =>
      cases hk : kv.toU64 with
      | none => simp [topCellEq, hk]
      | some i =>
          by_cases hbd : h < 64 ∧ 2 ^ h ≤ i
          · simp [hbd, topCellEq, hk]; intro hlt; omega
          · cases hh : vv.toHash with
            | none => simp [hh, topCellEq, hk]
            | some hash =>
                simp only [hbd, ite_false, Option.pure_def, Option.bind_some, List.length_cons,
                  hm3, runR, Bool.true_and]
                refine ⟨_, rfl, by simp, ?_, by simp, ?_, ?_, ?_⟩
                · intro u hu n p hm'
                  rcases List.mem_cons.mp hu with rfl | hu
                  · exact cache_keyFor_lt c _ hm'
                  · exact Nat.lt_of_lt_of_le (hok u (List.mem_cons_of_mem _ hu) n p hm')
                      (Cache.keyFor_le c _).2.2
                · exact ⟨i, hash, hk, hbd, hh, assocSet_get_same i hash leaves⟩
                · intro ⟨i0, hash0, hk0, _, hh0, hget0⟩
                  simp [hk] at hk0; subst hk0
                  simp [hh] at hh0; subst hh0
                  dsimp only; congr 1; exact assocSet_of_assocGet hget0
                · intro k2 v2 hdj h2
                  have hk2 : (SV.cell vv).asCell.bind (·.toHash) = some hash := hh
                  exact topCellEq_disjoint hdj h2 ⟨i, hash, hk, hbd, hk2, rfl⟩

private inductive SimpleChildR
  | addi (imm : Nat)
  | subi (imm : Nat)
  | cellIns (mk mv : AV)

private def SimpleChildR.ops : SimpleChildR → List ROp
  | .addi imm => [.addi imm]
  | .subi imm => [.subi imm]
  | .cellIns mk mv => [.push false (.cell mk), .push true (.cell mv), .ins false 1]

private theorem cache_keyFor_contains {c : Cache} {t : CTree} {ck : CKey}
    (h : c.contains ck = true) : (c.keyFor t).1.contains ck = true :=
  (Cache.keyFor_le c t).2.1 ck h

private theorem exec_simpleChildR (H : Hooks) (b : SimpleChildR) (ck₁ ck₂ : CKey)
    (child₁ child₂ : Entry) (keyE : Entry) (cont₁ cont₂ : Entry) (st₁ st₂ : List Entry)
    (c₁ c₂ : Cache) (rds : List AV)
    (hval : child₁.val = child₂.val)
    (hstr : child₁.strong = child₂.strong)
    (hstlen : st₁.length = st₂.length)
    (hck : c₁.contains ck₁ = true) (hc₂ : c₂.contains ck₂ = true)
    (hm3 : st₂.length + 3 ≤ maxStackHeight) :
    match runR H b.ops ⟨child₁ :: keyE :: cont₁ :: st₁, c₁, rds⟩,
          runR H b.ops ⟨child₂ :: keyE :: cont₂ :: st₂, c₂, rds⟩ with
    | none, none => True
    | some ⟨child₁' :: keyE₁' :: cont₁' :: st₁', c₁', rds₁'⟩,
      some ⟨child₂' :: keyE₂' :: cont₂' :: st₂', c₂', rds₂'⟩ =>
        child₁'.val = child₂'.val ∧ child₁'.strong = child₂'.strong ∧
        keyE₁' = keyE ∧ cont₁' = cont₁ ∧ st₁' = st₁ ∧ rds₁' = rds ∧
        keyE₂' = keyE ∧ cont₂' = cont₂ ∧ st₂' = st₂ ∧ rds₂' = rds ∧
        c₁'.contains ck₁ = true ∧ c₂'.contains ck₂ = true ∧
        (∀ n p, child₁'.key = some (n, p) → n < c₁'.length) ∧
        (∀ n p, child₂'.key = some (n, p) → n < c₂'.length) ∧
        (CacheKeysOk ⟨child₁ :: keyE :: cont₁ :: st₁, c₁, rds⟩ →
          CacheKeysOk ⟨child₁' :: keyE₁' :: cont₁' :: st₁', c₁', rds₁'⟩) ∧
        (CacheKeysOk ⟨child₂ :: keyE :: cont₂ :: st₂, c₂, rds⟩ →
          CacheKeysOk ⟨child₂' :: keyE₂' :: cont₂' :: st₂', c₂', rds₂'⟩)
    | _, _ => False := by
  cases b with
  | addi imm =>
      have h1a : ¬ (st₁.length + 1 + 1 + 1 < 1) := by omega
      have h1b : ¬ (st₂.length + 1 + 1 + 1 < 1) := by omega
      have h3a : ¬ (st₁.length + 1 + 1 + 1 > maxStackHeight) := by omega
      have h3b : ¬ (st₂.length + 1 + 1 + 1 > maxStackHeight) := by omega
      rw [SimpleChildR.ops, runR_zero_skip H _ _ _ rfl, runR_zero_skip H _ _ _ rfl]
      simp only [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop,
        VmState.pushNew, VmState.push, List.length_cons, Option.bind_eq_bind, h1a, h1b, ite_false,
        Option.bind_some, hval]
      cases hcell : child₂.val.asCell with
      | none => simp
      | some av =>
          cases hu : av.toU64 with
          | none => simp [hu]
          | some x =>
              by_cases hlt : x + imm < 2 ^ 64
              · simp only [hu, hlt, ite_true, Option.pure_def, Option.bind_some, List.length_cons,
                  h3a, h3b, ite_false, runR]
                exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                  hck, hc₂, fun _ _ h => by simp at h, fun _ _ h => by simp at h,
                  fun hok u hu n p hn => by
                    rcases List.mem_cons.mp hu with rfl | hu
                    · simp at hn
                    · exact hok u (List.mem_cons_of_mem _ hu) n p hn,
                  fun hok u hu n p hn => by
                    rcases List.mem_cons.mp hu with rfl | hu
                    · simp at hn
                    · exact hok u (List.mem_cons_of_mem _ hu) n p hn⟩
              · simp [hu, hlt]
  | subi imm =>
      have h1a : ¬ (st₁.length + 1 + 1 + 1 < 1) := by omega
      have h1b : ¬ (st₂.length + 1 + 1 + 1 < 1) := by omega
      have h3a : ¬ (st₁.length + 1 + 1 + 1 > maxStackHeight) := by omega
      have h3b : ¬ (st₂.length + 1 + 1 + 1 > maxStackHeight) := by omega
      rw [SimpleChildR.ops, runR_zero_skip H _ _ _ rfl, runR_zero_skip H _ _ _ rfl]
      simp only [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop,
        VmState.pushNew, VmState.push, List.length_cons, Option.bind_eq_bind, h1a, h1b, ite_false,
        Option.bind_some, hval]
      cases hcell : child₂.val.asCell with
      | none => simp
      | some av =>
          cases hu : av.toU64 with
          | none => simp [hu]
          | some x =>
              by_cases hle : imm ≤ x
              · simp only [hu, hle, ite_true, Option.pure_def, Option.bind_some, List.length_cons,
                  h3a, h3b, ite_false, runR]
                exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                  hck, hc₂, fun _ _ h => by simp at h, fun _ _ h => by simp at h,
                  fun hok u hu n p hn => by
                    rcases List.mem_cons.mp hu with rfl | hu
                    · simp at hn
                    · exact hok u (List.mem_cons_of_mem _ hu) n p hn,
                  fun hok u hu n p hn => by
                    rcases List.mem_cons.mp hu with rfl | hu
                    · simp at hn
                    · exact hok u (List.mem_cons_of_mem _ hu) n p hn⟩
              · simp [hu, hle]
  | cellIns mk mv =>
      have h0a : ¬ (st₁.length + 1 + 1 + 1 + 1 + 1 < 3) := by omega
      have h0b : ¬ (st₂.length + 1 + 1 + 1 + 1 + 1 < 3) := by omega
      have h3a : ¬ (st₁.length + 1 + 1 + 1 > maxStackHeight) := by omega
      have h3b : ¬ (st₂.length + 1 + 1 + 1 > maxStackHeight) := by omega
      rw [SimpleChildR.ops, runR_zero_skip H _ _ _ rfl, runR_zero_skip H _ _ _ rfl]
      simp only [ROp.exec, ROp.stackReq, VmState.push, List.length_cons, Nat.not_lt_zero, ite_false,
        Option.pure_def, Option.bind_some, hstlen]
      by_cases hm4 : st₂.length + 1 + 1 + 1 + 1 > maxStackHeight
      · simp [hm4]
      · simp only [hm4, ite_false]
        rw [runR_zero_skip H _ _ _ rfl, runR_zero_skip H _ _ _ rfl]
        simp only [ROp.exec, ROp.stackReq, VmState.push, List.length_cons, Nat.not_lt_zero, ite_false,
          Option.pure_def, Option.bind_some, hstlen]
        by_cases hm5 : st₂.length + 1 + 1 + 1 + 1 + 1 > maxStackHeight
        · simp [hm5]
        · simp only [hm5, ite_false]
          rw [runR_zero_skip H _ _ _ rfl, runR_zero_skip H _ _ _ rfl]
          simp only [ROp.exec, ROp.stackReq, List.length_cons, h0a, h0b, ite_false, VmState.pop, insLoop,
            SV.asCell, Bool.false_and, Bool.false_eq_true, Option.bind_eq_bind, Option.bind_some, hval]
          cases hcv : child₂.val with
          | null | cell _ => simp [Option.bind_none]
          | array es =>
              cases hi : mk.toU8 with
              | none => simp [Option.bind_none]
              | some i =>
                  by_cases hil : i < es.length
                  · simp only [hil, ite_true, Option.pure_def, Option.bind_some, List.length_cons,
                      h3a, h3b, ite_false, runR, Bool.true_and, hstr]
                    exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                      cache_keyFor_contains hck, cache_keyFor_contains hc₂,
                      fun _ _ hm' => cache_keyFor_lt c₁ _ hm',
                      fun _ _ hm' => cache_keyFor_lt c₂ _ hm',
                      fun hok u hu n p hn => by
                        rcases List.mem_cons.mp hu with rfl | hu
                        · exact cache_keyFor_lt c₁ _ hn
                        · exact Nat.lt_of_lt_of_le (hok u (List.mem_cons_of_mem _ hu) n p hn) (Cache.keyFor_le _ _).2.2,
                      fun hok u hu n p hn => by
                        rcases List.mem_cons.mp hu with rfl | hu
                        · exact cache_keyFor_lt c₂ _ hn
                        · exact Nat.lt_of_lt_of_le (hok u (List.mem_cons_of_mem _ hu) n p hn) (Cache.keyFor_le _ _).2.2⟩
                  · simp [hil, Option.bind_none]
          | map m =>
              simp only [Option.pure_def, Option.bind_some, List.length_cons, h3a, h3b, ite_false,
                runR, Bool.true_and, hstr]
              exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                cache_keyFor_contains hck, cache_keyFor_contains hc₂,
                fun _ _ hm' => cache_keyFor_lt c₁ _ hm',
                fun _ _ hm' => cache_keyFor_lt c₂ _ hm',
                fun hok u hu n p hn => by
                  rcases List.mem_cons.mp hu with rfl | hu
                  · exact cache_keyFor_lt c₁ _ hn
                  · exact Nat.lt_of_lt_of_le (hok u (List.mem_cons_of_mem _ hu) n p hn) (Cache.keyFor_le _ _).2.2,
                fun hok u hu n p hn => by
                  rcases List.mem_cons.mp hu with rfl | hu
                  · exact cache_keyFor_lt c₂ _ hn
                  · exact Nat.lt_of_lt_of_le (hok u (List.mem_cons_of_mem _ hu) n p hn) (Cache.keyFor_le _ _).2.2⟩
          | bmt h leaves =>
              cases hi : mk.toU64 with
              | none => simp [Option.bind_none]
              | some i =>
                  by_cases hbd : h < 64 ∧ 2 ^ h ≤ i
                  · simp [hbd, Option.bind_none]
                  · cases hh : mv.toHash with
                    | none => simp [Option.bind_none]
                    | some hash =>
                        simp only [hbd, ite_false, Option.pure_def, Option.bind_some, List.length_cons,
                          h3a, h3b, runR, Bool.true_and, hstr]
                        exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                          cache_keyFor_contains hck, cache_keyFor_contains hc₂,
                          fun _ _ hm' => cache_keyFor_lt c₁ _ hm',
                          fun _ _ hm' => cache_keyFor_lt c₂ _ hm',
                          fun hok u hu n p hn => by
                            rcases List.mem_cons.mp hu with rfl | hu
                            · exact cache_keyFor_lt c₁ _ hn
                            · exact Nat.lt_of_lt_of_le (hok u (List.mem_cons_of_mem _ hu) n p hn) (Cache.keyFor_le _ _).2.2,
                          fun hok u hu n p hn => by
                            rcases List.mem_cons.mp hu with rfl | hu
                            · exact cache_keyFor_lt c₂ _ hn
                            · exact Nat.lt_of_lt_of_le (hok u (List.mem_cons_of_mem _ hu) n p hn) (Cache.keyFor_le _ _).2.2⟩

private theorem jclosed_of_zero_skip : ∀ (rs : List ROp), (∀ r ∈ rs, r.skipMax = 0) → jclosed rs
  | [], _ => trivial
  | r :: rs, h => ⟨by simp [h r (List.mem_cons_self ..)], jclosed_of_zero_skip rs fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

private theorem idxOne_match (c : Cache) (e : Entry) (kv : AV) :
    idxOne c e kv false =
      (match e.val with
       | .array es => kv.toU8.bind fun i => es[i]?
       | .map m => some ((assocGet kv m).getD .null)
       | .bmt h leaves => kv.toU64.bind fun i =>
           if h < 64 ∧ 2 ^ h ≤ i then none
           else some (match assocGet i leaves with | some hash => .cell (AV.ofHash hash) | none => .null)
       | _ => none).bind fun res =>
         some ((c.visit (e.key.push kv)).1, ({ val := res, strong := e.strong, key := e.key.push kv } : Entry)) := by
  cases h : e.val with
  | null | cell _ => simp [idxOne, h]
  | array es =>
      simp only [idxOne, h, Option.bind_eq_bind]
      cases kv.toU8 <;> simp [Option.pure_def]
  | map m => simp [idxOne, h]
  | bmt h0 leaves =>
      simp only [idxOne, h, Option.bind_eq_bind]
      cases kv.toU64 with
      | none => simp
      | some i =>
          by_cases hbd : h0 < 64 ∧ 2 ^ h0 ≤ i <;> simp [hbd]
          cases assocGet i leaves <;> rfl

private theorem exec_childBlock_er (H : Hooks) (kv' : AV) (b : SimpleChildR) (s₁ s₂ : VmState)
    (hok₁ : CacheKeysOk s₁) (hok₂ : CacheKeysOk s₂)
    (her : s₁.er [] = s₂.er []) :
    let rops := [.idx false true [.value kv']] ++ b.ops ++ [.ins true 1]
    match runR H rops s₁, runR H rops s₂ with
    | none, none => True
    | some s₁', some s₂' => s₁'.er [] = s₂'.er [] ∧ CacheKeysOk s₁' ∧ CacheKeysOk s₂' ∧
        s₁'.stack.length = s₁.stack.length ∧
        (∀ e₁ st, s₁.stack = e₁ :: st →
          ∃ e₁', s₁'.stack = e₁' :: st ∧
            ∀ k0 v0, disjointKey kv' k0 = true → topCellEq k0 v0 e₁.val → topCellEq k0 v0 e₁'.val)
    | _, _ => False := by
  intro rops
  have hj : jclosed ([.idx false true [.value kv']] ++ b.ops) := by
    apply jclosed_of_zero_skip
    intro r hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | hr
    · rfl
    · cases b <;> simp [SimpleChildR.ops] at hr <;> rcases hr with rfl | rfl | rfl <;> rfl
  have h1 := runR_append H [.ins true 1] _ ([.idx false true [.value kv']] ++ b.ops) (Nat.le_refl _) hj s₁
  have h2 := runR_append H [.ins true 1] _ ([.idx false true [.value kv']] ++ b.ops) (Nat.le_refl _) hj s₂
  have hrs : s₁.reads = s₂.reads := by
    have := congrArg VmState.reads her; simpa [VmState.er] using this
  have hstk : s₁.stack.map Entry.er = s₂.stack.map Entry.er := by
    have := congrArg VmState.stack her; simpa [VmState.er] using this
  rcases hs1 : s₁.stack with _ | ⟨cont₁, stk₁⟩ <;>
    rcases hs2 : s₂.stack with _ | ⟨cont₂, stk₂⟩ <;>
    simp [hs1, hs2] at hstk
  · dsimp only [rops]
    simp only [List.cons_append, List.nil_append]
    rw [runR_zero_skip H (.idx false true [.value kv']) _ s₁ rfl,
      runR_zero_skip H (.idx false true [.value kv']) _ s₂ rfl]
    simp only [ROp.exec, ROp.stackReq, hs1, hs2, List.length_nil]
    trivial
  · obtain ⟨hc, hstkeq⟩ := hstk
    have hcval : cont₁.val = cont₂.val := congrArg (·.val) hc
    have hcstr : cont₁.strong = cont₂.strong := congrArg (·.strong) hc
    have hstklen : stk₁.length = stk₂.length := by
      have := congrArg List.length hstkeq; simpa using this
    dsimp only [rops] at *
    rw [h1, h2]
    rw [runR_append H b.ops _ [.idx false true [.value kv']] (Nat.le_refl _)
        (jclosed_of_zero_skip _ (by simp [ROp.skipMax])) s₁]
    rw [runR_append H b.ops _ [.idx false true [.value kv']] (Nat.le_refl _)
        (jclosed_of_zero_skip _ (by simp [ROp.skipMax])) s₂]
    rw [runR_zero_skip H (.idx false true [.value kv']) _ s₁ rfl,
      runR_zero_skip H (.idx false true [.value kv']) _ s₂ rfl]
    simp only [ROp.exec, ROp.stackReq, List.filter, hs1, hs2, List.length_cons, List.length_nil,
      List.nil_append, show ¬ (stk₁.length + 1 < 0 + 1) by omega, show ¬ (stk₂.length + 1 < 0 + 1) by omega,
      ite_false, List.drop_zero, VmState.pop, List.foldl_cons, List.foldl_nil,
      idxWalk, SV.asCell, VmState.push, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    have hcont1_ok : ∀ n p, cont₁.key = some (n, p) → n < s₁.cache.length :=
      fun n p hn => hok₁ cont₁ (by simp [hs1]) n p hn
    have hcont2_ok : ∀ n p, cont₂.key = some (n, p) → n < s₂.cache.length :=
      fun n p hn => hok₂ cont₂ (by simp [hs2]) n p hn
    simp only [idxOne_match, hcval]
    cases hres : (match cont₂.val with
      | .array es => kv'.toU8.bind fun i => es[i]?
      | .map m => some ((assocGet kv' m).getD .null)
      | .bmt h leaves => kv'.toU64.bind fun i =>
          if h < 64 ∧ 2 ^ h ≤ i then none
          else some (match assocGet i leaves with | some hash => .cell (AV.ofHash hash) | none => .null)
      | _ => none) with
    | none => simp
    | some childVal =>
        simp only [Option.bind_some, List.length_cons, hstklen]
        by_cases hmx : maxStackHeight < stk₂.length + 1 + 1 + 1
        · have hmx1 : maxStackHeight < stk₁.length + 1 + 1 + 1 := by omega
          simp [hmx, hmx1]
        · have hmx1 : ¬ (maxStackHeight < stk₁.length + 1 + 1 + 1) := by omega
          simp [hmx, hmx1]
          have hmx3 : stk₂.length + 3 ≤ maxStackHeight := by omega
          have hck1 : (s₁.cache.visit (cont₁.key.push kv')).1.contains (cont₁.key.push kv') = true :=
            cache_visit_contains_of_ok s₁.cache _ fun n p hp => by
              cases hk : cont₁.key with
              | none => simp [hk, CKey.push] at hp
              | some np =>
                  obtain ⟨n0, p0⟩ := np
                  simp [hk, CKey.push] at hp
                  exact hp.1 ▸ hcont1_ok n0 p0 hk
          have hck2 : (s₂.cache.visit (cont₂.key.push kv')).1.contains (cont₂.key.push kv') = true :=
            cache_visit_contains_of_ok s₂.cache _ fun n p hp => by
              cases hk : cont₂.key with
              | none => simp [hk, CKey.push] at hp
              | some np =>
                  obtain ⟨n0, p0⟩ := np
                  simp [hk, CKey.push] at hp
                  exact hp.1 ▸ hcont2_ok n0 p0 hk
          have hs1_mid : CacheKeysOk ⟨{ val := childVal, strong := cont₁.strong, key := cont₁.key.push kv' } ::
              { val := .cell kv', strong := false, key := none } :: cont₁ :: stk₁,
              (s₁.cache.visit (cont₁.key.push kv')).1, s₁.reads⟩ := by
            intro e he n p hn
            change n < (s₁.cache.visit (cont₁.key.push kv')).1.length
            rw [cache_visit_length]
            rcases List.mem_cons.mp he with rfl | he
            · cases hk : cont₁.key with
              | none => simp [hk, CKey.push] at hn
              | some np =>
                  obtain ⟨n0, p0⟩ := np
                  simp [hk, CKey.push] at hn
                  exact hn.1 ▸ hcont1_ok n0 p0 hk
            · rcases List.mem_cons.mp he with rfl | he
              · simp at hn
              · rcases List.mem_cons.mp he with rfl | he
                · exact hcont1_ok n p hn
                · exact hok₁ e (by simp [hs1, he]) n p hn
          have hs2_mid : CacheKeysOk ⟨{ val := childVal, strong := cont₂.strong, key := cont₂.key.push kv' } ::
              { val := .cell kv', strong := false, key := none } :: cont₂ :: stk₂,
              (s₂.cache.visit (cont₂.key.push kv')).1, s₂.reads⟩ := by
            intro e he n p hn
            change n < (s₂.cache.visit (cont₂.key.push kv')).1.length
            rw [cache_visit_length]
            rcases List.mem_cons.mp he with rfl | he
            · cases hk : cont₂.key with
              | none => simp [hk, CKey.push] at hn
              | some np =>
                  obtain ⟨n0, p0⟩ := np
                  simp [hk, CKey.push] at hn
                  exact hn.1 ▸ hcont2_ok n0 p0 hk
            · rcases List.mem_cons.mp he with rfl | he
              · simp at hn
              · rcases List.mem_cons.mp he with rfl | he
                · exact hcont2_ok n p hn
                · exact hok₂ e (by simp [hs2, he]) n p hn
          have hsc := exec_simpleChildR H b (cont₁.key.push kv') (cont₂.key.push kv')
            { val := childVal, strong := cont₁.strong, key := cont₁.key.push kv' }
            { val := childVal, strong := cont₂.strong, key := cont₂.key.push kv' }
            { val := .cell kv', strong := false, key := none } cont₁ cont₂ stk₁ stk₂
            (s₁.cache.visit (cont₁.key.push kv')).1 (s₂.cache.visit (cont₂.key.push kv')).1 s₁.reads
            rfl hcstr hstklen hck1 hck2 hmx3
          rw [hrs] at hsc
          cases hrb1 : runR H b.ops ⟨{ val := childVal, strong := cont₁.strong, key := cont₁.key.push kv' } ::
              { val := .cell kv', strong := false, key := none } :: cont₁ :: stk₁,
              (s₁.cache.visit (cont₁.key.push kv')).1, s₂.reads⟩ <;>
            cases hrb2 : runR H b.ops ⟨{ val := childVal, strong := cont₂.strong, key := cont₂.key.push kv' } ::
              { val := .cell kv', strong := false, key := none } :: cont₂ :: stk₂,
              (s₂.cache.visit (cont₂.key.push kv')).1, s₂.reads⟩
          · simp [runR, hrs, hrb1, hrb2]
          · simp [hrb1, hrb2] at hsc
          · simp [hrb1, hrb2] at hsc
          simp only [hrb1, hrb2] at hsc
          rename_i sm₁ sm₂
          rcases sm₁ with ⟨stkm₁, cm₁, rdsm₁⟩
          rcases sm₂ with ⟨stkm₂, cm₂, rdsm₂⟩
          rcases stkm₁ with _ | ⟨ch₁', _ | ⟨kE₁', _ | ⟨c₁', st₁'⟩⟩⟩ <;>
            rcases stkm₂ with _ | ⟨ch₂', _ | ⟨kE₂', _ | ⟨c₂', st₂'⟩⟩⟩ <;>
            simp at hsc
          obtain ⟨hchval, hchstr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmck1, hmck2, hck1', hck2', hokm1, hokm2⟩ := hsc
          have hok₁' := hokm1 (by simpa [hrs] using hs1_mid)
          have hok₂' := hokm2 hs2_mid
          clear hokm1 hokm2
          have hst1m : ¬ (st₁'.length + 1 + 1 + 1 < 3) := by omega
          have hst2m : ¬ (st₂'.length + 1 + 1 + 1 < 3) := by omega
          have hm1_out : ¬ (st₁'.length + 1 > maxStackHeight) := by omega
          have hm2_out : ¬ (st₂'.length + 1 > maxStackHeight) := by omega
          have hr0 : ∀ s0, runR H [] s0 = some s0 := fun _ => by unfold runR; rfl
          simp only [hr0, Option.bind_some, hrs, hrb1, hrb2]
          rw [runR_zero_skip H (.ins true 1) [] _ rfl, runR_zero_skip H (.ins true 1) [] _ rfl]
          simp only [ROp.exec, ROp.stackReq, List.length_cons, hst1m, hst2m, ite_false, VmState.pop,
            insLoop, SV.asCell, hmck1, hmck2, Bool.not_true, Bool.and_false, Bool.false_and,
            Option.bind_eq_bind, Option.bind_some, hchval, hchstr, hcval, hcstr]
          cases hcv : c₂'.val with
          | null | cell _ => simp [Option.bind_none]
          | array es =>
              cases hi : kv'.toU8 with
              | none => simp [Option.bind_none]
              | some i =>
                  by_cases hil : i < es.length
                  · simp only [hil, Bool.false_eq_true, ite_true, ite_false, Option.pure_def,
                      Option.bind_some, List.length_cons, hm1_out, hm2_out, runR]
                    refine ⟨?_, ?_, ?_, by simp [hstklen], ?_⟩
                    · simp [VmState.er, Entry.er, hstkeq]
                    · intro u hu n p hn
                      rcases List.mem_cons.mp hu with rfl | hu
                      · cases hcc : insCache _ kv' _ <;> simp [Cache.keyFor, hcc] at hn
                        obtain ⟨rfl, _⟩ := hn; simp [Cache.keyFor]
                      · exact Nat.lt_of_lt_of_le (hok₁' u (by simp [hu]) n p hn) (Cache.keyFor_le _ _).2.2
                    · intro u hu n p hn
                      rcases List.mem_cons.mp hu with rfl | hu
                      · cases hcc : insCache _ kv' _ <;> simp [Cache.keyFor, hcc] at hn
                        obtain ⟨rfl, _⟩ := hn; simp [Cache.keyFor]
                      · exact Nat.lt_of_lt_of_le (hok₂' u (by simp [hu]) n p hn) (Cache.keyFor_le _ _).2.2
                    · refine ⟨_, rfl, fun k0 v0 hdj htop => ?_⟩
                      exact topCellEq_disjoint hdj htop ⟨i, hi, hil, rfl⟩
                  · simp [hil, Option.bind_none]
          | map m =>
              simp only [Bool.false_eq_true, ite_false, Option.pure_def, Option.bind_some,
                List.length_cons, hm1_out, hm2_out, runR]
              refine ⟨?_, ?_, ?_, by simp [hstklen], ?_⟩
              · simp [VmState.er, Entry.er, hstkeq]
              · intro u hu n p hn
                rcases List.mem_cons.mp hu with rfl | hu
                · cases hcc : insCache _ kv' _ <;> simp [Cache.keyFor, hcc] at hn
                  obtain ⟨rfl, _⟩ := hn; simp [Cache.keyFor]
                · exact Nat.lt_of_lt_of_le (hok₁' u (by simp [hu]) n p hn) (Cache.keyFor_le _ _).2.2
              · intro u hu n p hn
                rcases List.mem_cons.mp hu with rfl | hu
                · cases hcc : insCache _ kv' _ <;> simp [Cache.keyFor, hcc] at hn
                  obtain ⟨rfl, _⟩ := hn; simp [Cache.keyFor]
                · exact Nat.lt_of_lt_of_le (hok₂' u (by simp [hu]) n p hn) (Cache.keyFor_le _ _).2.2
              · refine ⟨_, rfl, fun k0 v0 hdj htop => ?_⟩
                exact topCellEq_disjoint hdj htop rfl
          | bmt h leaves =>
              cases hi : kv'.toU64 with
              | none => simp [Option.bind_none]
              | some i =>
                  by_cases hbd : h < 64 ∧ 2 ^ h ≤ i
                  · simp [hbd, Option.bind_none]
                  · cases hchc : ch₂'.val with
                    | null | array _ | map _ | bmt _ _ => simp [Bool.false_eq_true, Option.bind_none]
                    | cell cval =>
                        cases hchh : cval.toHash with
                        | none => simp [hchh, Bool.false_eq_true, Option.bind_none]
                        | some hash =>
                            simp only [hbd, hchh, Bool.false_eq_true, ite_false, Option.pure_def,
                              Option.bind_some, List.length_cons, hm1_out, hm2_out, runR]
                            refine ⟨?_, ?_, ?_, by simp [hstklen], ?_⟩
                            · simp [VmState.er, Entry.er, hstkeq]
                            · intro u hu n p hn
                              rcases List.mem_cons.mp hu with rfl | hu
                              · cases hcc : insCache _ kv' _ <;> simp [Cache.keyFor, hcc] at hn
                                obtain ⟨rfl, _⟩ := hn; simp [Cache.keyFor]
                              · exact Nat.lt_of_lt_of_le (hok₁' u (by simp [hu]) n p hn) (Cache.keyFor_le _ _).2.2
                            · intro u hu n p hn
                              rcases List.mem_cons.mp hu with rfl | hu
                              · cases hcc : insCache _ kv' _ <;> simp [Cache.keyFor, hcc] at hn
                                obtain ⟨rfl, _⟩ := hn; simp [Cache.keyFor]
                              · exact Nat.lt_of_lt_of_le (hok₂' u (by simp [hu]) n p hn) (Cache.keyFor_le _ _).2.2
                            · refine ⟨_, rfl, fun k0 v0 hdj htop => ?_⟩
                              exact topCellEq_disjoint (k2 := ch₂'.val) hdj htop
                                ⟨i, hash, hi, hbd, by simp [SV.asCell, hchc, hchh], rfl⟩

private theorem blank_toR_decache_eq {p : Prims} {env : Env} {op : Op Expr} {op' : Op Fr} {r : ROp}
    (hts : LedgerBatchPath.opCacheSafe op = true) (hm : op.mapM (Expr.eval p env) = some op')
    (hr : Op.toR (Exec.blank op') = some r) :
    r.decache = r := by
  cases op with
  | idx c pp path =>
      cases c
      · simp only [Op.mapM, Option.bind_eq_bind] at hm
        obtain ⟨_, _, hm1⟩ := bind_some_elim hm
        simp only [Option.pure_def, Option.some.injEq] at hm1; subst hm1
        simp only [Exec.blank, Op.toR, Option.bind_eq_bind] at hr
        obtain ⟨_, _, hr1⟩ := bind_some_elim hr
        simp only [Option.pure_def, Option.some.injEq] at hr1; subst hr1; rfl
      · simp [LedgerBatchPath.opCacheSafe] at hts
  | ins c n =>
      cases c
      · simp [Op.mapM] at hm; subst hm
        simp [Exec.blank, Op.toR] at hr; subst hr; rfl
      · simp [LedgerBatchPath.opCacheSafe] at hts
  | rem c =>
      cases c
      · simp [Op.mapM] at hm; subst hm
        simp [Exec.blank, Op.toR] at hr; subst hr; rfl
      · simp [LedgerBatchPath.opCacheSafe] at hts
  | idxStack _ | concatCached _ | branch _ | jmp _ => simp [LedgerBatchPath.opCacheSafe] at hts
  | popeq _ _ _ =>
      obtain ⟨_, _, hm1⟩ := bind_some_elim hm
      simp only [Option.pure_def, Option.some.injEq] at hm1; subst hm1
      simp [Exec.blank, Op.toR] at hr; subst hr; rfl
  | addi _ | subi _ =>
      obtain ⟨_, _, hm1⟩ := bind_some_elim hm
      simp only [Option.pure_def, Option.some.injEq] at hm1; subst hm1
      simp only [Exec.blank, Op.toR, Option.bind_eq_bind] at hr
      obtain ⟨_, _, hr1⟩ := bind_some_elim hr
      simp only [Option.pure_def, Option.some.injEq] at hr1; subst hr1; rfl
  | push _ _ =>
      obtain ⟨_, _, hm1⟩ := bind_some_elim hm
      simp only [Option.pure_def, Option.some.injEq] at hm1; subst hm1
      simp only [Exec.blank, Op.toR, Option.bind_eq_bind] at hr
      obtain ⟨_, _, hr1⟩ := bind_some_elim hr
      simp only [Option.pure_def, Option.some.injEq] at hr1; subst hr1; rfl
  | pushState _ _ =>
      obtain ⟨_, _, hm1⟩ := bind_some_elim hm
      simp only [Option.pure_def, Option.some.injEq] at hm1; subst hm1
      simp only [Exec.blank, Op.toR, Option.bind_eq_bind] at hr
      obtain ⟨_, _, hr1⟩ := bind_some_elim hr
      simp only [Option.pure_def, Option.some.injEq] at hr1; subst hr1; rfl
  | concat _ =>
      simp [Op.mapM] at hm; subst hm
      simp [Exec.blank, Op.toR] at hr; subst hr; rfl
  | lt | eq | type | size | and | or | neg | log | root | pop
  | pushNull _ | add | sub | member | dup _ | swap _ | ckpt =>
      simp [Op.mapM] at hm; subst hm
      simp [Exec.blank, Op.toR] at hr; subst hr; rfl

private theorem simpleChild_req {p : Prims} {env : Env} (ops : List (Op Expr))
    (hs : LedgerBatchPath.isSimpleChildBody ops = true) (req : List (Op Fr)) (rops : List ROp)
    (hreq : Exec.request p env ops = some req) (hto : req.mapM Op.toR = some rops) :
    ∃ b : SimpleChildR, rops = b.ops := by
  cases ops with
  | nil => simp [LedgerBatchPath.isSimpleChildBody] at hs
  | cons op1 rest =>
      cases rest with
      | nil =>
          cases op1 with
          | addi e =>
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
          | subi e =>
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

private theorem runR_er_op_step {p : Prims} {env : Env} (H : Hooks)
    {op : Op Expr} {op' : Op Fr} {r : ROp} {s₁ s₂ : VmState}
    (hsafe : LedgerBatchPath.opCacheSafe op = true)
    (hm : op.mapM (Expr.eval p env) = some op') (hr : Op.toR (Exec.blank op') = some r)
    (hok₁ : CacheKeysOk s₁) (hok₂ : CacheKeysOk s₂) (her : s₁.er [] = s₂.er []) :
    (∀ s₁' k, r.exec H s₁ = some (s₁', k) → k = 0) ∧
    match r.exec H s₁, r.exec H s₂ with
    | none, none => True
    | some (s₁', k₁), some (s₂', k₂) =>
        k₁ = 0 ∧ k₂ = 0 ∧ s₁'.er [] = s₂'.er [] ∧ CacheKeysOk s₁' ∧ CacheKeysOk s₂'
    | _, _ => False := by
  have hdec : r.decache = r := blank_toR_decache_eq hsafe hm hr
  have hsh : r.shaped := (toR_props hr).2.1
  have hsk : r.skipMax = 0 := by
    rw [(toR_props hr).1, blank_skipN, mapM_skipN hm]
    cases op <;> simp [Op.skipN, LedgerBatchPath.opCacheSafe] at hsafe ⊢
  have hkzero : ∀ s s' k, r.exec H s = some (s', k) → k = 0 := fun s s' k hx =>
    Nat.le_zero.mp (hsk ▸ exec_skip H hx)
  refine ⟨fun s₁' k hx => hkzero s₁ s₁' k hx, ?_⟩
  have he1 := exec_er H [] s₁ r hdec hsh
  have he2 := exec_er H [] s₂ r hdec hsh
  rw [her] at he1
  cases hx1 : r.exec H s₁ with
  | none =>
      cases hx2 : r.exec H s₂ with
      | none => trivial
      | some pk2 => simp [hx1] at he1; simp [hx2, ← he1] at he2
  | some pk1 =>
      cases hx2 : r.exec H s₂ with
      | none => simp [hx1] at he1; simp [hx2, ← he1] at he2
      | some pk2 =>
          simp only [hx1, Option.map_some] at he1
          simp only [hx2, Option.map_some] at he2
          rw [← he1] at he2
          simp only [Option.some.injEq, Prod.mk.injEq] at he2
          exact ⟨hkzero s₁ pk1.1 pk1.2 hx1, hkzero s₂ pk2.1 pk2.2 hx2, he2.1.symm,
            rop_exec_cacheKeys H r s₁ pk1.1 pk1.2 hok₁ hx1, rop_exec_cacheKeys H r s₂ pk2.1 pk2.2 hok₂ hx2⟩

private theorem runR_er_child_prefix (p : Prims) (env : Env)
    {k' : Aligned Expr} {mid : List (Op Expr)} {req : List (Op Fr)} {rops : List ROp}
    (hcb : isSimpleChildBody mid = true)
    (hreq : Exec.request p env ([.idx false true [k']] ++ mid ++ [.ins true 1]) = some req)
    (hto : req.mapM Op.toR = some rops) :
    ∃ (kv' : AV) (b : SimpleChildR),
      rops = [.idx false true [.value kv']] ++ b.ops ++ [.ins true 1] := by
  rw [request_append p env ([Op.idx false true [k']] ++ mid) [Op.ins true 1]] at hreq
  obtain ⟨ra12, hra12, hrab⟩ := bind_some_elim hreq
  obtain ⟨ra3, hra3, hraEq⟩ := bind_some_elim hrab
  simp only [Option.pure_def, Option.some.injEq] at hraEq; subst hraEq
  rw [List.mapM_append] at hto
  obtain ⟨roa12, hroa12, hroab⟩ := bind_some_elim hto
  obtain ⟨roa3, hroa3, hroaEq⟩ := bind_some_elim hroab
  simp only [Option.pure_def, Option.some.injEq] at hroaEq; subst hroaEq
  rw [request_append p env [.idx false true [k']] mid] at hra12
  obtain ⟨ra1, hra1, hra12b⟩ := bind_some_elim hra12
  obtain ⟨ra2, hra2, hra12Eq⟩ := bind_some_elim hra12b
  simp only [Option.pure_def, Option.some.injEq] at hra12Eq; subst hra12Eq
  rw [List.mapM_append] at hroa12
  obtain ⟨roa1, hroa1, hroa12b⟩ := bind_some_elim hroa12
  obtain ⟨roa2, hroa2, hroa12Eq⟩ := bind_some_elim hroa12b
  simp only [Option.pure_def, Option.some.injEq] at hroa12Eq; subst hroa12Eq
  simp only [Exec.request, Option.bind_eq_bind] at hra1 hra3
  cases hkm : ([k'] : List (Aligned Expr)).mapM (Aligned.mapM (Expr.eval p env)) with
  | none => simp [Op.mapM, hkm] at hra1
  | some kfs0 =>
      have hlen0 : kfs0.length = 1 := by simpa using option_mapM_length (Aligned.mapM (Expr.eval p env)) hkm
      simp [Op.mapM, hkm] at hra1
      subst hra1
      simp only [Exec.blank, List.mapM_cons, List.mapM_nil, Op.toR, Option.bind_eq_bind,
        Option.pure_def, Option.bind_some] at hroa1
      obtain ⟨r1, hr1, hr1eq⟩ := bind_some_elim hroa1
      simp only [Option.some.injEq] at hr1eq; subst hr1eq
      obtain ⟨kfs, hkfs, hidxEq⟩ := bind_some_elim hr1
      cases hidxEq
      have hlen1 : kfs.length = 1 := (option_mapM_length AV.ofAligned hkfs).trans hlen0
      rcases kfs with _ | ⟨kv', _ | _⟩ <;> simp at hlen1
      simp [Op.mapM, Exec.blank] at hra3
      subst hra3
      simp [Op.toR] at hroa3
      subst hroa3
      obtain ⟨b, hb⟩ := simpleChild_req mid hcb ra2 roa2 hra2 hroa2
      subst hb
      exact ⟨kv', b, rfl⟩

private theorem jclosed_child_block (kv' : AV) (b : SimpleChildR) :
    jclosed ([.idx false true [.value kv']] ++ b.ops ++ [.ins true 1]) := by
  apply jclosed_of_zero_skip; intro r hr
  simp only [List.mem_append, List.mem_singleton] at hr
  rcases hr with (rfl | hr) | rfl
  · rfl
  · cases b <;> simp [SimpleChildR.ops] at hr <;> rcases hr with rfl | rfl | rfl <;> rfl
  · rfl

private theorem ruleCTailSafe_elim (ops : List (Op Expr)) :
    LedgerBatchPath.ruleCTailSafe ops = true →
    ops = [] ∨
    (∃ k' op1 tail, ops = .idx false true [k'] :: op1 :: .ins true 1 :: tail ∧
      LedgerBatchPath.isSimpleChildBody [op1] = true ∧ LedgerBatchPath.ruleCTailSafe tail = true) ∨
    (∃ k' op1 op2 op3 tail, ops = .idx false true [k'] :: op1 :: op2 :: op3 :: .ins true 1 :: tail ∧
      LedgerBatchPath.isSimpleChildBody [op1, op2, op3] = true ∧ LedgerBatchPath.ruleCTailSafe tail = true) ∨
    (∃ op rest, ops = op :: rest ∧ LedgerBatchPath.opCacheSafe op = true ∧ LedgerBatchPath.ruleCTailSafe rest = true) :=
  LedgerBatchPath.ruleCTailSafe_elim ops

private theorem runR_er_ruleC (p : Prims) (env : Env) (H : Hooks) :
    ∀ (n : Nat) (ops : List (Op Expr)) (req : List (Op Fr)) (rops : List ROp) (s₁ s₂ : VmState),
      ops.length ≤ n →
      ruleCTailSafe ops = true →
      Exec.request p env ops = some req →
      req.mapM Op.toR = some rops →
      CacheKeysOk s₁ → CacheKeysOk s₂ →
      s₁.er [] = s₂.er [] →
      (runR H rops s₁).map (·.er []) = (runR H rops s₂).map (·.er []) := by
  intro n
  induction n with
  | zero =>
      intro ops req rops s₁ s₂ hlen _ hreq hto _ _ her
      cases ops with
      | nil => simp [Exec.request] at hreq; subst hreq; simp at hto; subst hto; simp [runR, her]
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro ops req rops s₁ s₂ hlen hsafe hreq hto hok₁ hok₂ her
      have run_block : ∀ (k' : Aligned Expr) (mid tail : List (Op Expr)),
          mid.length + 2 + tail.length ≤ n + 1 →
          isSimpleChildBody mid = true →
          ruleCTailSafe tail = true →
          Exec.request p env (([.idx false true [k']] ++ mid ++ [.ins true 1]) ++ tail) = some req →
          (runR H rops s₁).map (·.er []) = (runR H rops s₂).map (·.er []) := by
        intro k' mid tail hlen' hcb hst hreq'
        rw [request_append p env _ tail] at hreq'
        obtain ⟨ra, hra, hreqb⟩ := bind_some_elim hreq'
        obtain ⟨rb, hrb, hreqEq⟩ := bind_some_elim hreqb
        simp only [Option.pure_def, Option.some.injEq] at hreqEq; subst hreqEq
        rw [List.mapM_append] at hto
        obtain ⟨roa, hroa, htob⟩ := bind_some_elim hto
        obtain ⟨rob, hrob, htoEq⟩ := bind_some_elim htob
        simp only [Option.pure_def, Option.some.injEq] at htoEq; subst htoEq
        obtain ⟨kv', b, hroaEq⟩ := runR_er_child_prefix p env hcb hra hroa
        rw [hroaEq]
        have hjblk := jclosed_child_block kv' b
        rw [runR_append H rob _ _ (Nat.le_refl _) hjblk s₁,
            runR_append H rob _ _ (Nat.le_refl _) hjblk s₂]
        have hblk := exec_childBlock_er H kv' b s₁ s₂ hok₁ hok₂ her
        cases hx1 : runR H ([.idx false true [.value kv']] ++ b.ops ++ [.ins true 1]) s₁ with
        | none =>
            cases hx2 : runR H ([.idx false true [.value kv']] ++ b.ops ++ [.ins true 1]) s₂ with
            | none => rfl
            | some _ => simp only [List.cons_append, List.nil_append] at hblk hx1 hx2; rw [hx1, hx2] at hblk; exact hblk.elim
        | some _ =>
            cases hx2 : runR H ([.idx false true [.value kv']] ++ b.ops ++ [.ins true 1]) s₂ with
            | none => simp only [List.cons_append, List.nil_append] at hblk hx1 hx2; rw [hx1, hx2] at hblk; exact hblk.elim
            | some _ =>
                simp only [List.cons_append, List.nil_append] at hblk hx1 hx2
                rw [hx1, hx2] at hblk
                exact ih tail rb rob _ _ (by omega) hst hrb hrob hblk.2.1 hblk.2.2.1 hblk.1
      rcases ruleCTailSafe_elim ops hsafe with
        rfl | ⟨k', op1, tail, rfl, hcb, hst⟩ | ⟨k', op1, op2, op3, tail, rfl, hcb, hst⟩ | ⟨op, rest, rfl, hsop, hsr⟩
      · simp [Exec.request] at hreq; subst hreq; simp at hto; subst hto; simp [runR, her]
      · exact run_block k' [op1] tail (by simp at hlen ⊢; omega) hcb hst hreq
      · exact run_block k' [op1, op2, op3] tail (by simp at hlen ⊢; omega) hcb hst hreq
      · simp only [Exec.request, Option.bind_eq_bind] at hreq
        obtain ⟨op', hm, hreqb⟩ := bind_some_elim hreq
        obtain ⟨reqRest, hreq', hreqEq⟩ := bind_some_elim hreqb
        simp only [Option.pure_def, Option.some.injEq] at hreqEq; subst hreqEq
        simp only [List.mapM_cons, Option.bind_eq_bind] at hto
        obtain ⟨r, hr, htob⟩ := bind_some_elim hto
        obtain ⟨rRest, hrr, htoEq⟩ := bind_some_elim htob
        simp only [Option.pure_def, Option.some.injEq] at htoEq; subst htoEq
        have ⟨_, hst⟩ := runR_er_op_step H hsop hm hr hok₁ hok₂ her
        rw [runR_cons, runR_cons]
        cases hx1 : r.exec H s₁ with
        | none =>
            cases hx2 : r.exec H s₂ with
            | none => rfl
            | some _ => simp [hx1, hx2] at hst
        | some pk1 =>
            cases hx2 : r.exec H s₂ with
            | none => simp [hx1, hx2] at hst
            | some pk2 =>
                simp only [hx1, hx2] at hst
                obtain ⟨hk1, hk2, her', hok₁', hok₂'⟩ := hst
                simp only [Option.bind_some]
                rw [hk1, hk2]
                have hlenEq : pk1.1.stack.length = pk2.1.stack.length := by
                  have := congrArg (fun x => x.stack.length) her'
                  simpa [VmState.er] using this
                simp only [Nat.not_lt_zero, ite_false, hlenEq]
                by_cases hmx : pk2.1.stack.length > maxStackHeight
                · simp [hmx]
                · simp only [hmx, ite_false]
                  exact ih rest reqRest rRest pk1.1 pk2.1 (by simp at hlen; omega) hsr hreq' hrr hok₁' hok₂' her'

/-! ## `peepOps` preservation invariants -/

private theorem isSimpleChildBody_noJumps : ∀ ops : List (Op Expr),
    isSimpleChildBody ops = true → LedgerBatchPath.noJumps ops = true := by
  intro ops h
  dsimp only [isSimpleChildBody] at h
  unfold LedgerBatchPath.isSimpleChildBody at h
  split at h <;> simp_all [LedgerBatchPath.noJumps]

private theorem request_swap0_swap0 (p : Prims) (env : Env) :
    Exec.request p env [.swap 0, .swap 0] = some [.swap 0, .swap 0] ∧
    (Exec.request p env [.swap 0, .swap 0]).bind (List.mapM Op.toR) = some [.swap 0, .swap 0] ∧
    (ledgerGroups p env true [.swap 0, .swap 0]).isSome = true ∧
    (ledgerGroups p env false [.swap 0, .swap 0]).isSome = true := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [ledgerGroups, Op.encode, Expr.evalList, Expr.eval]

private theorem ruleA_prefix_props (p : Prims) (env : Env) (k : Aligned Expr) (c : Bool) (n : Nat) :
    (Exec.request p env [.push true k, .dup 0, .ins c n]).isSome =
      (Exec.request p env [.push false k, .push true k, .ins c n]).isSome ∧
    ((Exec.request p env [.push true k, .dup 0, .ins c n]).bind (List.mapM Op.toR)).isSome =
      ((Exec.request p env [.push false k, .push true k, .ins c n]).bind (List.mapM Op.toR)).isSome ∧
    (∀ act, (ledgerGroups p env act [.push true k, .dup 0, .ins c n]).isSome =
      (ledgerGroups p env act [.push false k, .push true k, .ins c n]).isSome) ∧
    (∀ rP rO, Exec.request p env [.push true k, .dup 0, .ins c n] = some rP →
      Exec.request p env [.push false k, .push true k, .ins c n] = some rO →
      popeqAligns rP = popeqAligns rO) ∧
    ((Exec.request p env [.push true k, .dup 0, .ins c n]).bind (List.mapM Op.toR) =
      (Exec.request p env [.push false k, .push true k, .ins c n]).bind (List.mapM Op.toR) ∨
      ∃ kv : AV,
        (Exec.request p env [.push true k, .dup 0, .ins c n]).bind (List.mapM Op.toR) =
          some [.push true (.cell kv), .dup 0, .ins c n] ∧
        (Exec.request p env [.push false k, .push true k, .ins c n]).bind (List.mapM Op.toR) =
          some [.push false (.cell kv), .push true (.cell kv), .ins c n]) := by
  have henc : (Expr.evalList p env ((Op.push true k).encode Expr.const)).isSome =
      (Expr.evalList p env ((Op.push false k).encode Expr.const)).isSome := by
    simp [Op.encode, Expr.evalList, Expr.eval]
    cases Expr.evalList p env (k.encode Expr.const) <;> simp
  simp only [Exec.request, Op.mapM, Option.bind_eq_bind, Exec.blank]
  cases hkm : k.mapM (Expr.eval p env) with
  | none =>
      refine ⟨rfl, rfl, fun _ => ?_, fun _ _ h _ => by simp at h, Or.inl rfl⟩
      simp [ledgerGroups, Op.encode, Expr.evalList, Expr.eval]
      cases Expr.evalList p env (k.encode Expr.const) <;> simp
  | some kf =>
      simp only [Option.pure_def, Option.bind_some, List.mapM_cons, List.mapM_nil, Op.toR]
      refine ⟨rfl, ?_, fun act => ?_, fun rP rO h1 h2 => ?_, ?_⟩
      · cases AV.ofAligned kf <;> simp
      · simp [ledgerGroups, Op.encode, Expr.evalList, Expr.eval]
        cases Expr.evalList p env (k.encode Expr.const) <;> simp
      · simp at h1 h2; subst h1; subst h2; rfl
      · cases hav : AV.ofAligned kf with
        | none => left; simp
        | some kv => right; refine ⟨kv, ?_, ?_⟩ <;> simp

private theorem isSome_bind_map {α β γ : Type} (o : Option α) (f : α → Option β) (g : β → γ) :
    (o.bind (Option.map g ∘ f)).isSome = (o.bind f).isSome := by
  cases o with
  | none => rfl
  | some a => simp [Function.comp, Option.isSome_map]

private theorem request_cons_drop_step (p : Prims) (env : Env) (preP preO tailP tailO : List (Op Expr))
    (hreqEq : (Exec.request p env preP).isSome = (Exec.request p env preO).isSome)
    (htorEq : ((Exec.request p env preP).bind (List.mapM Op.toR)).isSome =
      ((Exec.request p env preO).bind (List.mapM Op.toR)).isSome)
    (hlgEq : ∀ act, (ledgerGroups p env act preP).isSome = (ledgerGroups p env act preO).isSome)
    (hpqEq : ∀ rP rO, Exec.request p env preP = some rP → Exec.request p env preO = some rO →
      popeqAligns rP = popeqAligns rO)
    (ih1 : (Exec.request p env tailP).isSome = (Exec.request p env tailO).isSome)
    (ih2 : ((Exec.request p env tailP).bind (List.mapM Op.toR)).isSome =
      ((Exec.request p env tailO).bind (List.mapM Op.toR)).isSome)
    (ih3 : ∀ act, (ledgerGroups p env act tailP).isSome = (ledgerGroups p env act tailO).isSome)
    (ih4 : ∀ rP rO, Exec.request p env tailP = some rP → Exec.request p env tailO = some rO →
      popeqAligns rP = popeqAligns rO) :
    (Exec.request p env (preP ++ tailP)).isSome = (Exec.request p env (preO ++ tailO)).isSome ∧
    ((Exec.request p env (preP ++ tailP)).bind (List.mapM Op.toR)).isSome =
      ((Exec.request p env (preO ++ tailO)).bind (List.mapM Op.toR)).isSome ∧
    (∀ act, (ledgerGroups p env act (preP ++ tailP)).isSome = (ledgerGroups p env act (preO ++ tailO)).isSome) ∧
    (∀ rP rO, Exec.request p env (preP ++ tailP) = some rP → Exec.request p env (preO ++ tailO) = some rO →
      popeqAligns rP = popeqAligns rO) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [request_append, request_append]
    cases hp : Exec.request p env preP <;> cases ho : Exec.request p env preO <;> simp_all
    cases ht : Exec.request p env tailP <;> cases hto : Exec.request p env tailO <;> simp_all
  · rw [request_append_map_toR, request_append_map_toR]
    cases hp : (Exec.request p env preP).bind (List.mapM Op.toR) <;>
      cases ho : (Exec.request p env preO).bind (List.mapM Op.toR) <;> simp_all [isSome_bind_map]
  · intro act
    rw [ledgerGroups_append, ledgerGroups_append, hlgEq act, ih3 act]
  · intro rP rO hP hO
    rw [request_append] at hP hO
    obtain ⟨rp1, hrp1, hPb⟩ := bind_some_elim hP
    obtain ⟨rp2, hrp2, hPEq⟩ := bind_some_elim hPb
    simp only [Option.pure_def, Option.some.injEq] at hPEq; subst hPEq
    obtain ⟨ro1, hro1, hOb⟩ := bind_some_elim hO
    obtain ⟨ro2, hro2, hOEq⟩ := bind_some_elim hOb
    simp only [Option.pure_def, Option.some.injEq] at hOEq; subst hOEq
    rw [request_popeqAligns_append, request_popeqAligns_append, hpqEq rp1 ro1 hrp1 hro1, ih4 rp2 ro2 hrp2 hro2]

private theorem exec_childBlock_props (H : Hooks) (kv' : AV) (b : SimpleChildR) (s : VmState)
    (hok : CacheKeysOk s) :
    match runR H ([.idx false true [.value kv']] ++ b.ops ++ [.ins true 1]) s with
    | none => True
    | some s' => CacheKeysOk s' ∧ s'.stack.length = s.stack.length ∧
        (∀ e st, s.stack = e :: st → ∃ e', s'.stack = e' :: st ∧
          ∀ k0 v0, disjointKey kv' k0 = true → topCellEq k0 v0 e.val → topCellEq k0 v0 e'.val) := by
  have h := exec_childBlock_er H kv' b s s hok hok rfl
  simp only [List.cons_append, List.nil_append] at h ⊢
  cases hx : runR H (.idx false true [.value kv'] :: (b.ops ++ [.ins true 1])) s with
  | none => trivial
  | some s' =>
      simp only [hx] at h
      exact ⟨h.2.1, h.2.2.2.1, fun e st hs => let ⟨e', he', htp⟩ := h.2.2.2.2 e st hs; ⟨e', he', htp⟩⟩

theorem stepDepth_none (op : Op Expr) : stepDepth none op = none := by
  cases op <;> rfl

theorem stepDepth_some_mono {op : Op Expr} {depth : Option Nat} {d sLen : Nat}
    (hs : ∀ d0, depth = some d0 → sLen = d0)
    (hsd : stepDepth (some sLen) op = some d) :
    ∀ d', stepDepth depth op = some d' → d = d' := by
  cases depth with
  | none => rw [stepDepth_none]; intro _ h; cases h
  | some d0 =>
      have := hs d0 rfl; subst this
      rw [hsd]; intro _ h; cases h; rfl

private theorem step_single_props (p : Prims) (env : Env) (H : Hooks)
    (op : Op Expr) (depth : Option Nat) (tailP tailO : List (Op Expr)) (s : VmState)
    (hnj : LedgerBatchPath.noJumps [op] = true)
    (htorEq : ((Exec.request p env tailP).bind (List.mapM Op.toR)).isSome =
      ((Exec.request p env tailO).bind (List.mapM Op.toR)).isSome)
    (hd : ∀ d, depth = some d → s.stack.length = d)
    (ih : ∀ H' s', CacheKeysOk s' → s'.stack.length ≤ maxStackHeight →
      (∀ d', stepDepth depth op = some d' → s'.stack.length = d') →
      ((Exec.request p env tailP).bind (List.mapM Op.toR)).bind (fun rops => (runR H' rops s').map (·.er [])) =
      ((Exec.request p env tailO).bind (List.mapM Op.toR)).bind (fun rops => (runR H' rops s').map (·.er [])))
    (hsok : CacheKeysOk s) (_hm : s.stack.length ≤ maxStackHeight) :
    ((Exec.request p env (op :: tailP)).bind (List.mapM Op.toR)).bind (fun rops => (runR H rops s).map (·.er [])) =
    ((Exec.request p env (op :: tailO)).bind (List.mapM Op.toR)).bind (fun rops => (runR H rops s).map (·.er [])) := by
  have hsplit : ∀ t, op :: t = [op] ++ t := fun _ => rfl
  rw [hsplit tailP, hsplit tailO, request_append_map_toR, request_append_map_toR]
  cases hreq : (Exec.request p env [op]).bind (List.mapM Op.toR) with
  | none => rfl
  | some rhead =>
      simp only [Option.bind_some]
      have hdec : ∃ op' r', op.mapM (Expr.eval p env) = some op' ∧ Op.toR (Exec.blank op') = some r' ∧ rhead = [r'] := by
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
        rw [runR_zero_skip H r0 rP s hskip, runR_zero_skip H r0 rO s hskip]
        cases hx : r0.exec H s with
        | none => rfl
        | some pk =>
            by_cases hmx : maxStackHeight < pk.1.stack.length
            · simp [hmx]
            · simp [hmx]
              have ⟨_, hsd⟩ := stepDepth_sound H hnj hopm hr0 hx
              have hres := ih H pk.1 (rop_exec_cacheKeys H r0 s pk.1 pk.2 hsok hx)
                (Nat.le_of_not_lt hmx) (fun d' h => stepDepth_some_mono hd hsd d' h)
              rw [htP, htO] at hres
              exact hres

private theorem stepDepth_push_dup_eq (depth : Option Nat) (k v : Aligned Expr) :
    stepDepth (stepDepth (stepDepth depth (.push true k)) (.dup 0)) (.ins c n) =
      stepDepth (stepDepth (stepDepth depth (.push false k)) (.push true v)) (.ins c n) := by
  cases depth with
  | none => rfl
  | some d =>
      have ha : stepDepth (some d) (.push true k) = some (d + 1) := by
        unfold stepDepth opStackEffect; dsimp only; simp [show (0 : Int) ≤ (d : Int) + 1 by omega]
      have hb : stepDepth (some (d + 1)) (.dup 0) = some (d + 2) := by
        unfold stepDepth opStackEffect; dsimp only
        simp [show (1 : Nat) ≤ d + 1 by omega]
        exact ⟨by omega, by omega⟩
      have hc : stepDepth (some d) (.push false k) = some (d + 1) := by
        unfold stepDepth opStackEffect; dsimp only; simp [show (0 : Int) ≤ (d : Int) + 1 by omega]
      have hd : stepDepth (some (d + 1)) (.push true v) = some (d + 2) := by
        unfold stepDepth opStackEffect; dsimp only
        simp
        exact ⟨by omega, by omega⟩
      rw [ha, hb, hc, hd]

private theorem step3_props (p : Prims) (env : Env) (H : Hooks)
    (op1 op2 op3 : Op Expr) (depth : Option Nat) (tailP tailO : List (Op Expr)) (s : VmState)
    (hnj1 : LedgerBatchPath.noJumps [op1] = true)
    (hnj2 : LedgerBatchPath.noJumps [op2] = true)
    (hnj3 : LedgerBatchPath.noJumps [op3] = true)
    (htorEq : ((Exec.request p env tailP).bind (List.mapM Op.toR)).isSome =
      ((Exec.request p env tailO).bind (List.mapM Op.toR)).isSome)
    (hd : ∀ d, depth = some d → s.stack.length = d)
    (ih : ∀ H' s', CacheKeysOk s' → s'.stack.length ≤ maxStackHeight →
      (∀ d', stepDepth (stepDepth (stepDepth depth op1) op2) op3 = some d' → s'.stack.length = d') →
      ((Exec.request p env tailP).bind (List.mapM Op.toR)).bind (fun rops => (runR H' rops s').map (·.er [])) =
      ((Exec.request p env tailO).bind (List.mapM Op.toR)).bind (fun rops => (runR H' rops s').map (·.er [])))
    (hsok : CacheKeysOk s) (hm : s.stack.length ≤ maxStackHeight) :
    ((Exec.request p env (op1 :: op2 :: op3 :: tailP)).bind (List.mapM Op.toR)).bind
      (fun rops => (runR H rops s).map (·.er [])) =
    ((Exec.request p env (op1 :: op2 :: op3 :: tailO)).bind (List.mapM Op.toR)).bind
      (fun rops => (runR H rops s).map (·.er [])) := by
  have htor23 : ((Exec.request p env (op2 :: op3 :: tailP)).bind (List.mapM Op.toR)).isSome =
      ((Exec.request p env (op2 :: op3 :: tailO)).bind (List.mapM Op.toR)).isSome := by
    rw [show op2 :: op3 :: tailP = [op2, op3] ++ tailP from rfl,
        show op2 :: op3 :: tailO = [op2, op3] ++ tailO from rfl,
        request_append_map_toR, request_append_map_toR]
    cases (Exec.request p env [op2, op3]).bind (List.mapM Op.toR)
    · rfl
    · cases h1 : (Exec.request p env tailP).bind (List.mapM Op.toR) <;>
        cases h2 : (Exec.request p env tailO).bind (List.mapM Op.toR) <;> simp_all
  have htor3 : ((Exec.request p env (op3 :: tailP)).bind (List.mapM Op.toR)).isSome =
      ((Exec.request p env (op3 :: tailO)).bind (List.mapM Op.toR)).isSome := by
    rw [show op3 :: tailP = [op3] ++ tailP from rfl,
        show op3 :: tailO = [op3] ++ tailO from rfl,
        request_append_map_toR, request_append_map_toR]
    cases (Exec.request p env [op3]).bind (List.mapM Op.toR)
    · rfl
    · cases h1 : (Exec.request p env tailP).bind (List.mapM Op.toR) <;>
        cases h2 : (Exec.request p env tailO).bind (List.mapM Op.toR) <;> simp_all
  refine step_single_props p env H op1 depth _ _ s hnj1 htor23 hd ?_ hsok hm
  intro H1 s1 hok1 hm1 hd1
  refine step_single_props p env H1 op2 (stepDepth depth op1) _ _ s1 hnj2 htor3 hd1 ?_ hok1 hm1
  intro H2 s2 hok2 hm2 hd2
  exact step_single_props p env H2 op3 (stepDepth (stepDepth depth op1) op2) tailP tailO s2 hnj3 htorEq hd2 ih hok2 hm2

private theorem ruleA_fallback_spec (p : Prims) (env : Env)
    (k v : Aligned Expr) (c : Bool) (n : Nat) (fuel : Nat) (rest : List (Op Expr))
    (depth : Option Nat) (known : List (AV × AV))
    (ih1 : (Exec.request p env (peepOps (if alignedSame k v && decide (1 ≤ n) then
        stepDepth (stepDepth (stepDepth depth (.push true k)) (.dup 0)) (.ins c n)
      else stepDepth (stepDepth (stepDepth depth (.push false k)) (.push true v)) (.ins c n)) [] fuel rest)).isSome =
      (Exec.request p env rest).isSome)
    (ih2 : ((Exec.request p env (peepOps (if alignedSame k v && decide (1 ≤ n) then
        stepDepth (stepDepth (stepDepth depth (.push true k)) (.dup 0)) (.ins c n)
      else stepDepth (stepDepth (stepDepth depth (.push false k)) (.push true v)) (.ins c n)) [] fuel rest)).bind
        (List.mapM Op.toR)).isSome =
      ((Exec.request p env rest).bind (List.mapM Op.toR)).isSome)
    (ih3 : ∀ act, (ledgerGroups p env act (peepOps (if alignedSame k v && decide (1 ≤ n) then
        stepDepth (stepDepth (stepDepth depth (.push true k)) (.dup 0)) (.ins c n)
      else stepDepth (stepDepth (stepDepth depth (.push false k)) (.push true v)) (.ins c n)) [] fuel rest)).isSome =
      (ledgerGroups p env act rest).isSome)
    (ih4 : ∀ reqP reqO, Exec.request p env (peepOps (if alignedSame k v && decide (1 ≤ n) then
        stepDepth (stepDepth (stepDepth depth (.push true k)) (.dup 0)) (.ins c n)
      else stepDepth (stepDepth (stepDepth depth (.push false k)) (.push true v)) (.ins c n)) [] fuel rest) = some reqP →
      Exec.request p env rest = some reqO → popeqAligns reqP = popeqAligns reqO)
    (ih5 : ∀ H (s : VmState), CacheKeysOk s → s.stack.length ≤ maxStackHeight →
      (∀ d, (if alignedSame k v && decide (1 ≤ n) then
          stepDepth (stepDepth (stepDepth depth (.push true k)) (.dup 0)) (.ins c n)
        else stepDepth (stepDepth (stepDepth depth (.push false k)) (.push true v)) (.ins c n)) = some d →
        s.stack.length = d) →
      ((Exec.request p env (peepOps (if alignedSame k v && decide (1 ≤ n) then
          stepDepth (stepDepth (stepDepth depth (.push true k)) (.dup 0)) (.ins c n)
        else stepDepth (stepDepth (stepDepth depth (.push false k)) (.push true v)) (.ins c n)) [] fuel rest)).bind
          (List.mapM Op.toR)).bind (fun rops => (runR H rops s).map (·.er [])) =
      ((Exec.request p env rest).bind (List.mapM Op.toR)).bind (fun rops => (runR H rops s).map (·.er []))) :
    let out := if alignedSame k v && decide (1 ≤ n) then
        .push true k :: .dup 0 :: .ins c n ::
          peepOps (stepDepth (stepDepth (stepDepth depth (.push true k)) (.dup 0)) (.ins c n)) [] fuel rest
      else
        .push false k :: .push true v :: .ins c n ::
          peepOps (stepDepth (stepDepth (stepDepth depth (.push false k)) (.push true v)) (.ins c n)) [] fuel rest
    (Exec.request p env out).isSome = (Exec.request p env (.push false k :: .push true v :: .ins c n :: rest)).isSome ∧
    ((Exec.request p env out).bind (List.mapM Op.toR)).isSome =
      ((Exec.request p env (.push false k :: .push true v :: .ins c n :: rest)).bind (List.mapM Op.toR)).isSome ∧
    (∀ act, (ledgerGroups p env act out).isSome =
      (ledgerGroups p env act (.push false k :: .push true v :: .ins c n :: rest)).isSome) ∧
    (∀ reqP reqO, Exec.request p env out = some reqP →
      Exec.request p env (.push false k :: .push true v :: .ins c n :: rest) = some reqO →
      popeqAligns reqP = popeqAligns reqO) ∧
    (∀ H (s : VmState), CacheKeysOk s → s.stack.length ≤ maxStackHeight →
      (∀ d, depth = some d → s.stack.length = d) →
      (∀ kvp ∈ known, ∃ e st, s.stack = e :: st ∧ topCellEq kvp.1 kvp.2 e.val) →
      ((Exec.request p env out).bind (List.mapM Op.toR)).bind (fun rops => (runR H rops s).map (·.er [])) =
      ((Exec.request p env (.push false k :: .push true v :: .ins c n :: rest)).bind (List.mapM Op.toR)).bind
        (fun rops => (runR H rops s).map (·.er []))) := by
  by_cases hal : (alignedSame k v && decide (1 ≤ n)) = true
  · simp only [hal, ite_true] at ih1 ih2 ih3 ih4 ih5 ⊢
    obtain ⟨hsa, hn1⟩ := Bool.and_eq_true .. |>.mp hal
    obtain ⟨rfl⟩ := alignedSame_eq hsa
    have hn1' : 1 ≤ n := by simpa using hn1
    have hpa := ruleA_prefix_props p env k c n
    have h4 := request_cons_drop_step p env [.push true k, .dup 0, .ins c n]
      [.push false k, .push true k, .ins c n] _ rest hpa.1 hpa.2.1 hpa.2.2.1 hpa.2.2.2.1 ih1 ih2 ih3 ih4
    refine ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, fun H s hsok hm hd _ => ?_⟩
    have hstep3 := step3_props p env H (.push false k) (.push true k) (.ins c n) depth
      (peepOps (stepDepth (stepDepth (stepDepth depth (.push true k)) (.dup 0)) (.ins c n)) [] fuel rest)
      rest s rfl rfl rfl ih2 hd (fun H' s' hsok' hm' hd' => ih5 H' s' hsok' hm' (by
        rw [stepDepth_push_dup_eq (c := c) (n := n) depth k k]; exact hd')) hsok hm
    rw [show (Op.push true k :: Op.dup 0 :: Op.ins c n ::
          peepOps (stepDepth (stepDepth (stepDepth depth (.push true k)) (.dup 0)) (.ins c n)) [] fuel rest : List (Op Expr)) =
        [Op.push true k, Op.dup 0, Op.ins c n] ++
          peepOps (stepDepth (stepDepth (stepDepth depth (.push true k)) (.dup 0)) (.ins c n)) [] fuel rest from rfl,
      show (Op.push false k :: Op.push true k :: Op.ins c n :: rest : List (Op Expr)) =
        [Op.push false k, Op.push true k, Op.ins c n] ++ rest from rfl,
      request_append_map_toR p env [.push true k, .dup 0, .ins c n]
        (peepOps (stepDepth (stepDepth (stepDepth depth (.push true k)) (.dup 0)) (.ins c n)) [] fuel rest),
      request_append_map_toR p env [.push false k, .push true k, .ins c n] rest]
    rw [show (Op.push false k :: Op.push true k :: Op.ins c n ::
          peepOps (stepDepth (stepDepth (stepDepth depth (.push true k)) (.dup 0)) (.ins c n)) [] fuel rest : List (Op Expr)) =
        [Op.push false k, Op.push true k, Op.ins c n] ++
          peepOps (stepDepth (stepDepth (stepDepth depth (.push true k)) (.dup 0)) (.ins c n)) [] fuel rest from rfl,
      show (Op.push false k :: Op.push true k :: Op.ins c n :: rest : List (Op Expr)) =
        [Op.push false k, Op.push true k, Op.ins c n] ++ rest from rfl] at hstep3
    rw [request_append_map_toR p env [.push false k, .push true k, .ins c n]
        (peepOps (stepDepth (stepDepth (stepDepth depth (.push true k)) (.dup 0)) (.ins c n)) [] fuel rest),
      request_append_map_toR p env [.push false k, .push true k, .ins c n] rest] at hstep3
    rcases hpa.2.2.2.2 with heqR | ⟨kv, hrA, hrB⟩
    · rw [heqR]; exact hstep3
    · rw [hrA, hrB]; rw [hrB] at hstep3
      cases htP : (Exec.request p env (peepOps (stepDepth (stepDepth (stepDepth depth (.push true k)) (.dup 0)) (.ins c n)) [] fuel rest)).bind (List.mapM Op.toR)
      · rw [htP] at hstep3; simpa using hstep3
      · rename_i rP
        simp only [htP, Option.map_some, Option.bind_some, List.cons_append, List.nil_append] at hstep3 ⊢
        rw [← ruleA_runR H c n hn1' kv rP s]
        exact hstep3
  · simp only [hal, Bool.false_eq_true, ite_false] at ih1 ih2 ih3 ih4 ih5 ⊢
    have h4 := request_cons_drop_step p env [.push false k, .push true v, .ins c n]
      [.push false k, .push true v, .ins c n] _ rest rfl rfl (fun _ => rfl)
      (fun _ _ h1 h2 => by rw [h1] at h2; cases h2; rfl) ih1 ih2 ih3 ih4
    refine ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, fun H s hsok hm hd _ => ?_⟩
    exact step3_props p env H (.push false k) (.push true v) (.ins c n) depth _ rest s
      rfl rfl rfl ih2 hd ih5 hsok hm

private theorem tryChild_spec (p : Prims) (env : Env)
    (k' : Aligned Expr) (kv' : AV) (mid : List (Op Expr)) (fuel : Nat) (rest : List (Op Expr))
    (known : List (AV × AV)) (hck : constAV k' = some kv') (hcb : isSimpleChildBody mid = true)
    (ih : (Exec.request p env (peepOps (some 3) (known.filter fun p => disjointKey kv' p.1) fuel rest)).isSome =
      (Exec.request p env rest).isSome ∧
      ((Exec.request p env (peepOps (some 3) (known.filter fun p => disjointKey kv' p.1) fuel rest)).bind (List.mapM Op.toR)).isSome =
      ((Exec.request p env rest).bind (List.mapM Op.toR)).isSome ∧
      (∀ act, (ledgerGroups p env act (peepOps (some 3) (known.filter fun p => disjointKey kv' p.1) fuel rest)).isSome =
        (ledgerGroups p env act rest).isSome) ∧
      (∀ reqP reqO, Exec.request p env (peepOps (some 3) (known.filter fun p => disjointKey kv' p.1) fuel rest) = some reqP →
        Exec.request p env rest = some reqO → popeqAligns reqP = popeqAligns reqO) ∧
      (∀ H (s : VmState), CacheKeysOk s → s.stack.length ≤ maxStackHeight →
        (∀ d, some 3 = some d → s.stack.length = d) →
        (∀ kvp ∈ known.filter (fun p => disjointKey kv' p.1), ∃ e st, s.stack = e :: st ∧ topCellEq kvp.1 kvp.2 e.val) →
        ((Exec.request p env (peepOps (some 3) (known.filter fun p => disjointKey kv' p.1) fuel rest)).bind (List.mapM Op.toR)).bind
          (fun rops => (runR H rops s).map (·.er [])) =
        ((Exec.request p env rest).bind (List.mapM Op.toR)).bind
          (fun rops => (runR H rops s).map (·.er [])))) :
    let head := [.idx false true [k']] ++ mid ++ [.ins true 1]
    (Exec.request p env (head ++ peepOps (some 3) (known.filter fun p => disjointKey kv' p.1) fuel rest)).isSome =
      (Exec.request p env (head ++ rest)).isSome ∧
    ((Exec.request p env (head ++ peepOps (some 3) (known.filter fun p => disjointKey kv' p.1) fuel rest)).bind (List.mapM Op.toR)).isSome =
      ((Exec.request p env (head ++ rest)).bind (List.mapM Op.toR)).isSome ∧
    (∀ act, (ledgerGroups p env act (head ++ peepOps (some 3) (known.filter fun p => disjointKey kv' p.1) fuel rest)).isSome =
      (ledgerGroups p env act (head ++ rest)).isSome) ∧
    (∀ reqP reqO, Exec.request p env (head ++ peepOps (some 3) (known.filter fun p => disjointKey kv' p.1) fuel rest) = some reqP →
      Exec.request p env (head ++ rest) = some reqO → popeqAligns reqP = popeqAligns reqO) ∧
    (∀ H (s : VmState), CacheKeysOk s → s.stack.length ≤ maxStackHeight →
      (∀ d, some 3 = some d → s.stack.length = d) →
      (∀ kvp ∈ known, ∃ e st, s.stack = e :: st ∧ topCellEq kvp.1 kvp.2 e.val) →
      ((Exec.request p env (head ++ peepOps (some 3) (known.filter fun p => disjointKey kv' p.1) fuel rest)).bind
        (List.mapM Op.toR)).bind (fun rops => (runR H rops s).map (·.er [])) =
      ((Exec.request p env (head ++ rest)).bind (List.mapM Op.toR)).bind
        (fun rops => (runR H rops s).map (·.er []))) := by
  obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := ih
  have h4 := request_cons_drop_step p env ([.idx false true [k']] ++ mid ++ [.ins true 1])
    ([.idx false true [k']] ++ mid ++ [.ins true 1]) _ rest rfl rfl (fun _ => rfl)
    (fun _ _ h1 h2 => by rw [h1] at h2; cases h2; rfl) ih1 ih2 ih3 ih4
  refine ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, fun H s hsok hm hd hk => ?_⟩
  rw [request_append_map_toR p env ([Op.idx false true [k']] ++ mid ++ [Op.ins true 1])
      (peepOps (some 3) (known.filter fun p => disjointKey kv' p.1) fuel rest),
    request_append_map_toR p env ([Op.idx false true [k']] ++ mid ++ [Op.ins true 1]) rest]
  cases hreq : Exec.request p env ([.idx false true [k']] ++ mid ++ [.ins true 1]) with
  | none => rfl
  | some reqh =>
      simp only [Option.bind_some]
      cases hto : reqh.mapM Op.toR with
      | none => simp
      | some rh =>
          obtain ⟨kv0, b, hrh⟩ := runR_er_child_prefix p env hcb hreq hto
          have hkv0 : kv0 = kv' := by
            obtain ⟨kf, hkf, hav, _⟩ := constAV_spec p env hck
            have hreqk : Exec.request p env [Op.idx false true [k']] = some [Op.idx false true [kf]] := by
              simp [Exec.request, Exec.blank, Op.mapM, hkf]
            rw [request_append, request_append] at hreq
            obtain ⟨ra12, hra12, hreq3b⟩ := bind_some_elim hreq
            obtain ⟨ra3, hra3, hreqEq⟩ := bind_some_elim hreq3b
            simp only [Option.pure_def, Option.some.injEq] at hreqEq; subst hreqEq
            obtain ⟨ra1, hra1, hra12b⟩ := bind_some_elim hra12
            obtain ⟨ra2, hra2, hra12Eq⟩ := bind_some_elim hra12b
            simp only [Option.pure_def, Option.some.injEq] at hra12Eq; subst hra12Eq
            rw [hreqk] at hra1; simp only [Option.some.injEq] at hra1; subst hra1
            rw [List.mapM_append, List.mapM_append] at hto
            obtain ⟨roa12, hroa12, hrob⟩ := bind_some_elim hto
            obtain ⟨roa3, _, htoEq⟩ := bind_some_elim hrob
            simp only [Option.pure_def, Option.some.injEq] at htoEq
            obtain ⟨roa1, hroa1, hroab⟩ := bind_some_elim hroa12
            obtain ⟨roa2, _, hroa12Eq⟩ := bind_some_elim hroab
            simp only [Option.pure_def, Option.some.injEq] at hroa12Eq
            simp [Op.toR, hav] at hroa1; subst hroa1
            have : (.idx false true [.value kv'] :: (roa2 ++ roa3) : List ROp) =
                [.idx false true [.value kv0]] ++ b.ops ++ [.ins true 1] := by
              have hfull : roa12 ++ roa3 = ([ROp.idx false true [.value kv']] ++ roa2) ++ roa3 := by
                rw [← hroa12Eq]
              rw [htoEq, hrh] at hfull; exact hfull.symm
            simp only [List.cons_append, List.nil_append, List.cons.injEq, ROp.idx.injEq, List.cons.injEq,
              Key.value.injEq] at this
            exact this.1.2.2.1.symm
          rw [hkv0] at hrh
          simp only [Option.bind_some]
          cases htP : (Exec.request p env (peepOps (some 3) (known.filter fun p => disjointKey kv' p.1) fuel rest)).bind
              (List.mapM Op.toR) with
          | none =>
              cases htO : (Exec.request p env rest).bind (List.mapM Op.toR) with
              | none => simp
              | some _ => simp [htP, htO] at ih2
          | some rP =>
              cases htO : (Exec.request p env rest).bind (List.mapM Op.toR) with
              | none => simp [htP, htO] at ih2
              | some rO =>
                  simp only [Option.map_some, Option.bind_some]
                  rw [hrh, runR_append H rP _ _ (Nat.le_refl _) (jclosed_child_block kv' b) s,
                      runR_append H rO _ _ (Nat.le_refl _) (jclosed_child_block kv' b) s]
                  have hblk := exec_childBlock_props H kv' b s hsok
                  cases hx : runR H ([.idx false true [.value kv']] ++ b.ops ++ [.ins true 1]) s with
                  | none => rfl
                  | some s' =>
                      simp only [hx] at hblk
                      obtain ⟨hok', hlen', htp'⟩ := hblk
                      have hs'len : s'.stack.length = 3 := hlen'.trans (hd 3 rfl)
                      have hm' : s'.stack.length ≤ maxStackHeight := by rw [hs'len]; decide
                      have hk' : ∀ kvp ∈ known.filter (fun p => disjointKey kv' p.1),
                          ∃ e st, s'.stack = e :: st ∧ topCellEq kvp.1 kvp.2 e.val := by
                        intro kvp hmem
                        simp only [List.mem_filter] at hmem
                        obtain ⟨e0, st0, hstk0, htop0⟩ := hk kvp hmem.1
                        obtain ⟨e', hstk', htop'⟩ := htp' e0 st0 hstk0
                        exact ⟨e', st0, hstk', htop' kvp.1 kvp.2 hmem.2 htop0⟩
                      have hres := ih5 H s' hok' hm' (fun d h => by cases h; exact hs'len) hk'
                      simpa [htP, htO] using hres

private theorem peepOps_idx_fallback (k' : Aligned Expr) (kv' : AV) (hck : constAV k' = some kv')
    (fuel : Nat) (known : List (AV × AV)) (body : List (Op Expr))
    (h1 : ∀ op1 r, body = op1 :: .ins true 1 :: r → isSimpleChildBody [op1] = false)
    (h3 : ∀ op1 op2 op3 r, body = op1 :: op2 :: op3 :: .ins true 1 :: r → isSimpleChildBody [op1, op2, op3] = false) :
    peepOps (some 3) known (fuel + 1) (.idx false true [k'] :: body) =
      .idx false true [k'] :: peepOps (stepDepth (some 3) (.idx false true [k'])) [] fuel body := by
  conv => lhs; unfold peepOps
  simp only [hck]
  split
  · exfalso
    split at * <;> simp_all
  · rfl

private theorem peepOps_cases (depth : Option Nat) (known : List (AV × AV)) (fuel : Nat)
    (ops : List (Op Expr)) (P : List (Op Expr) → List (Op Expr) → Prop)
    (h_nil : ops = [] → P [] [])
    (h_swap : ∀ rest, ops = .swap 0 :: .swap 0 :: rest →
      P (peepOps depth known (fuel + 1) (.swap 0 :: .swap 0 :: rest)) (.swap 0 :: .swap 0 :: rest))
    (h_push : ∀ k v c n rest, ops = .push false k :: .push true v :: .ins c n :: rest →
      P (peepOps depth known (fuel + 1) (.push false k :: .push true v :: .ins c n :: rest))
        (.push false k :: .push true v :: .ins c n :: rest))
    (h_idx : ∀ k' body, ops = .idx false true [k'] :: body →
      P (peepOps depth known (fuel + 1) (.idx false true [k'] :: body)) (.idx false true [k'] :: body))
    (h_other : ∀ op rest, ops = op :: rest →
      peepOps depth known (fuel + 1) (op :: rest) = op :: peepOps (stepDepth depth op) [] fuel rest →
      P (op :: peepOps (stepDepth depth op) [] fuel rest) (op :: rest)) :
    P (peepOps depth known (fuel + 1) ops) ops := by
  cases ops with
  | nil => exact h_nil rfl
  | cons op rest =>
      by_cases h1 : ∃ rest₁, op :: rest = .swap 0 :: .swap 0 :: rest₁
      · rcases h1 with ⟨rest₁, h⟩; exact h ▸ h_swap rest₁ h
      by_cases h2 : ∃ k v c n rest₁, op :: rest = .push false k :: .push true v :: .ins c n :: rest₁
      · rcases h2 with ⟨k, v, c, n, rest₁, h⟩; exact h ▸ h_push k v c n rest₁ h
      by_cases h3 : ∃ k' body, op :: rest = .idx false true [k'] :: body
      · rcases h3 with ⟨k', body, h⟩; exact h ▸ h_idx k' body h
      have hpeep : peepOps depth known (fuel + 1) (op :: rest) =
          op :: peepOps (stepDepth depth op) [] fuel rest := by
        conv => lhs; unfold peepOps
        cases op with
        | swap m =>
            cases m with
            | succ _ => rfl
            | zero =>
                cases rest with
                | nil => rfl
                | cons o2 r2 =>
                    cases o2 with
                    | swap m2 =>
                        cases m2 with
                        | zero => exfalso; exact h1 ⟨r2, rfl⟩
                        | succ _ => rfl
                    | _ => rfl
        | push st k =>
            cases st with
            | true => rfl
            | false =>
                cases rest with
                | nil => rfl
                | cons o2 r2 =>
                    cases o2 with
                    | push st2 v =>
                        cases st2 with
                        | false => rfl
                        | true =>
                            cases r2 with
                            | nil => rfl
                            | cons o3 r3 =>
                                cases o3 with
                                | ins c n => exfalso; exact h2 ⟨k, v, c, n, r3, rfl⟩
                                | _ => rfl
                    | _ => rfl
        | idx c pp p =>
            cases c with
            | true => rfl
            | false =>
                cases pp with
                | false => rfl
                | true =>
                    cases p with
                    | nil => rfl
                    | cons k' t =>
                        cases t with
                        | nil => exfalso; exact h3 ⟨k', rest, rfl⟩
                        | cons _ _ => rfl
        | _ => rfl
      rw [hpeep]
      exact h_other op rest rfl hpeep

private theorem peepOps_spec (p : Prims) (env : Env) :
    ∀ (fuel : Nat) (ops : List (Op Expr)) (depth : Option Nat) (known : List (AV × AV)),
      LedgerBatchPath.noJumps ops = true →
      (Exec.request p env (peepOps depth known fuel ops)).isSome = (Exec.request p env ops).isSome ∧
      ((Exec.request p env (peepOps depth known fuel ops)).bind (List.mapM Op.toR)).isSome =
        ((Exec.request p env ops).bind (List.mapM Op.toR)).isSome ∧
      (∀ act, (ledgerGroups p env act (peepOps depth known fuel ops)).isSome =
        (ledgerGroups p env act ops).isSome) ∧
      (∀ reqP reqO, Exec.request p env (peepOps depth known fuel ops) = some reqP →
        Exec.request p env ops = some reqO → popeqAligns reqP = popeqAligns reqO) ∧
      (∀ H (s : VmState), CacheKeysOk s → s.stack.length ≤ maxStackHeight →
        (∀ d, depth = some d → s.stack.length = d) →
        (∀ kvp ∈ known, ∃ e st, s.stack = e :: st ∧ topCellEq kvp.1 kvp.2 e.val) →
        ((Exec.request p env (peepOps depth known fuel ops)).bind (List.mapM Op.toR)).bind
          (fun rops => (runR H rops s).map (·.er [])) =
        ((Exec.request p env ops).bind (List.mapM Op.toR)).bind
          (fun rops => (runR H rops s).map (·.er [])))
  | 0, ops, depth, known, _ => by
      exact ⟨rfl, rfl, fun _ => rfl, fun _ _ h1 h2 => by
        have h1' : Exec.request p env ops = some _ := h1
        rw [h1'] at h2; cases h2; rfl, fun _ _ _ _ _ _ => rfl⟩
  | _ + 1, [], depth, known, _ => by
      exact ⟨rfl, rfl, fun _ => rfl, fun _ _ h1 h2 => by
        have h1' : Exec.request p env [] = some _ := h1
        rw [h1'] at h2; cases h2; rfl, fun _ _ _ _ _ _ => rfl⟩
  | fuel + 1, ops, depth, known, hnj => by
    refine peepOps_cases depth known fuel ops
      (fun out orig => LedgerBatchPath.noJumps orig = true →
        (Exec.request p env out).isSome = (Exec.request p env orig).isSome ∧
        ((Exec.request p env out).bind (List.mapM Op.toR)).isSome =
          ((Exec.request p env orig).bind (List.mapM Op.toR)).isSome ∧
        (∀ act, (ledgerGroups p env act out).isSome = (ledgerGroups p env act orig).isSome) ∧
        (∀ reqP reqO, Exec.request p env out = some reqP →
          Exec.request p env orig = some reqO → popeqAligns reqP = popeqAligns reqO) ∧
        (∀ H (s : VmState), CacheKeysOk s → s.stack.length ≤ maxStackHeight →
          (∀ d, depth = some d → s.stack.length = d) →
          (∀ kvp ∈ known, ∃ e st, s.stack = e :: st ∧ topCellEq kvp.1 kvp.2 e.val) →
          ((Exec.request p env out).bind (List.mapM Op.toR)).bind
            (fun rops => (runR H rops s).map (·.er [])) =
          ((Exec.request p env orig).bind (List.mapM Op.toR)).bind
            (fun rops => (runR H rops s).map (·.er []))))
      ?_ ?_ ?_ ?_ ?_ hnj
    · intro _ _
      exact ⟨rfl, rfl, fun _ => rfl, fun _ _ h1 h2 => by rw [h1] at h2; cases h2; rfl, fun _ _ _ _ _ _ => rfl⟩
    · rintro rest _ hnj
      have hnj_rest : LedgerBatchPath.noJumps rest = true := by simpa [LedgerBatchPath.noJumps] using hnj
      have hnj_swap : LedgerBatchPath.noJumps (.swap 0 :: rest) = true := by simpa [LedgerBatchPath.noJumps] using hnj
      rcases depth with _ | d
      · simp only [peepOps, Bool.false_eq_true, ite_false]
        obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ :=
          peepOps_spec p env fuel (.swap 0 :: rest) (stepDepth none (.swap 0)) [] hnj_swap
        have h4 := request_cons_drop_step p env [.swap 0] [.swap 0]
          (peepOps (stepDepth none (.swap 0)) [] fuel (.swap 0 :: rest)) (.swap 0 :: rest)
          rfl rfl (fun _ => rfl) (fun _ _ h1 h2 => by rw [h1] at h2; cases h2; rfl) ih1 ih2 ih3 ih4
        refine ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, fun H s hsok hm hd _ => ?_⟩
        exact step_single_props p env H (.swap 0) none
          (peepOps (stepDepth none (.swap 0)) [] fuel (.swap 0 :: rest)) (.swap 0 :: rest) s
          rfl ih2 hd (fun H' s' hsok' hm' hd' => ih5 H' s' hsok' hm' hd' fun _ h => by cases h) hsok hm
      · by_cases hok : 2 ≤ d
        · simp only [peepOps, hok, decide_true, ite_true]
          obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := peepOps_spec p env fuel rest (some d) known hnj_rest
          have ⟨hs1, hs2, hs3, hs4⟩ := request_swap0_swap0 p env
          have h4 := request_cons_drop_step p env [] [.swap 0, .swap 0] (peepOps (some d) known fuel rest) rest
            (by rw [hs1]; simp [Exec.request])
            (by rw [hs2]; simp [Exec.request])
            (fun a => by cases a with
              | false => rw [hs4]; simp [ledgerGroups]
              | true => rw [hs3]; simp [ledgerGroups])
            (fun rP rO h1 h2 => by
              simp [Exec.request] at h1; rw [hs1] at h2; simp at h2
              subst h1; subst h2; rfl)
            ih1 ih2 ih3 ih4
          refine ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, fun H s hsok hm hd hk => ?_⟩
          rw [List.nil_append] at h4
          rw [ih5 H s hsok hm hd hk]
          have hsplit : .swap 0 :: .swap 0 :: rest = [.swap 0, .swap 0] ++ rest := rfl
          rw [hsplit, request_append_map_toR, hs2]
          cases hrest : (Exec.request p env rest).bind (List.mapM Op.toR) with
          | none => rfl
          | some rrest =>
              simp only [Option.bind_some, Option.map_some, List.cons_append, List.nil_append]
              have hd2 : 2 ≤ s.stack.length := (hd d rfl) ▸ hok
              rw [ruleB_runR H rrest s hd2 hm]
        · simp only [peepOps, hok, decide_false, Bool.false_eq_true, ite_false]
          obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ :=
            peepOps_spec p env fuel (.swap 0 :: rest) (stepDepth (some d) (.swap 0)) [] hnj_swap
          have h4 := request_cons_drop_step p env [.swap 0] [.swap 0]
            (peepOps (stepDepth (some d) (.swap 0)) [] fuel (.swap 0 :: rest)) (.swap 0 :: rest)
            rfl rfl (fun _ => rfl) (fun _ _ h1 h2 => by rw [h1] at h2; cases h2; rfl) ih1 ih2 ih3 ih4
          refine ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, fun H s hsok hm hd _ => ?_⟩
          exact step_single_props p env H (.swap 0) (some d)
            (peepOps (stepDepth (some d) (.swap 0)) [] fuel (.swap 0 :: rest)) (.swap 0 :: rest) s
            rfl ih2 hd (fun H' s' hsok' hm' hd' => ih5 H' s' hsok' hm' hd' fun _ h => by cases h) hsok hm
    · rintro k v c n rest _ hnj
      have hnj_rest : LedgerBatchPath.noJumps rest = true := by simpa [LedgerBatchPath.noJumps] using hnj
      have hrec := peepOps_spec p env fuel rest
        (if alignedSame k v && decide (1 ≤ n) then
          stepDepth (stepDepth (stepDepth depth (.push true k)) (.dup 0)) (.ins c n)
        else stepDepth (stepDepth (stepDepth depth (.push false k)) (.push true v)) (.ins c n)) [] hnj_rest
      have hfb := ruleA_fallback_spec p env k v c n fuel rest depth known
        hrec.1 hrec.2.1 hrec.2.2.1 hrec.2.2.2.1
        (fun H s hsok hm hd => hrec.2.2.2.2 H s hsok hm hd (fun _ h => by cases h))
      dsimp only [peepOps]
      by_cases hrc : (!c && (n == 1) && (depth == some 3) && ruleCTailSafe rest) = true
      · simp only [hrc, ite_true]
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hrc
        obtain ⟨⟨⟨rfl, rfl⟩, hdep3⟩, hsafe⟩ := hrc
        subst hdep3
        cases hck : constAV k with
        | none => exact hfb
        | some kv =>
            cases hcv : constAV v with
            | none => exact hfb
            | some vv =>
                have ⟨kf, hpk, htpk, hlgk1, hlgk2, _⟩ := push_const_spec p env false hck
                have ⟨_, hptk, htptk, hlgtk1, hlgtk2, _⟩ := push_const_spec p env true hck
                have ⟨vf, hpv, htpv, hlgv1, hlgv2, _⟩ := push_const_spec p env true hcv
                have ⟨hi1, hi2, hi3, hi4, _⟩ := ins_false1_spec p env false 1
                have hreqO : Exec.request p env [.push false k, .push true v, .ins false 1] =
                    some [.push false kf, .push true vf, .ins false 1] := by
                  rw [show ([Op.push false k, Op.push true v, Op.ins false 1] : List (Op Expr)) =
                      [.push false k] ++ [.push true v] ++ [.ins false 1] from rfl]
                  rw [request_append, request_append, hpk, hpv, hi1]; rfl
                have htorO : (Exec.request p env [.push false k, .push true v, .ins false 1]).bind (List.mapM Op.toR) =
                    some [.push false (.cell kv), .push true (.cell vv), .ins false 1] := by
                  rw [show ([Op.push false k, Op.push true v, Op.ins false 1] : List (Op Expr)) =
                      [.push false k] ++ [.push true v] ++ [.ins false 1] from rfl]
                  rw [request_append_map_toR, request_append_map_toR, htpk, htpv, hi1, hi2]; rfl
                have hlgO : ∀ act, (ledgerGroups p env act [.push false k, .push true v, .ins false 1]).isSome = true := fun act => by
                  rw [show ([Op.push false k, Op.push true v, Op.ins false 1] : List (Op Expr)) =
                      [.push false k] ++ [.push true v] ++ [.ins false 1] from rfl]
                  rw [ledgerGroups_append, ledgerGroups_append]
                  cases act <;> simp [hlgk1, hlgk2, hlgv1, hlgv2, hi3, hi4]
                by_cases hmem : (known.any fun p => p.1 == kv && p.2 == vv) = true
                · simp only [hmem, ite_true]
                  obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := peepOps_spec p env fuel rest (some 3) known hnj_rest
                  have h4 := request_cons_drop_step p env [] [.push false k, .push true v, .ins false 1]
                    (peepOps (some 3) known fuel rest) rest
                    (by rw [hreqO]; simp [Exec.request]) (by rw [htorO]; simp [Exec.request])
                    (fun a => by rw [hlgO a]; simp [ledgerGroups])
                    (fun rP rO h1 h2 => by
                      simp [Exec.request] at h1
                      rw [hreqO] at h2; simp at h2; subst h1; subst h2; rfl)
                    ih1 ih2 ih3 ih4
                  refine ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, fun H s hsok hm hd hk => ?_⟩
                  rw [ih5 H s hsok hm hd hk]
                  have hsplit : .push false k :: .push true v :: .ins false 1 :: rest =
                      [.push false k, .push true v, .ins false 1] ++ rest := rfl
                  rw [hsplit, request_append_map_toR, htorO]
                  cases hrest : (Exec.request p env rest).bind (List.mapM Op.toR) with
                  | none => rfl
                  | some rrest =>
                      simp only [Option.bind_some, Option.map_some, List.cons_append, List.nil_append]
                      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hmem
                      obtain ⟨⟨k0, v0⟩, hkin, rfl, rfl⟩ := hmem
                      obtain ⟨e, st, hstk, htop⟩ := hk (k0, v0) hkin
                      have hstlen : st.length + 3 ≤ maxStackHeight := by
                        have h3 := hd 3 rfl; simp [hstk] at h3; unfold maxStackHeight; omega
                      have hrc_exec := ruleC_step_exec H k0 v0 e st s.cache s.reads (by rw [← hstk]; exact hsok) hstlen
                      have hsplit3 : (.push false (.cell k0) :: .push true (.cell v0) :: .ins false 1 :: rrest) =
                          [.push false (.cell k0), .push true (.cell v0), .ins false 1] ++ rrest := rfl
                      have hj3 : jclosed [.push false (.cell k0), .push true (.cell v0), .ins false 1] :=
                        jclosed_of_zero_skip _ (by simp [ROp.skipMax])
                      rw [hsplit3, runR_append H rrest _ _ (Nat.le_refl _) hj3]
                      have hsEq : s = ⟨e :: st, s.cache, s.reads⟩ := by
                        cases s; simp at hstk; subst hstk; rfl
                      rw [hsEq] at hsok ⊢
                      cases hx3 : runR H [.push false (.cell k0), .push true (.cell v0), .ins false 1] ⟨e :: st, s.cache, s.reads⟩ with
                      | none => simp [hx3] at hrc_exec; exact absurd htop hrc_exec
                      | some s' =>
                          simp only [hx3] at hrc_exec
                          obtain ⟨e', hstk', hrds', hok', hstr', _, heq', _⟩ := hrc_exec
                          have her' : s'.er [] = (⟨e :: st, s.cache, s.reads⟩ : VmState).er [] := by
                            cases s'; simp at hstk' hrds'
                            simp [VmState.er, hstk', hrds', Entry.er, heq' htop, hstr']
                          cases hro : Exec.request p env rest with
                          | none => simp [hro] at hrest
                          | some rq =>
                              simp only [hro, Option.bind_some] at hrest
                              simp only [Option.bind_some]
                              exact runR_er_ruleC p env H rest.length rest rq rrest ⟨e :: st, s.cache, s.reads⟩ s'
                                (Nat.le_refl _) hsafe hro hrest hsok hok' her'.symm
                · simp only [hmem, Bool.false_eq_true, ite_false]
                  let known' := (kv, vv) :: known.filter fun p => disjointKey kv p.1
                  obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := peepOps_spec p env fuel rest (some 3) known' hnj_rest
                  have hrun3 : ∀ (H : Hooks) (s : VmState) (rP rO : List ROp),
                      CacheKeysOk s → s.stack.length = 3 →
                      (∀ kvp ∈ known, ∃ e st, s.stack = e :: st ∧ topCellEq kvp.1 kvp.2 e.val) →
                      ((Exec.request p env (peepOps (some 3) known' fuel rest)).bind (List.mapM Op.toR)) = some rP →
                      ((Exec.request p env rest).bind (List.mapM Op.toR)) = some rO →
                      (runR H ([.push false (.cell kv), .push true (.cell vv), .ins false 1] ++ rP) s).map (·.er []) =
                      (runR H ([.push false (.cell kv), .push true (.cell vv), .ins false 1] ++ rO) s).map (·.er []) := by
                    intro H s rP rO hsok hlen3 hk hP hO
                    rcases hs : s.stack with _ | ⟨e, st⟩
                    · simp [hs] at hlen3
                    · have hstlen : st.length + 3 ≤ maxStackHeight := by
                        simp [hs] at hlen3; unfold maxStackHeight; omega
                      have hj3 : jclosed [.push false (.cell kv), .push true (.cell vv), .ins false 1] :=
                        jclosed_of_zero_skip _ (by simp [ROp.skipMax])
                      rw [runR_append H rP _ _ (Nat.le_refl _) hj3, runR_append H rO _ _ (Nat.le_refl _) hj3]
                      have hrc_exec := ruleC_step_exec H kv vv e st s.cache s.reads (by rw [← hs]; exact hsok) hstlen
                      have hsEq : s = ⟨e :: st, s.cache, s.reads⟩ := by
                        cases s; simp at hs; subst hs; rfl
                      rw [hsEq] at hsok hlen3 hk ⊢
                      cases hx3 : runR H [.push false (.cell kv), .push true (.cell vv), .ins false 1] ⟨e :: st, s.cache, s.reads⟩ with
                      | none => rfl
                      | some s' =>
                          simp only [hx3] at hrc_exec
                          obtain ⟨e', hstk', hrds', hok', hstr', htop', _, hdisj'⟩ := hrc_exec
                          have hs'len : s'.stack.length = 3 := by simp [hstk'] at hlen3 ⊢; exact hlen3
                          have hs'm : s'.stack.length ≤ maxStackHeight := by rw [hs'len]; decide
                          have hk' : ∀ kvp ∈ known', ∃ e0 st0, s'.stack = e0 :: st0 ∧ topCellEq kvp.1 kvp.2 e0.val := by
                            intro kvp hmem'
                            rcases List.mem_cons.mp hmem' with rfl | hfilt
                            · exact ⟨e', st, hstk', htop'⟩
                            · simp only [List.mem_filter] at hfilt
                              obtain ⟨e0, st0, hstk0, htop0⟩ := hk kvp hfilt.1
                              simp only [List.cons.injEq] at hstk0
                              obtain ⟨rfl, rfl⟩ := hstk0
                              exact ⟨e', st, hstk', hdisj' kvp.1 kvp.2 hfilt.2 htop0⟩
                          have hres := ih5 H s' hok' hs'm (fun d h => by cases h; exact hs'len) hk'
                          simpa [hP, hO] using hres
                  by_cases hal : alignedSame k v = true
                  · simp only [hal, ite_true]
                    obtain ⟨rfl⟩ := alignedSame_eq hal
                    have hkv_eq : kv = vv := by rw [hck] at hcv; simp at hcv; exact hcv
                    subst hkv_eq
                    have hpa := ruleA_prefix_props p env k false 1
                    have h4 := request_cons_drop_step p env [.push true k, .dup 0, .ins false 1]
                      [.push false k, .push true k, .ins false 1] _ rest hpa.1 hpa.2.1 hpa.2.2.1 hpa.2.2.2.1 ih1 ih2 ih3 ih4
                    refine ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, fun H s hsok hm hd hk => ?_⟩
                    have htorP : (Exec.request p env [.push true k, .dup 0, .ins false 1]).bind (List.mapM Op.toR) =
                        some [.push true (.cell kv), .dup 0, .ins false 1] := by
                      rw [show ([Op.push true k, .dup 0, .ins false 1] : List (Op Expr)) =
                          [.push true k] ++ [.dup 0] ++ [.ins false 1] from rfl]
                      rw [request_append_map_toR, request_append_map_toR, htptk]; rfl
                    rw [show (Op.push true k :: Op.dup 0 :: Op.ins false 1 :: peepOps (some 3) known' fuel rest : List (Op Expr)) =
                          [Op.push true k, Op.dup 0, Op.ins false 1] ++ peepOps (some 3) known' fuel rest from rfl,
                        show (Op.push false k :: Op.push true k :: Op.ins false 1 :: rest : List (Op Expr)) =
                          [Op.push false k, Op.push true k, Op.ins false 1] ++ rest from rfl,
                        request_append_map_toR, request_append_map_toR, htorP, htorO]
                    cases hP : (Exec.request p env (peepOps (some 3) known' fuel rest)).bind (List.mapM Op.toR) with
                    | none =>
                        cases hO : (Exec.request p env rest).bind (List.mapM Op.toR) with
                        | none => simp
                        | some rO => simp [hP, hO] at ih2
                    | some rP =>
                        cases hO : (Exec.request p env rest).bind (List.mapM Op.toR) with
                        | none => simp [hP, hO] at ih2
                        | some rO =>
                            simp only [Option.map_some, Option.bind_some, List.cons_append, List.nil_append]
                            rw [← ruleA_runR H false 1 (Nat.le_refl _) kv rP s]
                            exact hrun3 H s rP rO hsok (hd 3 rfl) hk hP hO
                  · simp only [hal, Bool.false_eq_true, ite_false]
                    have h4 := request_cons_drop_step p env [.push false k, .push true v, .ins false 1]
                      [.push false k, .push true v, .ins false 1] _ rest rfl rfl (fun _ => rfl)
                      (fun _ _ h1 h2 => by rw [h1] at h2; cases h2; rfl) ih1 ih2 ih3 ih4
                    refine ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, fun H s hsok hm hd hk => ?_⟩
                    rw [show (Op.push false k :: Op.push true v :: Op.ins false 1 :: peepOps (some 3) known' fuel rest : List (Op Expr)) =
                          [Op.push false k, Op.push true v, Op.ins false 1] ++ peepOps (some 3) known' fuel rest from rfl,
                        show (Op.push false k :: Op.push true v :: Op.ins false 1 :: rest : List (Op Expr)) =
                          [Op.push false k, Op.push true v, Op.ins false 1] ++ rest from rfl,
                        request_append_map_toR, request_append_map_toR, htorO]
                    cases hP : (Exec.request p env (peepOps (some 3) known' fuel rest)).bind (List.mapM Op.toR) with
                    | none =>
                        cases hO : (Exec.request p env rest).bind (List.mapM Op.toR) with
                        | none => simp
                        | some rO => simp [hP, hO] at ih2
                    | some rP =>
                        cases hO : (Exec.request p env rest).bind (List.mapM Op.toR) with
                        | none => simp [hP, hO] at ih2
                        | some rO =>
                            simp only [Option.map_some, Option.bind_some, List.cons_append, List.nil_append]
                            exact hrun3 H s rP rO hsok (hd 3 rfl) hk hP hO
      · simp only [hrc, Bool.false_eq_true, ite_false]; exact hfb
    · rintro k' body _ hnj
      have hnj_body : LedgerBatchPath.noJumps body = true := by
        simp only [LedgerBatchPath.noJumps, List.all_cons, Bool.and_eq_true] at hnj; exact hnj.2
      have hfb :
          let out := .idx false true [k'] :: peepOps (stepDepth depth (.idx false true [k'])) [] fuel body
          (Exec.request p env out).isSome = (Exec.request p env (.idx false true [k'] :: body)).isSome ∧
          ((Exec.request p env out).bind (List.mapM Op.toR)).isSome =
            ((Exec.request p env (.idx false true [k'] :: body)).bind (List.mapM Op.toR)).isSome ∧
          (∀ act, (ledgerGroups p env act out).isSome =
            (ledgerGroups p env act (.idx false true [k'] :: body)).isSome) ∧
          (∀ reqP reqO, Exec.request p env out = some reqP →
            Exec.request p env (.idx false true [k'] :: body) = some reqO →
            popeqAligns reqP = popeqAligns reqO) ∧
          (∀ H (s : VmState), CacheKeysOk s → s.stack.length ≤ maxStackHeight →
            (∀ d, depth = some d → s.stack.length = d) →
            (∀ kvp ∈ known, ∃ e st, s.stack = e :: st ∧ topCellEq kvp.1 kvp.2 e.val) →
            ((Exec.request p env out).bind (List.mapM Op.toR)).bind (fun rops => (runR H rops s).map (·.er [])) =
            ((Exec.request p env (.idx false true [k'] :: body)).bind (List.mapM Op.toR)).bind
              (fun rops => (runR H rops s).map (·.er []))) := by
        obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := peepOps_spec p env fuel body (stepDepth depth (.idx false true [k'])) [] hnj_body
        have h4 := request_cons_drop_step p env [.idx false true [k']] [.idx false true [k']] _ body rfl rfl
          (fun _ => rfl) (fun _ _ h1 h2 => by rw [h1] at h2; cases h2; rfl) ih1 ih2 ih3 ih4
        refine ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, fun H s hsok hm hd _ => ?_⟩
        exact step_single_props p env H (.idx false true [k']) depth _ body s rfl ih2 hd
          (fun H' s' hsok' hm' hd' => ih5 H' s' hsok' hm' hd' fun _ h => by cases h) hsok hm
      by_cases hd3 : depth = some 3
      · subst hd3
        cases hck : constAV k' with
        | none => dsimp only [peepOps]; simp only [hck]; exact hfb
        | some kv' =>
            cases body with
            | nil => dsimp only [peepOps]; simp only [hck]; exact hfb
            | cons op1 b1 =>
                cases b1 with
                | nil => dsimp only [peepOps]; simp only [hck]; exact hfb
                | cons op2 b2 =>
                    have hnj_b2 : LedgerBatchPath.noJumps b2 = true := by
                      simp only [LedgerBatchPath.noJumps, List.all_cons, Bool.and_eq_true] at hnj_body
                      exact hnj_body.2.2
                    cases op2 with
                    | push st2 mv2 =>
                        cases b2 with
                        | nil => dsimp only [peepOps]; simp only [hck]; exact hfb
                        | cons op3 b3 =>
                            cases b3 with
                            | nil => dsimp only [peepOps]; simp only [hck]; exact hfb
                            | cons op4 b4 =>
                                have hnj_b4 : LedgerBatchPath.noJumps b4 = true := by
                                  simp only [LedgerBatchPath.noJumps, List.all_cons, Bool.and_eq_true] at hnj_b2
                                  exact hnj_b2.2.2
                                cases op4 with
                                | ins c4 n4 =>
                                    cases c4 with
                                    | false => dsimp only [peepOps]; simp only [hck]; exact hfb
                                    | true =>
                                        cases n4 with
                                        | zero => dsimp only [peepOps]; simp only [hck]; exact hfb
                                        | succ m4 =>
                                            cases m4 with
                                            | succ _ => dsimp only [peepOps]; simp only [hck]; exact hfb
                                            | zero =>
                                                by_cases hcb : isSimpleChildBody [op1, .push st2 mv2, op3] = true
                                                · dsimp only [peepOps]
                                                  simpa [hck, hcb] using
                                                    tryChild_spec p env k' kv' [op1, .push st2 mv2, op3] fuel b4 known hck hcb
                                                      (peepOps_spec p env fuel b4 (some 3) _ hnj_b4)
                                                · dsimp only [peepOps]; simpa [hck, hcb] using hfb
                                | _ => dsimp only [peepOps]; simp only [hck]; exact hfb
                    | ins c2 n2 =>
                        cases c2 with
                        | true =>
                            cases n2 with
                            | succ m2 =>
                                cases m2 with
                                | zero =>
                                    by_cases hcb : isSimpleChildBody [op1] = true
                                    · dsimp only [peepOps]
                                      simpa [hck, hcb] using
                                        tryChild_spec p env k' kv' [op1] fuel b2 known hck hcb
                                          (peepOps_spec p env fuel b2 (some 3) _ hnj_b2)
                                    · dsimp only [peepOps]; simpa [hck, hcb] using hfb
                                | succ _ =>
                                    rw [peepOps_idx_fallback k' kv' hck fuel known _
                                      (fun _ _ h => by injection h with _ h'; injection h' with h''; cases h'')
                                      (fun _ _ _ _ h => by
                                        injection h with _ h'; injection h' with h''; subst h''
                                        simp [LedgerBatchPath.isSimpleChildBody])]
                                    exact hfb
                            | zero =>
                                rw [peepOps_idx_fallback k' kv' hck fuel known _
                                  (fun _ _ h => by injection h with _ h'; injection h' with h''; cases h'')
                                  (fun _ _ _ _ h => by
                                    injection h with _ h'; injection h' with h''; subst h''
                                    simp [LedgerBatchPath.isSimpleChildBody])]
                                exact hfb
                        | false =>
                            rw [peepOps_idx_fallback k' kv' hck fuel known _
                              (fun _ _ h => by injection h with _ h'; injection h' with h''; cases h'')
                              (fun _ _ _ _ h => by
                                injection h with _ h'; injection h' with h''; subst h''
                                simp [LedgerBatchPath.isSimpleChildBody])]
                            exact hfb
                    | _ =>
                        rw [peepOps_idx_fallback k' kv' hck fuel known _
                          (fun _ _ h => by injection h with _ h'; injection h' with h''; cases h'')
                          (fun _ _ _ _ h => by
                            injection h with _ h'; injection h' with h''
                            simp only [← h'', LedgerBatchPath.isSimpleChildBody])]
                        exact hfb
      · dsimp only [peepOps]
        rcases depth with _ | d
        · exact hfb
        · rcases d with _ | _ | _ | _ | d'
          · exact hfb
          · exact hfb
          · exact hfb
          · exact absurd rfl hd3
          · exact hfb
    · rintro op rest _ hpeep hnj
      have hnj_op : LedgerBatchPath.noJumps [op] = true := by
        simp only [LedgerBatchPath.noJumps, List.all_cons, Bool.and_eq_true] at hnj ⊢; exact ⟨hnj.1, rfl⟩
      have hnj_rest : LedgerBatchPath.noJumps rest = true := by
        simp only [LedgerBatchPath.noJumps, List.all_cons, Bool.and_eq_true] at hnj; exact hnj.2
      obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := peepOps_spec p env fuel rest (stepDepth depth op) [] hnj_rest
      have h4 := request_cons_drop_step p env [op] [op] _ rest rfl rfl (fun _ => rfl)
        (fun _ _ h1 h2 => by rw [h1] at h2; cases h2; rfl) ih1 ih2 ih3 ih4
      refine ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, fun H s hsok hm hd _ => ?_⟩
      exact step_single_props p env H op depth _ rest s hnj_op ih2 hd
        (fun H' s' hsok' hm' hd' => ih5 H' s' hsok' hm' hd' fun _ h => by cases h) hsok hm

/-! ## Well-formedness and oracle preservation -/

private theorem tryChild_eq_some {depth : Option Nat} {known : List (AV × AV)} {fuel : Nat}
    {k' : Aligned Expr} {body out : List (Op Expr)}
    (h : (match depth, constAV k' with
      | some 3, some kv' =>
          match body with
          | op1 :: .ins true 1 :: rest =>
              if isSimpleChildBody [op1] then
                some (.idx false true [k'] :: op1 :: .ins true 1 ::
                  peepOps (some 3) (known.filter fun p => disjointKey kv' p.1) fuel rest)
              else none
          | op1 :: op2 :: op3 :: .ins true 1 :: rest =>
              if isSimpleChildBody [op1, op2, op3] then
                some (.idx false true [k'] :: op1 :: op2 :: op3 :: .ins true 1 ::
                  peepOps (some 3) (known.filter fun p => disjointKey kv' p.1) fuel rest)
              else none
          | _ => none
      | _, _ => none) = some out) :
    ∃ (kv' : AV) (mid rest : List (Op Expr)),
      body = mid ++ [.ins true 1] ++ rest ∧
      out = [.idx false true [k']] ++ mid ++ [.ins true 1] ++
        peepOps (some 3) (known.filter fun p => disjointKey kv' p.1) fuel rest := by
  cases depth with
  | none => simp at h
  | some d =>
      by_cases hd3 : d = 3
      · subst hd3
        cases hck : constAV k' with
        | none => simp [hck] at h
        | some kv' =>
            simp only [hck] at h
            split at h
            · split at h
              · simp only [Option.some.injEq] at h; exact ⟨kv', [_], _, rfl, h.symm⟩
              · cases h
            · split at h
              · simp only [Option.some.injEq] at h; exact ⟨kv', [_, _, _], _, rfl, h.symm⟩
              · cases h
            · cases h
      · simp [hd3] at h

private theorem peepOps_allResults_aux : ∀ (fuel : Nat) (depth : Option Nat) (known : List (AV × AV))
    (ops : List (Op Expr)),
    allResults (peepOps depth known fuel ops) = allResults ops
  | 0, _, _, _ => rfl
  | _ + 1, _, _, [] => rfl
  | fuel + 1, depth, known, ops => by
      refine peepOps_cases depth known fuel ops (fun out orig => allResults out = allResults orig)
        ?_ ?_ ?_ ?_ ?_
      · intro _; rfl
      · rintro rest _
        rcases depth with _ | d
        · simp only [peepOps, Bool.false_eq_true, ite_false, allResults, List.flatMap_cons,
            Op.results, List.nil_append]
          have ih := peepOps_allResults_aux fuel (stepDepth none (.swap 0)) [] (.swap 0 :: rest)
          simp only [allResults, List.flatMap_cons, Op.results, List.nil_append] at ih
          exact ih
        · by_cases h2 : 2 ≤ d
          · simp only [peepOps, h2, decide_true, ite_true, allResults, List.flatMap_cons,
              Op.results, List.nil_append]
            exact peepOps_allResults_aux fuel (some d) known rest
          · simp only [peepOps, h2, decide_false, Bool.false_eq_true, ite_false, allResults,
              List.flatMap_cons, Op.results, List.nil_append]
            have ih := peepOps_allResults_aux fuel (stepDepth (some d) (.swap 0)) [] (.swap 0 :: rest)
            simp only [allResults, List.flatMap_cons, Op.results, List.nil_append] at ih
            exact ih
      · rintro k v c n rest _
        simp only [peepOps]
        split
        · next out heq =>
            by_cases hcnd : (!c && n == 1 && depth == some 3 && ruleCTailSafe rest) = true
            · simp only [hcnd, ite_true] at heq
              cases hck : constAV k <;> cases hcv : constAV v <;> simp only [hck, hcv] at heq
              · simp at heq
              · simp at heq
              · simp at heq
              · rename_i kv vv
                by_cases hany : (known.any fun p => p.1 == kv && p.2 == vv) = true
                · simp only [hany, ite_true, Option.some.injEq] at heq; subst heq
                  simpa [allResults, List.flatMap_cons, Op.results] using
                    peepOps_allResults_aux fuel (some 3) known rest
                · simp only [hany, Bool.false_eq_true, ite_false] at heq
                  by_cases hsame : alignedSame k v = true
                  · simp only [hsame, ite_true, Option.some.injEq] at heq; subst heq
                    simpa [allResults, List.flatMap_cons, Op.results] using
                      peepOps_allResults_aux fuel (some 3) _ rest
                  · simp only [hsame, Bool.false_eq_true, ite_false, Option.some.injEq] at heq; subst heq
                    simpa [allResults, List.flatMap_cons, Op.results] using
                      peepOps_allResults_aux fuel (some 3) _ rest
            · simp [hcnd] at heq
        · split <;> simpa [allResults, List.flatMap_cons, Op.results] using
            peepOps_allResults_aux fuel _ [] rest
      · rintro k' body _
        simp only [peepOps]
        split
        · next out heq =>
            obtain ⟨kv', mid, rest₂, rfl, rfl⟩ := tryChild_eq_some heq
            have ih := peepOps_allResults_aux fuel (some 3) (known.filter fun p => disjointKey kv' p.1) rest₂
            simp only [allResults, List.flatMap_cons, List.flatMap_append, Op.results,
              List.nil_append] at ih ⊢
            rw [ih]
            simp
        · simpa [allResults, List.flatMap_cons, Op.results] using
            peepOps_allResults_aux fuel (stepDepth depth (.idx false true [k'])) [] body
      · rintro op rest _ _
        simpa [allResults, List.flatMap_cons, Op.results] using
          peepOps_allResults_aux fuel (stepDepth depth op) [] rest

private theorem peepOps_allResults (depth : Option Nat) (known : List (AV × AV))
    (fuel : Nat) (ops : List (Op Expr)) :
    allResults (peepOps depth known fuel ops) = allResults ops :=
  peepOps_allResults_aux fuel depth known ops

private theorem varsList_push_sub {k : Aligned Expr} {v : Var} :
    v ∈ Expr.varsList ((Op.push true k).blank.encode Expr.const) →
      v ∈ Expr.varsList ((Op.push false k).blank.encode Expr.const) := by
  intro h
  simpa [Op.blank, Op.encode, Aligned.encode, Expr.varsList, Expr.vars] using h

private theorem peepOps_vars_sub_aux : ∀ (fuel : Nat) (depth : Option Nat) (known : List (AV × AV))
    (ops : List (Op Expr)) (v : Var),
    v ∈ (peepOps depth known fuel ops).flatMap (fun op => Expr.varsList (op.blank.encode Expr.const)) →
    v ∈ ops.flatMap (fun op => Expr.varsList (op.blank.encode Expr.const))
  | 0, _, _, _, _, h => h
  | _ + 1, _, _, [], _, h => h
  | fuel + 1, depth, known, ops, v, h => by
      refine peepOps_cases depth known fuel ops
        (fun out orig =>
          v ∈ out.flatMap (fun op => Expr.varsList (op.blank.encode Expr.const)) →
          v ∈ orig.flatMap (fun op => Expr.varsList (op.blank.encode Expr.const)))
        ?_ ?_ ?_ ?_ ?_ h
      · intro _ h0; exact h0
      · rintro rest _ h0
        rcases depth with _ | d
        · simp only [peepOps, Bool.false_eq_true, ite_false, List.flatMap_cons, List.mem_append] at h0
          rcases h0 with h0 | h0
          · exact List.mem_append_left _ h0
          · simp only [List.flatMap_cons]
            exact List.mem_append_right _ (peepOps_vars_sub_aux fuel (stepDepth none (.swap 0)) [] (.swap 0 :: rest) v h0)
        · by_cases h2 : 2 ≤ d
          · simp only [peepOps, h2, decide_true, ite_true] at h0
            simp only [List.flatMap_cons]
            exact List.mem_append_right _ (List.mem_append_right _ (peepOps_vars_sub_aux fuel (some d) known rest v h0))
          · simp only [peepOps, h2, decide_false, Bool.false_eq_true, ite_false, List.flatMap_cons,
              List.mem_append] at h0
            rcases h0 with h0 | h0
            · exact List.mem_append_left _ h0
            · simp only [List.flatMap_cons]
              exact List.mem_append_right _ (peepOps_vars_sub_aux fuel (stepDepth (some d) (.swap 0)) [] (.swap 0 :: rest) v h0)
      · rintro k val c n rest _ h0
        simp only [peepOps] at h0
        split at h0
        · next out heq =>
            by_cases hcnd : (!c && n == 1 && depth == some 3 && ruleCTailSafe rest) = true
            · simp only [hcnd, ite_true] at heq
              cases hck : constAV k <;> cases hcv : constAV val <;> simp only [hck, hcv] at heq
              · simp at heq
              · simp at heq
              · simp at heq
              · rename_i kv vv
                by_cases hany : (known.any fun p => p.1 == kv && p.2 == vv) = true
                · simp only [hany, ite_true, Option.some.injEq] at heq; subst heq
                  simp only [List.flatMap_cons]
                  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
                    (peepOps_vars_sub_aux fuel (some 3) known rest v h0)))
                · simp only [hany, Bool.false_eq_true, ite_false] at heq
                  by_cases hsame : alignedSame k val = true
                  · simp only [hsame, ite_true, Option.some.injEq] at heq; subst heq
                    simp only [List.flatMap_cons, Op.blank, Op.encode, Expr.varsList, Expr.vars,
                      List.mem_append, List.nil_append] at h0 ⊢
                    rcases h0 with h0 | h0
                    · exact Or.inl (by simpa [Aligned.encode] using h0)
                    · exact Or.inr (Or.inr (peepOps_vars_sub_aux fuel (some 3) _ rest v h0))
                  · simp only [hsame, Bool.false_eq_true, ite_false, Option.some.injEq] at heq; subst heq
                    simp only [List.flatMap_cons, Op.blank, Op.encode, Expr.varsList, Expr.vars,
                      List.mem_append, List.nil_append] at h0 ⊢
                    rcases h0 with h0 | (h0 | h0)
                    · exact Or.inl h0
                    · exact Or.inr (Or.inl h0)
                    · exact Or.inr (Or.inr (peepOps_vars_sub_aux fuel (some 3) _ rest v h0))
            · simp [hcnd] at heq
        · split at h0 <;> simp only [List.flatMap_cons, Op.blank, Op.encode,
            Expr.varsList, Expr.vars, List.mem_append, List.nil_append] at h0 ⊢
          · rcases h0 with h0 | h0
            · exact Or.inl (by simpa [Aligned.encode] using h0)
            · exact Or.inr (Or.inr (peepOps_vars_sub_aux fuel _ [] rest v h0))
          · rcases h0 with h0 | (h0 | h0)
            · exact Or.inl h0
            · exact Or.inr (Or.inl h0)
            · exact Or.inr (Or.inr (peepOps_vars_sub_aux fuel _ [] rest v h0))
      · rintro k' body _ h0
        simp only [peepOps] at h0
        split at h0
        · next out heq =>
            obtain ⟨kv', mid, rest₂, rfl, rfl⟩ := tryChild_eq_some heq
            simp only [List.flatMap_cons, List.flatMap_append, List.mem_append, List.flatMap_nil,
              List.append_nil] at h0 ⊢
            rcases h0 with ((h0 | h0) | h0) | h0
            · exact Or.inl h0
            · exact Or.inr (Or.inl (Or.inl h0))
            · exact Or.inr (Or.inl (Or.inr h0))
            · exact Or.inr (Or.inr (peepOps_vars_sub_aux fuel (some 3) _ rest₂ v h0))
        · simp only [List.flatMap_cons, List.mem_append] at h0 ⊢
          rcases h0 with h0 | h0
          · exact Or.inl h0
          · exact Or.inr (peepOps_vars_sub_aux fuel _ [] body v h0)
      · rintro op rest _ _ h0
        simp only [List.flatMap_cons, List.mem_append] at h0 ⊢
        rcases h0 with h0 | h0
        · exact Or.inl h0
        · exact Or.inr (peepOps_vars_sub_aux fuel (stepDepth depth op) [] rest v h0)

private theorem peepOps_vars_sub (depth : Option Nat) (known : List (AV × AV))
    (fuel : Nat) (ops : List (Op Expr)) (v : Var)
    (h : v ∈ (peepOps depth known fuel ops).flatMap (fun op => Expr.varsList (op.blank.encode Expr.const))) :
    v ∈ ops.flatMap (fun op => Expr.varsList (op.blank.encode Expr.const)) :=
  peepOps_vars_sub_aux fuel depth known ops v h

private def dropStepNext (curD : Option Nat) (pending : List (Nat × Nat)) (op : Op Expr) :
    Option Nat × List (Nat × Nat) :=
  match curD with
  | none => (none, decPending pending)
  | some d =>
      match op with
      | .jmp k => (none, (k, d) :: decPending pending)
      | .branch k => (some (d - 1), (k, d - 1) :: decPending pending)
      | _ => (some (stepMinDepth d op), decPending pending)

private theorem dropJumpSafeSwap0_succ_nil (curD : Option Nat) (pending : List (Nat × Nat)) (fuel : Nat) :
    dropJumpSafeSwap0 curD pending (fuel + 1) [] = [] := by
  unfold dropJumpSafeSwap0; rfl

private theorem dropJumpSafeSwap0_succ_swap_ok (curD : Option Nat) (pending : List (Nat × Nat))
    (fuel d : Nat) (rest : List (Op Expr))
    (h1 : (drainPending curD pending).1 = some d) (hd : 2 ≤ d) (h2 : (drainPending curD pending).2 = []) :
    dropJumpSafeSwap0 curD pending (fuel + 1) (.swap 0 :: .swap 0 :: rest) =
      dropJumpSafeSwap0 (some d) [] fuel rest := by
  generalize hR : dropJumpSafeSwap0 (some d) [] fuel rest = rhs
  unfold dropJumpSafeSwap0
  rcases hdp : drainPending curD pending with ⟨c, p⟩
  rw [hdp] at h1 h2
  dsimp only at h1 h2 ⊢
  subst h1; subst h2
  simp [hd, hR]

private theorem dropJumpSafeSwap0_succ_swap_fail (curD : Option Nat) (pending : List (Nat × Nat))
    (fuel : Nat) (rest : List (Op Expr))
    (hf : ((drainPending curD pending).2.isEmpty &&
      match (drainPending curD pending).1 with | some d => 2 ≤ d | none => false) = false) :
    dropJumpSafeSwap0 curD pending (fuel + 1) (.swap 0 :: .swap 0 :: rest) =
      .swap 0 :: dropJumpSafeSwap0
        (dropStepNext (drainPending curD pending).1 (drainPending curD pending).2 (.swap 0)).1
        (dropStepNext (drainPending curD pending).1 (drainPending curD pending).2 (.swap 0)).2
        fuel (.swap 0 :: rest) := by
  generalize hR : dropJumpSafeSwap0
    (dropStepNext (drainPending curD pending).1 (drainPending curD pending).2 (.swap 0)).1
    (dropStepNext (drainPending curD pending).1 (drainPending curD pending).2 (.swap 0)).2
    fuel (.swap 0 :: rest) = rhs
  unfold dropJumpSafeSwap0
  rcases hdp : drainPending curD pending with ⟨c, p⟩
  rw [hdp] at hf
  rw [← hR, hdp]
  cases c with
  | none => simp [dropStepNext]
  | some d =>
      dsimp only at hf ⊢
      simp [hf, dropStepNext]

private theorem dropJumpSafeSwap0_succ_other (curD : Option Nat) (pending : List (Nat × Nat))
    (fuel : Nat) (op : Op Expr) (rest : List (Op Expr))
    (hns : ∀ r2, op :: rest ≠ .swap 0 :: .swap 0 :: r2) :
    dropJumpSafeSwap0 curD pending (fuel + 1) (op :: rest) =
      op :: dropJumpSafeSwap0
        (dropStepNext (drainPending curD pending).1 (drainPending curD pending).2 op).1
        (dropStepNext (drainPending curD pending).1 (drainPending curD pending).2 op).2
        fuel rest := by
  generalize hR : dropJumpSafeSwap0
    (dropStepNext (drainPending curD pending).1 (drainPending curD pending).2 op).1
    (dropStepNext (drainPending curD pending).1 (drainPending curD pending).2 op).2
    fuel rest = rhs
  unfold dropJumpSafeSwap0
  rcases hdp : drainPending curD pending with ⟨c, p⟩
  rw [← hR, hdp]
  dsimp only
  cases op with
  | swap n =>
      cases n with
      | succ _ => cases c <;> rfl
      | zero =>
          cases rest with
          | nil => cases c <;> rfl
          | cons o2 r2 =>
              cases o2 with
              | swap n2 =>
                  cases n2 with
                  | zero => exact False.elim (hns r2 rfl)
                  | succ _ => cases c <;> rfl
              | _ => cases c <;> rfl
  | _ => cases c <;> rfl

private theorem dropJumpSafeSwap0_cases (curD : Option Nat) (pending : List (Nat × Nat)) (fuel : Nat)
    (ops : List (Op Expr)) (P : List (Op Expr) → List (Op Expr) → Prop)
    (h_nil : ops = [] → P [] [])
    (h_drop : ∀ d rest, ops = .swap 0 :: .swap 0 :: rest →
      (drainPending curD pending).1 = some d → 2 ≤ d → (drainPending curD pending).2 = [] →
      P (dropJumpSafeSwap0 (some d) [] fuel rest) (.swap 0 :: .swap 0 :: rest))
    (h_emit : ∀ op rest, ops = op :: rest →
      P (op :: dropJumpSafeSwap0 (dropStepNext (drainPending curD pending).1 (drainPending curD pending).2 op).1
          (dropStepNext (drainPending curD pending).1 (drainPending curD pending).2 op).2 fuel rest)
        (op :: rest)) :
    P (dropJumpSafeSwap0 curD pending (fuel + 1) ops) ops := by
  cases ops with
  | nil =>
      rw [dropJumpSafeSwap0_succ_nil]
      exact h_nil rfl
  | cons op rest =>
      by_cases hswap : ∃ r2, op :: rest = .swap 0 :: .swap 0 :: r2
      · rcases hswap with ⟨r2, heq⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        cases hok : ((drainPending curD pending).2.isEmpty &&
            match (drainPending curD pending).1 with | some d => 2 ≤ d | none => false) with
        | true =>
            have hok' := hok
            simp only [Bool.and_eq_true, List.isEmpty_iff] at hok'
            obtain ⟨hp1, hd⟩ := hok'
            cases hcd : (drainPending curD pending).1 with
            | none => rw [hcd] at hd; cases hd
            | some d =>
                rw [hcd] at hd
                simp only [decide_eq_true_eq] at hd
                rw [dropJumpSafeSwap0_succ_swap_ok curD pending fuel d r2 hcd hd hp1]
                exact h_drop d r2 rfl hcd hd hp1
        | false =>
            rw [dropJumpSafeSwap0_succ_swap_fail curD pending fuel r2 hok]
            exact h_emit (.swap 0) (.swap 0 :: r2) rfl
      · rw [dropJumpSafeSwap0_succ_other curD pending fuel op rest (fun r2 h => hswap ⟨r2, h⟩)]
        exact h_emit op rest rfl

private theorem dropJumpSafeSwap0_allResults :
    ∀ (fuel : Nat) (curD : Option Nat) (pending : List (Nat × Nat)) (ops : List (Op Expr)),
      allResults (dropJumpSafeSwap0 curD pending fuel ops) = allResults ops
  | 0, _, _, _ => rfl
  | fuel + 1, curD, pending, ops => by
      apply dropJumpSafeSwap0_cases curD pending fuel ops (fun a b => allResults a = allResults b)
      · intro _; rfl
      · intro d rest _ _ _ _
        simp only [allResults, List.flatMap_cons, Op.results, List.nil_append]
        exact dropJumpSafeSwap0_allResults fuel (some d) [] rest
      · intro op rest _
        simp only [allResults, List.flatMap_cons]
        change op.results ++ allResults (dropJumpSafeSwap0 _ _ fuel rest) = op.results ++ allResults rest
        rw [dropJumpSafeSwap0_allResults fuel]

private theorem dropJumpSafeSwap0_vars_sub :
    ∀ (fuel : Nat) (curD : Option Nat) (pending : List (Nat × Nat)) (ops : List (Op Expr)) (v : Var),
      v ∈ (dropJumpSafeSwap0 curD pending fuel ops).flatMap (fun op => Expr.varsList (op.blank.encode Expr.const)) →
      v ∈ ops.flatMap (fun op => Expr.varsList (op.blank.encode Expr.const))
  | 0, _, _, _, _, h => h
  | fuel + 1, curD, pending, ops, v, hv => by
      have hmem := dropJumpSafeSwap0_cases curD pending fuel ops
        (fun a b => v ∈ a.flatMap (fun op => Expr.varsList (op.blank.encode Expr.const)) →
          v ∈ b.flatMap (fun op => Expr.varsList (op.blank.encode Expr.const)))
        (fun _ h => h)
        (fun d rest _ _ _ _ h => by
          have ih := dropJumpSafeSwap0_vars_sub fuel (some d) [] rest v h
          simp only [List.flatMap_cons, List.mem_append]
          exact Or.inr (Or.inr ih))
        (fun op rest _ h => by
          simp only [List.flatMap_cons, List.mem_append] at h ⊢
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (dropJumpSafeSwap0_vars_sub fuel _ _ rest v h))
      exact hmem hv

private theorem dropJumpSafeSwap0_props (p : Prims) (env : Env) :
    ∀ (fuel : Nat) (curD : Option Nat) (pending : List (Nat × Nat)) (ops : List (Op Expr)),
      (Exec.request p env (dropJumpSafeSwap0 curD pending fuel ops)).isSome = (Exec.request p env ops).isSome ∧
      ((Exec.request p env (dropJumpSafeSwap0 curD pending fuel ops)).bind (List.mapM Op.toR)).isSome =
        ((Exec.request p env ops).bind (List.mapM Op.toR)).isSome ∧
      (∀ act, (ledgerGroups p env act (dropJumpSafeSwap0 curD pending fuel ops)).isSome =
        (ledgerGroups p env act ops).isSome) ∧
      (∀ reqP reqO, Exec.request p env (dropJumpSafeSwap0 curD pending fuel ops) = some reqP →
        Exec.request p env ops = some reqO → popeqAligns reqP = popeqAligns reqO)
  | 0, _, _, _ => ⟨rfl, rfl, fun _ => rfl, fun _ _ h1 h2 => by simp only [dropJumpSafeSwap0] at h1; rw [h1] at h2; cases h2; rfl⟩
  | fuel + 1, curD, pending, ops => by
      apply dropJumpSafeSwap0_cases curD pending fuel ops (fun a b =>
        (Exec.request p env a).isSome = (Exec.request p env b).isSome ∧
        ((Exec.request p env a).bind (List.mapM Op.toR)).isSome = ((Exec.request p env b).bind (List.mapM Op.toR)).isSome ∧
        (∀ act, (ledgerGroups p env act a).isSome = (ledgerGroups p env act b).isSome) ∧
        (∀ reqP reqO, Exec.request p env a = some reqP → Exec.request p env b = some reqO → popeqAligns reqP = popeqAligns reqO))
      · intro _; exact ⟨rfl, rfl, fun _ => rfl, fun _ _ h1 h2 => by rw [h1] at h2; cases h2; rfl⟩
      · intro d rest _ _ _ _
        have ih := dropJumpSafeSwap0_props p env fuel (some d) [] rest
        have hsw := request_swap0_swap0 p env
        rw [show (.swap 0 :: .swap 0 :: rest : List (Op Expr)) = [.swap 0, .swap 0] ++ rest from rfl]
        have h1 : (Exec.request p env (dropJumpSafeSwap0 (some d) [] fuel rest)).isSome =
            (Exec.request p env ([.swap 0, .swap 0] ++ rest)).isSome := by
          rw [request_append, hsw.1]
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          cases hre : Exec.request p env rest <;> simp [hre, ih.1]
        have h2 : ((Exec.request p env (dropJumpSafeSwap0 (some d) [] fuel rest)).bind (List.mapM Op.toR)).isSome =
            ((Exec.request p env ([.swap 0, .swap 0] ++ rest)).bind (List.mapM Op.toR)).isSome := by
          rw [request_append_map_toR, hsw.2.1, Option.bind_some]
          cases hrt : (Exec.request p env rest).bind (List.mapM Op.toR) <;> simp [hrt, ih.2.1]
        have h3 : ∀ act, (ledgerGroups p env act (dropJumpSafeSwap0 (some d) [] fuel rest)).isSome =
            (ledgerGroups p env act ([.swap 0, .swap 0] ++ rest)).isSome := fun act => by
          rw [ledgerGroups_append]
          cases act
          · obtain ⟨g0, hg0⟩ := Option.isSome_iff_exists.mp hsw.2.2.2
            rw [hg0]
            cases hlg : ledgerGroups p env false rest <;> simp [hlg, ih.2.2.1 false]
          · obtain ⟨g1, hg1⟩ := Option.isSome_iff_exists.mp hsw.2.2.1
            rw [hg1]
            cases hlg : ledgerGroups p env true rest <;> simp [hlg, ih.2.2.1 true]
        have h4 : ∀ reqP reqO, Exec.request p env (dropJumpSafeSwap0 (some d) [] fuel rest) = some reqP →
            Exec.request p env ([.swap 0, .swap 0] ++ rest) = some reqO → popeqAligns reqP = popeqAligns reqO := by
          intro reqP reqO hP hO
          rw [request_append, hsw.1] at hO
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hO
          obtain ⟨rR, hrR, hcat⟩ := bind_some_elim hO
          simp only [Option.some.injEq] at hcat
          subst hcat
          have hal : popeqAligns [.swap 0, .swap 0] = [] := rfl
          rw [request_popeqAligns_append, hal, List.nil_append]
          exact ih.2.2.2 reqP rR hP hrR
        exact ⟨h1, h2, h3, h4⟩
      · intro op rest _
        have ih := dropJumpSafeSwap0_props p env fuel
          (dropStepNext (drainPending curD pending).1 (drainPending curD pending).2 op).1
          (dropStepNext (drainPending curD pending).1 (drainPending curD pending).2 op).2 rest
        rw [show (op :: dropJumpSafeSwap0 _ _ fuel rest : List (Op Expr)) =
            [op] ++ dropJumpSafeSwap0 _ _ fuel rest from rfl,
          show (op :: rest : List (Op Expr)) = [op] ++ rest from rfl]
        exact request_cons_drop_step p env [op] [op] _ rest rfl rfl (fun _ => rfl)
          (fun _ _ h1 h2 => by rw [h1] at h2; cases h2; rfl) ih.1 ih.2.1 ih.2.2.1 ih.2.2.2

private theorem stepDepth_some_elim {d req : Nat} {delta : Int} {res : Nat}
    (h : (if req ≤ d then if (0 : Int) ≤ (d : Int) + delta then some ((d : Int) + delta).toNat else none else none) = some res) :
    req ≤ d ∧ (0 : Int) ≤ (d : Int) + delta ∧ res = ((d : Int) + delta).toNat := by
  by_cases h1 : req ≤ d <;> by_cases h2 : (0 : Int) ≤ (d : Int) + delta <;> simp [h1, h2] at h
  exact ⟨h1, h2, h.symm⟩

private theorem stepMinDepth_le_of_stepDepth {op : Op Expr} {d sLen res : Nat}
    (hd : d ≤ sLen) (hsd : stepDepth (some sLen) op = some res) :
    stepMinDepth d op ≤ res := by
  cases op with
  | branch _ | jmp _ => simp [stepDepth] at hsd
  | lt | eq | add | sub | and | or | member | rem _ | concat _ | concatCached _ | idxStack _ =>
      simp only [stepDepth, opStackEffect] at hsd
      obtain ⟨_, _, rfl⟩ := stepDepth_some_elim hsd
      simp only [stepMinDepth]; omega
  | type | size | neg | root | addi _ | subi _ | swap _ =>
      simp only [stepDepth, opStackEffect] at hsd
      obtain ⟨_, _, rfl⟩ := stepDepth_some_elim hsd
      simp only [stepMinDepth]; omega
  | log | pop | popeq _ _ _ =>
      simp only [stepDepth, opStackEffect] at hsd
      obtain ⟨_, _, rfl⟩ := stepDepth_some_elim hsd
      simp only [stepMinDepth]; omega
  | push _ _ | pushNull _ | pushState _ _ | dup _ =>
      simp only [stepDepth, opStackEffect] at hsd
      obtain ⟨_, _, rfl⟩ := stepDepth_some_elim hsd
      simp only [stepMinDepth]; omega
  | ckpt =>
      simp only [stepDepth, opStackEffect] at hsd
      obtain ⟨_, _, rfl⟩ := stepDepth_some_elim hsd
      simp only [stepMinDepth]; omega
  | idx _ pushPath path =>
      simp only [stepDepth, opStackEffect] at hsd
      obtain ⟨_, _, rfl⟩ := stepDepth_some_elim hsd
      simp only [stepMinDepth]; cases pushPath <;> simp <;> omega
  | ins _ n =>
      simp only [stepDepth, opStackEffect] at hsd
      obtain ⟨h1, _, rfl⟩ := stepDepth_some_elim hsd
      simp only [stepMinDepth]; omega

private theorem exec_stepMinDepth_le {p : Prims} {env : Env} {op : Op Expr} {op' : Op Fr} {r : ROp}
    (H : Hooks) {s s' : VmState} {k d : Nat}
    (hm : op.mapM (Expr.eval p env) = some op') (hr : Op.toR (Exec.blank op') = some r)
    (hx : r.exec H s = some (s', k)) (hd : d ≤ s.stack.length) :
    (∀ j, op = .jmp j → s' = s ∧ k = j) ∧
    (∀ j, op = .branch j → d - 1 ≤ s'.stack.length ∧ (k = 0 ∨ k = j)) ∧
    ((∀ j, op ≠ .jmp j) → (∀ j, op ≠ .branch j) → stepMinDepth d op ≤ s'.stack.length ∧ k = 0) := by
  refine ⟨fun j heq => ?_, fun j heq => ?_, fun hj hb => ?_⟩
  · subst heq
    simp [Op.mapM] at hm; subst hm
    simp [Exec.blank, Op.toR] at hr; subst hr
    simp [ROp.exec, ROp.stackReq] at hx
    exact ⟨hx.1.symm, hx.2.symm⟩
  · subst heq
    simp [Op.mapM] at hm; subst hm
    simp [Exec.blank, Op.toR] at hr; subst hr
    unfold ROp.exec at hx
    simp only [ROp.stackReq, Option.bind_eq_bind] at hx
    by_cases hlen : s.stack.length < 1
    · simp [hlen] at hx
    · simp only [hlen, ite_false] at hx
      obtain ⟨⟨v, s1⟩, hp, hfin⟩ := bind_some_elim hx
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
      obtain ⟨rfl, rfl⟩ := hfin
      obtain ⟨_, hl⟩ := popCell_length hp
      refine ⟨by omega, ?_⟩
      by_cases ha : v.atoms = [0] <;> simp [ha]
  · cases op with
    | jmp j => exact absurd rfl (hj j)
    | branch j => exact absurd rfl (hb j)
    | _ =>
        obtain ⟨hk0, hsd⟩ := stepDepth_sound H (by rfl) hm hr hx
        exact ⟨stepMinDepth_le_of_stepDepth hd hsd, hk0⟩

private def DropSound (H : Hooks) (curD : Option Nat) (pending : List (Nat × Nat))
    (rops rops' : List ROp) : Prop :=
  (∀ d, curD = some d → ∀ s : VmState, d ≤ s.stack.length → s.stack.length ≤ maxStackHeight →
    runR H rops' s = runR H rops s) ∧
  (∀ dist d, (dist, d) ∈ pending →
    (dist ≤ rops'.length ↔ dist ≤ rops.length) ∧
    ∀ s : VmState, d ≤ s.stack.length → s.stack.length ≤ maxStackHeight →
      runR H (rops'.drop dist) s = runR H (rops.drop dist) s)

private theorem joinMinDepth_le_left : ∀ curD d d₁,
    joinMinDepth curD (some d) = some d₁ → d₁ ≤ d
  | none, _, _, h => by simp [joinMinDepth] at h; omega
  | some _, _, _, h => by simp [joinMinDepth] at h; omega

private theorem joinMinDepth_le_right : ∀ curD d₀ d d₁,
    curD = some d₀ → joinMinDepth curD (some d) = some d₁ → d₁ ≤ d₀
  | none, _, _, _, h, _ => by cases h
  | some _, _, _, _, rfl, h => by simp [joinMinDepth] at h; omega

private theorem drainPending_props (curD : Option Nat) (pending : List (Nat × Nat)) :
    let (curD₁, pending₁) := drainPending curD pending
    (∀ d₀, curD = some d₀ → ∃ d₁, curD₁ = some d₁ ∧ d₁ ≤ d₀) ∧
    (∀ d, (0, d) ∈ pending → ∃ d₁, curD₁ = some d₁ ∧ d₁ ≤ d) ∧
    (∀ dist d, (dist, d) ∈ pending → dist ≠ 0 → (dist, d) ∈ pending₁) ∧
    (∀ dist d, (dist, d) ∈ pending₁ → dist ≠ 0) := by
  induction pending with
  | nil =>
      simp only [drainPending]
      exact ⟨fun d₀ h => ⟨d₀, h, Nat.le_refl _⟩, fun _ h => by simp at h,
        fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  | cons p ps ih =>
      obtain ⟨dist, d⟩ := p
      dsimp only [drainPending]
      rcases hdp : drainPending curD ps with ⟨curD', ps'⟩
      simp only [hdp] at ih ⊢
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
      by_cases h0 : dist = 0
      · subst h0
        simp only [beq_self_eq_true, ite_true]
        refine ⟨fun d₀ hd0 => ?_, fun d₀ hm => ?_, fun di d₀ hm hne => ?_, ih4⟩
        · obtain ⟨d', hc', hle'⟩ := ih1 d₀ hd0
          cases hjm : joinMinDepth curD' (some d) with
          | none => rw [hc'] at hjm; simp [joinMinDepth] at hjm
          | some d₁ => exact ⟨d₁, rfl, Nat.le_trans (joinMinDepth_le_right curD' d' d d₁ hc' hjm) hle'⟩
        · simp only [List.mem_cons, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩ | hm
          · cases hjm : joinMinDepth curD' (some d₀) with
            | none => cases curD' <;> simp [joinMinDepth] at hjm
            | some d₁ => exact ⟨d₁, rfl, joinMinDepth_le_left curD' d₀ d₁ hjm⟩
          · obtain ⟨d', hc', hle'⟩ := ih2 d₀ hm
            cases hjm : joinMinDepth curD' (some d) with
            | none => rw [hc'] at hjm; simp [joinMinDepth] at hjm
            | some d₁ => exact ⟨d₁, rfl, Nat.le_trans (joinMinDepth_le_right curD' d' d d₁ hc' hjm) hle'⟩
        · simp only [List.mem_cons, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, _⟩ | hm
          · exact absurd rfl hne
          · exact ih3 di d₀ hm hne
      · simp only [beq_iff_eq, h0, ite_false]
        refine ⟨ih1, fun d₀ hm => ?_, fun di d₀ hm hne => ?_, fun di d₀ hm => ?_⟩
        · simp only [List.mem_cons, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, _⟩ | hm
          · exact absurd rfl h0
          · exact ih2 d₀ hm
        · simp only [List.mem_cons] at hm
          rcases hm with h_eq | hm
          · simp [h_eq]
          · exact List.mem_cons_of_mem _ (ih3 di d₀ hm hne)
        · simp only [List.mem_cons, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, _⟩ | hm
          · exact h0
          · exact ih4 di d₀ hm

private theorem dropSound_of_drainPending (H : Hooks) (curD : Option Nat) (pending : List (Nat × Nat))
    (rops rops' : List ROp)
    (h : DropSound H (drainPending curD pending).1 (drainPending curD pending).2 rops rops') :
    DropSound H curD pending rops rops' := by
  have hdp := drainPending_props curD pending
  dsimp only at hdp
  obtain ⟨h1, h2, h3, _⟩ := hdp
  refine ⟨fun d₀ hc s hs hm => ?_, fun dist d hmem => ?_⟩
  · obtain ⟨d₁, hc₁, hle⟩ := h1 d₀ hc
    exact h.1 d₁ hc₁ s (Nat.le_trans hle hs) hm
  · by_cases h0 : dist = 0
    · subst h0
      refine ⟨by simp, fun s hs hm => ?_⟩
      obtain ⟨d₁, hc₁, hle⟩ := h2 d hmem
      simp only [List.drop_zero]
      exact h.1 d₁ hc₁ s (Nat.le_trans hle hs) hm
    · exact h.2 dist d (h3 dist d hmem h0)

private theorem decPending_mem_of {dist d : Nat} {pending : List (Nat × Nat)}
    (hmem : (dist + 1, d) ∈ pending) : (dist, d) ∈ decPending pending :=
  List.mem_map.mpr ⟨(dist + 1, d), hmem, by simp⟩

private theorem dropStepNext_nonJump {curD : Option Nat} {pending : List (Nat × Nat)} {d : Nat}
    {op : Op Expr} (hc : curD = some d) (hj : ∀ j, op ≠ .jmp j) (hb : ∀ j, op ≠ .branch j) :
    (dropStepNext curD pending op).1 = some (stepMinDepth d op) := by
  cases op <;> simp only [dropStepNext, hc]
  · exact absurd rfl (hb _)
  · exact absurd rfl (hj _)

private theorem emit_head_sound {p : Prims} {env : Env} (H : Hooks)
    (curD₁ : Option Nat) (pending₁ : List (Nat × Nat))
    (op : Op Expr) (op' : Op Fr) (r0 : ROp) (rrest rrest' : List ROp)
    (hm : op.mapM (Expr.eval p env) = some op') (hr : Op.toR (Exec.blank op') = some r0)
    (hn0 : ∀ dist d, (dist, d) ∈ pending₁ → dist ≠ 0)
    (hnext : DropSound H (dropStepNext curD₁ pending₁ op).1 (dropStepNext curD₁ pending₁ op).2 rrest rrest') :
    DropSound H curD₁ pending₁ (r0 :: rrest) (r0 :: rrest') := by
  refine ⟨fun d hc s hd hms => ?_, fun dist d hmem => ?_⟩
  · rw [runR_cons H r0 rrest' s, runR_cons H r0 rrest s]
    cases hx : r0.exec H s with
    | none => rfl
    | some pk =>
        obtain ⟨s', k⟩ := pk
        simp only [Option.bind_some]
        have hmd := exec_stepMinDepth_le H hm hr hx hd
        by_cases hmx : maxStackHeight < s'.stack.length
        · have hklen : (k ≤ rrest'.length ↔ k ≤ rrest.length) := by
            cases op with
            | jmp j =>
                obtain ⟨_, rfl⟩ := hmd.1 j rfl
                exact (hnext.2 k d (by simp [dropStepNext, hc])).1
            | branch j =>
                rcases (hmd.2.1 j rfl).2 with rfl | rfl
                · simp
                · exact (hnext.2 k (d - 1) (by simp [dropStepNext, hc])).1
            | _ =>
                have hk0 := (hmd.2.2 (fun _ h => by cases h) (fun _ h => by cases h)).2
                subst hk0; simp
          by_cases hgt : k > rrest'.length
          · have hgt2 : k > rrest.length := by omega
            simp [hgt, hgt2]
          · have hgt2 : ¬ k > rrest.length := by omega
            simp [hgt, hgt2, hmx]
        · have hle_max : s'.stack.length ≤ maxStackHeight := Nat.le_of_not_lt hmx
          cases op with
          | jmp j =>
              obtain ⟨hs_eq, hk_eq⟩ := hmd.1 j rfl
              subst hs_eq
              rw [hk_eq]
              have hj := hnext.2 j d (by simp [dropStepNext, hc])
              by_cases hgt : j > rrest'.length
              · have hgt2 : j > rrest.length := by omega
                rw [ite_eq_left hgt, ite_eq_left hgt2]
              · have hgt2 : ¬ j > rrest.length := by omega
                rw [ite_eq_right hgt, ite_eq_right hgt2]
                simp only [hmx, ite_false]
                exact hj.2 s' hd hms
          | branch j =>
              obtain ⟨hds, hk⟩ := hmd.2.1 j rfl
              rcases hk with rfl | hk_eq
              · simp only [Nat.not_lt_zero, ite_false, List.drop_zero, hmx]
                exact hnext.1 (d - 1) (by simp [dropStepNext, hc]) s' hds hle_max
              · rw [hk_eq]
                have hj := hnext.2 j (d - 1) (by simp [dropStepNext, hc])
                by_cases hgt : j > rrest'.length
                · have hgt2 : j > rrest.length := by omega
                  rw [ite_eq_left hgt, ite_eq_left hgt2]
                · have hgt2 : ¬ j > rrest.length := by omega
                  rw [ite_eq_right hgt, ite_eq_right hgt2]
                  simp only [hmx, ite_false]
                  exact hj.2 s' hds hle_max
          | _ =>
              obtain ⟨hsd, hk0⟩ := hmd.2.2 (fun _ h => by cases h) (fun _ h => by cases h)
              subst hk0
              simp only [Nat.not_lt_zero, ite_false, List.drop_zero, hmx]
              exact hnext.1 _ (dropStepNext_nonJump hc (fun _ h => by cases h) (fun _ h => by cases h)) s' hsd hle_max
  · have hne := hn0 dist d hmem
    cases dist with
    | zero => exact absurd rfl hne
    | succ m =>
        have hmem_dec : (m, d) ∈ decPending pending₁ := decPending_mem_of hmem
        have hmem_next : (m, d) ∈ (dropStepNext curD₁ pending₁ op).2 := by
          cases curD₁ with
          | none => simpa [dropStepNext] using hmem_dec
          | some _ => cases op <;> simp [dropStepNext, hmem_dec]
        have hih := hnext.2 m d hmem_next
        simp only [List.length_cons, Nat.succ_le_succ_iff, List.drop_succ_cons]
        exact hih

private theorem dropJumpSafeSwap0_sound (p : Prims) (env : Env) (H : Hooks) :
    ∀ (fuel : Nat) (curD : Option Nat) (pending : List (Nat × Nat))
      (ops : List (Op Expr)) (rops rops' : List ROp),
      (Exec.request p env ops).bind (List.mapM Op.toR) = some rops →
      (Exec.request p env (dropJumpSafeSwap0 curD pending fuel ops)).bind (List.mapM Op.toR) = some rops' →
      DropSound H curD pending rops rops'
  | 0, _, _, _, rops, rops', h1, h2 => by
      dsimp only [dropJumpSafeSwap0] at h2
      rw [h1] at h2; cases h2
      exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => ⟨Iff.rfl, fun _ _ _ => rfl⟩⟩
  | fuel + 1, curD, pending, ops, rops, rops', h1, h2 => by
      apply dropSound_of_drainPending
      have hdp := drainPending_props curD pending
      dsimp only at hdp
      refine (dropJumpSafeSwap0_cases curD pending fuel ops (fun a b =>
        (Exec.request p env b).bind (List.mapM Op.toR) = some rops →
        (Exec.request p env a).bind (List.mapM Op.toR) = some rops' →
        DropSound H (drainPending curD pending).1 (drainPending curD pending).2 rops rops')
        ?_ ?_ ?_) h1 h2
      · intro hnil hr1 hr2
        subst hnil
        simp [Exec.request] at hr1 hr2; subst hr1; subst hr2
        exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => ⟨Iff.rfl, fun _ _ _ => rfl⟩⟩
      · intro d rest heq hcur hd2 hpend hr1 hr2
        subst heq
        have hsw := request_swap0_swap0 p env
        rw [show (.swap 0 :: .swap 0 :: rest : List (Op Expr)) = [.swap 0, .swap 0] ++ rest from rfl,
          request_append_map_toR, hsw.2.1, Option.bind_some] at hr1
        obtain ⟨rrest, hrest, rfl⟩ := Option.map_eq_some_iff.mp hr1
        have ih := dropJumpSafeSwap0_sound p env H fuel (some d) [] rest rrest rops' hrest hr2
        refine ⟨fun d' hc' s hs hms => ?_, fun _ _ hm => by rw [hpend] at hm; cases hm⟩
        rw [hcur] at hc'; injection hc' with hc''; subst hc''
        simp only [List.cons_append, List.nil_append]
        rw [ih.1 d rfl s hs hms, ruleB_runR H rrest s (Nat.le_trans hd2 hs) hms]
      · intro op rest heq hr1 hr2
        subst heq
        rw [show (op :: rest : List (Op Expr)) = [op] ++ rest from rfl,
          request_append_map_toR] at hr1
        let st2 := dropStepNext (drainPending curD pending).1 (drainPending curD pending).2 op
        rw [show (op :: dropJumpSafeSwap0 st2.1 st2.2 fuel rest : List (Op Expr)) =
            [op] ++ dropJumpSafeSwap0 st2.1 st2.2 fuel rest from rfl,
          request_append_map_toR] at hr2
        obtain ⟨r0_l, hr0l, hrest1⟩ := bind_some_elim hr1
        obtain ⟨r0_l', hr0l', hrest2⟩ := bind_some_elim hr2
        rw [hr0l] at hr0l'; injection hr0l' with hreq; subst hreq
        obtain ⟨rrest, hrrest, rfl⟩ := Option.map_eq_some_iff.mp hrest1
        obtain ⟨rrest', hrrest', rfl⟩ := Option.map_eq_some_iff.mp hrest2
        have hdec : ∃ op' r0, op.mapM (Expr.eval p env) = some op' ∧ Op.toR (Exec.blank op') = some r0 ∧ r0_l = [r0] := by
          simp only [Exec.request, Option.bind_eq_bind] at hr0l
          cases hm0 : op.mapM (Expr.eval p env) with
          | none => simp [hm0] at hr0l
          | some op1 =>
              simp only [hm0, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
                Option.bind_some, Option.pure_def] at hr0l
              cases hto : Op.toR (Exec.blank op1) with
              | none => simp [hto] at hr0l
              | some r0 => simp only [hto, Option.bind_some, Option.some.injEq] at hr0l; exact ⟨op1, r0, rfl, hto, hr0l.symm⟩
        obtain ⟨op', r0, hopm, hto, rfl⟩ := hdec
        simp only [List.singleton_append]
        have ih := dropJumpSafeSwap0_sound p env H fuel st2.1 st2.2 rest rrest rrest' hrrest hrrest'
        exact emit_head_sound H _ _ op op' r0 rrest rrest' hopm hto hdp.2.2.2 ih

private theorem peepStmt_ledgerProblem {s : Stmt} (h : s.ledgerProblem = none) :
    (peepStmt s).ledgerProblem = none := by
  have hcheck : ∀ ops' : List (Op Expr),
      allResults ops' = allResults (match s with | .ledger _ _ ops => ops | _ => []) →
      (∀ v, v ∈ ops'.flatMap (fun (op : Op Expr) => Expr.varsList (op.blank.encode Expr.const)) →
        v ∈ (match s with | .ledger _ _ ops => ops | _ => []).flatMap (fun (op : Op Expr) => Expr.varsList (op.blank.encode Expr.const))) →
      ∀ g rs ops, s = .ledger g rs ops →
        (if ops'.isEmpty && !ops.isEmpty then Stmt.ledger g rs ops else Stmt.ledger g rs ops').ledgerProblem = none := by
    intro ops' hall hsub g rs ops hs
    subst hs
    by_cases hemp : (ops'.isEmpty && !ops.isEmpty) = true
    · simp only [hemp, ite_true]; exact h
    · simp only [hemp, Bool.false_eq_true, ite_false]
      simp only [Stmt.ledgerProblem, ledgerProblem] at h ⊢
      by_cases ha : (allResults ops == rs.map Expr.var) = true
      · by_cases hn : decide rs.Nodup = true
        · simp only [hall, ha, hn, Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
          cases hf : List.find? rs.contains
              (ops'.flatMap fun op => Expr.varsList (op.blank.encode Expr.const)) with
          | none => rfl
          | some w =>
              exfalso
              have hmem := List.mem_of_find?_eq_some hf
              have hw := List.find?_some hf
              have hsubw := hsub w hmem
              cases hf0 : List.find? rs.contains (ops.flatMap fun op => Expr.varsList (op.blank.encode Expr.const)) with
              | none =>
                  have := List.find?_eq_none.mp hf0 w hsubw
                  simp_all
              | some _ => simp [hf0] at h
        · simp [ha, hn] at h
      · simp [ha] at h
  cases s with
  | bind _ _ _ | assert _ _ | constrain _ _ | witness _ _ _ _ _ => exact h
  | ledger g rs ops =>
      unfold peepStmt
      by_cases hlen : ops.length ≤ 10000
      · simp only [hlen, ite_true]
        by_cases hnj : LedgerBatchPath.noJumps ops = true
        · simp only [hnj, ite_true]
          exact hcheck _ (peepOps_allResults (some 3) [] ops.length ops)
            (peepOps_vars_sub (some 3) [] ops.length ops) g rs ops rfl
        · simp only [hnj, Bool.false_eq_true, ite_false]
          exact hcheck _ (dropJumpSafeSwap0_allResults ops.length (some 3) [] ops)
            (dropJumpSafeSwap0_vars_sub ops.length (some 3) [] ops) g rs ops rfl
      · simp only [hlen, ite_false]; exact h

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

private theorem peepOps_ledgerOracle (p : Prims) (env : Env) (H : Hooks) (q : LedgerState)
    (ops : List (Op Expr)) (hnj : LedgerBatchPath.noJumps ops = true) :
    ((Exec.request p env (peepOps (some 3) [] ops.length ops)).bind (ledgerOracle H · q)) =
      ((Exec.request p env ops).bind (ledgerOracle H · q)) := by
  obtain ⟨h1, htoR, _, h3, h4⟩ := peepOps_spec p env ops.length ops (some 3) [] hnj
  have hm3 : q.vm.stack.length ≤ maxStackHeight := by
    rw [vm_eq]; simp [initStack, maxStackHeight]
  have hlen3 : q.vm.stack.length = 3 := by rw [vm_eq]; rfl
  have hvm := h4 H q.vm (vm_init_cacheKeys q) hm3 (fun d hd => by cases hd; exact hlen3) fun _ h => by cases h
  cases hreqB : Exec.request p env (peepOps (some 3) [] ops.length ops) <;>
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

private theorem dropJumpSafeSwap0_ledgerOracle (p : Prims) (env : Env) (H : Hooks) (q : LedgerState)
    (ops : List (Op Expr)) :
    ((Exec.request p env (dropJumpSafeSwap0 (some 3) [] ops.length ops)).bind (ledgerOracle H · q)) =
      ((Exec.request p env ops).bind (ledgerOracle H · q)) := by
  have hprops := dropJumpSafeSwap0_props p env ops.length (some 3) [] ops
  have hm3 : q.vm.stack.length ≤ maxStackHeight := by
    rw [vm_eq]; simp [initStack, maxStackHeight]
  have hlen3 : 3 ≤ q.vm.stack.length := by rw [vm_eq]; simp [initStack]
  cases hreqB : Exec.request p env (dropJumpSafeSwap0 (some 3) [] ops.length ops) <;>
    cases hreqO : Exec.request p env ops
  · rfl
  · have h1 := hprops.1; rw [hreqB, hreqO] at h1; cases h1
  · have h1 := hprops.1; rw [hreqB, hreqO] at h1; cases h1
  · rename_i reqB reqO
    simp only [Option.bind_some, ledgerOracle, Option.bind_eq_bind]
    have htoR := hprops.2.1
    simp only [hreqB, hreqO, Option.bind_some] at htoR
    cases htB : reqB.mapM Op.toR <;> cases htO : reqO.mapM Op.toR
    · rfl
    · rw [htB, htO] at htoR; cases htoR
    · rw [htB, htO] at htoR; cases htoR
    · rename_i rB rO
      have hsnd := dropJumpSafeSwap0_sound p env H ops.length (some 3) [] ops rO rB
        (by simp [hreqO, htO]) (by simp [hreqB, htB])
      have hvm := congrArg (Option.map (·.er [])) (hsnd.1 3 rfl q.vm hlen3 hm3)
      simp only [Option.bind_some]
      rw [query_of_er_eq H hvm]
      cases query H rO q with
      | none => rfl
      | some rq => simp only [Option.bind_some, hprops.2.2.2 reqB reqO hreqB hreqO]

private def SameObs {ω σ : Type} (s₁ s₂ : Exec.State ω σ) : Prop :=
  s₁.env = s₂.env ∧ s₁.priv = s₂.priv ∧ s₁.pub = s₂.pub ∧
    s₁.private_ = s₂.private_ ∧ s₁.ledger = s₂.ledger

private theorem peepStmt_step {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    (st : Stmt) {s₁ s₂ : Exec.State ω LedgerState} (hs : SameObs s₁ s₂) :
    match Exec.step p (oracles H w) s₁ (peepStmt st), Exec.step p (oracles H w) s₂ st with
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
      have hrewrite : ∀ ops' : List (Op Expr),
          (ops = [] → ops' = []) →
          (∀ env0 : Env, (Exec.request p env0 ops').isSome = (Exec.request p env0 ops).isSome) →
          (∀ env0 : Env, ∀ act, (ledgerGroups p env0 act ops').isSome = (ledgerGroups p env0 act ops).isSome) →
          ((Exec.request p s₂.env ops').bind ((oracles H w).ledger · s₂.ledger) =
            (Exec.request p s₂.env ops).bind ((oracles H w).ledger · s₂.ledger)) →
          match Exec.step p (oracles H w) s₁ (if ops'.isEmpty && !ops.isEmpty then .ledger g rs ops else .ledger g rs ops'),
              Exec.step p (oracles H w) s₂ (.ledger g rs ops) with
          | none, none => True
          | some s₁', some s₂' => SameObs s₁' s₂'
          | _, _ => False := by
        intro ops' hnil hreqEq hlgEq hor
        by_cases hempBad : (ops'.isEmpty && !ops.isEmpty) = true
        · simp only [hempBad, ite_true]; exact hkeep _
        · simp only [hempBad, Bool.false_eq_true, ite_false]
          have hempEq : ops'.isEmpty = ops.isEmpty := by
            cases ops with
            | nil => rw [hnil rfl]
            | cons a rest =>
                simp only [List.isEmpty_cons, Bool.not_false, Bool.and_true] at hempBad
                cases hp : ops' with
                | nil => rw [hp] at hempBad; cases hempBad rfl
                | cons _ _ => rfl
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
                              have his_env' := hlgEq env' false
                              cases hlg1 : ledgerGroups p env' false ops' <;>
                                cases hlg2 : ledgerGroups p env' false ops <;>
                                simp [hlg1, hlg2] at his_env' ⊢ <;>
                                simp [hb, SameObs, hpriv, hpub, hprv]
                      | true =>
                          have hjoin := hor
                          cases h1 : (Exec.request p s₂.env ops').bind ((oracles H w).ledger · s₂.ledger) with
                          | none =>
                              rw [h1] at hjoin
                              cases hreq1 : Exec.request p s₂.env ops' <;>
                                cases hreq2 : Exec.request p s₂.env ops
                              · simp [hb]
                              · exfalso
                                have h1s := hreqEq s₂.env
                                simp [hreq1, hreq2] at h1s
                              · exfalso
                                have h1s := hreqEq s₂.env
                                simp [hreq1, hreq2] at h1s
                              · simp only [hreq1, hreq2, Option.bind_some] at h1 hjoin
                                simp [hb, h1, hjoin.symm]
                          | some res =>
                              rw [h1] at hjoin
                              cases hreq1 : Exec.request p s₂.env ops' with
                              | none => simp [hreq1] at h1
                              | some req1 =>
                                  cases hreq2 : Exec.request p s₂.env ops with
                                  | none => simp [hreq2] at hjoin
                                  | some req2 =>
                                      simp only [hreq1, hreq2, Option.bind_some] at h1 hjoin
                                      simp only [h1, hjoin.symm, Option.bind_some]
                                      cases hass : assign s₂.env (rs.map fun v => (v, none)) res.1 with
                                      | none => simp [hb]
                                      | some env' =>
                                          have his_env' := hlgEq env' true
                                          cases hlg1 : ledgerGroups p env' true ops' <;>
                                            cases hlg2 : ledgerGroups p env' true ops
                                          · simp [hb, hlg1, hlg2]
                                          · simp [hlg1, hlg2] at his_env'
                                          · simp [hlg1, hlg2] at his_env'
                                          · simp [hb, hlg1, hlg2, SameObs, hpriv, hpub, hprv]
      unfold peepStmt
      by_cases hlen : ops.length ≤ 10000
      · simp only [hlen, ite_true]
        by_cases hnj : LedgerBatchPath.noJumps ops = true
        · simp only [hnj, ite_true]
          exact hrewrite _ (fun h => by subst h; rfl)
            (fun env0 => (peepOps_spec p env0 ops.length ops (some 3) [] hnj).1)
            (fun env0 act => (peepOps_spec p env0 ops.length ops (some 3) [] hnj).2.2.1 act)
            (peepOps_ledgerOracle p s₂.env H s₂.ledger ops hnj)
        · simp only [hnj, Bool.false_eq_true, ite_false]
          exact hrewrite _ (fun h => by subst h; rfl)
            (fun env0 => (dropJumpSafeSwap0_props p env0 ops.length (some 3) [] ops).1)
            (fun env0 act => (dropJumpSafeSwap0_props p env0 ops.length (some 3) [] ops).2.2.1 act)
            (dropJumpSafeSwap0_ledgerOracle p s₂.env H s₂.ledger ops)
      · simp only [hlen, ite_false]; exact hkeep _

private theorem peepStmts_steps {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState) :
    ∀ (l : List Stmt) {s₁ s₂ : Exec.State ω LedgerState},
      SameObs s₁ s₂ →
      match Exec.steps p (oracles H w) (l.map peepStmt) s₁, Exec.steps p (oracles H w) l s₂ with
      | none, none => True
      | some s₁', some s₂' => SameObs s₁' s₂'
      | _, _ => False
  | [], _, _, hs => hs
  | st :: ss, _, _, hs => by
      simp only [List.map_cons, Exec.steps, Option.bind_eq_bind]
      have h1 := peepStmt_step H p w st hs
      cases h1s : Exec.step p (oracles H w) _ (peepStmt st) <;>
        cases h2s : Exec.step p (oracles H w) _ st <;>
        simp [h1s, h2s] at h1
      · trivial
      · exact peepStmts_steps H p w ss h1

end LedgerPeephole

/-- `Circuit.ledgerPeephole` is sound against the modelled ledger (`Pass.SoundLedger`). -/
theorem Circuit.ledgerPeephole_soundLedger : Pass.SoundLedger Circuit.ledgerPeephole := by
  refine ⟨fun {ω} H p w _ c inputs pr σ _ => ?_⟩
  simp only [Exec.run, Circuit.ledgerPeephole, List.toList_toArray, Option.bind_eq_bind]
  cases bindInputs (fun _ => 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      have hs := LedgerPeephole.peepStmts_steps H p w c.body.toList
        (s₁ := ⟨env0, [], [], [], pr, σ⟩) (s₂ := ⟨env0, [], [], [], pr, σ⟩)
        ⟨rfl, rfl, rfl, rfl, rfl⟩
      cases h1 : Exec.steps p (oracles H w) (c.body.toList.map LedgerPeephole.peepStmt)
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

/-- `Circuit.ledgerPeephole` keeps ledger statements well formed (`Pass.KeepsLedger`). -/
theorem Circuit.ledgerPeephole_checkLedger : Pass.KeepsLedger Circuit.ledgerPeephole := fun c h => by
  simp only [Circuit.checkLedger, Circuit.ledgerPeephole, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  intro s hs
  obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
  exact LedgerPeephole.peepStmt_ledgerProblem (h s0 hs0)

end Damp.IR