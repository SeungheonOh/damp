/-
Shared definitions for the theorems about ledger operations
(`Damp/Proofs/Ledger/*.lean`), stated against the VM model
(`Damp/Ledger/Vm.lean`, `Damp/Ledger/Query.lean`).

An operation of `Damp/Lang/Ledger.lean` (`Cell.read`, `Counter.increment`,
...) is a `CircuitM` action that emits one ledger statement. `emitted m` is
that statement's instruction list, taken from running the real definition; the
theorems are about `Exec.request` of it (operands evaluated, as the executor
sends them) run through `ledgerOracle`, the ledger oracle the VM model induces.
-/
import Damp.Lang.Ledger
import Damp.Ledger.Query
import Damp.Proofs.Interface.Slots

namespace Damp.Ledger
open Damp.IR Damp.Impact

/-- The instructions of the last ledger statement `m` emits, run from the empty builder. -/
def emitted {α : Type} (m : CircuitM α) : Option (List (Op Expr)) :=
  match (m.run {}).2.stmts.toList.getLast? with
  | some (.ledger _ _ ops) | some (.ledgerTyped _ _ ops) => some ops
  | _ => none

/-- A ledger state is well formed when its effects are as the runtime would
    re-encode them (true of every state the runtime produces). -/
def LedgerState.WF (σ : LedgerState) : Prop := decodeEffects σ.effects = some σ.effects

/-- The contract's state has top-level field `i` holding `v`. -/
def LedgerState.field (σ : LedgerState) (i : Nat) : Option SV :=
  match σ.state with
  | .array fs => fs[i]?
  | _ => none

/-- Replace top-level field `i`. -/
def LedgerState.setField (σ : LedgerState) (i : Nat) (v : SV) : LedgerState :=
  match σ.state with
  | .array fs => { σ with state := .array (fs.set i v) }
  | _ => σ

/-! ## Values made of field elements only

The operations of `Damp/Lang/Ledger.lean` `encode` the typed parts of what
they store, and read a typed part as a typed public input. For a type made of
field elements only (`Value.Native`) none of that happens: `aligned x` is
`alignedOf x`, and `ledgerRead` emits a plain `ledger` statement. -/

/-- A primitive type that is not a ZKIR one has the one alignment atom `Ty.align` gives. -/
@[simp] theorem _root_.Damp.IR.Ty.aligns_field : Ty.aligns .field = [Ty.align .field] := rfl
@[simp] theorem _root_.Damp.IR.Ty.aligns_bool : Ty.aligns .bool = [Ty.align .bool] := rfl
@[simp] theorem _root_.Damp.IR.Ty.aligns_uint (m : Nat) : Ty.aligns (.uint m) = [Ty.align (.uint m)] := rfl
@[simp] theorem _root_.Damp.IR.Ty.aligns_bytes (n : Nat) : Ty.aligns (.bytes n) = [Ty.align (.bytes n)] := rfl
@[simp] theorem _root_.Damp.IR.Ty.aligns_enum (m : Nat) : Ty.aligns (.enum m) = [Ty.align (.enum m)] := rfl

/-- A primitive type whose slots are field elements has the one alignment atom `Ty.align` gives. -/
theorem _root_.Damp.IR.Ty.aligns_of_native {t : Ty} (h : ∀ s ∈ t.slots, s.1 = Zkir.IrType.native) :
    t.aligns = [t.align] := by
  cases t with
  | zkir ty =>
      obtain rfl : ty = .native := h (ty, none) (by simp [Ty.slots])
      rfl
  | _ => rfl

section Native
variable {α : Type} [Value α] [Value.Native α]

/-- For a type made of field elements, one alignment atom per primitive value. -/
theorem alignOf_native (α : Type) [Value α] [Value.Native α] : alignOf α = (Value.tys α).map Ty.align := by
  have h := Value.Native.native (α := α)
  unfold Value.slots Shape.slots at h
  unfold alignOf Value.tys
  generalize (Value.shape α).tys = ts at h
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      rw [List.flatMap_cons, List.map_cons,
        Ty.aligns_of_native fun s hs => h s (List.mem_flatMap.2 ⟨t, by simp, hs⟩),
        ih fun s hs => by
          obtain ⟨u, hu, hsu⟩ := List.mem_flatMap.1 hs
          exact h s (List.mem_flatMap.2 ⟨u, by simp [hu], hsu⟩)]
      rfl

/-- Nothing is encoded for a value made of field elements. -/
@[simp] theorem aligned_native (x : α) : aligned x = pure (alignedOf x) := by
  unfold aligned; rw [Value.encode_native]; rfl

@[simp] theorem leafHashM_native (x : α) : leafHashM x = pure (leafHash x) := by
  unfold leafHashM; rw [Value.encode_native]; rfl

/-- Reading a value made of field elements: a `ledger` statement reading one variable per element. -/
theorem ledgerRead_native (α : Type) [Value α] [Value.Native α] (mk : List Expr → List (Op Expr)) :
    ledgerRead α mk = (do
      let vs ← (List.range (Value.width α)).mapM fun _ => freshVar
      ledgerOp vs (mk (vs.map Expr.var))
      return Value.ofExprs (vs.map Expr.var)) := by
  unfold ledgerRead
  refine bind_congr fun vs => ?_
  rw [withTys_native _ _ Value.slotTys_native, List.mapM_map,
    mapM_pure (fun v => ((v, .native, [v]) : Var × Zkir.IrType × List Var))
      (readSlot ∘ fun x => (x, Zkir.IrType.native)) vs (fun _ _ => rfl)]
  have h1 : ((vs.map fun v => ((v, .native, [v]) : Var × Zkir.IrType × List Var)).flatMap (·.2.2)) = vs := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp [ih]
  have h2 : ∀ g ops, ledgerStmt g (vs.map fun v => ((v, .native, [v]) : Var × Zkir.IrType × List Var)) ops
      = .ledger g vs ops := by
    intro g ops
    have ha : (vs.map fun v => ((v, .native, [v]) : Var × Zkir.IrType × List Var)).all (·.2.1.isNative) = true := by
      simp [Zkir.IrType.isNative]
    simp [ledgerStmt, ha, List.map_map, Function.comp_def]
  simp only [pure_bind, h1, h2]
  rfl

end Native

/-- What `insertDefault` stores for a plain value made of field elements: its zero. -/
@[simp] theorem MapValue.initial_value {ν : Type} [Value ν] [Value.Native ν] :
    MapValue.initial ν = .cell ⟨alignOf ν, Value.toExprs (Value.zero ν)⟩ := by
  show StateLit.cell _ = _
  rw [Value.nativeExprs_native]

/-- Closes `emitted (op …) = some […]` and `op … = ledgerRead α …` for an
    operation on values made of field elements: unfolds the operation, drops
    its `aligned` steps (pure for such values) and compares. -/
macro "ledger_rfl" : tactic =>
  `(tactic| first
    | rfl
    | (simp only [Cell.write, Map.member, Map.lookup, Map.insert, Map.remove, Map.insertDefault,
        Set.member, Set.insert, Set.remove, LedgerList.pushFront, LedgerList.head,
        MerkleTree.insert, MerkleTree.insertIndex, HistoricMerkleTree.insert,
        HistoricMerkleTree.insertIndex, aligned_native, leafHashM_native, MapValue.initial_value,
        pure_bind]; rfl))

/-! ## Lemmas -/

theorem evalList_eq_mapM (p : Zkir.Prims) (env : Env) : ∀ xs : List Expr,
    Expr.evalList p env xs = xs.mapM (Expr.eval p env)
  | [] => rfl
  | x :: xs => by simp only [Expr.evalList, List.mapM_cons, evalList_eq_mapM p env xs]

theorem Fr.ofInt_natCast_val {i : Nat} (h : i < Fr.modulus) : (Fr.ofInt (i : Int)).val = i := by
  show (Fr.ofNat i).val = i
  exact Nat.mod_eq_of_lt h

theorem modulus_gt_2_64 : 2 ^ 64 < Fr.modulus := by decide

/-- A one-byte key `{1: i}`, as the VM sees it. -/
theorem ofAligned_byteKey {i : Nat} (h : i < 256) :
    AV.ofAligned ⟨[.bytes 1], [Fr.ofInt (i : Int)]⟩ = some ⟨[.bytes 1], [i]⟩ := by
  have hm : i < Fr.modulus := Nat.lt_trans h (by decide)
  simp [AV.ofAligned, AV.ofFields, atomWidth, atomOfFields, atomFits, Fr.ofInt_natCast_val hm]
  omega

theorem ofFields_key0 : AV.ofFields [.bytes 1] [Fr.ofInt 0] = some ⟨[.bytes 1], [0]⟩ :=
  ofAligned_byteKey (i := 0) (by decide)
theorem ofFields_key1 : AV.ofFields [.bytes 1] [Fr.ofInt 1] = some ⟨[.bytes 1], [1]⟩ :=
  ofAligned_byteKey (i := 1) (by decide)
theorem ofFields_key2 : AV.ofFields [.bytes 1] [Fr.ofInt 2] = some ⟨[.bytes 1], [2]⟩ :=
  ofAligned_byteKey (i := 2) (by decide)
theorem ofFields_key3 : AV.ofFields [.bytes 1] [Fr.ofInt 3] = some ⟨[.bytes 1], [3]⟩ :=
  ofAligned_byteKey (i := 3) (by decide)
theorem frOfInt_val_one : (Fr.ofInt 1).val = 1 := rfl

theorem readBack_nil : readBack [] [] = some [] := rfl

theorem readBack_cons (a : List Zkir.AlignAtom) (as : List (List Zkir.AlignAtom)) (v : AV) (vs : List AV) :
    readBack (a :: as) (v :: vs) = (do
      let f ← fieldsOf a v.atoms
      let rest ← readBack as vs
      pure (f ++ rest)) := rfl

/-! ## What a reading operation emits -/

theorem mapM_freshVar {β : Type} : ∀ (l : List β) (s : Build),
    (l.mapM (fun _ => freshVar)).run s =
      ((List.range l.length).map (s.next + ·), { s with next := s.next + l.length })
  | [], s => rfl
  | _ :: l, s => by
      rw [List.mapM_cons]
      have h : ((freshVar >>= fun a => l.mapM (fun _ => freshVar) >>= fun r => pure (a :: r)) : CircuitM _).run s
          = (s.next :: ((l.mapM (fun _ => freshVar)).run { s with next := s.next + 1 }).1,
             ((l.mapM (fun _ => freshVar)).run { s with next := s.next + 1 }).2) := rfl
      rw [h, mapM_freshVar l]
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      refine Prod.ext ?_ ?_
      · show s.next :: _ = (s.next + 0) :: _
        congr 1
        apply List.map_congr_left; intro a _
        simp only [Function.comp, Nat.succ_eq_add_one]; rw [Nat.add_assoc, Nat.add_comm 1]
      · show Build.mk _ _ _ _ = Build.mk _ _ _ _
        congr 1; rw [Nat.add_assoc, Nat.add_comm 1]

/-- The variables a reading operation reads into, run from the empty builder. -/
def readVars (α : Type) [Value α] : List Expr := (List.range (Value.width α)).map Expr.var

theorem emitted_ledgerRead (α : Type) [Value α] [Value.Native α] (mk : List Expr → List (Op Expr)) :
    emitted (ledgerRead α mk) = some (mk (readVars α)) := by
  rw [ledgerRead_native]
  have h := mapM_freshVar (List.range (Value.width α)) {}
  simp only [List.length_range] at h
  have h0 : (List.range (Value.width α)).map ((({} : Build).next) + ·) = List.range (Value.width α) := by
    show (List.range (Value.width α)).map (0 + ·) = _
    simp
  rw [h0] at h
  have e : (do
        let vs ← (List.range (Value.width α)).mapM fun _ => freshVar
        ledgerOp vs (mk (vs.map Expr.var))
        return (Value.ofExprs (vs.map Expr.var) : α) : CircuitM α).run {} =
      (Value.ofExprs ((List.range (Value.width α)).map Expr.var),
       { ((List.range (Value.width α)).mapM (fun _ => freshVar)).run {} |>.2 with
         stmts := #[.ledger (.const 1) (List.range (Value.width α)) (mk ((List.range (Value.width α)).map Expr.var))] }) := by
    show (let r := ((List.range (Value.width α)).mapM (fun _ => freshVar)).run {};
          (Value.ofExprs (r.1.map Expr.var),
           { r.2 with stmts := r.2.stmts.push (.ledger r.2.guard r.1 (mk (r.1.map Expr.var))) })) = _
    rw [h]
    rfl
  unfold emitted
  rw [e]
  simp [readVars]

/-- Evaluating plain variables that hold native values never fails. -/
theorem mapM_eval_vars (p : Zkir.Prims) (env : Env) : ∀ vs : List Var,
    (∀ v ∈ vs, ∃ x, env v = .native x) → ∃ xs, (vs.map Expr.var).mapM (Expr.eval p env) = some xs
  | [], _ => ⟨[], rfl⟩
  | v :: vs, h => by
      obtain ⟨x, hx⟩ := h v (by simp)
      obtain ⟨xs, hxs⟩ := mapM_eval_vars p env vs fun w hw => h w (by simp [hw])
      exact ⟨x :: xs, by simp [List.mapM_cons, hx, hxs]⟩

/-- The variables a reading operation reads into (`readVars α`) hold native
    values. The executor evaluates every operand of a request, what the
    `popeq`s read included, before it blanks those, so a reading operation's
    request exists only in such an environment. -/
def ReadsNative (α : Type) [Value α] (env : Env) : Prop :=
  ∀ v, v < Value.width α → ∃ x, env v = .native x

/-- Where every variable outside `typed` is native, so are the read variables
    if none is in `typed`. -/
theorem ReadsNative.of_nativesExcept {α : Type} [Value α] {env : Env} {typed : List Var}
    (h : Env.NativesExcept env typed) (hr : ∀ v, v < Value.width α → v ∉ typed) : ReadsNative α env :=
  fun v hv => h v (hr v hv)

theorem mapM_eval_readVars {α : Type} [Value α] (p : Zkir.Prims) {env : Env} (hn : ReadsNative α env) :
    ∃ xs, (readVars α).mapM (Expr.eval p env) = some xs :=
  mapM_eval_vars p env _ fun v hv => hn v (List.mem_range.1 hv)

/-! ## Running the VM model in proofs

`vm_simp [h₁, ...]` unfolds the ledger oracle, the query, the program's
decoding and every instruction the operations emit, with the given facts. -/

syntax (name := vmSimp) "vm_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| vm_simp $[ [$hs,*] ]?) => do
    let hs : Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma) := match hs with
      | some hs => hs.getElems
      | none => #[]
    `(tactic| simp [ledgerOracle, Op.toR, AV.ofAligned, query, LedgerState.vm, VmState.init, runR, ROp.exec,
      ROp.stackReq, VmState.push, VmState.pop, VmState.popCell, VmState.popU64, VmState.popBool, VmState.pushNew,
      idxWalk, idxOne, insLoop, Cache.visit, CTree.visit, Cache.get, CTree.get, Cache.contains, CTree.contains,
      Cache.keyFor, insCache, assocGet, assocSet, AV.toU8, AV.toU64, SV.asCell, maxStackHeight, popeqAligns,
      CKey.push, readBack_nil, $hs,*])

end Damp.Ledger
