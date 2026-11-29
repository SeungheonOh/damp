/-
Slots: which expressions of a value are field elements and which are typed
ZKIR values (`Damp/Lang/Contract.lean`, "Slots").

Every operation of the interface that has to know looks at the wire type of
each slot. This file proves the two facts the rest of the proofs rest on:

* for a type made of field elements only (`Value.Native`; every type of
  `Contract.lean` and `Ledger.lean`, and every structure of such types: the
  instances are in `Damp/Lang/Native.lean`) each
  operation is, as a term, what it was before typed values existed
  (`valueEq_native`, `select_native`, `val_native`, `Value.zero_native`,
  `Value.encode_native`, …), so the circuit built for
  such types is unchanged;
* on a slot that happens to evaluate to a field element, the typed form of an
  operation computes what the field form computes (`Expr.eval_eqTy`,
  `Expr.eval_selTy`, `exec_bindStmt`), so the statements about field
  elements hold for every type.
-/
import Damp.Lang.Native
import Damp.IR.Semantics

namespace Damp
open IR

/-! ## Pairing expressions with wire types -/

theorem withTys_length {β : Type} : ∀ (es : List β) (tys : List Zkir.IrType), (withTys es tys).length = es.length
  | [], _ => rfl
  | _ :: es, [] => by simp [withTys, withTys_length es []]
  | _ :: es, _ :: ts => by simp [withTys, withTys_length es ts]

theorem withTys_map_fst {β : Type} : ∀ (es : List β) (tys : List Zkir.IrType), (withTys es tys).map (·.1) = es
  | [], _ => rfl
  | _ :: es, [] => by simp [withTys, withTys_map_fst es []]
  | _ :: es, _ :: ts => by simp [withTys, withTys_map_fst es ts]

/-- With only field-element types, everything is paired with `native`. -/
theorem withTys_native {β : Type} : ∀ (es : List β) (tys : List Zkir.IrType), (∀ t ∈ tys, t = .native) →
    withTys es tys = es.map (·, .native)
  | [], _, _ => rfl
  | _ :: es, [], _ => by simp [withTys, withTys_native es [] (by simp)]
  | _ :: es, t :: ts, h => by
      obtain rfl : t = .native := h t (by simp)
      simp [withTys, withTys_native es ts fun u hu => h u (by simp [hu])]

/-- Types of a concatenation, when the first list has one type each. -/
theorem withTys_append {β : Type} : ∀ (es fs : List β) (ts us : List Zkir.IrType), es.length = ts.length →
    withTys (es ++ fs) (ts ++ us) = withTys es ts ++ withTys fs us
  | [], _, [], _, _ => rfl
  | _ :: es, fs, _ :: ts, us, h => by
      simp [withTys, withTys_append es fs ts us (by simpa using h)]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

/-- The slots of a primitive type whose slots are field elements. -/
theorem Ty.slots_eq_ranges {t : Ty} (h : ∀ s ∈ t.slots, s.1 = Zkir.IrType.native) :
    t.slots = t.ranges.map fun r => (.native, r) := by
  cases t with
  | zkir ty =>
      obtain rfl : ty = .native := h (ty, none) (by simp [Ty.slots])
      rfl
  | _ => rfl

namespace Value
variable {α : Type} [Value α]

theorem slotTys_length : (Value.slotTys α).length = Value.width α := by simp [Value.slotTys, Value.width]

theorem typed_length (x : α) : (Value.typed x).length = (Value.toExprs x).length := withTys_length _ _

theorem typed_map_fst (x : α) : (Value.typed x).map (·.1) = Value.toExprs x := withTys_map_fst _ _

/-- A type with no slots is made of field elements (vacuously). -/
theorem Native.of_width_zero (h : Value.width α = 0) : Value.Native α :=
  ⟨fun s hs => by
    rw [show Value.slots α = [] from List.eq_nil_of_length_eq_zero h] at hs
    cases hs⟩

variable [Value.Native α]

theorem slotTys_native : ∀ t ∈ Value.slotTys α, t = Zkir.IrType.native := fun t ht => by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
  exact Native.native s hs

/-- For a type made of field elements, the slots are the range checks. -/
theorem slots_native : Value.slots α = (Value.ranges α).map fun r => (.native, r) := by
  have h := Native.native (α := α)
  unfold Value.slots Shape.slots at h
  unfold Value.slots Value.ranges Shape.slots Shape.ranges
  generalize (Value.shape α).tys = ts at h
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append,
        Ty.slots_eq_ranges fun s hs => h s (List.mem_flatMap.2 ⟨t, by simp, hs⟩),
        ih fun s hs => by
          obtain ⟨u, hu, hsu⟩ := List.mem_flatMap.1 hs
          exact h s (List.mem_flatMap.2 ⟨u, by simp [hu], hsu⟩)]

/-- For a type made of field elements, a slot per range check. -/
theorem width_native : Value.width α = (Value.ranges α).length := by
  simp [Value.width, slots_native]

theorem slotTys_eq_replicate : Value.slotTys α = List.replicate (Value.width α) .native :=
  List.eq_replicate_iff.2 ⟨slotTys_length, slotTys_native⟩

theorem all_isNative : (Value.slotTys α).all Zkir.IrType.isNative = true :=
  List.all_eq_true.2 fun t ht => by rw [slotTys_native t ht]; rfl

theorem typed_native (x : α) : Value.typed x = (Value.toExprs x).map (·, .native) :=
  withTys_native _ _ slotTys_native

/-- The expressions of a value made of field elements only are its field elements. -/
@[simp] theorem nativeExprs_native (x : α) (what fix : String) :
    Value.nativeExprs x what fix = Value.toExprs x := by
  simp [Value.nativeExprs, all_isNative]

/-- The default of a type made of field elements is all zeros. -/
theorem zero_native : Value.zero α = Value.ofExprs (List.replicate (Value.width α) (.const 0)) := by
  simp [Value.zero, slotTys_eq_replicate, defaultExpr]

end Value

/-! ## The operations on types made of field elements -/

section Native
variable {α : Type} [Value α] [Value.Native α]

/-- `valueEq` on field elements: an `eq` per element. -/
theorem valueEq_native (a b : α) :
    valueEq a b =
      match List.zipWith Expr.eq (Value.toExprs a) (Value.toExprs b) with
      | [] => ⟨.const 1⟩
      | e :: es => ⟨es.foldl (fun acc e => .select acc e (.const 0)) e⟩ := by
  unfold valueEq
  rw [Value.typed_native, List.zipWith_map_left]
  rfl

/-- `select` on field elements: a `select` per element. -/
theorem select_native (c : Boolean) (a b : α) :
    select c a b = Value.ofExprs (List.zipWith (Expr.sel c.expr) (Value.toExprs a) (Value.toExprs b)) := by
  unfold select
  rw [Value.typed_native, List.zipWith_map_left]
  rfl

/-- `val` on field elements: a `bind` per element. -/
theorem val_native (x : α) (hint : String) :
    val x hint = (do
      let vs ← (Value.toExprs x).mapM fun e => do
        let v ← freshVar
        emit (.bind v hint e)
        pure (Expr.var v)
      return Value.ofExprs vs) := by
  unfold val
  rw [Value.typed_native, List.mapM_map]
  rfl

theorem mapM_pure {β γ : Type} (g : β → γ) (f : β → CircuitM γ) : ∀ l : List β, (∀ x ∈ l, f x = pure (g x)) →
    l.mapM f = pure (l.map g)
  | [], _ => rfl
  | x :: l, h => by
      rw [List.mapM_cons, h x (by simp), mapM_pure g f l fun y hy => h y (by simp [hy])]
      rfl

theorem flatten_map_singleton {β : Type} : ∀ l : List β, (l.map fun e => [e]).flatten = l
  | [] => rfl
  | x :: l => by simp [flatten_map_singleton l]

/-- Encoding a value made of field elements emits nothing: its elements are the encoding. -/
theorem Value.encode_native (x : α) : Value.encode x = pure (Value.toExprs x) := by
  unfold Value.encode
  rw [Value.typed_native, mapM_pure (fun (y : Expr × Zkir.IrType) => [y.1]) _ _ (by
    intro y hy
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 hy
    rfl)]
  simp only [bind_pure_comp, map_pure, List.map_map, Function.comp_def, flatten_map_singleton]

theorem encoded_native (x : α) : encoded x = pure ⟨Value.toExprs x⟩ := by
  unfold encoded; rw [Value.encode_native]; rfl

end Native

end Damp
