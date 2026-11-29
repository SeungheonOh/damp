/-
Types made of field elements only: the `Value.Native` instances.

`Value.Native α` (`Damp/Lang/Contract.lean`) says that no slot of a value of
type `α` is a typed ZKIR value. Every type of `Contract.lean` and `Ledger.lean`
has it, and a structure has it when its fields do; the points, scalars and
foreign-field elements of `Crypto.lean` do not. The declarations of
`Damp/Lang/Syntax.lean` look these instances up, to build for such types
exactly what they built before typed values existed; what the operations of
the interface are on such types is proved in
`Damp/Proofs/Interface/Slots.lean`.
-/
import Damp.Lang.Ledger

namespace Damp
open IR

/-! ## Slots of composite shapes -/

theorem Shape.tysList_flatMap : ∀ ss : List Shape, Shape.tysList ss = ss.flatMap Shape.tys
  | [] => rfl
  | s :: ss => by simp [Shape.tysList, Shape.tysList_flatMap ss]

theorem Shape.slots_prim (t : Ty) : (Shape.prim t).slots = t.slots := by
  simp [Shape.slots, Shape.tys]

theorem Shape.slots_tuple (ss : List Shape) : (Shape.tuple ss).slots = ss.flatMap Shape.slots := by
  simp [Shape.slots, Shape.tys, Shape.tysList_flatMap, List.flatMap_assoc]; rfl

theorem Shape.slots_struct (n : String) (fs : List String) (ss : List Shape) :
    (Shape.struct n fs ss).slots = ss.flatMap Shape.slots := by
  simp [Shape.slots, Shape.tys, Shape.tysList_flatMap, List.flatMap_assoc]; rfl

theorem Shape.slots_vector (n : Nat) (e : Shape) :
    (Shape.vector n e).slots = (List.replicate n e.slots).flatten := by
  simp only [Shape.slots, Shape.tys]
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, List.flatMap_append, ih]

/-! ## Types made of field elements only -/

/-- A primitive type other than a ZKIR one. -/
def _root_.Damp.IR.Ty.isNative : Ty → Bool
  | .zkir _ => false
  | _ => true

/-- The slots of a primitive type that is not a ZKIR one are field elements,
    checked as `Ty.ranges` says. -/
theorem Ty.slots_of_isNative {t : Ty} (h : t.isNative = true) : t.slots = t.ranges.map fun r => (.native, r) := by
  cases t <;> first | rfl | simp [Ty.isNative] at h
namespace Value
variable {α : Type} [Value α]

/-- A type is made of field elements when none of its primitive types is a ZKIR one. -/
theorem Native.of_tys (h : ∀ t ∈ Value.tys α, t.isNative = true) : Value.Native α := by
  refine ⟨fun s hs => ?_⟩
  obtain ⟨t, ht, hst⟩ := List.mem_flatMap.1 hs
  rw [Ty.slots_of_isNative (h t ht)] at hst
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hst
  rfl

/-- A type is made of field elements when its shape's slots are. -/
theorem Native.of_slots (h : ∀ s ∈ (Value.shape α).slots, s.1 = Zkir.IrType.native) : Value.Native α := ⟨h⟩

/-- A structure is made of field elements when each of its fields is: with
    `Native.shape_slots` for the fields, what a `struct` declaration needs. -/
theorem Native.of_struct {name : String} {fields : List String} {shapes : List Shape}
    (hs : Value.shape α = .struct name fields shapes)
    (h : ∀ sh ∈ shapes, ∀ s ∈ sh.slots, s.1 = Zkir.IrType.native) : Value.Native α :=
  ⟨fun s hs' => by
    rw [Value.slots, hs, Shape.slots_struct] at hs'
    obtain ⟨sh, hsh, hmem⟩ := List.mem_flatMap.1 hs'
    exact h sh hsh s hmem⟩

/-- The slots of the shape of a type made of field elements. -/
theorem Native.shape_slots (α : Type) [Value α] [Value.Native α] :
    ∀ s ∈ (Value.shape α).slots, s.1 = Zkir.IrType.native := Native.native

/-- No fields: the base case of what `Native.of_struct` asks for. -/
theorem Native.fields_nil : ∀ sh ∈ ([] : List Shape), ∀ s ∈ sh.slots, s.1 = Zkir.IrType.native :=
  fun _ h => nomatch h

/-- One more field, of a type made of field elements. -/
theorem Native.fields_cons (α : Type) [Value α] [Value.Native α] {shapes : List Shape}
    (h : ∀ sh ∈ shapes, ∀ s ∈ sh.slots, s.1 = Zkir.IrType.native) :
    ∀ sh ∈ Value.shape α :: shapes, ∀ s ∈ sh.slots, s.1 = Zkir.IrType.native := fun sh hsh => by
  rcases List.mem_cons.1 hsh with rfl | hsh
  · exact Native.shape_slots α
  · exact h sh hsh

/-- A type of one primitive type that is not a ZKIR one (an `enum` declaration). -/
theorem Native.of_prim {t : Ty} (hs : Value.shape α = .prim t) (ht : t.isNative = true) : Value.Native α :=
  .of_tys fun u hu => by
    rw [Value.tys, hs] at hu
    obtain rfl := List.mem_singleton.1 hu
    exact ht
end Value

theorem Value.slots_prod {α β : Type} [Value α] [Value β] :
    Value.slots (α × β) = Value.slots α ++ Value.slots β := by
  simp [Value.slots, Value.shape, Shape.slots_tuple]

theorem Value.slots_maybe {α : Type} [Value α] :
    Value.slots (Maybe α) = (.native, some .bool) :: Value.slots α := by
  simp [Value.slots, Value.shape, Shape.slots_struct, Shape.slots_prim, Ty.slots, Ty.ranges]

theorem Value.slots_vector {α : Type} [Value α] {n : Nat} :
    Value.slots (Vector α n) = (List.replicate n (Value.slots α)).flatten := by
  simp [Value.slots, Value.shape, Shape.slots_vector]

instance : Value.Native Field := .of_tys (by simp [Value.tys, Value.shape, Shape.tys, Ty.isNative])
instance : Value.Native Boolean := .of_tys (by simp [Value.tys, Value.shape, Shape.tys, Ty.isNative])
instance {m : Nat} : Value.Native (Uint m) := .of_tys (by simp [Value.tys, Value.shape, Shape.tys, Ty.isNative])
instance : Value.Native Unit := .of_tys (by simp [Value.tys, Value.shape, Shape.tys, Shape.tysList])
instance {n : Nat} : Value.Native (Bytes n) := .of_tys (by simp [Value.tys, Value.shape, Shape.tys, Ty.isNative])

instance {α β : Type} [Value α] [Value β] [Value.Native α] [Value.Native β] : Value.Native (α × β) :=
  ⟨fun s hs => by
    rw [Value.slots_prod] at hs
    rcases List.mem_append.1 hs with h | h
    · exact Value.Native.native s h
    · exact Value.Native.native s h⟩

instance {α β : Type} [Value α] [Value β] [Value.Native α] [Value.Native β] : Value.Native (MProd α β) :=
  ⟨fun s hs => Value.Native.native (α := α × β) s hs⟩

instance {α : Type} [Value α] [Value.Native α] : Value.Native (ForInStep α) :=
  ⟨fun s hs => Value.Native.native (α := α) s hs⟩

instance {α : Type} [Value α] [Value.Native α] : Value.Native (Maybe α) :=
  ⟨fun s hs => by
    rw [Value.slots_maybe] at hs
    rcases List.mem_cons.1 hs with rfl | h
    · rfl
    · exact Value.Native.native s h⟩

instance {α : Type} [Value α] [Value.Native α] {n : Nat} : Value.Native (Vector α n) :=
  ⟨fun s hs => by
    rw [Value.slots_vector] at hs
    obtain ⟨l, hl, hsl⟩ := List.mem_flatten.1 hs
    obtain rfl := (List.mem_replicate.1 hl).2
    exact Value.Native.native s hsl⟩

instance : Value.Native ContractAddress :=
  .of_tys (by simp [Value.tys, Value.shape, Shape.tys, Shape.tysList, Ty.isNative])
instance : Value.Native MerkleTreeDigest :=
  .of_tys (by simp [Value.tys, Value.shape, Shape.tys, Shape.tysList, Ty.isNative])
instance : Value.Native UserAddress :=
  .of_tys (by simp [Value.tys, Value.shape, Shape.tys, Shape.tysList, Ty.isNative])
instance : Value.Native MerkleTreePathEntry :=
  .of_tys (by simp [Value.tys, Value.shape, Shape.tys, Shape.tysList, Ty.isNative])

instance {α β : Type} [Value α] [Value β] [Value.Native α] [Value.Native β] : Value.Native (Either α β) :=
  ⟨fun s hs => by
    simp only [Value.slots, Value.shape, Shape.slots_struct, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Shape.slots_prim, List.mem_append] at hs
    rcases hs with h | h | h
    · simp only [Ty.slots, Ty.ranges, List.map_cons, List.map_nil, List.mem_singleton] at h; subst h; rfl
    · exact Value.Native.native (α := α) s h
    · exact Value.Native.native (α := β) s h⟩

instance {α : Type} [Value α] [Value.Native α] {n : Nat} : Value.Native (MerkleTreePath n α) :=
  ⟨fun s hs => by
    simp only [Value.slots, Value.shape, Shape.slots_struct, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append] at hs
    rcases hs with h | h
    · exact Value.Native.native (α := α) s h
    · exact Value.Native.native (α := Vector MerkleTreePathEntry n) s h⟩

/-- The primitive types of an encoding are not ZKIR ones. -/
theorem Ty.encodedTys_isNative (t : Ty) : ∀ u ∈ t.encodedTys, u.isNative = true := by
  cases t with
  | zkir ty =>
      intro u hu
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hu
      cases a <;> rfl
  | _ => intro u hu; simp [Ty.encodedTys] at hu; subst hu; rfl

/-- An encoded value is made of field elements only. -/
instance {α : Type} [Value α] : Value.Native (Encoded α) := .of_tys (by
  intro u hu
  simp only [Value.tys, Value.shape, Shape.tys, Shape.tysList_flatMap] at hu
  obtain ⟨sh, hsh, hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨t, _, hsh⟩ := List.mem_flatMap.1 hsh
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hsh
  simp only [Shape.tys, List.mem_singleton] at hu
  subst hu
  exact Ty.encodedTys_isNative t _ hv)
end Damp
