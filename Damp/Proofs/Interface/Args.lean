/-
Circuit arguments at every position and of every shape.

`mkCircuit name names f` allocates one input variable per slot of each
argument, in argument order, numbered from 0, and applies `f` to the
values `Value.ofExprs` reads off those variables. `CircuitFnSpec` states this
once for every circuit function: it is proved for `CircuitM ρ` and for
`α → φ` from the statement for `φ`, following the instance chain of
`CircuitFn`, so it holds for any number of arguments of any `Value` type
(structures, tuples, vectors, `Maybe`, `Bytes`, curve points and scalars, …).

`mkCircuit_runTyped` says what running the built circuit means for every
circuit function: the inputs are split among the slots, a typed slot decoding
its share (`decodeSlots`); the run rejects when that fails or a checked slot
fails its range check (`slotsHold`), and otherwise it is the run of the
statements `f` builds when applied to the decoded arguments
(`CircuitFnSpec.apply f (argVars N)`), with input variable `v` holding the
value of slot `v`, and the outputs encoded as their types say.

For a circuit function whose arguments and result are made of field elements
only (`CircuitFnSpec.Native`), `mkCircuit_run` is the same statement in the
plain form: it rejects when the number of inputs is wrong or some input fails
the range check of its position (`rangesHold`), and otherwise input variable
`v` holds the `v`-th input. `Value.RoundTrip` then says the argument `f`
receives means the inputs at its position.
-/
import Damp.Proofs.Interface

namespace Damp
open IR

/-! ## Allocating inputs -/

/-- Allocating one input per slot numbers them from the next free variable. -/
theorem allocInputs_run (name : String) : ∀ (ss : List (Zkir.IrType × Option Range)) (s : Build),
    (ss.mapM fun x => do
        let v ← freshVar
        pure ({ name, var := v, range := x.2, ty := x.1 } : Input) : CircuitM (List Input)).run s =
      (((List.range' s.next ss.length).zip ss).map fun x => { name, var := x.1, range := x.2.2, ty := x.2.1 },
       { s with next := s.next + ss.length })
  | [], s => rfl
  | r :: ss, s => by
    rw [List.mapM_cons, CircuitM.bind_run]
    have h1 : ((do let v ← freshVar; pure ({ name, var := v, range := r.2, ty := r.1 } : Input)) :
        CircuitM Input).run s
        = ({ name, var := s.next, range := r.2, ty := r.1 }, { s with next := s.next + 1 }) := rfl
    rw [h1]; dsimp only
    rw [CircuitM.bind_run, allocInputs_run name ss]
    simp [CircuitM.pure_run, List.range'_succ, Nat.add_assoc, Nat.add_comm 1]

/-- One step of `checkUintBounds`. -/
def checkUintBound1 : Ty → CircuitM Unit
  | .uint m => unless m ≤ Uint.maxBound do buildError (Uint.tooLarge m)
  | _ => pure ()

theorem checkUintBounds_cons (t : Ty) (ts : List Ty) :
    checkUintBounds (t :: ts) = (checkUintBound1 t >>= fun _ => checkUintBounds ts) := by
  cases t <;> rfl

/-- `checkUintBounds` only records errors. -/
theorem checkUintBounds_run : ∀ (tys : List Ty) (s : Build),
    ((checkUintBounds tys).run s).2 = { s with errors := ((checkUintBounds tys).run s).2.errors }
  | [], s => rfl
  | t :: ts, s => by
    rw [checkUintBounds_cons, CircuitM.bind_run]
    have hq : ((checkUintBound1 t).run s).2 = { s with errors := ((checkUintBound1 t).run s).2.errors } := by
      cases t with
      | uint m => by_cases h : m ≤ Uint.maxBound <;> simp [checkUintBound1, h] <;> rfl
      | _ => rfl
    generalize (checkUintBound1 t).run s = q at hq
    rw [checkUintBounds_run ts q.2, hq]

/-! ## The specification of `CircuitFn.build` -/

/-- The variables `k, k+1, …, k+n-1` as expressions. -/
def argVars (k n : Nat) : List Expr := (List.range' k n).map Expr.var

/-- What building a circuit function from state `s` produces, when its inputs are the
    slots `ss` and its body, applied to the input variables, is `body`: the inputs are the
    next `ss.length` variables with those wire types and ranges; the statements, the
    counter and the guard are those of `body` run with the variables allocated; the outputs
    are its result's, with their wire types. -/
structure BuildsAs (ss : List (Zkir.IrType × Option Range)) {ρ : Type} [Value ρ] (body : CircuitM ρ)
    (s : Build) (q : Signature × Build) : Prop where
  inputs : q.1.inputs.map (fun i => (i.var, i.ty, i.range)) = (List.range' s.next ss.length).zip ss
  outputs : q.1.outputs = Value.typed (body.run { s with next := s.next + ss.length }).1
  result : q.1.result = Value.shape ρ
  state : q.2 = { (body.run { s with next := s.next + ss.length }).2 with errors := q.2.errors }

/-- `CircuitFn.build`, specified uniformly in the arguments: `apply f xs` feeds the flat list
    of argument expressions `xs` to `f`, one `Value.ofExprs` per argument. -/
class CircuitFnSpec (φ : Type) [CircuitFn φ] where
  /-- The result type of the circuit. -/
  Res : Type
  [resValue : Value Res]
  /-- The range checks of all inputs, in order, one per field element of the arguments' encoding. -/
  ranges : List (Option Range)
  /-- The slots of all inputs, in order: one input variable each. -/
  slots : List (Zkir.IrType × Option Range)
  /-- Apply the function to arguments read off a flat list of expressions. -/
  apply : φ → List Expr → CircuitM Res
  build_run : ∀ (f : φ) (names : List String) (s : Build),
    BuildsAs slots (apply f (argVars s.next slots.length)) s ((CircuitFn.build f names).run s)

set_option warn.classDefReducibility false in
attribute [instance] CircuitFnSpec.resValue

instance CircuitFnSpec.result {ρ : Type} [Value ρ] : CircuitFnSpec (CircuitM ρ) where
  Res := ρ
  ranges := []
  slots := []
  apply m _ := m
  build_run m names s := by
    have hs : ({ s with next := s.next + ([] : List (Zkir.IrType × Option Range)).length } : Build) = s := rfl
    refine ⟨rfl, ?_, rfl, ?_⟩ <;> rw [hs] <;> rfl

theorem argVars_take {k a b : Nat} : (argVars k (a + b)).take a = argVars k a := by
  rw [argVars, ← List.map_take, ← List.range'_append_1, List.take_left' (by simp)]; rfl

theorem argVars_drop {k a b : Nat} : (argVars k (a + b)).drop a = argVars (k + a) b := by
  rw [argVars, ← List.map_drop, ← List.range'_append_1, List.drop_left' (by simp)]; rfl

theorem map_zip_fst {β γ : Type} (g : Nat → γ) : ∀ (l : List Nat) (rs : List β), l.length = rs.length →
    ((l.zip rs).map fun x => g x.1) = l.map g
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | a :: l, r :: rs, h => by simp [map_zip_fst g l rs (by simpa using h)]

theorem insVars (name : String) (k : Nat) (ss : List (Zkir.IrType × Option Range)) :
    ((((List.range' k ss.length).zip ss).map fun (x : Nat × Zkir.IrType × Option Range) =>
        ({ name, var := x.1, range := x.2.2, ty := x.2.1 } : Input)).map
      fun i => Expr.var i.var) = argVars k ss.length := by
  rw [List.map_map]; exact map_zip_fst Expr.var _ _ (by simp)

theorem insPairs (name : String) (k : Nat) (ss : List (Zkir.IrType × Option Range)) :
    ((((List.range' k ss.length).zip ss).map fun (x : Nat × Zkir.IrType × Option Range) =>
        ({ name, var := x.1, range := x.2.2, ty := x.2.1 } : Input)).map
      fun i => (i.var, i.ty, i.range)) = (List.range' k ss.length).zip ss := by
  rw [List.map_map]; exact List.map_id'' (fun _ => rfl) _

theorem CircuitFnSpec.arrow_build_run {α φ : Type} [Value α] [CircuitFn φ] [CircuitFnSpec φ] (f : α → φ) (names : List String) (s : Build) :
    BuildsAs (Value.slots α ++ CircuitFnSpec.slots φ) (CircuitFnSpec.apply (f (Value.ofExprs ((argVars s.next (Value.slots α ++ CircuitFnSpec.slots φ).length).take (Value.width α)))) ((argVars s.next (Value.slots α ++ CircuitFnSpec.slots φ).length).drop (Value.width α)))
      s ((CircuitFn.build f names).run s) := by
  simp only [CircuitFn.build]
  rw [CircuitM.bind_run, allocInputs_run]
  dsimp only
  rw [CircuitM.bind_run, CircuitM.bind_run, CircuitM.pure_run, insVars]
  have hw : Value.width α = (Value.slots α).length := rfl
  rw [hw]
  generalize hs1 : ({ s with next := s.next + (Value.slots α).length } : Build) = s1
  have ih := CircuitFnSpec.build_run (f (Value.ofExprs (argVars s.next (Value.slots α).length))) names.tail s1
  have hn : s1.next = s.next + (Value.slots α).length := by rw [← hs1]
  rw [hn] at ih
  generalize (CircuitFn.build (f (Value.ofExprs (argVars s.next (Value.slots α).length))) names.tail).run s1 = q at ih
  obtain ⟨hi, ho, hr, hst⟩ := ih
  rw [hn] at hi ho hst
  have hs1' : ({ s1 with next := s.next + (Value.slots α).length + (CircuitFnSpec.slots φ).length } : Build) = { s with next := s.next + (Value.slots α ++ CircuitFnSpec.slots φ).length } := by
    rw [← hs1, List.length_append, Nat.add_assoc]
  rw [hs1'] at ho hst
  rw [List.length_append, argVars_take, argVars_drop]
  refine ⟨?_, ho, hr, ?_⟩
  · simp only [List.map_append, insPairs, hi, List.length_append]
    rw [← List.range'_append_1, List.zip_append (by simp)]
  · rw [checkUintBounds_run, hst]

instance CircuitFnSpec.arrow {α φ : Type} [Value α] [CircuitFn φ] [CircuitFnSpec φ] :
    CircuitFnSpec (α → φ) where
  Res := CircuitFnSpec.Res φ
  ranges := Value.ranges α ++ CircuitFnSpec.ranges φ
  slots := Value.slots α ++ CircuitFnSpec.slots φ
  apply f xs := CircuitFnSpec.apply (f (Value.ofExprs (xs.take (Value.width α)))) (xs.drop (Value.width α))
  build_run f names s := CircuitFnSpec.arrow_build_run f names s

/-- A circuit function whose arguments and result are made of field elements only. -/
class CircuitFnSpec.Native (φ : Type) [CircuitFn φ] [CircuitFnSpec φ] : Prop where
  slots : CircuitFnSpec.slots φ = (CircuitFnSpec.ranges φ).map fun r => (.native, r)
  res : Value.Native (CircuitFnSpec.Res φ)

instance {ρ : Type} [Value ρ] [Value.Native ρ] : CircuitFnSpec.Native (CircuitM ρ) := ⟨rfl, ‹_›⟩

instance {α φ : Type} [Value α] [Value.Native α] [CircuitFn φ] [CircuitFnSpec φ] [CircuitFnSpec.Native φ] :
    CircuitFnSpec.Native (α → φ) :=
  ⟨by
    show Value.slots α ++ CircuitFnSpec.slots φ = (Value.ranges α ++ CircuitFnSpec.ranges φ).map _
    rw [Value.slots_native, CircuitFnSpec.Native.slots, List.map_append],
   CircuitFnSpec.Native.res (φ := φ)⟩

theorem CircuitFnSpec.slots_length (φ : Type) [CircuitFn φ] [CircuitFnSpec φ] [CircuitFnSpec.Native φ] :
    (CircuitFnSpec.slots φ).length = (CircuitFnSpec.ranges φ).length := by
  rw [CircuitFnSpec.Native.slots]; simp


/-! ## Running the circuit -/

section Run
variable {p : Zkir.Prims}
/-- Whether each input passes the range check of its position (an unchecked position passes). -/
def rangesHold (rs : List (Option Range)) (xs : List Fr) : Bool :=
  (rs.zip xs).all fun (r, x) => r.all (·.holds x)

/-- The values of the input variables: the inputs split among the slots in
    order, a field-element slot taking one input and a typed slot decoding as
    many as its type's encoding has. `none` when the inputs do not divide so
    or a typed slot's share does not decode. -/
def decodeSlots (p : Zkir.Prims) : List (Zkir.IrType × Option Range) → List Fr → Option (List Zkir.Value)
  | [], [] => some []
  | s :: ss, xs =>
      match s.1 with
      | .wire .native =>
          match xs with
          | x :: rest => (decodeSlots p ss rest).map (.native x :: ·)
          | [] => none
      | t =>
          if !t.valid then none
          else if xs.length < t.encodedWidth then none
          else do
            let v ← Zkir.decodeVal p t (xs.take t.encodedWidth)
            let vs ← decodeSlots p ss (xs.drop t.encodedWidth)
            pure (v :: vs)
  | _, _ => none

/-- One value per slot. -/
theorem decodeSlots_length : ∀ (ss : List (Zkir.IrType × Option Range)) (xs : List Fr) {vs : List Zkir.Value},
    decodeSlots p ss xs = some vs → vs.length = ss.length
  | [], [], vs, h => by simp only [decodeSlots, Option.some.injEq] at h; subst h; rfl
  | [], _ :: _, _, h => by simp [decodeSlots] at h
  | s :: ss, xs, vs, h => by
    simp only [decodeSlots] at h
    split at h
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨ws, hws, rfl⟩ := h
        simp [decodeSlots_length ss _ hws]
      · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
          obtain ⟨v, -, ws, hws, rfl⟩ := h
          simp [decodeSlots_length ss _ hws]

/-- Slots that are all field elements take one input each. -/
theorem decodeSlots_native : ∀ (rs : List (Option Range)) (xs : List Fr),
    decodeSlots p (rs.map fun r => (.native, r)) xs = if xs.length = rs.length then some (xs.map .native) else none
  | [], [] => rfl
  | [], _ :: _ => by simp [decodeSlots]
  | _ :: _, [] => by simp [decodeSlots]
  | _ :: rs, x :: xs => by
    simp only [List.map_cons, decodeSlots, decodeSlots_native rs xs, List.length_cons, Nat.add_right_cancel_iff]
    split <;> rfl

theorem IrType.eq_native_of_isNative {t : Zkir.IrType} (h : t.isNative = true) : t = .native := by
  cases t with
  | wire w => cases w <;> first | rfl | simp [Zkir.IrType.isNative] at h
  | bytes _ => simp [Zkir.IrType.isNative] at h

/-- Binding a typed input: its share of the inputs is decoded. -/
theorem bindInputs_cons_typed {i : Input} (h : i.ty.isNative = false) (ins : List Input) (env : Env)
    (xs : List Fr) :
    bindInputs p env (i :: ins) xs =
      if !i.ty.valid then none
      else if xs.length < i.ty.encodedWidth then none
      else (Zkir.decodeVal p i.ty (xs.take i.ty.encodedWidth)).bind fun v =>
        bindInputs p (env.setVal i.var v) ins (xs.drop i.ty.encodedWidth) := by
  simp only [bindInputs]
  cases hty : i.ty with
  | wire w => cases w <;> first | (simp [hty, Zkir.IrType.isNative] at h; done) | rfl
  | bytes n => rfl

/-- The value of a typed slot: its share of the inputs, decoded. -/
theorem decodeSlots_cons_typed {s : Zkir.IrType × Option Range} (h : s.1.isNative = false)
    (ss : List (Zkir.IrType × Option Range)) (xs : List Fr) :
    decodeSlots p (s :: ss) xs =
      if !s.1.valid then none
      else if xs.length < s.1.encodedWidth then none
      else (Zkir.decodeVal p s.1 (xs.take s.1.encodedWidth)).bind fun v =>
        (decodeSlots p ss (xs.drop s.1.encodedWidth)).bind fun vs => some (v :: vs) := by
  simp only [decodeSlots]
  cases hty : s.1 with
  | wire w => cases w <;> first | (simp [hty, Zkir.IrType.isNative] at h; done) | rfl
  | bytes n => rfl

/-- Binding inputs to consecutive variables: variable `k + j` gets the value of slot `j`. -/
theorem bindInputs_slots : ∀ (ins : List Input) (k : Nat) (env : Env) (xs : List Fr),
    ins.map (·.var) = List.range' k ins.length →
    bindInputs p env ins xs = (decodeSlots p (ins.map fun i => (i.ty, i.range)) xs).map fun vs =>
      fun v => if k ≤ v ∧ v < k + ins.length then vs.getD (v - k) (.native 0) else env v
  | [], k, env, [], _ => by
    simp only [bindInputs, List.map_nil, decodeSlots, Option.map_some, Option.some.injEq]
    funext v; split <;> first | (rename_i h; simp at h; omega) | rfl
  | [], k, env, _ :: _, _ => by simp [bindInputs, decodeSlots]
  | i :: ins, k, env, xs, h => by
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at h
    have henv : ∀ (val : Zkir.Value) (vs : List Zkir.Value),
        (fun v => if k + 1 ≤ v ∧ v < k + 1 + ins.length then vs.getD (v - (k + 1)) (.native 0)
          else (env.setVal i.var val) v)
        = fun v => if k ≤ v ∧ v < k + (ins.length + 1) then (val :: vs).getD (v - k) (.native 0) else env v := by
      intro val vs; funext v
      simp only [Env.setVal, h.1]
      by_cases hv : v = k
      · subst hv; simp; intro h; omega
      · by_cases h1 : k + 1 ≤ v ∧ v < k + 1 + ins.length
        · have h2 : k ≤ v ∧ v < k + (ins.length + 1) := by omega
          simp only [h1, h2, and_self, ↓reduceIte]
          obtain ⟨j, rfl⟩ : ∃ j, v = k + 1 + j := ⟨v - (k + 1), by omega⟩
          simp [show k + 1 + j - k = j + 1 by omega, show k + 1 + j - (k + 1) = j by omega]
        · have h2 : ¬ (k ≤ v ∧ v < k + (ins.length + 1)) := by omega
          simp [h1, h2, hv]
    have ih := fun env' xs' => bindInputs_slots ins (k + 1) env' xs' h.2
    simp only [List.map_cons, List.length_cons]
    cases hn : i.ty.isNative with
    | true =>
      have hty := IrType.eq_native_of_isNative hn
      cases xs with
      | nil => simp [bindInputs, decodeSlots, hty]
      | cons x rest =>
        simp only [bindInputs, decodeSlots, hty]
        rw [show env.set i.var x = env.setVal i.var (.native x) from rfl, ih]
        cases decodeSlots p (ins.map fun i => (i.ty, i.range)) rest with
        | none => rfl
        | some vs => simp only [Option.map_some, henv]
    | false =>
      rw [bindInputs_cons_typed hn, decodeSlots_cons_typed (s := (i.ty, i.range)) hn]
      by_cases hv : (!i.ty.valid) = true
      · simp [hv]
      · by_cases hl : xs.length < i.ty.encodedWidth
        · simp [hv, hl]
        · simp only [hv, hl, ↓reduceIte, Bool.false_eq_true]
          cases Zkir.decodeVal p i.ty (xs.take i.ty.encodedWidth) with
          | none => rfl
          | some val =>
            simp only [Option.bind_some, ih]
            cases decodeSlots p (ins.map fun i => (i.ty, i.range)) (xs.drop i.ty.encodedWidth) with
            | none => rfl
            | some vs => simp only [Option.map_some, Option.bind_some, henv]

/-- Binding field-element inputs to consecutive variables. -/
theorem bindInputs_consecutive : ∀ (ins : List Input) (k : Nat) (env : Env) (xs : List Fr),
    ins.map (·.var) = List.range' k ins.length → (∀ i ∈ ins, i.ty = .native) →
    bindInputs p env ins xs = if xs.length = ins.length then
      some (fun v => if k ≤ v ∧ v < k + ins.length then .native (xs.getD (v - k) 0) else env v) else none
  | [], k, env, [], _, _ => by simp only [bindInputs]; simp; funext v; split <;> first | omega | rfl
  | [], k, env, _ :: _, _, _ => by simp [bindInputs]
  | i :: _, k, env, [], _, hty => by simp [bindInputs, hty i (List.mem_cons_self ..)]
  | i :: ins, k, env, x :: xs, h, hty => by
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at h
    simp only [bindInputs, hty i (List.mem_cons_self ..), List.length_cons, Nat.add_right_cancel_iff]
    rw [bindInputs_consecutive ins (k + 1) _ xs h.2 fun j hj => hty j (List.mem_cons_of_mem _ hj)]
    split
    · congr 1; funext v
      simp only [Env.set, Env.setVal, h.1]
      by_cases hv : v = k
      · subst hv; simp; intro h; omega
      · by_cases h1 : k + 1 ≤ v ∧ v < k + 1 + ins.length
        · have h2 : k ≤ v ∧ v < k + (ins.length + 1) := by omega
          simp only [h1, h2, and_self, ↓reduceIte]
          obtain ⟨j, rfl⟩ : ∃ j, v = k + 1 + j := ⟨v - (k + 1), by omega⟩
          simp [show k + 1 + j - k = j + 1 by omega, show k + 1 + j - (k + 1) = j by omega]
        · have h2 : ¬ (k ≤ v ∧ v < k + (ins.length + 1)) := by omega
          simp [h1, h2, hv]
    · rfl

/-- Whether a slot's value passes the slot's range check: an unchecked slot
    passes, a checked one must hold a field element in range. -/
def slotHolds (r : Option Range) (v : Zkir.Value) : Bool :=
  match r, v with
  | none, _ => true
  | some r, .native x => r.holds x
  | some _, _ => false

/-- Whether each slot's value passes the slot's range check. -/
def slotsHold (ss : List (Zkir.IrType × Option Range)) (vs : List Zkir.Value) : Bool :=
  (ss.zip vs).all fun x => slotHolds x.1.2 x.2

/-- On field elements, the slots' checks are the range checks. -/
theorem slotsHold_native : ∀ (rs : List (Option Range)) (xs : List Fr),
    slotsHold (rs.map fun r => (.native, r)) (xs.map .native) = rangesHold rs xs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | r :: rs, x :: xs => by
    have ih := slotsHold_native rs xs
    simp only [slotsHold, rangesHold, List.map_cons, List.zip_cons_cons, List.all_cons] at ih ⊢
    rw [ih]; cases r <;> rfl

/-- Executing the input checks: they pass, changing nothing, exactly when every
    checked input holds a field element in range. -/
theorem execAll_inputChecks_typed : ∀ (ins : List Input) (st : RunState),
    execAll p (inputChecks ins) st =
      if ins.all (fun i => slotHolds i.range (st.env i.var)) then some st else none
  | [], st => rfl
  | i :: ins, st => by
    have ih := execAll_inputChecks_typed ins st
    cases hr : i.range with
    | none =>
      have : inputChecks (i :: ins) = inputChecks ins := by simp [inputChecks, hr]
      rw [this, ih]; simp [hr, slotHolds]
    | some r =>
      have : inputChecks (i :: ins) = Stmt.constrain (.var i.var) r :: inputChecks ins := by
        simp [inputChecks, hr]
      rw [this]
      simp only [execAll, Stmt.exec, IR.Expr.eval_var, List.all_cons, hr]
      cases hv : st.env i.var with
      | native x => by_cases hx : r.holds x = true <;> simp [hx, ih, slotHolds]
      | _ => simp [slotHolds]

/-- Executing the input checks, the inputs holding the field elements `vals`: they pass,
    changing nothing, exactly when every checked input is in range. -/
theorem execAll_inputChecks_eq : ∀ (ins : List Input) (st : RunState) (vals : Var → Fr),
    (∀ i ∈ ins, st.env i.var = .native (vals i.var)) →
    execAll p (inputChecks ins) st =
      if ins.all (fun i => i.range.all (·.holds (vals i.var))) then some st else none
  | [], st, _, _ => rfl
  | i :: ins, st, vals, hv => by
    have ih := execAll_inputChecks_eq ins st vals fun j hj => hv j (List.mem_cons_of_mem _ hj)
    cases hr : i.range with
    | none =>
      have : inputChecks (i :: ins) = inputChecks ins := by simp [inputChecks, hr]
      rw [this, ih]; simp [hr]
    | some r =>
      have : inputChecks (i :: ins) = Stmt.constrain (.var i.var) r :: inputChecks ins := by
        simp [inputChecks, hr]
      rw [this]
      simp only [execAll, exec_constrain r (eval_var_native (hv i (List.mem_cons_self ..)))]
      by_cases hx : r.holds (vals i.var) = true
      · simp [hx, ih, hr]
      · simp [hx, hr]

theorem all_zip_range' (env : Var → Fr) : ∀ (k : Nat) (rs : List (Option Range)) (xs : List Fr),
    xs.length = rs.length → (∀ j (hj : j < xs.length), env (k + j) = xs[j]) →
    (((List.range' k rs.length).zip rs).all fun (vr : Nat × Option Range) => vr.2.all (·.holds (env vr.1)))
      = rangesHold rs xs
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, h, _ => by simp at h
  | _, _ :: _, [], h, _ => by simp at h
  | k, r :: rs, x :: xs, hl, he => by
    simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.all_cons, rangesHold] at *
    have h0 : env k = x := by simpa using he 0 (by simp)
    rw [h0, all_zip_range' env (k + 1) rs xs (by omega) fun j hj => by
      have := he (j + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1] using this]
    rfl

theorem all_zip_range'_slots (env : Env) : ∀ (k : Nat) (ss : List (Zkir.IrType × Option Range))
    (vs : List Zkir.Value),
    vs.length = ss.length → (∀ j (hj : j < vs.length), env (k + j) = vs[j]) →
    (((List.range' k ss.length).zip ss).all fun (x : Nat × Zkir.IrType × Option Range) =>
        slotHolds x.2.2 (env x.1))
      = slotsHold ss vs
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, h, _ => by simp at h
  | _, _ :: _, [], h, _ => by simp at h
  | k, s :: ss, v :: vs, hl, he => by
    simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.all_cons, slotsHold] at *
    have h0 : env k = v := by simpa using he 0 (by simp)
    rw [h0, all_zip_range'_slots env (k + 1) ss vs (by omega) fun j hj => by
      have := he (j + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1] using this]
    rfl

/-- The rest of a run once the inputs are bound: execute the statements, read the outputs,
    and require both transcripts to be used up (the tail of `Circuit.run`). -/
def runBody (p : Zkir.Prims) (stmts : List Stmt) (outs : List Expr) (env : Env) (priv pub : List Fr) :
    Option Zkir.Outcome := do
  let s ← execAll p stmts { env, priv, pub }
  let outputs ← Expr.evalList p s.env outs
  if s.priv.isEmpty && s.pub.isEmpty then pure { outputs, groups := s.groups } else none

/-- `runBody` with outputs of any wire types, each encoded as its type says. -/
def runBodyTyped (p : Zkir.Prims) (stmts : List Stmt) (outs : List (Expr × Zkir.IrType)) (env : Env)
    (priv pub : List Fr) : Option Zkir.Outcome := do
  let s ← execAll p stmts { env, priv, pub }
  let outputs ← evalOutputs p s.env outs
  if s.priv.isEmpty && s.pub.isEmpty then pure { outputs, groups := s.groups } else none

theorem runBodyTyped_native (stmts : List Stmt) (outs : List Expr) (env : Env) (priv pub : List Fr) :
    runBodyTyped p stmts (outs.map (·, .native)) env priv pub = runBody p stmts outs env priv pub := by
  simp only [runBodyTyped, runBody, evalOutputs_native]

/-- **Running a circuit.** The inputs are decoded into the slots of the
    arguments; if that succeeds and every checked slot is in range, the run is
    that of the body applied to the argument variables, variable `v` holding
    the value of slot `v`, with the result's slots as outputs. -/
theorem mkCircuit_runTyped {φ : Type} [CircuitFn φ] [CircuitFnSpec φ] (name : String) (names : List String)
    (f : φ) (xs priv pub : List Fr) :
    (mkCircuit name names f).run p xs priv pub =
      (decodeSlots p (CircuitFnSpec.slots φ) xs).bind fun vs =>
        if slotsHold (CircuitFnSpec.slots φ) vs = true then
          let r := (CircuitFnSpec.apply f (argVars 0 (CircuitFnSpec.slots φ).length)).run
            { next := (CircuitFnSpec.slots φ).length }
          runBodyTyped p r.2.stmts.toList (Value.typed r.1) (fun v => vs.getD v (.native 0)) priv pub
        else none := by
  have hb := CircuitFnSpec.build_run f names {}
  unfold mkCircuit
  generalize (CircuitFn.build f names).run {} = q at hb
  obtain ⟨sig, st⟩ := q
  obtain ⟨hi, ho, -, hst⟩ := hb
  have h0 : ({ ({} : Build) with next := ({} : Build).next + (CircuitFnSpec.slots φ).length } : Build)
      = { next := (CircuitFnSpec.slots φ).length } := by simp
  rw [h0] at ho hst
  simp only at hi ho hst ⊢
  generalize (CircuitFnSpec.apply f (argVars 0 (CircuitFnSpec.slots φ).length)).run
    { next := (CircuitFnSpec.slots φ).length } = r at ho hst
  generalize hrs : CircuitFnSpec.slots φ = ss at hi ho hst
  have hlen : sig.inputs.length = ss.length := by
    have := congrArg List.length hi; simpa using this
  have hvars : sig.inputs.map (·.var) = List.range' 0 sig.inputs.length := by
    have := congrArg (List.map Prod.fst) hi
    rw [List.map_map, List.map_fst_zip (by simp)] at this
    rw [hlen]; exact this
  have htys : sig.inputs.map (fun i => (i.ty, i.range)) = ss := by
    have := congrArg (List.map Prod.snd) hi
    rw [List.map_map, List.map_snd_zip (by simp)] at this
    exact this
  simp only [Circuit.run]
  rw [bindInputs_slots _ 0 _ xs hvars, htys]
  cases hd : decodeSlots p ss xs with
  | none => rfl
  | some vs =>
    have hvl := decodeSlots_length ss xs hd
    have henv : (fun v => if 0 ≤ v ∧ v < 0 + sig.inputs.length then vs.getD (v - 0) (.native 0)
          else (fun _ => Zkir.Value.native 0) v) = fun v => vs.getD v (.native 0) := by
      funext v; split
      · simp
      · rename_i h; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show vs.length ≤ v by omega)]
    simp only [Option.map_some, Option.bind_some, henv, Array.toList_append]
    change (execAll p (inputChecks sig.inputs ++ st.stmts.toList)
      { env := fun v => vs.getD v (.native 0), priv, pub }).bind _ = _
    rw [execAll_append, execAll_inputChecks_typed]
    have hall : (sig.inputs.all fun i => slotHolds i.range (vs.getD i.var (.native 0))) = slotsHold ss vs := by
      have := congrArg (List.all · fun (x : Nat × Zkir.IrType × Option Range) =>
        slotHolds x.2.2 (vs.getD x.1 (.native 0))) hi
      simp only [List.all_map] at this
      rw [← all_zip_range'_slots (fun v => vs.getD v (.native 0)) 0 ss vs hvl (fun j hj => by simp [hj])]
      exact this
    simp only [hall]
    by_cases hh : slotsHold ss vs = true
    · have hstm : st.stmts = r.2.stmts := (congrArg Build.stmts hst :)
      simp only [hh, ↓reduceIte, runBodyTyped, hstm, ho]
      rfl
    · simp [hh]

/-- The outputs of a result made of field elements are its field elements. -/
theorem evalOutputs_typed_native {ρ : Type} [Value ρ] [Value.Native ρ] (env : Env) (r : ρ) :
    evalOutputs p env (Value.typed r) = Expr.evalList p env (Value.toExprs r) := by
  rw [Value.typed_native, evalOutputs_native]

theorem mkCircuit_run {φ : Type} [CircuitFn φ] [CircuitFnSpec φ] [CircuitFnSpec.Native φ] (name : String)
    (names : List String) (f : φ) (xs priv pub : List Fr) :
    (mkCircuit name names f).run p xs priv pub =
      if xs.length = (CircuitFnSpec.ranges φ).length ∧ rangesHold (CircuitFnSpec.ranges φ) xs = true then
        let r := (CircuitFnSpec.apply f (argVars 0 (CircuitFnSpec.ranges φ).length)).run
          { next := (CircuitFnSpec.ranges φ).length }
        runBody p r.2.stmts.toList (Value.toExprs r.1) (fun v => .native (xs.getD v 0)) priv pub
      else none := by
  have : Value.Native (CircuitFnSpec.Res φ) := CircuitFnSpec.Native.res
  rw [mkCircuit_runTyped, CircuitFnSpec.slots_length, CircuitFnSpec.Native.slots, decodeSlots_native]
  by_cases hx : xs.length = (CircuitFnSpec.ranges φ).length
  · have henv : (fun v => (xs.map Zkir.Value.native).getD v (.native 0)) = fun v => .native (xs.getD v 0) := by
      funext v
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases xs[v]? <;> rfl
    simp only [hx, ↓reduceIte, Option.bind_some, slotsHold_native, true_and, henv, Value.typed_native,
      runBodyTyped_native]
  · simp [hx]

end Run

/-! ## Widths of composite values -/

theorem Shape.tysList_eq : ∀ ss : List Shape, Shape.tysList ss = ss.flatMap Shape.tys
  | [] => rfl
  | s :: ss => by simp [Shape.tysList, Shape.tysList_eq ss]
theorem Shape.ranges_tuple (ss : List Shape) : (Shape.tuple ss).ranges = ss.flatMap Shape.ranges := by
  simp [Shape.ranges, Shape.tys, Shape.tysList_eq, List.flatMap_assoc]; rfl
theorem Shape.ranges_struct (n : String) (fs : List String) (ss : List Shape) :
    (Shape.struct n fs ss).ranges = ss.flatMap Shape.ranges := by
  simp [Shape.ranges, Shape.tys, Shape.tysList_eq, List.flatMap_assoc]; rfl
theorem Shape.ranges_vector (n : Nat) (e : Shape) :
    (Shape.vector n e).ranges = (List.replicate n e.ranges).flatten := by
  simp only [Shape.ranges, Shape.tys]
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, List.flatMap_append, ih]
theorem Shape.ranges_prim (t : Ty) : (Shape.prim t).ranges = t.ranges := by
  simp [Shape.ranges, Shape.tys]
theorem Value.width_prod {α β} [Value α] [Value β] : Value.width (α × β) = Value.width α + Value.width β := by
  simp [Value.width, Value.slots_prod]
theorem Value.width_maybe {α} [Value α] : Value.width (Maybe α) = 1 + Value.width α := by
  simp [Value.width, Value.slots_maybe]; omega
theorem Value.width_vector {α} [Value α] {n} : Value.width (Vector α n) = n * Value.width α := by
  simp [Value.width, Value.slots_vector]
theorem Value.width_bytes {n} : Value.width (Bytes n) = byteLimbs n := by
  rw [Value.width_native]; simp [Value.ranges, Value.shape, Shape.ranges_prim, Ty.ranges]
/-- Two lists of expressions mean the same, everywhere. -/
def ExprsEquiv (es fs : List Expr) : Prop := ∀ p env, Expr.evalList p env es = Expr.evalList p env fs

theorem evalList_append (p : Zkir.Prims) (env : Env) : ∀ (a b : List Expr),
    Expr.evalList p env (a ++ b) = (do let x ← Expr.evalList p env a; let y ← Expr.evalList p env b; pure (x ++ y))
  | [], b => by simp [Expr.evalList]
  | e :: a, b => by
    simp only [List.cons_append, Expr.evalList, evalList_append p env a b]
    cases e.eval p env <;> cases Expr.evalList p env a <;> cases Expr.evalList p env b <;> rfl

theorem ExprsEquiv.refl (es : List Expr) : ExprsEquiv es es := fun _ _ => rfl
theorem ExprsEquiv.append {a b c d : List Expr} (h1 : ExprsEquiv a c) (h2 : ExprsEquiv b d) :
    ExprsEquiv (a ++ b) (c ++ d) := fun p env => by rw [evalList_append, evalList_append, h1, h2]

theorem ExprsEquiv.flatten_ofFn : ∀ {n : Nat} (F G : Fin n → List Expr), (∀ i, ExprsEquiv (F i) (G i)) →
    ExprsEquiv (List.ofFn F).flatten (List.ofFn G).flatten
  | 0, _, _, _ => ExprsEquiv.refl _
  | n + 1, F, G, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons]
    exact (h 0).append (ExprsEquiv.flatten_ofFn _ _ fun i => h i.succ)

theorem flatten_chunks {β : Type} (w : Nat) : ∀ (n : Nat) (es : List β), es.length = n * w →
    (List.ofFn fun (i : Fin n) => (es.drop (i.val * w)).take w).flatten = es
  | 0, es, h => by simp at h; simp [h]
  | n + 1, es, h => by
    rw [List.ofFn_succ, List.flatten_cons]
    have ih := flatten_chunks w n (es.drop w) (by simp [h, Nat.succ_mul])
    simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero, Fin.val_succ]
    have : ∀ i : Fin n, (es.drop ((i.val + 1) * w)).take w = ((es.drop w).drop (i.val * w)).take w := by
      intro i; rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]
    simp only [this, ih, List.take_append_drop]
/-- Reading a value off a list of the right length and flattening it again keeps the meaning
    of every element. -/
def Value.RoundTrip (α : Type) [Value α] : Prop :=
  ∀ es : List Expr, es.length = Value.width α → ExprsEquiv (Value.toExprs (Value.ofExprs es : α)) es

theorem Value.width_field : Value.width Field = 1 := rfl
theorem Value.width_boolean : Value.width Boolean = 1 := rfl
theorem Value.width_uint {m : Nat} : Value.width (Uint m) = 1 := by
  rw [Value.width_native]; simp [Value.ranges, Value.shape, Shape.ranges_prim, ranges_uint]
theorem Value.width_unit : Value.width Unit = 0 := rfl

theorem single_of_length {β : Type} {es : List β} (h : es.length = 1) : ∃ e, es = [e] := by
  match es, h with
  | [e], _ => exact ⟨e, rfl⟩

theorem roundTrip_field : Value.RoundTrip Field := fun es h => by
  obtain ⟨e, rfl⟩ := single_of_length h; exact ExprsEquiv.refl _
theorem roundTrip_boolean : Value.RoundTrip Boolean := fun es h => by
  obtain ⟨e, rfl⟩ := single_of_length h; exact ExprsEquiv.refl _
theorem roundTrip_unit : Value.RoundTrip Unit := fun es h => by
  match es, h with | [], _ => exact ExprsEquiv.refl _
theorem roundTrip_uint {m : Nat} (hm : m ≤ Uint.maxBound) : Value.RoundTrip (Uint m) := fun es h => by
  obtain ⟨e, rfl⟩ := single_of_length (h.trans Value.width_uint)
  intro p env
  show Expr.evalList p env [Uint.capped m e] = _
  simp [Expr.evalList, Uint.capped_eval hm]
theorem roundTrip_bytes {n : Nat} : Value.RoundTrip (Bytes n) := fun es h => by
  rw [Value.width_bytes] at h
  show ExprsEquiv (es.take (byteLimbs n)) es
  rw [← h, List.take_length]; exact ExprsEquiv.refl _

theorem Value.take_eq {α : Type} [Value α] (es : List Expr) :
    Value.take α es = (Value.ofExprs (es.take (Value.width α)), es.drop (Value.width α)) := rfl

theorem roundTrip_prod {α β : Type} [Value α] [Value β] (ha : Value.RoundTrip α) (hb : Value.RoundTrip β) :
    Value.RoundTrip (α × β) := fun es h => by
  rw [Value.width_prod] at h
  show ExprsEquiv (Value.toExprs (Value.ofExprs (es.take (Value.width α)) : α) ++
    Value.toExprs (Value.ofExprs (es.drop (Value.width α)) : β)) es
  conv => rhs; rw [← List.take_append_drop (Value.width α) es]
  exact (ha _ (by simp; omega)).append (hb _ (by simp; omega))

theorem roundTrip_mprod {α β : Type} [Value α] [Value β] (ha : Value.RoundTrip α) (hb : Value.RoundTrip β) :
    Value.RoundTrip (MProd α β) := fun es h => by
  have hw : Value.width (MProd α β) = Value.width α + Value.width β := Value.width_prod (α := α) (β := β)
  rw [hw] at h
  show ExprsEquiv (Value.toExprs (Value.ofExprs (es.take (Value.width α)) : α) ++
    Value.toExprs (Value.ofExprs (es.drop (Value.width α)) : β)) es
  conv => rhs; rw [← List.take_append_drop (Value.width α) es]
  exact (ha _ (by simp; omega)).append (hb _ (by simp; omega))

theorem roundTrip_maybe {α : Type} [Value α] (ha : Value.RoundTrip α) : Value.RoundTrip (Maybe α) := fun es h => by
  rw [Value.width_maybe] at h
  match es, h with
  | [], h => simp at h; omega
  | e :: es, h =>
    show ExprsEquiv ([e] ++ Value.toExprs (Value.ofExprs es : α)) ([e] ++ es)
    exact (ExprsEquiv.refl _).append (ha _ (by simp at h; omega))

theorem roundTrip_forInStep {α : Type} [Value α] (ha : Value.RoundTrip α) : Value.RoundTrip (ForInStep α) :=
  fun es h => ha es h

theorem roundTrip_vector {α : Type} [Value α] {n : Nat} (ha : Value.RoundTrip α) :
    Value.RoundTrip (Vector α n) := fun es h => by
  rw [Value.width_vector] at h
  show ExprsEquiv ((Vector.ofFn fun (i : Fin n) =>
    (Value.ofExprs ((es.drop (i.val * Value.width α)).take (Value.width α)) : α)).toList.flatMap Value.toExprs) es
  rw [Vector.toList_ofFn, List.flatMap_def, List.map_ofFn]
  conv => rhs; rw [← flatten_chunks (Value.width α) n es h]
  refine ExprsEquiv.flatten_ofFn _ _ fun i => ha _ ?_
  simp only [List.length_take, List.length_drop, h]
  have : i.val * Value.width α + Value.width α ≤ n * Value.width α := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt
  omega

/-! ## Each argument means the inputs at its position -/

/-- A value means the list of field elements its expressions evaluate to. -/
def Value.Is (p : Zkir.Prims) (env : Env) {α : Type} [Value α] (a : α) (xs : List Fr) : Prop :=
  Expr.evalList p env (Value.toExprs a) = some xs

section Decode
variable {p : Zkir.Prims}

/-- Feeding arguments to `α → φ`: the first `width α` expressions make the first argument. -/
@[simp] theorem CircuitFnSpec.apply_arrow {α φ : Type} [Value α] [CircuitFn φ] [CircuitFnSpec φ]
    (f : α → φ) (xs : List Expr) :
    CircuitFnSpec.apply f xs =
      CircuitFnSpec.apply (f (Value.ofExprs (xs.take (Value.width α)))) (xs.drop (Value.width α)) := rfl

/-- With no arguments left, the body is the function itself. -/
@[simp] theorem CircuitFnSpec.apply_result {ρ : Type} [Value ρ] (m : CircuitM ρ) (xs : List Expr) :
    CircuitFnSpec.apply m xs = m := rfl

@[simp] theorem CircuitFnSpec.ranges_arrow {α φ : Type} [Value α] [CircuitFn φ] [CircuitFnSpec φ] :
    CircuitFnSpec.ranges (α → φ) = Value.ranges α ++ CircuitFnSpec.ranges φ := rfl

@[simp] theorem CircuitFnSpec.ranges_result {ρ : Type} [Value ρ] : CircuitFnSpec.ranges (CircuitM ρ) = [] := rfl

@[simp] theorem CircuitFnSpec.slots_arrow {α φ : Type} [Value α] [CircuitFn φ] [CircuitFnSpec φ] :
    CircuitFnSpec.slots (α → φ) = Value.slots α ++ CircuitFnSpec.slots φ := rfl

@[simp] theorem CircuitFnSpec.slots_result {ρ : Type} [Value ρ] : CircuitFnSpec.slots (CircuitM ρ) = [] := rfl

/-- Feeding the input variables to `α → φ`: the first argument is read off the first `width α`. -/
theorem CircuitFnSpec.apply_argVars_slots {α φ : Type} [Value α] [CircuitFn φ] [CircuitFnSpec φ]
    (f : α → φ) (k : Nat) :
    CircuitFnSpec.apply f (argVars k (CircuitFnSpec.slots (α → φ)).length) =
      CircuitFnSpec.apply (f (Value.ofExprs (argVars k (Value.width α))))
        (argVars (k + Value.width α) (CircuitFnSpec.slots φ).length) := by
  rw [CircuitFnSpec.apply_arrow, CircuitFnSpec.slots_arrow, List.length_append]
  rw [show (Value.slots α).length = Value.width α from rfl, argVars_take, argVars_drop]

/-- The same in terms of the range checks, for a first argument made of field elements. -/
theorem CircuitFnSpec.apply_argVars {α φ : Type} [Value α] [Value.Native α] [CircuitFn φ] [CircuitFnSpec φ]
    (f : α → φ) (k : Nat) :
    CircuitFnSpec.apply f (argVars k (CircuitFnSpec.ranges (α → φ)).length) =
      CircuitFnSpec.apply (f (Value.ofExprs (argVars k (Value.width α))))
        (argVars (k + Value.width α) (CircuitFnSpec.ranges φ).length) := by
  rw [CircuitFnSpec.apply_arrow, CircuitFnSpec.ranges_arrow, List.length_append]
  rw [← Value.width_native, argVars_take, argVars_drop]

/-- Field elements, as values, are read back as they are. -/
theorem asNatives_map_native : ∀ xs : List Fr, asNatives (xs.map .native) = some xs
  | [] => rfl
  | x :: xs => by simp [asNatives, asNatives_map_native xs]

/-- The input variables evaluate to their values, when these are all field elements. -/
theorem evalList_argVars (env : Env) (k n : Nat) :
    Expr.evalList p env (argVars k n) = asNatives ((List.range' k n).map env) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [argVars, List.range'_succ, List.map_cons, Expr.evalList, IR.Expr.eval_var] at ih ⊢
    rw [ih]
    cases env k <;> first | rfl | (simp only [asNatives, Value.asNative_native]; cases asNatives _ <;> rfl)

/-- The values of the input variables `k … k+n-1` are the inputs at those positions. -/
theorem range'_map_getD (xs : List Fr) (k n : Nat) (h : k + n ≤ xs.length) :
    (List.range' k n).map (fun v => xs.getD v 0) = (xs.drop k).take n := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp at h1
  simp [List.getElem_range', List.getElem?_eq_getElem (show k + i < xs.length by omega)]

/-- **Decoding.** An argument of a type that round-trips, read off input variables `k …`,
    means the field elements those variables hold. -/
theorem arg_is {α : Type} [Value α] (h : Value.RoundTrip α) (env : Env) (k : Nat) {xs : List Fr}
    (hx : (List.range' k (Value.width α)).map env = xs.map .native) :
    Value.Is p env (Value.ofExprs (argVars k (Value.width α)) : α) xs := by
  unfold Value.Is
  rw [h _ (by simp [argVars]) p env, evalList_argVars, hx, asNatives_map_native]

/-- **Decoding**, with the inputs bound as `mkCircuit_run` binds them: an argument at offset `k`
    means the inputs `k … k + width α - 1`. -/
theorem arg_is_inputs {α : Type} [Value α] (h : Value.RoundTrip α) (xs : List Fr) (k : Nat)
    (hk : k + Value.width α ≤ xs.length) :
    Value.Is p (fun v => .native (xs.getD v 0)) (Value.ofExprs (argVars k (Value.width α)) : α)
      ((xs.drop k).take (Value.width α)) :=
  arg_is h _ k (by rw [← range'_map_getD xs k _ hk, List.map_map]; rfl)

/-- Range checks of consecutive arguments. -/
theorem rangesHold_append (r₁ r₂ : List (Option Range)) (xs : List Fr) (h : r₁.length ≤ xs.length) :
    rangesHold (r₁ ++ r₂) xs = (rangesHold r₁ (xs.take r₁.length) && rangesHold r₂ (xs.drop r₁.length)) := by
  induction r₁ generalizing xs with
  | nil => simp [rangesHold]
  | cons r r₁ ih =>
    match xs, h with
    | x :: xs, h =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at h
      simp only [rangesHold, List.cons_append, List.zip_cons_cons, List.all_cons, List.length_cons,
        List.take_succ_cons, List.drop_succ_cons] at ih ⊢
      rw [ih xs h, Bool.and_assoc]

/-- A `Uint m` argument whose input passed its range check means the input's number. -/
theorem arg_uint_is {m : Nat} (hm : m ≤ Uint.maxBound) (env : Env) (v : Var) {x : Fr}
    (hx : env v = .native x) (h : rangesHold (Value.ranges (Uint m)) [x] = true) :
    Uint.Is p env (Value.ofExprs [Expr.var v] : Uint m) x.val := by
  rw [valueRanges_uint] at h
  have hv := uint_of_holds (p := p) (Uint.lt_of_le_maxBound hm) hx (by simpa [rangesHold] using h)
  exact ⟨hv.1, by show (Uint.capped m _).eval p env = _; rw [Uint.capped_eval hm]; exact hv.2⟩

/-- A `Boolean` argument whose input passed its range check means a truth value. -/
theorem arg_boolean_is (env : Env) (v : Var) {x : Fr} (hx : env v = .native x)
    (h : rangesHold (Value.ranges Boolean) [x] = true) :
    ∃ b, Boolean.Is p env (Value.ofExprs [Expr.var v] : Boolean) b :=
  boolean_of_holds hx (by simpa [rangesHold, Value.ranges, Value.shape, Shape.ranges_prim, Ty.ranges] using h)

end Decode
end Damp
