/-
What the typed and cryptographic operations of `Damp/Lang/Crypto.lean` mean,
against the reference semantics of the IR (`Damp/IR/Semantics.lean`).

A typed value is a wrapper around an IR expression whose value is a ZKIR value
(`Zkir.Value`): a point, an element of a foreign field. `Wire.Is p env x v`
says the wire `x` evaluates to `v`; `Value.IsVal` says the same of every slot
of a value of any type. Each operation with one result is shown to evaluate to
what the instruction of the same name computes from the operands' values (the
curve and field operations themselves are parameters of the semantics,
`Zkir.Prims`), failing exactly when it does:

* curve arithmetic: `ecAdd_is`, `ecMul_is`, `ecMulGenerator_is`,
  `constructJubjubPoint_is`, `hashToCurve_is`;
* foreign-field arithmetic: `ff_add_is`, `ff_mul_is`, `ff_sub_is`, `neg_is`,
  `inv_is`, and `Field.inv_is` for the native field;
* casts: `Field.toJubjubScalar_is`, `Bytes.toField_is` (two limbs: the
  reconstituted field element, or no value when it would overflow),
  `Bytes.toForeign_is`, `Bytes.toCurve25519Scalar_is`, `Bytes.index_eval`;
* `==.` and `select` on typed values: `cmpEq_point_is`, `cmpEq_ffield_is`,
  `select_wire_is`; the default value: `zero_wire`.

The operations that emit a statement are described by `Runs`, as the
statements of `Contract.lean` are (`Logic.lean`); all of them are one
multi-output instruction into fresh variables (`Runs.unpackFresh`):
`Runs.coords` (`into_coordinates`), `Runs.jubjubCoords` (`jubjubPointX/Y`),
`Runs.bytesIntoNatives`, `Runs.toBytes`,
`Runs.toField` (`encode` of a `JubjubScalar`), `Runs.encodeSlot` and
`Runs.encodeWire` (`Value.encode` of a typed value: what a ledger write and a
hash see), and `Runs.keccak256` / `Runs.sha512` for values made of field
elements; `Runs.val_wire` is `const` on a typed value.

Not proved here: run-level statements for the five signature and address
checks (`jubjubSchnorrVerify`, …), which are compositions of the operations
above, and `Value.encode` of a structure mixing typed and field-element slots.

Typed circuit inputs and outputs are in `Args.lean` and `Circuit.lean`
(`mkCircuit_runTyped`, `mkCircuit_runTyped_of_Runs`): an argument is read off
the input variables, which hold the decoded slots (`arg_wire_is`). A typed
witness result and a typed ledger read are what `readAllTyped` and
`readLedgerTyped` bind: `exec_witnessStmt` and `exec_ledger_eq_typed` /
`ledgerStmt_typed` reduce the statements `askWitness` and `ledgerRead` emit
(`askWitness_run_slots`, `ledgerRead_run_wire`) to the typed statements,
whose execution is those two functions.
-/
import Damp.Lang.Crypto
import Damp.Proofs.Interface.LedgerLogic

namespace Damp
open IR Zkir

variable {p : Zkir.Prims} {env : Env}

/-! ## Meaning predicates -/

/-- The wire `x` evaluates to the ZKIR value `v`. -/
def Wire.Is (p : Zkir.Prims) (env : Env) {w : WireTy} (x : Wire w) (v : Zkir.Value) : Prop :=
  x.expr.evalVal p env = some v

/-- A value means the list of ZKIR values its slots evaluate to. -/
def Value.IsVal (p : Zkir.Prims) (env : Env) {α : Type} [Value α] (a : α) (vs : List Zkir.Value) : Prop :=
  Expr.evalValList p env (Value.toExprs a) = some vs

theorem Wire.isVal_iff {w : WireTy} {x : Wire w} {v : Zkir.Value} :
    Value.IsVal p env x [v] ↔ Wire.Is p env x v := by
  unfold Value.IsVal Wire.Is
  show Expr.evalValList p env [x.expr] = some [v] ↔ _
  simp only [Expr.evalValList, Option.bind_eq_bind, Option.pure_def]
  cases x.expr.evalVal p env <;> simp

/-- Expressions that evaluate to field elements evaluate, as values, to those. -/
theorem evalValList_of_evalList : ∀ {es : List Expr} {xs : List Fr}, Expr.evalList p env es = some xs →
    Expr.evalValList p env es = some (xs.map .native)
  | [], xs, h => by simp [Expr.evalList] at h; subst h; rfl
  | e :: es, xs, h => by
    obtain ⟨x, xs', he, hes, rfl⟩ := evalList_cons.1 h
    simp [Expr.evalValList, Expr.evalVal_of_eval he, evalValList_of_evalList hes]

/-- A value made of field elements means them, as ZKIR values. -/
theorem Value.Is.isVal {α : Type} [Value α] {a : α} {xs : List Fr} (h : Value.Is p env a xs) :
    Value.IsVal p env a (xs.map .native) := evalValList_of_evalList h

/-- A field element, as a ZKIR value. -/
theorem Field.Is.evalVal {x : Field} {v : Fr} (h : Field.Is p env x v) : x.expr.evalVal p env = some (.native v) :=
  Expr.evalVal_of_eval h

/-! ## Curve arithmetic -/

/-- `ecAdd` is the curve's addition (`Prims.ecAdd`). -/
theorem ecAdd_is {c : Curve} {a b : Point c} {x₁ y₁ x₂ y₂ : Nat} {i₁ i₂ : Bool}
    (ha : Wire.Is p env a (.point c x₁ y₁ i₁)) (hb : Wire.Is p env b (.point c x₂ y₂ i₂)) :
    (ecAdd a b).expr.evalVal p env = p.ecAdd c (.point c x₁ y₁ i₁) (.point c x₂ y₂ i₂) := by
  unfold Wire.Is at ha hb
  simp [ecAdd, Expr.evalVal, Expr.evalValList, ha, hb, ZOp.eval]

/-- `ecMul` is the curve's scalar multiplication (`Prims.ecMul`). -/
theorem ecMul_is {w : WireTy} {c : Curve} [ScalarOf w c] {a : Point c} {s : Wire w} {x y : Nat} {i : Bool}
    {vs : Zkir.Value} (ha : Wire.Is p env a (.point c x y i)) (hs : Wire.Is p env s vs) :
    (ecMul a s).expr.evalVal p env = p.ecMul c (.point c x y i) vs := by
  unfold Wire.Is at ha hs
  simp [ecMul, Expr.evalVal, Expr.evalValList, ha, hs, ZOp.eval]

theorem curveOfScalar_scalarOf (c : Curve) : curveOfScalar? c.scalarOf = some c := by
  cases c <;> rfl

/-- `ecMulGenerator` is multiplication of the generator of the scalar's curve (`Prims.ecMulGen`). -/
theorem ecMulGenerator_is {w : WireTy} {c : Curve} [h : ScalarOf w c] {s : Wire w} {n : Nat}
    (hs : Wire.Is p env s (.ffield w n)) :
    (ecMulGenerator s : Point c).expr.evalVal p env = p.ecMulGen c (.ffield w n) := by
  unfold Wire.Is at hs
  have hc : curveOfScalar? w = some c := by rw [← h.eq]; exact curveOfScalar_scalarOf c
  simp [ecMulGenerator, Expr.evalVal, Expr.evalValList, hs, ZOp.eval, hc]

/-- `constructJubjubPoint` is `from_coordinates` on the two field elements (`Prims.fromCoords`). -/
theorem constructJubjubPoint_is {x y : Field} {vx vy : Fr} (hx : Field.Is p env x vx) (hy : Field.Is p env y vy) :
    (constructJubjubPoint x y).expr.evalVal p env = p.fromCoords .jubjub (.native vx) (.native vy) := by
  simp [constructJubjubPoint, Expr.evalVal, Expr.evalValList, hx.evalVal, hy.evalVal, ZOp.eval]

theorem asNatives_map_native' : ∀ xs : List Fr, asNatives (xs.map .native) = some xs
  | [] => rfl
  | x :: xs => by simp [asNatives, asNatives_map_native' xs]

/-- `hashToCurve` of a value made of field elements is `Prims.hashToCurve` of them. -/
theorem hashToCurve_is {α : Type} [Value α] [Value.Native α] {x : α} {xs : List Fr} (hx : Value.Is p env x xs) :
    Wire.Is p env (hashToCurve x) (p.hashToCurve xs) := by
  unfold Wire.Is
  simp [hashToCurve, Expr.evalVal, evalValList_of_evalList hx, ZOp.eval, asNatives_map_native']

/-! ## Foreign-field arithmetic -/

section FF
variable {c : ForeignCurve} {k : FieldKind} {a b : Wire (.foreignField c k)} {x y : Nat}

/-- `a + b` in a foreign field is the field's addition (`Prims.ffAdd`). -/
theorem ff_add_is (ha : Wire.Is p env a (.ffield (.foreignField c k) x))
    (hb : Wire.Is p env b (.ffield (.foreignField c k) y)) :
    (a + b).expr.evalVal p env = (p.ffAdd (.foreignField c k) x y).map (.ffield (.foreignField c k)) := by
  unfold Wire.Is at ha hb
  show (Expr.zop .add [a.expr, b.expr]).evalVal p env = _
  simp [Expr.evalVal, Expr.evalValList, ha, hb, ZOp.eval]

/-- `a * b` in a foreign field is the field's multiplication (`Prims.ffMul`). -/
theorem ff_mul_is (ha : Wire.Is p env a (.ffield (.foreignField c k) x))
    (hb : Wire.Is p env b (.ffield (.foreignField c k) y)) :
    (a * b).expr.evalVal p env = (p.ffMul (.foreignField c k) x y).map (.ffield (.foreignField c k)) := by
  unfold Wire.Is at ha hb
  show (Expr.zop .mul [a.expr, b.expr]).evalVal p env = _
  simp [Expr.evalVal, Expr.evalValList, ha, hb, ZOp.eval]

/-- `neg a` is the field's negation (`Prims.ffNeg`). -/
theorem neg_is (ha : Wire.Is p env a (.ffield (.foreignField c k) x)) :
    (neg a).expr.evalVal p env = (p.ffNeg (.foreignField c k) x).map (.ffield (.foreignField c k)) := by
  unfold Wire.Is at ha
  simp [neg, Expr.evalVal, Expr.evalValList, ha, ZOp.eval]

/-- `inv a` is the field's inverse (`Prims.ffInv`). -/
theorem inv_is (ha : Wire.Is p env a (.ffield (.foreignField c k) x)) :
    (inv a).expr.evalVal p env = (p.ffInv (.foreignField c k) x).map (.ffield (.foreignField c k)) := by
  unfold Wire.Is at ha
  simp [inv, Expr.evalVal, Expr.evalValList, ha, ZOp.eval]

/-- `a - b` in a foreign field: `b` negated, then added. -/
theorem ff_sub_is (ha : Wire.Is p env a (.ffield (.foreignField c k) x))
    (hb : Wire.Is p env b (.ffield (.foreignField c k) y)) :
    (a - b).expr.evalVal p env = (p.ffNeg (.foreignField c k) y).bind fun ny =>
      (p.ffAdd (.foreignField c k) x ny).map (.ffield (.foreignField c k)) := by
  unfold Wire.Is at ha hb
  show (Expr.zop .add [a.expr, .zop .neg [b.expr]]).evalVal p env = _
  simp only [Expr.evalVal, Expr.evalValList, ha, hb, ZOp.eval, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]
  cases p.ffNeg (.foreignField c k) y <;> simp

end FF

/-- `Field.inv` is the inverse in the native field; it has no value at 0. -/
theorem Field.inv_is {a : Field} {x : Fr} (ha : Field.Is p env a x) :
    a.inv.expr.evalVal p env =
      if x = 0 then none else some (.native (Fr.ofNat (natModPow x.val (Fr.modulus - 2) Fr.modulus))) := by
  simp [Field.inv, Expr.evalVal, Expr.evalValList, ha.evalVal, ZOp.eval]

/-! ## Casts -/

/-- `x as JubjubScalar` is the field element reduced into Jubjub's scalar field. -/
theorem Field.toJubjubScalar_is {x : Field} {v : Fr} (hx : Field.Is p env x v) :
    Wire.Is p env x.toJubjubScalar (.ffield .jubjubScalar (p.jubjubScalarFromNative v)) := by
  unfold Wire.Is
  simp [Field.toJubjubScalar, Expr.evalVal, Expr.evalValList, hx.evalVal, ZOp.eval, Zkir.Value.asNative]

/-- The two limbs of a `Bytes n` whose limbs evaluate to `[h, l]`. -/
theorem Bytes.limbs_of_is {n : Nat} {b : Bytes n} {h l : Fr} (hb : Bytes.Is p env b [h, l]) :
    ∃ e₁ e₂, b.limbs = [e₁, e₂] ∧ e₁.eval p env = some h ∧ e₂.eval p env = some l := by
  unfold Bytes.Is at hb
  match hl : b.limbs, hb with
  | [e₁, e₂], hb =>
    obtain ⟨x, xs', h1, hrest, hxs⟩ := evalList_cons.1 hb
    obtain ⟨y, ys', h2, hnil, hys⟩ := evalList_cons.1 hrest
    simp only [Expr.evalList, Option.some.injEq] at hnil
    subst hnil hys
    simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨rfl, rfl⟩ := hxs
    exact ⟨e₁, e₂, rfl, h1, h2⟩
  | [], hb => simp [Expr.evalList] at hb
  | [_], hb =>
    obtain ⟨_, _, _, hrest, hxs⟩ := evalList_cons.1 hb
    simp only [Expr.evalList, Option.some.injEq] at hrest; subst hrest; simp at hxs
  | _ :: _ :: _ :: _, hb =>
    obtain ⟨_, _, _, hrest, hxs⟩ := evalList_cons.1 hb
    obtain ⟨_, _, _, hrest2, hys⟩ := evalList_cons.1 hrest
    obtain ⟨_, _, _, _, hzs⟩ := evalList_cons.1 hrest2
    subst hzs hys; simp at hxs

/-- **`Bytes<n> as Field` for a value of two limbs** (32 to 62 bytes): the top
    limb `h` times `2 ^ 248` plus the low limb `l`, as a field element when
    that number is below the field's order (and `l` is a limb), and no value
    otherwise, which is when Compact's cast fails. -/
theorem Bytes.toField_is {n : Nat} {b : Bytes n} {h l : Fr} (hn : 31 < n) (hn' : n ≤ 62)
    (hb : Bytes.Is p env b [h, l]) :
    b.toField.expr.eval p env =
      if l.val < 2 ^ 248 ∧ h.val * 2 ^ 248 + l.val < Fr.modulus then
        some (Fr.ofNat (h.val * 2 ^ 248 + l.val))
      else none := by
  obtain ⟨e₁, e₂, hl, h1, h2⟩ := Bytes.limbs_of_is hb
  have h31 : ¬ n ≤ 31 := by omega
  simp only [Bytes.toField, h31, hn', ↓reduceIte, hl, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero,
    IR.Expr.eval, Expr.evalVal, Expr.evalValList, Expr.evalVal_of_eval h1, Expr.evalVal_of_eval h2, ZOp.eval,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Zkir.Value.asNative, reconstitute]
  by_cases hc : l.val < 2 ^ 248 ∧ h.val * 2 ^ 248 + l.val < Fr.modulus
  · simp [hc.1, hc.2]
  · by_cases hl' : l.val < 2 ^ 248
    · have : ¬ h.val * 2 ^ 248 + l.val < Fr.modulus := fun h' => hc ⟨hl', h'⟩
      simp [hl', this]
    · simp [hl']

theorem evalList_reverse : ∀ {es : List Expr} {xs : List Fr}, Expr.evalList p env es = some xs →
    Expr.evalList p env es.reverse = some xs.reverse
  | [], xs, h => by simp [Expr.evalList] at h; subst h; rfl
  | e :: es, xs, h => by
    obtain ⟨x, xs', he, hes, rfl⟩ := evalList_cons.1 h
    rw [List.reverse_cons, List.reverse_cons]
    exact evalList_append_some (evalList_reverse hes) (by simp [Expr.evalList, he])

/-- The limbs of a `Bytes n`, least significant first, as one ZKIR byte string
    (`bytes_from_natives`; no value unless each limb fits its bytes). -/
theorem Bytes.packed_evalVal {n : Nat} {b : Bytes n} {xs : List Fr} (hb : Bytes.Is p env b xs) :
    b.packed.evalVal p env = (bytesOfNatives n xs.reverse).map Zkir.Value.bytes := by
  unfold Bytes.Is at hb
  simp only [Bytes.packed, Expr.evalVal, evalValList_of_evalList (evalList_reverse hb), ZOp.eval,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, asNatives_map_native']
  cases bytesOfNatives n xs.reverse <;> rfl

/-- **`Bytes<32> as <foreign field>`**: the 32 bytes converted by
    `Prims.fromBytes` (which reduces modulo the field's order). -/
theorem Bytes.toForeign_is {c : ForeignCurve} {k : FieldKind} {b : Bytes 32} {xs : List Fr}
    (hb : Bytes.Is p env b xs) :
    (b.toForeign : Wire (.foreignField c k)).expr.evalVal p env =
      (bytesOfNatives 32 xs.reverse).bind (p.fromBytes (.foreignField c k)) := by
  simp only [Bytes.toForeign, Expr.evalVal, Expr.evalValList, Bytes.packed_evalVal hb, Option.bind_eq_bind,
    Option.pure_def]
  cases bytesOfNatives 32 xs.reverse <;> simp [ZOp.eval]

/-- **`Bytes<64> as Curve25519Scalar`**: the 64 bytes converted by `Prims.fromBytes`. -/
theorem Bytes.toCurve25519Scalar_is {b : Bytes 64} {xs : List Fr} (hb : Bytes.Is p env b xs) :
    b.toCurve25519Scalar.expr.evalVal p env =
      (bytesOfNatives 64 xs.reverse).bind (p.fromBytes (.foreignField .curve25519 .scalar)) := by
  simp only [Bytes.toCurve25519Scalar, Expr.evalVal, Expr.evalValList, Bytes.packed_evalVal hb,
    Option.bind_eq_bind, Option.pure_def]
  cases bytesOfNatives 64 xs.reverse <;> simp [ZOp.eval]

/-- `b[i]` is byte `i mod 31` of the limb holding it: the limb divided by
    `256 ^ (i mod 31)`, modulo 256. -/
theorem Bytes.index_eval {n : Nat} {b : Bytes n} {i : Nat} {x : Fr} (hi : i < n)
    (hx : (b.limbs.getD (byteLimbs n - 1 - i / 31) (.const 0)).eval p env = some x) :
    (b.index i).expr.eval p env =
      some (Fr.ofNat ((Fr.ofNat (x.val / 2 ^ (8 * (i % 31)))).val % 2 ^ 8)) := by
  have h1 : 8 * (i % 31) ≤ 248 := by have := Nat.mod_lt i (show 31 > 0 by decide); omega
  simp only [Bytes.index, hi, ↓reduceIte, IR.Expr.eval_divmod, hx, Option.bind_eq_bind, Option.bind_some, h1,
    Option.pure_def, show (8 : Nat) ≤ 248 by decide, Bool.false_eq_true]

/-! ## `==.`, `select` and the default on typed values -/

theorem cmpEq_wire_expr {w : WireTy} (a b : Wire w) :
    (cmpEq a b).expr = Expr.eqTy (.wire w) a.expr b.expr := rfl

theorem select_wire_expr {w : WireTy} (c : Boolean) (a b : Wire w) :
    (select c a b).expr = Expr.selTy (.wire w) c.expr a.expr b.expr := rfl

/-- `a ==. b` on two points of one curve: `test_eq`, true when coordinates and identity flag agree. -/
theorem cmpEq_point_is {c : Curve} {a b : Point c} {x₁ y₁ x₂ y₂ : Nat} {i₁ i₂ : Bool}
    (ha : Wire.Is p env a (.point c x₁ y₁ i₁)) (hb : Wire.Is p env b (.point c x₂ y₂ i₂)) :
    Boolean.Is p env (cmpEq a b) (decide (x₁ = x₂ ∧ y₁ = y₂ ∧ i₁ = i₂)) := by
  unfold Wire.Is at ha hb
  unfold Boolean.Is
  rw [cmpEq_wire_expr]
  simp [Expr.eqTy, IR.Expr.eval, Expr.evalVal, Expr.evalValList, ha, hb, ZOp.eval, Zkir.Value.asNative,
    testEqVal]

/-- `a ==. b` on two elements of one non-native field: `test_eq`, equality of the elements. -/
theorem cmpEq_ffield_is {w : WireTy} (hw : w ≠ .native) {a b : Wire w} {x y : Nat}
    (ha : Wire.Is p env a (.ffield w x)) (hb : Wire.Is p env b (.ffield w y)) :
    Boolean.Is p env (cmpEq a b) (decide (x = y)) := by
  unfold Wire.Is at ha hb
  unfold Boolean.Is
  rw [cmpEq_wire_expr]
  cases w <;> first
    | exact absurd rfl hw
    | simp [Expr.eqTy, IR.Expr.eval, Expr.evalVal, Expr.evalValList, ha, hb, ZOp.eval, Zkir.Value.asNative,
        testEqVal]

/-- Two typed values `cond_select` chooses between: points of one curve, or
    elements of one field. -/
inductive Selectable : Zkir.Value → Zkir.Value → Prop
  | point (c : Curve) (x₁ y₁ : Nat) (i₁ : Bool) (x₂ y₂ : Nat) (i₂ : Bool) :
      Selectable (.point c x₁ y₁ i₁) (.point c x₂ y₂ i₂)
  | ffield (w : WireTy) (x y : Nat) : Selectable (.ffield w x) (.ffield w y)

/-- `cond_select` between two typed values on a Boolean condition. -/
theorem evalVal_condSelect {c a b : Expr} {cv : Fr} {va vb : Zkir.Value} (hc : c.eval p env = some cv)
    (ha : a.evalVal p env = some va) (hb : b.evalVal p env = some vb) (hs : Selectable va vb) :
    (Expr.zop .condSelect [c, a, b]).evalVal p env = (asBool cv).map fun t => if t then va else vb := by
  simp only [Expr.evalVal, Expr.evalValList, Expr.evalVal_of_eval hc, ha, hb, ZOp.eval, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, Zkir.Value.asNative]
  cases hs <;> simp only [selectVal] <;> cases asBool cv with
    | none => simp
    | some t => cases t <;> simp

/-- **`select` on a typed value** picks by its condition. -/
theorem select_wire_is {w : WireTy} (hw : w ≠ .native) {c : Boolean} {u : Bool} {a b : Wire w}
    {va vb : Zkir.Value} (hc : Boolean.Is p env c u) (ha : Wire.Is p env a va) (hb : Wire.Is p env b vb)
    (hs : Selectable va vb) : Wire.Is p env (select c a b) (if u then va else vb) := by
  unfold Wire.Is at ha hb ⊢
  unfold Boolean.Is at hc
  rw [select_wire_expr]
  have hz : (match c.expr with
      | .select s (.const 0) (.const 1) => Expr.zop .condSelect [s, b.expr, a.expr]
      | ce => Expr.zop .condSelect [ce, a.expr, b.expr]).evalVal p env = some (if u then va else vb) := by
    split
    · rename_i s hce
      rw [hce] at hc
      simp only [IR.Expr.eval_select, IR.Expr.eval_const] at hc
      cases hs' : s.eval p env with
      | none => simp [hs'] at hc
      | some sv =>
        cases hq : asBool sv with
        | none => simp [hs', hq] at hc
        | some t =>
          simp only [hs', hq, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hc
          have hsym : Selectable vb va := by cases hs <;> constructor
          rw [evalVal_condSelect hs' hb ha hsym, hq]
          cases t <;> cases u <;> first | rfl | exact absurd hc (by decide)
    · rw [evalVal_condSelect hc ha hb hs, asBool_ofBool]; rfl
  cases w <;> first | exact absurd rfl hw | exact hz

/-- The default of a typed value is its type's default expression. -/
theorem zero_wire (w : WireTy) : (Value.zero (Wire w)).expr = defaultExpr (.wire w) := rfl

/-- The default Jubjub point is `from_coordinates` of `(0, 1)`. -/
theorem zero_jubjubPoint_is :
    (Value.zero JubjubPoint).expr.evalVal p env = p.fromCoords .jubjub (.native 0) (.native 1) := by
  rw [zero_wire]
  simp [defaultExpr, Expr.evalVal, Expr.evalValList, ZOp.eval]
  rfl

/-! ## Arguments -/

/-- **A typed argument** read off an input variable means the value the variable holds: the
    decoded slot (`mkCircuit_runTyped`, `decodeSlots`). -/
theorem arg_wire_is {w : WireTy} (env : Env) (v : Var) :
    Wire.Is p env (Value.ofExprs [Expr.var v] : Wire w) (env v) := rfl

/-- The same, stably. -/
theorem arg_wire_means {w : WireTy} {k : Nat} {env : Env} {v : Var} (hv : v < k) :
    Stable k env (fun e => Wire.Is p e (Value.ofExprs [Expr.var v] : Wire w) (env v)) :=
  fun e he => by show some (e v) = some (env v); rw [he v hv]

theorem decodeSlots_nil (xs : List Fr) : decodeSlots p [] xs = if xs = [] then some [] else none := by
  cases xs <;> rfl

/-- One typed slot takes its type's share of the inputs, decoded. -/
theorem decodeSlots_wire {w : WireTy} (hw : (IrType.wire w).isNative = false) (r : Option Range) (xs : List Fr) :
    decodeSlots p [(.wire w, r)] xs =
      if xs.length = (IrType.wire w).encodedWidth then (decodeVal p (.wire w) xs).map ([·]) else none := by
  rw [decodeSlots_cons_typed (s := (.wire w, r)) hw]
  have hvalid : (IrType.wire w).valid = true := rfl
  simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeSlots_nil]
  by_cases hlt : xs.length < (IrType.wire w).encodedWidth
  · have hne : xs.length ≠ (IrType.wire w).encodedWidth := Nat.ne_of_lt hlt
    simp only [hlt, hne, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    by_cases heq : xs.length = (IrType.wire w).encodedWidth
    · have ht : xs.take (IrType.wire w).encodedWidth = xs := by rw [← heq]; exact List.take_length
      have hd : xs.drop (IrType.wire w).encodedWidth = [] := by rw [← heq]; exact List.drop_length
      rw [ht, hd]
      simp only [heq, ↓reduceIte]
      cases decodeVal p (.wire w) xs <;> rfl
    · have hd : xs.drop (IrType.wire w).encodedWidth ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [List.length_drop, List.length_nil] at this
        omega
      simp only [heq, ↓reduceIte, hd]
      cases decodeVal p (.wire w) (xs.take (IrType.wire w).encodedWidth) <;> rfl

/-! ## Statements -/

section Stmts
variable {s : Build} {st : RunState}

/-- Binding consecutive fresh variables: nothing below them changes, and they hold the values. -/
theorem foldl_setVal_range' : ∀ (vs : List Zkir.Value) (k : Nat) (env : Env),
    (∀ v, v < k →
      (((List.range' k vs.length).zip vs).foldl (fun (e : Env) x => e.setVal x.1 x.2) env) v = env v) ∧
    (List.range' k vs.length).map
      (((List.range' k vs.length).zip vs).foldl (fun (e : Env) x => e.setVal x.1 x.2) env) = vs
  | [], _, _ => ⟨fun _ _ => rfl, rfl⟩
  | x :: vs, k, env => by
    obtain ⟨h1, h2⟩ := foldl_setVal_range' vs (k + 1) (env.setVal k x)
    simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.foldl_cons, List.map_cons]
    refine ⟨fun v hv => ?_, ?_⟩
    · have hne : v ≠ k := by omega
      rw [h1 v (by omega), Env.setVal_ne env hne]
    · rw [h2, h1 k (by omega), Env.setVal_self]

theorem range_map_add (k n : Nat) : (List.range n).map (k + ·) = List.range' k n := by
  rw [List.range'_eq_map_range]

theorem unpackFresh_run (op : UnpackOp) (e : Expr) (m : Nat) (s : Build) :
    (unpackFresh op e m).run s =
      (List.range' s.next m,
       { s with next := s.next + m, stmts := s.stmts.push (.unpack op e (List.range' s.next m)) }) := by
  have hm := Ledger.mapM_freshVar (List.range m) s
  simp only [List.length_range, range_map_add] at hm
  show (let r := ((List.range m).mapM (fun _ => freshVar)).run s;
        (r.1, { r.2 with stmts := r.2.stmts.push (.unpack op e r.1) })) = _
  rw [hm]

/-- Variables that hold field elements evaluate to them. -/
theorem evalList_vars {env : Env} : ∀ (ws : List Var) (xs : List Fr), ws.map env = xs.map .native →
    Expr.evalList p env (ws.map Expr.var) = some xs
  | [], xs, h => by cases xs <;> simp_all [Expr.evalList]
  | w :: ws, xs, h => by
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp [Expr.evalList, h.1, Zkir.Value.asNative, evalList_vars ws xs h.2]

/-- **A multi-output instruction** (`unpackFresh`): with `e` evaluating to `v`,
    it succeeds exactly when the instruction yields `m` values on `v`, and the
    `m` fresh variables then hold them. -/
theorem Runs.unpackFresh {op : UnpackOp} {e : Expr} {m : Nat} {v : Zkir.Value}
    (he : e.evalVal p st.env = some v) :
    Runs p (Damp.unpackFresh op e m) s st (∃ vs, op.eval p v = some vs ∧ vs.length = m)
      (fun r env => ∃ vs, op.eval p v = some vs ∧ r = List.range' s.next m ∧ r.map env = vs) := by
  have hrun := unpackFresh_run op e m s
  have hx : execAll p [Stmt.unpack op e (List.range' s.next m)] st =
      (op.eval p v).bind fun vs =>
        if m = vs.length then
          some { st with env := (((List.range' s.next m).zip vs).foldl (fun (e : Env) x => e.setVal x.1 x.2)
            st.env) }
        else none := by
    rw [execAll_single]
    simp only [Stmt.exec, he, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.length_range']
  refine ⟨by rw [hrun]; exact Nat.le_add_right _ _, by rw [hrun], _, by rw [hrun]; exact Array.toList_push,
    ?_, fun st' h' => ?_⟩
  · rw [hx]
    cases op.eval p v with
    | none => simp
    | some vs => by_cases hl : m = vs.length <;> simp [hl, eq_comm]
  · rw [hx] at h'
    cases hop : op.eval p v with
    | none => simp [hop] at h'
    | some vs =>
      simp only [hop, Option.bind_some] at h'
      by_cases hl : m = vs.length
      · subst hl
        simp only [↓reduceIte, Option.some.injEq] at h'
        subst h'
        obtain ⟨h1, h2⟩ := foldl_setVal_range' vs s.next st.env
        refine ⟨fun w hw => (h1 w hw).symm, rfl, rfl, rfl, ?_⟩
        rw [hrun]
        intro env' hag
        refine ⟨vs, rfl, rfl, ?_⟩
        exact (List.map_congr_left fun w hw => by
          have := List.mem_range'_1.1 hw
          exact (hag w (by simp only at this ⊢; omega)).symm).trans h2
      · simp [hl] at h'

/-- A result computed from another's, when what is known of the one gives what is claimed of the other. -/
theorem Runs.map {α β : Type} {m : CircuitM α} {g : α → β} {ok : Prop} {Q : α → Env → Prop}
    {Q' : β → Env → Prop} (h : Runs p m s st ok Q) (hq : ∀ a e, Q a e → Q' (g a) e) :
    Runs p (m >>= fun a => Pure.pure (g a)) s st ok Q' :=
  (Runs.bind (f := fun a => (Pure.pure (g a) : CircuitM β)) h (Grows.pure' _)
    fun _ _ _ _ _ hQ => Runs.pure (hQ.imp fun e => hq _ e)).conseq (by simp) fun _ _ h => h

/-- **The coordinates of a point** (`into_coordinates`): succeeds exactly when
    `Prims.intoCoords` has them; the two results then evaluate to them. -/
theorem Runs.coords {c : Curve} {pt : Point c} {v : Zkir.Value} (hp : Wire.Is p st.env pt v) :
    Runs p pt.coords s st (p.intoCoords v).isSome
      (fun r e => ∃ vx vy, p.intoCoords v = some (vx, vy) ∧
        r.1.evalVal p e = some vx ∧ r.2.evalVal p e = some vy) := by
  have hop : UnpackOp.eval p .intoCoords v = (p.intoCoords v).map fun c => [c.1, c.2] := by
    simp only [UnpackOp.eval, Option.bind_eq_bind, Option.pure_def]
    cases p.intoCoords v with
    | none => rfl
    | some c => obtain ⟨vx, vy⟩ := c; rfl
  refine (Runs.map (g := fun (vs : List Var) => ((Expr.var (vs.getD 0 0), Expr.var (vs.getD 1 0)) : Expr × Expr))
    (Runs.unpackFresh (op := .intoCoords) (m := 2) hp) ?_).conseq ?_ fun _ _ h => h
  · rintro a e ⟨vs, hvs, rfl, hmap⟩
    rw [hop] at hvs
    cases hc : p.intoCoords v with
    | none => simp [hc] at hvs
    | some c =>
      obtain ⟨vx, vy⟩ := c
      simp only [hc, Option.map_some, Option.some.injEq] at hvs
      subst hvs
      simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        at hmap
      exact ⟨vx, vy, rfl, by show some (e s.next) = _; rw [hmap.1], by show some (e (s.next + 1)) = _; rw [hmap.2]⟩
  · rw [hop]
    cases p.intoCoords v with
    | none => simp
    | some c => simp

/-- **`bytes_into_natives`** of a ZKIR byte string `bs`: succeeds exactly when
    it has as many limbs as a `Bytes n`; the result's limbs are the natives,
    most significant first. -/
theorem Runs.bytesIntoNatives {e : Expr} {n : Nat} {bs : List Nat} (he : e.evalVal p st.env = some (.bytes bs)) :
    Runs p (Damp.bytesIntoNatives e n) s st ((bytesToNatives bs).length = byteLimbs n)
      (fun r env => Bytes.Is p env r (bytesToNatives bs).reverse) := by
  refine (Runs.map (g := fun (vs : List Var) => (⟨vs.reverse.map Expr.var⟩ : Bytes n))
    (Runs.unpackFresh (op := .bytesIntoNatives) (m := byteLimbs n) he) ?_).conseq ?_ fun _ _ h => h
  · rintro a env' ⟨vs, hvs, rfl, hmap⟩
    simp only [UnpackOp.eval, Option.some.injEq] at hvs
    subst hvs
    exact evalList_vars _ _ (by rw [List.map_reverse, hmap, List.map_reverse])
  · simp [UnpackOp.eval]

/-- **`x as Bytes<32>` for an element of a foreign field**: `Prims.toBytes`,
    split into limbs. -/
theorem Runs.toBytes {c : ForeignCurve} {k : FieldKind} {x : Wire (.foreignField c k)} {v : Zkir.Value}
    {bs : List Nat} (hx : Wire.Is p st.env x v) (hbs : p.toBytes v = some bs) :
    Runs p x.toBytes s st ((bytesToNatives bs).length = byteLimbs 32)
      (fun r env => Bytes.Is p env r (bytesToNatives bs).reverse) := by
  unfold Wire.Is at hx
  refine Runs.bytesIntoNatives ?_
  simp only [Expr.evalVal, Expr.evalValList, hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  cases v <;> simp [ZOp.eval, hbs]

/-- **A typed slot `encode`d**: succeeds exactly when the value has an
    encoding of its type's width; the results then evaluate to it. -/
theorem Runs.encodeSlot {e : Expr} {ty : IrType} {v : Zkir.Value} (hty : ty.isNative = false)
    (he : e.evalVal p st.env = some v) :
    Runs p (Damp.encodeSlot (e, ty)) s st (∃ fs, encodeVal p v = some fs ∧ fs.length = ty.encodedWidth)
      (fun r env => ∃ fs, encodeVal p v = some fs ∧ Expr.evalList p env r = some fs) := by
  have hdef : Damp.encodeSlot (e, ty) =
      (Damp.unpackFresh .encode e ty.encodedWidth >>= fun vs => Pure.pure (vs.map Expr.var)) := by
    cases ty with
    | wire w => cases w <;> first | (simp [IrType.isNative] at hty; done) | rfl
    | bytes _ => rfl
  rw [hdef]
  refine (Runs.map (g := fun (vs : List Var) => vs.map Expr.var)
    (Runs.unpackFresh (op := .encode) (m := ty.encodedWidth) he) ?_).conseq ?_ fun _ _ h => h
  · rintro a env' ⟨vs, hvs, rfl, hmap⟩
    simp only [UnpackOp.eval, Option.map_eq_some_iff] at hvs
    obtain ⟨fs, hfs, rfl⟩ := hvs
    exact ⟨fs, hfs, evalList_vars _ _ hmap⟩
  · simp only [UnpackOp.eval, Option.map_eq_some_iff]
    constructor
    · rintro ⟨vs, ⟨fs, hfs, rfl⟩, hl⟩; exact ⟨fs, hfs, by simpa using hl⟩
    · rintro ⟨fs, hfs, hl⟩; exact ⟨_, ⟨fs, hfs, rfl⟩, by simpa using hl⟩

/-- Encoding a typed value is encoding its one slot. -/
theorem Value.encode_wire {w : WireTy} (x : Wire w) : Value.encode x = Damp.encodeSlot (x.expr, .wire w) := by
  show (do
    let a ← ([(x.expr, IrType.wire w)].mapM Damp.encodeSlot : CircuitM (List (List Expr)))
    Pure.pure a.flatten) = _
  simp [List.mapM_cons, List.mapM_nil]

/-- **`Value.encode` of a typed value** (what a ledger write and a hash see):
    the field elements `Zkir.encodeVal` gives for the wire's value. -/
theorem Runs.encodeWire {w : WireTy} (hw : (IrType.wire w).isNative = false) {x : Wire w} {v : Zkir.Value}
    (hx : Wire.Is p st.env x v) :
    Runs p (Value.encode x) s st (∃ fs, encodeVal p v = some fs ∧ fs.length = (IrType.wire w).encodedWidth)
      (fun r env => ∃ fs, encodeVal p v = some fs ∧ Expr.evalList p env r = some fs) := by
  rw [Value.encode_wire]; exact Runs.encodeSlot hw hx

/-- **`s as Field` for a Jubjub scalar**: the one field element of its encoding. -/
theorem Runs.toField {x : JubjubScalar} {v : Zkir.Value} (hx : Wire.Is p st.env x v) :
    Runs p x.toField s st (∃ f, encodeVal p v = some [f])
      (fun r env => ∃ f, encodeVal p v = some [f] ∧ Field.Is p env r f) := by
  refine (Runs.map (g := fun (vs : List Var) => (⟨.var (vs.headD 0)⟩ : Field))
    (Runs.unpackFresh (op := .encode) (m := 1) hx) ?_).conseq ?_ fun _ _ h => h
  · rintro a env' ⟨vs, hvs, rfl, hmap⟩
    simp only [UnpackOp.eval, Option.map_eq_some_iff] at hvs
    obtain ⟨fs, hfs, rfl⟩ := hvs
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil] at hmap
    cases fs with
    | nil => simp at hmap
    | cons f fs =>
      cases fs with
      | cons _ _ => simp at hmap
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
        exact ⟨f, hfs, by show (Expr.var s.next).eval p env' = some f; simp [hmap]⟩
  · simp only [UnpackOp.eval, Option.map_eq_some_iff]
    constructor
    · rintro ⟨vs, ⟨fs, hfs, rfl⟩, hl⟩
      cases fs with
      | nil => simp at hl
      | cons f fs =>
        cases fs with
        | cons _ _ => simp at hl
        | nil => exact ⟨f, hfs⟩
    · rintro ⟨f, hf⟩; exact ⟨_, ⟨[f], hf, rfl⟩, rfl⟩

/-- **The coordinates of a Jubjub point as field elements** (`jubjubPointX`,
    `jubjubPointY`): the two field elements of the point's encoding. -/
theorem Runs.jubjubCoords {x : JubjubPoint} {v : Zkir.Value} (hx : Wire.Is p st.env x v) :
    Runs p x.jubjubCoords s st (∃ a b, encodeVal p v = some [a, b])
      (fun r env => ∃ a b, encodeVal p v = some [a, b] ∧ Field.Is p env r.1 a ∧ Field.Is p env r.2 b) := by
  refine (Runs.map (g := fun (vs : List Var) =>
      (((⟨.var (vs.getD 0 0)⟩ : Field), (⟨.var (vs.getD 1 0)⟩ : Field)) : Field × Field))
    (Runs.unpackFresh (op := .encode) (m := 2) hx) ?_).conseq ?_ fun _ _ h => h
  · rintro a env' ⟨vs, hvs, rfl, hmap⟩
    simp only [UnpackOp.eval, Option.map_eq_some_iff] at hvs
    obtain ⟨fs, hfs, rfl⟩ := hvs
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil] at hmap
    match fs, hmap with
    | [a, b], hmap =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
      exact ⟨a, b, hfs, by show (Expr.var s.next).eval p env' = some a; simp [hmap.1],
        by show (Expr.var (s.next + 1)).eval p env' = some b; simp [hmap.2]⟩
    | [], hmap => simp at hmap
    | [_], hmap => simp at hmap
    | _ :: _ :: _ :: _, hmap => simp at hmap
  · simp only [UnpackOp.eval, Option.map_eq_some_iff]
    constructor
    · rintro ⟨vs, ⟨fs, hfs, rfl⟩, hl⟩
      match fs, hl with
      | [a, b], _ => exact ⟨a, b, hfs⟩
      | [], hl => simp at hl
      | [_], hl => simp at hl
      | _ :: _ :: _ :: _, hl => simp at hl
    · rintro ⟨a, b, hf⟩; exact ⟨_, ⟨[a, b], hf, rfl⟩, rfl⟩

/-- **A byte hash of a value made of field elements**: with the hash of its
    field elements under its alignment being `d`, the result's limbs are `d`'s,
    most significant first. -/
theorem Runs.byteHash {kind : ByteHash} {α : Type} [Value α] [Value.Native α] {x : α} {xs : List Fr}
    {d : List Nat} (hx : Value.Is p st.env x xs)
    (hd : (match kind with
      | .persistent => p.persistentHash (Value.shape α).aligns xs
      | .keccak256 => p.keccak256 (Value.shape α).aligns xs
      | .sha512 => p.sha512 (Value.shape α).aligns xs) = some d) :
    Runs p (Damp.byteHash kind x) s st ((bytesToNatives d).length = byteLimbs kind.digestLen)
      (fun r env => Bytes.Is p env r (bytesToNatives d).reverse) := by
  unfold Damp.byteHash
  rw [Value.encode_native, pure_bind]
  refine Runs.bytesIntoNatives ?_
  simp only [Expr.evalVal, evalValList_of_evalList hx, ZOp.eval, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, asNatives_map_native']
  cases kind <;> simp only at hd <;> simp [hd]

/-- **`keccak256`** of a value made of field elements is `Prims.keccak256` of them. -/
theorem Runs.keccak256 {α : Type} [Value α] [Value.Native α] {x : α} {xs : List Fr} {d : List Nat}
    (hx : Value.Is p st.env x xs) (hd : p.keccak256 (Value.shape α).aligns xs = some d) :
    Runs p (Damp.keccak256 x) s st ((bytesToNatives d).length = byteLimbs 32)
      (fun r env => Bytes.Is p env r (bytesToNatives d).reverse) :=
  Runs.byteHash (kind := .keccak256) hx hd

/-- **`sha512`** of a value made of field elements is `Prims.sha512` of them. -/
theorem Runs.sha512 {α : Type} [Value α] [Value.Native α] {x : α} {xs : List Fr} {d : List Nat}
    (hx : Value.Is p st.env x xs) (hd : p.sha512 (Value.shape α).aligns xs = some d) :
    Runs p (Damp.sha512 x) s st ((bytesToNatives d).length = byteLimbs 64)
      (fun r env => Bytes.Is p env r (bytesToNatives d).reverse) :=
  Runs.byteHash (kind := .sha512) hx hd

/-- **`val` on a typed value** (`const x := e`): a `bindVal`; the result means what `e` meant. -/
theorem Runs.val_wire {w : WireTy} (hw : (IrType.wire w).isNative = false) {x : Wire w} {v : Zkir.Value}
    (hint : String) (hx : Wire.Is p st.env x v) :
    Runs p (Damp.val x hint) s st True (fun r env => Wire.Is p env r v) := by
  have hrun : (Damp.val x hint).run s =
      (⟨.var s.next⟩, { s with next := s.next + 1, stmts := s.stmts.push (.bindVal s.next hint x.expr) }) := by
    cases w <;> first | (simp [IrType.isNative] at hw; done) | rfl
  unfold Wire.Is at hx
  have hex : execAll p [Stmt.bindVal s.next hint x.expr] st = some { st with env := st.env.setVal s.next v } := by
    rw [execAll_single]; simp only [Stmt.exec, hx]; rfl
  refine ⟨by rw [hrun]; exact Nat.le_succ _, by rw [hrun], _, by rw [hrun]; exact Array.toList_push,
    by rw [hex]; simp, fun st' h' => ?_⟩
  rw [hex, Option.some.injEq] at h'; subst h'
  refine ⟨fun u hu => ?_, rfl, rfl, rfl, ?_⟩
  · have hne : u ≠ s.next := by omega
    exact (Env.setVal_ne st.env hne v).symm
  · rw [hrun]
    intro env' hag
    show some (env' s.next) = some v
    rw [← hag s.next (Nat.lt_succ_self _)]
    simp [Env.setVal]

end Stmts

/-! ## Witness results and ledger reads of any wire types

`askWitness` and `ledgerRead` emit a `witness` / `ledger` statement when every
slot is a field element and the typed statement otherwise. Either way the
statement does what the typed one does: reads one value per slot from the
transcript, decoding a typed slot's share (`readAllTyped`,
`readLedgerTyped`). -/

theorem readAll_eq_typed (active : Bool) : ∀ (outs : List (Var × IrType × Option Range)) (env : Env)
    (stream : List Fr), outs.all (·.2.1.isNative) = true →
    readAll active env (outs.map fun o => (o.1, o.2.2)) stream = readAllTyped p active env outs stream
  | [], _, _, _ => rfl
  | (v, ty, r) :: outs, env, stream, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain rfl := IrType.eq_native_of_isNative h.1
    simp only [List.map_cons, readAll, readAllTyped, readVal, Option.bind_eq_bind, Option.pure_def]
    cases Zkir.readOne active stream with
    | none => rfl
    | some xr =>
      obtain ⟨x, rest⟩ := xr
      simp only [Option.bind_some]
      cases r with
      | none => exact readAll_eq_typed active outs _ _ h.2
      | some rg =>
        simp only
        split
        · exact readAll_eq_typed active outs _ _ h.2
        · rfl

/-- **The statement `askWitness` emits** runs as a typed witness call: the
    guard is evaluated, and unless there is nothing to read, one value per
    slot is read from the private transcript (`readAllTyped`). -/
theorem exec_witnessStmt (g : Expr) (name : String) (args : List Expr)
    (outs : List (Var × IrType × Option Range)) (shape : Shape) (typedArgs : Bool) (st : RunState) :
    (witnessStmt g name args outs shape typedArgs).exec p st =
      (Stmt.witnessTyped g name args outs shape).exec p st := by
  unfold witnessStmt
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    simp only [Stmt.exec, List.isEmpty_map]
    cases g.eval p st.env with
    | none => rfl
    | some gv =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      split
      · rfl
      · cases asBool gv with
        | none => rfl
        | some act =>
          simp only [Option.bind_some]
          rw [readAll_eq_typed (p := p) act outs st.env st.priv h.2]
  · rfl

theorem readAll_eq_ledgerTyped (active : Bool) : ∀ (vs : List Var) (env : Env) (stream : List Fr),
    readAll active env (vs.map fun v => (v, none)) stream =
      readLedgerTyped p active env (vs.map fun v => (v, .native, [v])) stream
  | [], _, _ => rfl
  | v :: vs, env, stream => by
    simp only [List.map_cons, readAll, readLedgerTyped, readVal, Option.bind_eq_bind, Option.pure_def]
    cases Zkir.readOne active stream with
    | none => rfl
    | some xr =>
      obtain ⟨x, rest⟩ := xr
      simp only [Option.bind_some, beq_self_eq_true]
      exact readAll_eq_ledgerTyped active vs _ _

/-- **The statement `ledgerRead` emits for a value made of field elements**
    runs as the typed one whose reads are their own encodings. -/
theorem exec_ledger_eq_typed (g : Expr) (vs : List Var) (ops : List (Impact.Op Expr)) (st : RunState) :
    (Stmt.ledger g vs ops).exec p st =
      (Stmt.ledgerTyped g (vs.map fun v => (v, .native, [v])) ops).exec p st := by
  simp only [Stmt.exec, List.isEmpty_map]
  cases g.eval p st.env with
  | none => rfl
  | some gv =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · rfl
    · cases asBool gv with
      | none => rfl
      | some act =>
        simp only [Option.bind_some]
        rw [readAll_eq_ledgerTyped (p := p) act vs st.env st.pub]

/-- With a typed slot among them, `ledgerRead`'s statement is the typed one:
    `readLedgerTyped` reads each slot, a typed one decoded from its share of
    the public transcript and bound together with its encoding, which the
    `popeq` compares. -/
theorem ledgerStmt_typed (g : Expr) (reads : List (Var × IrType × List Var)) (ops : List (Impact.Op Expr))
    (h : reads.all (·.2.1.isNative) = false) : ledgerStmt g reads ops = .ledgerTyped g reads ops := by
  simp [ledgerStmt, h]

/-- **What `ledgerRead` builds for a typed value**: one typed read into a
    fresh variable, bound together with the fresh variables of its encoding,
    which the instructions' `popeq` is given. Executing it is
    `readLedgerTyped` (`Stmt.exec`): the value is decoded from its share of the
    public transcript, and the encoding variables hold `Zkir.encodeVal` of it. -/
theorem ledgerRead_run_wire {w : WireTy} (hw : (IrType.wire w).isNative = false)
    (mk : List Expr → List (Impact.Op Expr)) (s : Build) :
    (ledgerRead (Wire w) mk).run s =
      (⟨.var s.next⟩,
       { s with
         next := s.next + 1 + (IrType.wire w).encodedWidth
         stmts := s.stmts.push (.ledgerTyped s.guard
           [(s.next, .wire w, (List.range (IrType.wire w).encodedWidth).map (s.next + 1 + ·))]
           (mk (((List.range (IrType.wire w).encodedWidth).map (s.next + 1 + ·)).map Expr.var))) }) := by
  cases w with
  | native => simp [IrType.isNative] at hw
  | point c =>
    cases c with
    | jubjub => rfl
    | foreign fc => cases fc <;> rfl
  | foreignField c k => cases c <;> cases k <;> rfl
  | bool | byte | jubjubScalar => rfl

/-! ## Byte strings, bytes and bits as typed values

The operations of `Damp/Lang/Crypto.lean` that compactc never emits: each is
the ZKIR instruction of the same name on the values its operands mean. -/

/-- The byte string `s` evaluates to the bytes `bs`. -/
def ByteString.Is (p : Zkir.Prims) (env : Env) {n : Nat} (s : ByteString n) (bs : List Nat) : Prop :=
  s.expr.evalVal p env = some (.bytes bs)

/-- `copy` is the value itself. -/
theorem Wire.copy_is {w : WireTy} {x : Wire w} {v : Zkir.Value} (h : Wire.Is p env x v) :
    Wire.Is p env x.copy v := by
  unfold Wire.Is at h ⊢
  simp [Wire.copy, Expr.evalVal, Expr.evalValList, h, ZOp.eval]

section Bits
variable {a b : Bit} {x y : Bool}

theorem Wire.and_is (ha : Wire.Is p env a (.bool x)) (hb : Wire.Is p env b (.bool y)) :
    Wire.Is p env (a.and b) (.bool (x && y)) := by
  unfold Wire.Is at ha hb ⊢
  simp only [Wire.and, Expr.evalVal, Expr.evalValList, ha, hb, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]
  rfl

theorem Wire.or_is (ha : Wire.Is p env a (.bool x)) (hb : Wire.Is p env b (.bool y)) :
    Wire.Is p env (a.or b) (.bool (x || y)) := by
  unfold Wire.Is at ha hb ⊢
  simp only [Wire.or, Expr.evalVal, Expr.evalValList, ha, hb, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]
  rfl

theorem Wire.xor_is (ha : Wire.Is p env a (.bool x)) (hb : Wire.Is p env b (.bool y)) :
    Wire.Is p env (a.xor b) (.bool (Bool.xor x y)) := by
  unfold Wire.Is at ha hb ⊢
  simp only [Wire.xor, Expr.evalVal, Expr.evalValList, ha, hb, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]
  rfl

theorem Wire.not_is (ha : Wire.Is p env a (.bool x)) : Wire.Is p env a.not (.bool (!x)) := by
  unfold Wire.Is at ha ⊢
  simp [Wire.not, Expr.evalVal, Expr.evalValList, ha, ZOp.eval]

/-- A constant bit. -/
theorem Bit.ofBool_is (u : Bool) : Wire.Is p env (Bit.ofBool u) (.bool u) := by
  cases u <;> rfl

/-- A `Boolean` as a ZKIR boolean. -/
theorem Boolean.toBit_is {c : Boolean} {u : Bool} (hc : c.expr.eval p env = some (Fr.ofBool u)) :
    Wire.Is p env c.toBit (.bool u) := by
  have hv : c.expr.evalVal p env = some (.native (Fr.ofBool u)) := Expr.evalVal_of_eval hc
  have h1 := Bit.ofBool_is (p := p) (env := env) Bool.true
  have h0 := Bit.ofBool_is (p := p) (env := env) Bool.false
  unfold Wire.Is at h1 h0 ⊢
  simp only [Boolean.toBit, Expr.evalVal, Expr.evalValList, hv, h1, h0, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, ZOp.eval, Zkir.Value.asNative]
  cases u <;> rfl

end Bits

section ByteStrings
variable {n : Nat} {s : ByteString n} {bs : List Nat}

/-- `Bytes.toByteString`: the limbs put together (`bytesOfNatives`, least significant limb first). -/
theorem Bytes.toByteString_evalVal {b : Bytes n} {xs : List Fr} (hb : Bytes.Is p env b xs) :
    b.toByteString.expr.evalVal p env = (bytesOfNatives n xs.reverse).map Zkir.Value.bytes :=
  Bytes.packed_evalVal hb

theorem ByteString.reverse_is (h : ByteString.Is p env s bs) : ByteString.Is p env s.reverse bs.reverse := by
  unfold ByteString.Is at h ⊢
  simp [ByteString.reverse, Expr.evalVal, Expr.evalValList, h, ZOp.eval]

theorem ByteString.reverseBytes_is (h : ByteString.Is p env s bs) :
    ByteString.Is p env s.reverseBytes bs.reverse := by
  unfold ByteString.Is at h ⊢
  simp [ByteString.reverseBytes, Expr.evalVal, Expr.evalValList, h, ZOp.eval]

/-- `slice`: `len` bytes from `start`. -/
theorem ByteString.slice_is {start len : Nat} (h : ByteString.Is p env s bs) (hn : 0 < len ∧ start + len ≤ n)
    (hb : start + len ≤ bs.length) : ByteString.Is p env (s.slice start len) ((bs.drop start).take len) := by
  unfold ByteString.Is at h ⊢
  simp [ByteString.slice, hn, Expr.evalVal, Expr.evalValList, h, ZOp.eval, hb]

/-- `nth`: byte `i`. -/
theorem ByteString.nth_is {i : Nat} (h : ByteString.Is p env s bs) (hn : i < n) (hb : i < bs.length) :
    Wire.Is p env (s.nth i) (.byte bs[i]) := by
  unfold ByteString.Is at h
  unfold Wire.Is
  simp [ByteString.nth, hn, Expr.evalVal, Expr.evalValList, h, ZOp.eval, hb]

/-- `append`: one after the other, unless longer than ZKIR allows a byte string to be. -/
theorem ByteString.append_evalVal {m : Nat} {t : ByteString m} {cs : List Nat} (h : ByteString.Is p env s bs)
    (ht : ByteString.Is p env t cs) : (s.append t).expr.evalVal p env = bytesWithin (bs ++ cs) := by
  unfold ByteString.Is at h ht
  simp only [ByteString.append, Expr.evalVal, Expr.evalValList, h, ht, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]
  show (some (bs ++ (cs ++ []))).bind bytesWithin = _
  rw [List.append_nil]; rfl

/-- `intoBytes32`, for a type whose values have 32 bytes: the value's bytes. -/
theorem Wire.intoBytes32_evalVal {w : WireTy} (hw : w.hasBytes32 = true) {x : Wire w} {v : Zkir.Value}
    (h : Wire.Is p env x v) : x.intoBytes32.expr.evalVal p env = (toBytes32 p v).map Zkir.Value.bytes := by
  unfold Wire.Is at h
  simp [Wire.intoBytes32, hw, Expr.evalVal, Expr.evalValList, h, ZOp.eval]

/-- `toForeign`: the bytes converted by `Prims.fromBytes`. -/
theorem ByteString.toForeign_evalVal {c : ForeignCurve} {k : FieldKind} (h : ByteString.Is p env s bs) :
    (s.toForeign : Wire (.foreignField c k)).expr.evalVal p env = p.fromBytes (.foreignField c k) bs := by
  unfold ByteString.Is at h
  simp [ByteString.toForeign, Expr.evalVal, Expr.evalValList, h, ZOp.eval]

end ByteStrings

end Damp
