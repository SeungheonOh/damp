/-
What the circuit IR means.

A run takes the circuit inputs and the two oracle streams of the Kachina model:
the private transcript (witness results) and the values read from the public
state. It yields the outputs and one group of public inputs per on-chain
instruction, or `none` when the inputs and transcripts do not satisfy the
circuit.

This is deliberately the same shape, the same result type and the same notion
of failure as the ZKIR evaluator in `Damp/Zkir/Semantics.lean`, which is a port
of Midnight's reference implementation. The definition here is the statement
of what the emitter must achieve: `Damp/Proofs/Emit.lean` proves that the
ZKIR emitted for a circuit evaluates to exactly what this file says.

Partiality follows ZKIR:

* a conditional on a value that is neither 0 nor 1 fails;
* a comparison fails unless both sides fit the stated width;
* `invalid` has no value;
* both branches of a conditional are evaluated, so a failure in either fails.
-/
import Damp.IR.Basic
import Damp.Zkir.Semantics

namespace Damp.IR
open Damp.Zkir (Prims Group Outcome Value IrType fitsBits bytesToNatives
  decodeVal encodeVal readVal natModPow curveOfScalar? curveOfBase? selectVal testEqVal
  reconstitute bytesOfNatives toBytes32 bytes32OfLowHigh bytesWithin)

/-- Unified variable environment mapping each IR variable to a typed `Zkir.Value`. -/
abbrev Env := Var → Value

/-- Bind `v` to a typed `Zkir.Value`. -/
def Env.setVal (env : Env) (v : Var) (x : Value) : Env := fun w => if w = v then x else env w

/-- Bind `v` to a native field element `Fr`. -/
def Env.set (env : Env) (v : Var) (x : Fr) : Env := env.setVal v (.native x)

/-- Project a `Zkir.Value` to a native field element, failing on non-native values. -/
def _root_.Damp.Zkir.Value.asNative : Value → Option Fr
  | .native x => some x
  | _ => none

@[simp] theorem Value.asNative_native (x : Fr) : Value.asNative (.native x) = some x := rfl
@[simp] theorem Value.asNative_bool (b : Bool) : Value.asNative (.bool b) = none := rfl
@[simp] theorem Value.asNative_byte (n : Nat) : Value.asNative (.byte n) = none := rfl
@[simp] theorem Value.asNative_bytes (bs : List Nat) : Value.asNative (.bytes bs) = none := rfl
@[simp] theorem Value.asNative_point (c x y id) : Value.asNative (.point c x y id) = none := rfl
@[simp] theorem Value.asNative_ffield (w x) : Value.asNative (.ffield w x) = none := rfl
@[simp] theorem Env.setVal_self (env : Env) (v : Var) (x : Value) : (env.setVal v x) v = x := by
  simp [Env.setVal]
@[simp] theorem Env.setVal_ne (env : Env) {v w : Var} (h : w ≠ v) (x : Value) :
    (env.setVal v x) w = env w := by
  simp [Env.setVal, h]
@[simp] theorem Env.set_self (env : Env) (v : Var) (x : Fr) : (env.set v x) v = .native x := by
  simp [Env.set]
@[simp] theorem Env.set_ne (env : Env) {v w : Var} (h : w ≠ v) (x : Fr) :
    (env.set v x) w = env w := by
  simp [Env.set, h]

/-- Every variable not listed in `typed` currently holds a native field element `.native x`. -/
def Env.NativesExcept (env : Env) (typed : List Var) : Prop :=
  ∀ v, v ∉ typed → ∃ x, env v = .native x

theorem Env.nativesExcept_init (typed : List Var) : Env.NativesExcept (fun _ => .native 0) typed :=
  fun _ _ => ⟨0, rfl⟩

theorem Env.nativesExcept_mono {env : Env} {t1 t2 : List Var} (h : Env.NativesExcept env t1)
    (hsub : ∀ v, v ∈ t1 → v ∈ t2) : Env.NativesExcept env t2 :=
  fun v hv => h v fun hv1 => hv (hsub v hv1)

theorem Env.nativesExcept_set {env : Env} {typed : List Var} (h : Env.NativesExcept env typed)
    (v : Var) (x : Fr) : Env.NativesExcept (env.set v x) typed := by
  intro w hw
  by_cases hvw : w = v
  · subst hvw; exact ⟨x, by simp⟩
  · rw [Env.set_ne env hvw]; exact h w hw

theorem Env.nativesExcept_setVal_mem {env : Env} {typed : List Var} (h : Env.NativesExcept env typed)
    {v : Var} (hv : v ∈ typed) (val : Value) : Env.NativesExcept (env.setVal v val) typed := by
  intro w hw
  have hne : w ≠ v := fun heq => hw (heq ▸ hv)
  rw [Env.setVal_ne env hne]; exact h w hw

theorem Env.nativesExcept_foldl_set {typed : List Var} :
    ∀ (ps : List (Var × Fr)) (env : Env), Env.NativesExcept env typed →
      Env.NativesExcept (ps.foldl (fun e (w, f) => e.set w f) env) typed
  | [], _, h => h
  | (w, f) :: ps, env, h => Env.nativesExcept_foldl_set ps (env.set w f) (Env.nativesExcept_set h w f)

theorem Env.nativesExcept_foldl_setVal {typed : List Var} :
    ∀ (ps : List (Var × Value)) (env : Env), Env.NativesExcept env typed →
      (∀ p ∈ ps, p.1 ∈ typed ∨ ∃ x, p.2 = .native x) →
      Env.NativesExcept (ps.foldl (fun e (w, v) => e.setVal w v) env) typed
  | [], env, h, _ => h
  | (w, val) :: ps, env, h, hp => by
      have hw : w ∈ typed ∨ ∃ x, val = .native x := hp (w, val) (by simp)
      have h1 : Env.NativesExcept (env.setVal w val) typed := by
        rcases hw with hm | ⟨x, rfl⟩
        · exact Env.nativesExcept_setVal_mem h hm val
        · exact Env.nativesExcept_set h w x
      exact Env.nativesExcept_foldl_setVal ps (env.setVal w val) h1 fun q hq =>
        hp q (List.mem_cons_of_mem _ hq)

/-- Project a list of values to native field elements. -/
def asNatives : List Value → Option (List Fr)
  | [] => some []
  | .native x :: xs => (asNatives xs).map (x :: ·)
  | _ :: _ => none

/-- A field element as a condition: 0 is false, 1 is true, anything else fails. -/
def asBool (x : Fr) : Option Bool :=
  if x = 0 then some false else if x = 1 then some true else none

private def boolValFold (f : Bool → Bool → Bool) (init : Bool) : List Value → Option Bool
  | [] => some init
  | .bool b :: vs => boolValFold f (f init b) vs
  | _ :: _ => none

private def runBoolValOp (f : Bool → Bool → Bool) : List Value → Option Value
  | .bool b :: vs => (boolValFold f b vs).map .bool
  | _ => none

private def concatValBytes : List Value → Option (List Nat)
  | [] => some []
  | .byte b :: vs => (concatValBytes vs).map (b :: ·)
  | .bytes bs :: vs => (concatValBytes vs).map (bs ++ ·)
  | _ => none

/-- Evaluate a `ZOp` on evaluated argument values, matching `Zkir.Instr.step` 1-to-1. -/
def ZOp.eval (p : Prims) : ZOp → List Value → Option Value
  | .copy, [v] => some v
  | .loadConstant t enc, [] =>
      if t.valid && enc.length == t.encodedWidth then do
        let v ← decodeVal p t (enc.map Fr.ofInt)
        if v.typeMatches t then pure v else none
      else none
  | .condSelect, [vb, x, y] => do
      let b ← vb.asNative >>= asBool
      selectVal b x y
  | .testEq, [x, y] => (testEqVal x y).map fun r => .native (Fr.ofBool r)
  | .add, [va, vb] =>
      match va, vb with
      | .native x, .native y => some (.native (x + y))
      | .point c .., .point c' .. => if c = c' then p.ecAdd c va vb else none
      | .ffield w1 x, .ffield w2 y =>
          if w1 = w2 then (p.ffAdd w1 x y).map (.ffield w1) else none
      | _, _ => none
  | .mul, [va, vb] =>
      match va, vb with
      | .native x, .native y => some (.native (x * y))
      | .ffield w1 x, .ffield w2 y =>
          if w1 = w2 then (p.ffMul w1 x y).map (.ffield w1) else none
      | _, _ => none
  | .neg, [va] =>
      match va with
      | .native x => some (.native (-x))
      | .bool b => some (.bool (!b))
      | .point c .. => p.ecNeg c va
      | .ffield w x => (p.ffNeg w x).map (.ffield w)
      | _ => none
  | .inv, [va] =>
      match va with
      | .native x =>
          if x = 0 then none
          else some (.native (Fr.ofNat (natModPow x.val (Fr.modulus - 2) Fr.modulus)))
      | .ffield w x => (p.ffInv w x).map (.ffield w)
      | _ => none
  | .not, [va] => do
      let b ← va.asNative >>= asBool
      pure (.native (Fr.ofBool (!b)))
  | .reconstituteField bits, [vd, vm] => do
      let d ← vd.asNative
      let m ← vm.asNative
      (reconstitute bits d m).map .native
  | .byteHash kind align, vs => do
      let xs ← asNatives vs
      let digest ← match kind with
        | .persistent => p.persistentHash align xs
        | .keccak256 => p.keccak256 align xs
        | .sha512 => p.sha512 align xs
      pure (.bytes digest)
  | .bytesFromNatives len, vs => do
      let xs ← asNatives vs
      let bs ← bytesOfNatives len xs
      pure (.bytes bs)
  | .toBytes, [v] => (p.toBytes v).map .bytes
  | .intoBytes32, [v] => (toBytes32 p v).map .bytes
  | .fromBytes (.wire w), [.bytes bs] => p.fromBytes w bs
  | .fromBytes32 (.wire w), [.bytes bs] =>
      if bs.length = 32 then p.fromBytes w bs else none
  | .reverseBytes, [.bytes bs] | .reverse, [.bytes bs] => some (.bytes bs.reverse)
  | .bytes32FromLowHigh, [vx, vy] => (bytes32OfLowHigh p vx vy).map .bytes
  | .slice start len, [.bytes bs] =>
      if len > 0 ∧ start + len ≤ bs.length then
        some (.bytes ((bs.drop start).take len))
      else none
  | .nth idx, [.bytes bs] =>
      if h : idx < bs.length then some (.byte bs[idx]) else none
  | .concat, vs =>
      if vs.isEmpty then none
      else (concatValBytes vs).bind bytesWithin
  | .boolAnd, vs => runBoolValOp (· && ·) vs
  | .boolOr, vs => runBoolValOp (· || ·) vs
  | .boolXor, vs => runBoolValOp Bool.xor vs
  | .ecMul, [va@(.point c ..), vs] => p.ecMul c va vs
  | .ecMulGen, [vs@(.ffield w _)] =>
      match curveOfScalar? w with
      | some c => p.ecMulGen c vs
      | none => none
  | .hashToCurve, vs => do
      let xs ← asNatives vs
      pure (p.hashToCurve xs)
  | .fromCoords, [vx, vy] => do
      let c ← match vx, vy with
        | .native _, .native _ => some .jubjub
        | .ffield w1 _, .ffield w2 _ => if w1 = w2 then curveOfBase? w1 else none
        | _, _ => none
      p.fromCoords c vx vy
  | .jubjubScalarFromNative, [vn] => do
      let x ← vn.asNative
      pure (.ffield .jubjubScalar (p.jubjubScalarFromNative x))
  | _, _ => none

mutual
/-- Evaluate an expression to a typed `Zkir.Value`. -/
def Expr.evalVal (p : Prims) (env : Env) : Expr → Option Value
  | .var v => some (env v)
  | .const c => some (.native (Fr.ofInt c))
  | .invalid _ => none
  | .disclose e => e.evalVal p env
  | .add a b => do
      let va ← a.evalVal p env
      let vb ← b.evalVal p env
      match va, vb with
      | .native x, .native y => pure (.native (x + y))
      | _, _ => none
  | .mul a b => do
      let va ← a.evalVal p env
      let vb ← b.evalVal p env
      match va, vb with
      | .native x, .native y => pure (.native (x * y))
      | _, _ => none
  | .neg a => do
      match ← a.evalVal p env with
      | .native x => pure (.native (-x))
      | _ => none
  | .lt bits a b => do
      let va ← a.evalVal p env
      let vb ← b.evalVal p env
      match va, vb with
      | .native x, .native y =>
          if fitsBits x bits && fitsBits y bits then pure (.native (Fr.ofBool (x.val < y.val)))
          else none
      | _, _ => none
  | .eq a b => do
      let va ← a.evalVal p env
      let vb ← b.evalVal p env
      match va, vb with
      | .native x, .native y => pure (.native (Fr.ofBool (x = y)))
      | _, _ => none
  | .select c a b => do
      let vc ← c.evalVal p env
      let va ← a.evalVal p env
      let vb ← b.evalVal p env
      match vc, va, vb with
      | .native c', .native x, .native y => do
          let b' ← asBool c'
          pure (.native (if b' then x else y))
      | _, _, _ => none
  | .divmod quot bits a => do
      match ← a.evalVal p env with
      | .native x =>
          if bits ≤ 248 then
            pure (.native (Fr.ofNat (if quot then x.val / 2 ^ bits else x.val % 2 ^ bits)))
          else none
      | _ => none
  | .hash xs => do
      let vs ← Expr.evalValList p env xs
      let xs' ← asNatives vs
      pure (.native (p.transientHash xs'))
  | .phash high align xs => do
      let vs ← Expr.evalValList p env xs
      let xs' ← asNatives vs
      let digest ← p.persistentHash align xs'
      match bytesToNatives digest with
      | [lo, hi] => pure (.native (if high then hi else lo))
      | _ => none
  | .zop op args => do
      let vs ← Expr.evalValList p env args
      op.eval p vs
def Expr.evalValList (p : Prims) (env : Env) : List Expr → Option (List Value)
  | [] => some []
  | x :: xs => do
      let v ← x.evalVal p env
      let vs ← Expr.evalValList p env xs
      pure (v :: vs)
end

/-- Evaluate a native field expression to `Fr`, failing on non-native values. -/
def Expr.eval (p : Prims) (env : Env) (e : Expr) : Option Fr :=
  (e.evalVal p env).bind Value.asNative

/-- Evaluate a list of native field expressions to `List Fr`. -/
def Expr.evalList (p : Prims) (env : Env) : List Expr → Option (List Fr)
  | [] => some []
  | x :: xs => do
      let y ← x.eval p env
      let ys ← Expr.evalList p env xs
      pure (y :: ys)

theorem Expr.evalValList_asNatives (p : Prims) (env : Env) :
    ∀ xs : List Expr, ((Expr.evalValList p env xs).bind asNatives) = Expr.evalList p env xs
  | [] => rfl
  | x :: xs => by
      simp only [Expr.evalValList, Expr.evalList, Expr.eval, Option.bind_eq_bind]
      cases hx : x.evalVal p env with
      | none => simp
      | some v =>
          cases v with
          | native f =>
              simp only [Option.bind_some, Value.asNative]
              have ih := Expr.evalValList_asNatives p env xs
              cases hxs : Expr.evalValList p env xs with
              | none =>
                  simp only [hxs, Option.bind_none] at ih
                  simp [← ih]
              | some vs =>
                  simp only [hxs, Option.bind_some] at ih
                  cases has : asNatives vs with
                  | none => simp [← ih, has, asNatives]
                  | some fs => simp [← ih, has, asNatives]
          | _ =>
              simp only [Option.bind_some, Value.asNative]
              cases Expr.evalValList p env xs <;> simp [asNatives]

@[simp] theorem Expr.eval_var (p : Prims) (env : Env) (v : Var) :
    (Expr.var v).eval p env = (env v).asNative := rfl

@[simp] theorem Expr.eval_const (p : Prims) (env : Env) (c : Int) :
    (Expr.const c).eval p env = some (Fr.ofInt c) := rfl

@[simp] theorem Expr.eval_invalid (p : Prims) (env : Env) (msg : String) :
    (Expr.invalid msg).eval p env = none := rfl

@[simp] theorem Expr.eval_disclose (p : Prims) (env : Env) (e : Expr) :
    (Expr.disclose e).eval p env = e.eval p env := rfl

@[simp] theorem Expr.eval_add (p : Prims) (env : Env) (a b : Expr) :
    (Expr.add a b).eval p env = (do let x ← a.eval p env; let y ← b.eval p env; pure (x + y)) := by
  simp only [Expr.eval, Expr.evalVal, Option.bind_eq_bind]
  cases a.evalVal p env with
  | none => cases b.evalVal p env <;> rfl
  | some va =>
      cases va with
      | native x =>
          cases b.evalVal p env with
          | none => rfl
          | some vb => cases vb <;> rfl
      | _ => cases b.evalVal p env <;> rfl

@[simp] theorem Expr.eval_mul (p : Prims) (env : Env) (a b : Expr) :
    (Expr.mul a b).eval p env = (do let x ← a.eval p env; let y ← b.eval p env; pure (x * y)) := by
  simp only [Expr.eval, Expr.evalVal, Option.bind_eq_bind]
  cases a.evalVal p env with
  | none => cases b.evalVal p env <;> rfl
  | some va =>
      cases va with
      | native x =>
          cases b.evalVal p env with
          | none => rfl
          | some vb => cases vb <;> rfl
      | _ => cases b.evalVal p env <;> rfl

@[simp] theorem Expr.eval_neg (p : Prims) (env : Env) (a : Expr) :
    (Expr.neg a).eval p env = (do let x ← a.eval p env; pure (-x)) := by
  simp only [Expr.eval, Expr.evalVal, Option.bind_eq_bind]
  cases a.evalVal p env with
  | none => rfl
  | some va => cases va <;> rfl

@[simp] theorem Expr.eval_lt (p : Prims) (env : Env) (bits : Nat) (a b : Expr) :
    (Expr.lt bits a b).eval p env = (do
      let x ← a.eval p env
      let y ← b.eval p env
      if fitsBits x bits && fitsBits y bits then pure (Fr.ofBool (x.val < y.val)) else none) := by
  simp only [Expr.eval, Expr.evalVal, Option.bind_eq_bind]
  cases a.evalVal p env with
  | none => rfl
  | some va =>
      cases va with
      | native x =>
          cases b.evalVal p env with
          | none => rfl
          | some vb =>
              cases vb with
              | native y => simp only [Option.bind_some, Option.pure_def, Value.asNative]; split <;> rfl
              | _ => rfl
      | _ => cases b.evalVal p env <;> rfl

@[simp] theorem Expr.eval_eq (p : Prims) (env : Env) (a b : Expr) :
    (Expr.eq a b).eval p env = (do let x ← a.eval p env; let y ← b.eval p env; pure (Fr.ofBool (x = y))) := by
  simp only [Expr.eval, Expr.evalVal, Option.bind_eq_bind]
  cases a.evalVal p env with
  | none => rfl
  | some va =>
      cases va with
      | native x =>
          cases b.evalVal p env with
          | none => rfl
          | some vb => cases vb <;> rfl
      | _ => cases b.evalVal p env <;> rfl

@[simp] theorem Expr.eval_select (p : Prims) (env : Env) (c a b : Expr) :
    (Expr.select c a b).eval p env = (do
      let c ← c.eval p env
      let x ← a.eval p env
      let y ← b.eval p env
      let c ← asBool c
      pure (if c then x else y)) := by
  simp only [Expr.eval, Expr.evalVal, Option.bind_eq_bind]
  cases c.evalVal p env with
  | none => rfl
  | some vc =>
      cases vc with
      | native c' =>
          cases a.evalVal p env with
          | none => rfl
          | some va =>
              cases va with
              | native x =>
                  cases b.evalVal p env with
                  | none => rfl
                  | some vb =>
                      cases vb with
                      | native y => cases hc : asBool c' <;> simp [hc]
                      | _ => rfl
              | _ => cases b.evalVal p env <;> rfl
      | _ =>
          cases a.evalVal p env <;> try rfl
          cases b.evalVal p env <;> rfl

@[simp] theorem Expr.eval_divmod (p : Prims) (env : Env) (quot : Bool) (bits : Nat) (a : Expr) :
    (Expr.divmod quot bits a).eval p env = (do
      let x ← a.eval p env
      if bits ≤ 248 then
        pure (Fr.ofNat (if quot then x.val / 2 ^ bits else x.val % 2 ^ bits))
      else none) := by
  simp only [Expr.eval, Expr.evalVal, Option.bind_eq_bind]
  cases a.evalVal p env with
  | none => rfl
  | some va =>
      cases va with
      | native x => by_cases h : bits ≤ 248 <;> simp [h]
      | _ => rfl

@[simp] theorem Expr.eval_hash (p : Prims) (env : Env) (xs : List Expr) :
    (Expr.hash xs).eval p env = (do
      let xs ← Expr.evalList p env xs
      pure (p.transientHash xs)) := by
  rw [Expr.eval, Expr.evalVal, ← Expr.evalValList_asNatives p env xs]
  cases Expr.evalValList p env xs with
  | none => rfl
  | some vs => cases has : asNatives vs <;> simp [has]

@[simp] theorem Expr.eval_phash (p : Prims) (env : Env) (high : Bool) (align : List Zkir.AlignAtom)
    (xs : List Expr) :
    (Expr.phash high align xs).eval p env = (do
      let xs ← Expr.evalList p env xs
      let digest ← p.persistentHash align xs
      match bytesToNatives digest with
      | [lo, hi] => pure (if high then hi else lo)
      | _ => none) := by
  rw [Expr.eval, Expr.evalVal, ← Expr.evalValList_asNatives p env xs]
  cases Expr.evalValList p env xs with
  | none => rfl
  | some vs =>
      cases has : asNatives vs with
      | none => simp [has]
      | some fs =>
          simp only [has, Option.bind_some]
          cases hp : p.persistentHash align fs with
          | none => simp [has, hp]
          | some d =>
              cases hd : bytesToNatives d with
              | nil => simp [has, hp, hd]
              | cons lo rest => cases rest with
                | nil => simp [has, hp, hd]
                | cons hi rest' => cases rest' <;> simp [has, hp, hd]

/-- Evaluate a multi-output `UnpackOp`, matching `Zkir.Instr.step` 1-to-1. -/
def UnpackOp.eval (p : Prims) : UnpackOp → Value → Option (List Value)
  | .encode, v => (encodeVal p v).map (·.map .native)
  | .bytesIntoNatives, .bytes bs => some ((bytesToNatives bs).map .native)
  | .bytes32IntoLowHigh, .bytes bs =>
      if bs.length = 32 then
        match bytesToNatives bs with
        | [lo, hi] => some [.native lo, .native hi]
        | _ => none
      else none
  | .intoCoords, v => do
      let (vx, vy) ← p.intoCoords v
      pure [vx, vy]
  | _, _ => none

/-- Whether a value passes a range check, as the instructions emitted for the
    check decide it. -/
def Range.holds (x : Fr) : Range → Bool
  | .zero => x = 0
  | .bool => x = 0 || x = 1
  | .bits n => fitsBits x n
  | .below bound width =>
      fitsBits x width && fitsBits (Fr.ofInt bound) width && x.val < (Fr.ofInt (bound : Int)).val

structure RunState where
  env : Env
  priv : List Fr
  pub : List Fr
  groups : List Group := []

/-- Read one value per variable from a stream when active, zeros otherwise,
    checking each against its range as it arrives. -/
def readAll (active : Bool) (env : Env) :
    List (Var × Option Range) → List Fr → Option (Env × List Fr)
  | [], stream => some (env, stream)
  | (v, range) :: rest, stream => do
      let (x, stream) ← Zkir.readOne active stream
      match range with
      | some r => if r.holds x then pure () else none
      | none => pure ()
      readAll active (env.set v x) rest stream

/-- Read one typed ZKIR value per variable from a stream when active, defaults otherwise,
    checking any attached range check. A range is a check on a native value:
    attached to a value of another type it always fails, as the instructions
    emitted for it do (`constrain_bits`, `less_than` and the others take native
    operands only). A typed value needs none, as `readVal` only yields values
    of the type. -/
def readAllTyped (p : Prims) (active : Bool) (env : Env) :
    List (Var × IrType × Option Range) → List Fr → Option (Env × List Fr)
  | [], stream => some (env, stream)
  | (v, ty, range) :: rest, stream => do
      let (val, stream) ← readVal p ty active stream
      match range with
      | some r =>
          match val with
          | .native x => if r.holds x then pure () else none
          | _ => none
      | none => pure ()
      readAllTyped p active (env.setVal v val) rest stream

/-- Read typed ledger values and bind both each read variable and its encoded
    native variables `encVars` (`[v]` when `ty = .native` and `encVars = [v]`).
    The stream holds each value as its encoding (`encodeVal`): the field form
    of what the ledger read under the alignment `zkirEncodedAlign ty`. -/
def readLedgerTyped (p : Prims) (active : Bool) (env : Env) :
    List (Var × IrType × List Var) → List Fr → Option (Env × List Fr)
  | [], stream => some (env, stream)
  | (v, ty, encVars) :: rest, stream => do
      let (val, stream) ← readVal p ty active stream
      let env1 := env.setVal v val
      if ty == .native && encVars == [v] then
        readLedgerTyped p active env1 rest stream
      else
        let fs ← encodeVal p val
        if encVars.length = fs.length then
          let env2 := (encVars.zip fs).foldl (fun e (w, f) => e.set w f) env1
          readLedgerTyped p active env2 rest stream
        else none

/-- The public inputs one ledger statement declares: every operand is
    evaluated whether or not the guard holds; the values are zeroed if not. -/
def ledgerGroups (p : Prims) (env : Env) (active : Bool) :
    List (Impact.Op Expr) → Option (List Group)
  | [] => some []
  | op :: ops => do
      let vals ← Expr.evalList p env (op.encode Expr.const)
      let rest ← ledgerGroups p env active ops
      pure ({ active, vals := if active then vals else vals.map fun _ => 0 } :: rest)

def Stmt.exec (p : Prims) (s : RunState) : Stmt → Option RunState
  | .bind v _ e => do
      let x ← e.eval p s.env
      pure { s with env := s.env.set v x }
  | .assert cond _ => do
      let c ← cond.eval p s.env
      let c ← asBool c
      if c then pure s else none
  | .constrain e r => do
      let x ← e.eval p s.env
      if r.holds x then pure s else none
  | .witness guard _ _ outs _ => do
      let g ← guard.eval p s.env
      -- With nothing to read, no instruction looks at the guard.
      if outs.isEmpty then pure s
      else
        let active ← asBool g
        let (env, priv) ← readAll active s.env outs s.priv
        pure { s with env, priv }
  | .ledger guard reads ops => do
      let g ← guard.eval p s.env
      if reads.isEmpty && ops.isEmpty then pure s
      else
        let active ← asBool g
        let (env, pub) ← readAll active s.env (reads.map fun v => (v, none)) s.pub
        let groups ← ledgerGroups p env active ops
        pure { s with env, pub, groups := s.groups ++ groups }
  | .bindVal v _ e => do
      let x ← e.evalVal p s.env
      pure { s with env := s.env.setVal v x }
  | .constrainEq a b => do
      let va ← a.evalVal p s.env
      let vb ← b.evalVal p s.env
      if va = vb then pure s else none
  | .unpack op inp outs => do
      let v ← inp.evalVal p s.env
      let vs ← op.eval p v
      if outs.length = vs.length then
        pure { s with env := (outs.zip vs).foldl (fun e (w, x) => e.setVal w x) s.env }
      else none
  | .witnessTyped guard _ _ outs _ => do
      let g ← guard.eval p s.env
      if outs.isEmpty then pure s
      else
        let active ← asBool g
        let (env, priv) ← readAllTyped p active s.env outs s.priv
        pure { s with env, priv }
  | .ledgerTyped guard reads ops => do
      let g ← guard.eval p s.env
      if reads.isEmpty && ops.isEmpty then pure s
      else
        let active ← asBool g
        let (env, pub) ← readLedgerTyped p active s.env reads s.pub
        let groups ← ledgerGroups p env active ops
        pure { s with env, pub, groups := s.groups ++ groups }

def execAll (p : Prims) : List Stmt → RunState → Option RunState
  | [], s => some s
  | stmt :: rest, s => do
      let s' ← stmt.exec p s
      execAll p rest s'

/-- Bind circuit inputs, decoding non-native ZKIR types from their encoded field limbs. -/
def bindInputs (p : Prims) (env : Env) : List Input → List Fr → Option Env
  | [], [] => some env
  | i :: ins, xs =>
      match i.ty with
      | .wire .native =>
          match xs with
          | x :: rest => bindInputs p (env.set i.var x) ins rest
          | [] => none
      | t =>
          if !t.valid then none
          else
            let k := t.encodedWidth
            if xs.length < k then none
            else do
              let v ← decodeVal p t (xs.take k)
              bindInputs p (env.setVal i.var v) ins (xs.drop k)
  | _, _ => none

/-- Evaluate circuit outputs according to their declared ZKIR types, encoding each to `Fr`s. -/
def evalOutputs (p : Prims) (env : Env) : List (Expr × IrType) → Option (List Fr)
  | [] => some []
  | (e, .wire .native) :: rest => do
      let x ← e.eval p env
      let xs ← evalOutputs p env rest
      pure (x :: xs)
  | (e, t) :: rest => do
      let v ← e.evalVal p env
      if v.typeMatches t then
        let fs ← encodeVal p v
        let xs ← evalOutputs p env rest
        pure (fs ++ xs)
      else none

theorem evalOutputs_native (p : Prims) (env : Env) :
    ∀ es : List Expr, evalOutputs p env (es.map (·, .native)) = Expr.evalList p env es
  | [] => rfl
  | e :: es => by
      simp only [List.map_cons, evalOutputs, Expr.evalList, evalOutputs_native p env es]

theorem evalOutputs_mapNativeOutputs (p : Prims) (env : Env) (f : Expr → Expr)
    (hf : ∀ e, (f e).eval p env = e.eval p env) :
    ∀ outs : List (Expr × IrType),
      evalOutputs p env (mapNativeOutputs f outs) = evalOutputs p env outs
  | [] => rfl
  | (e, .wire .native) :: rest => by
      simp [mapNativeOutputs, evalOutputs, hf e, evalOutputs_mapNativeOutputs p env f hf rest]
  | (e, .wire .bool) :: rest | (e, .wire .byte) :: rest | (e, .wire (.point _)) :: rest
  | (e, .wire .jubjubScalar) :: rest | (e, .wire (.foreignField _ _)) :: rest
  | (e, .bytes _) :: rest => by
      simp [mapNativeOutputs, evalOutputs, evalOutputs_mapNativeOutputs p env f hf rest]

theorem readAll_nativesExcept {typed : List Var} {active : Bool} :
    ∀ (outs : List (Var × Option Range)) (env : Env) (stream : List Fr)
      {env' : Env} {stream' : List Fr},
      Env.NativesExcept env typed →
      readAll active env outs stream = some (env', stream') →
      Env.NativesExcept env' typed
  | [], _, _, env', _, h, hr => by simp [readAll] at hr; obtain ⟨rfl, _⟩ := hr; exact h
  | (v, r) :: rest, env, stream, env', stream', h, hr => by
      simp only [readAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨x, s1⟩, _, hrec⟩ := hr
      cases r with
      | none => exact readAll_nativesExcept rest (env.set v x) s1 (Env.nativesExcept_set h v x) hrec
      | some rg =>
          simp only at hrec
          split at hrec
          · exact readAll_nativesExcept rest (env.set v x) s1 (Env.nativesExcept_set h v x) hrec
          · cases hrec

theorem readAllTyped_nativesExcept {p : Prims} {typed : List Var} {active : Bool} :
    ∀ (outs : List (Var × IrType × Option Range)) (env : Env) (stream : List Fr)
      {env' : Env} {stream' : List Fr},
      Env.NativesExcept env typed →
      (∀ v ty r, (v, ty, r) ∈ outs → (match ty with | .wire .native => none | _ => some v) = none ∨ v ∈ typed) →
      readAllTyped p active env outs stream = some (env', stream') →
      Env.NativesExcept env' typed
  | [], _, _, env', _, h, _, hr => by simp [readAllTyped] at hr; obtain ⟨rfl, _⟩ := hr; exact h
  | (v, ty, r) :: rest, env, stream, env', stream', h, hsub, hr => by
      simp only [readAllTyped, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨val, s1⟩, hrv, hrec⟩ := hr
      have hsub1 := hsub v ty r (by simp)
      have h1 : Env.NativesExcept (env.setVal v val) typed := by
        rcases hsub1 with hnat | hm
        · cases ty with
          | wire wt =>
              cases wt with
              | native =>
                  simp only [readVal, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at hrv
                  obtain ⟨⟨x, _⟩, _, hrv'⟩ := hrv
                  cases hrv'; exact Env.nativesExcept_set h v x
              | _ => simp at hnat
          | bytes _ => simp at hnat
        · exact Env.nativesExcept_setVal_mem h hm val
      cases r with
      | none =>
          exact readAllTyped_nativesExcept rest (env.setVal v val) s1 h1
            (fun w t r' hw => hsub w t r' (List.mem_cons_of_mem _ hw)) hrec
      | some rg =>
          simp only at hrec
          cases val with
          | native x =>
              simp only at hrec
              split at hrec
              · exact readAllTyped_nativesExcept rest (env.setVal v (.native x)) s1 h1
                  (fun w t r' hw => hsub w t r' (List.mem_cons_of_mem _ hw)) hrec
              · cases hrec
          | bool _ | byte _ | bytes _ | point _ _ _ _ | ffield _ _ => simp at hrec

theorem readLedgerTyped_nativesExcept {p : Prims} {typed : List Var} {active : Bool} :
    ∀ (reads : List (Var × IrType × List Var)) (env : Env) (stream : List Fr)
      {env' : Env} {stream' : List Fr},
      Env.NativesExcept env typed →
      (∀ v ty ev, (v, ty, ev) ∈ reads → (match ty with | .wire .native => none | _ => some v) = none ∨ v ∈ typed) →
      readLedgerTyped p active env reads stream = some (env', stream') →
      Env.NativesExcept env' typed
  | [], env, stream, env', _, h, _, hr => by simp [readLedgerTyped] at hr; obtain ⟨rfl, _⟩ := hr; exact h
  | (v, ty, ev) :: rest, env, stream, env', stream', h, hsub, hr => by
      simp only [readLedgerTyped, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨val, s1⟩, hrv, hif⟩ := hr
      have hsub1 := hsub v ty ev (by simp)
      have h1 : Env.NativesExcept (env.setVal v val) typed := by
        rcases hsub1 with hnat | hm
        · cases ty with
          | wire wt =>
              cases wt with
              | native =>
                  simp only [readVal, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at hrv
                  obtain ⟨⟨x, _⟩, _, hrv'⟩ := hrv
                  cases hrv'; exact Env.nativesExcept_set h v x
              | _ => simp at hnat
          | bytes _ => simp at hnat
        · exact Env.nativesExcept_setVal_mem h hm val
      split at hif
      · exact readLedgerTyped_nativesExcept rest _ s1 h1
          (fun w t e hw => hsub w t e (List.mem_cons_of_mem _ hw)) hif
      · simp only [Option.bind_eq_some_iff] at hif
        obtain ⟨fs, _, hrec⟩ := hif
        split at hrec <;> try cases hrec
        exact readLedgerTyped_nativesExcept rest _ s1
          (Env.nativesExcept_foldl_set (ev.zip fs) _ h1)
          (fun w t e hw => hsub w t e (List.mem_cons_of_mem _ hw)) hrec

theorem unpack_eval_nativesExcept {p : Prims} {typed : List Var} (h : Env.NativesExcept env typed)
    (op : UnpackOp) (v : Value) (vs : List Value) (outs : List Var)
    (he : op.eval p v = some vs)
    (hsub : ∀ w, w ∈ (match op with | .intoCoords => outs | _ => []) → w ∈ typed) :
    Env.NativesExcept ((outs.zip vs).foldl (fun e (w, x) => e.setVal w x) env) typed := by
  apply Env.nativesExcept_foldl_setVal _ env h
  intro q hq
  have hq2 := List.of_mem_zip hq
  cases op with
  | intoCoords => exact Or.inl (hsub q.1 hq2.1)
  | encode =>
      simp only [UnpackOp.eval, Option.map_eq_some_iff] at he
      obtain ⟨fs, _, rfl⟩ := he
      simp only [List.mem_map] at hq2
      obtain ⟨x, _, hx⟩ := hq2.2
      exact Or.inr ⟨x, hx.symm⟩
  | bytesIntoNatives =>
      cases v with
      | bytes bs =>
          simp only [UnpackOp.eval, Option.some.injEq] at he
          rw [← he] at hq2
          simp only [List.mem_map] at hq2
          obtain ⟨x, _, hx⟩ := hq2.2
          exact Or.inr ⟨x, hx.symm⟩
      | _ => simp [UnpackOp.eval] at he
  | bytes32IntoLowHigh =>
      cases v with
      | bytes bs =>
          simp only [UnpackOp.eval] at he
          split at he <;> try cases he
          split at he <;> try cases he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
          rcases hq2.2 with h1 | h1 <;> exact Or.inr ⟨_, h1⟩
      | _ => simp [UnpackOp.eval] at he

theorem Stmt.exec_nativesExcept {p : Prims} {typed : List Var} {s s' : RunState} {st : Stmt}
    (h : Env.NativesExcept s.env typed)
    (hsub : ∀ v ∈ st.typedDefs, v ∈ typed)
    (he : st.exec p s = some s') :
    Env.NativesExcept s'.env typed := by
  cases st with
  | bind v hint e =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨x, _, hres⟩ := he; cases hres; exact Env.nativesExcept_set h v x
  | assert cond msg =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨_, _, _, _, hres⟩ := he; split at hres <;> cases hres; exact h
  | constrain e r =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨_, _, hres⟩ := he; split at hres <;> cases hres; exact h
  | witness g name args outs shape =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨_, _, hres⟩ := he
      split at hres
      · cases hres; exact h
      · simp only [Option.bind_eq_some_iff] at hres
        obtain ⟨act, _, ⟨env1, p1⟩, hr, hres'⟩ := hres
        cases hres'; exact readAll_nativesExcept outs s.env s.priv h hr
  | ledger g reads ops =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨_, _, hres⟩ := he
      split at hres
      · cases hres; exact h
      · simp only [Option.bind_eq_some_iff] at hres
        obtain ⟨act, _, ⟨env1, p1⟩, hr, _, _, hres'⟩ := hres
        cases hres'; exact readAll_nativesExcept _ s.env s.pub h hr
  | bindVal v hint e =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨val, _, hres⟩ := he; cases hres
      exact Env.nativesExcept_setVal_mem h (hsub v (by simp [Stmt.typedDefs])) val
  | constrainEq a b =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨va, _, vb, _, hres⟩ := he; split at hres <;> cases hres; exact h
  | unpack op inp outs =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨v, _, vs, hvs, hres⟩ := he
      split at hres <;> try cases hres
      exact unpack_eval_nativesExcept h op v vs outs hvs fun w hw => by
        apply hsub w; cases op <;> simp_all [Stmt.typedDefs]
  | witnessTyped g name args outs shape =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨_, _, hres⟩ := he
      split at hres
      · cases hres; exact h
      · simp only [Option.bind_eq_some_iff] at hres
        obtain ⟨act, _, ⟨env1, p1⟩, hr, hres'⟩ := hres
        cases hres'
        refine readAllTyped_nativesExcept outs s.env s.priv h ?_ hr
        intro v ty r hm
        cases ty with
        | wire wt => cases wt with
          | native => exact Or.inl rfl
          | _ => exact Or.inr (hsub v (List.mem_filterMap.mpr ⟨_, hm, rfl⟩))
        | bytes _ => exact Or.inr (hsub v (List.mem_filterMap.mpr ⟨_, hm, rfl⟩))
  | ledgerTyped g reads ops =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨_, _, hres⟩ := he
      split at hres
      · cases hres; exact h
      · simp only [Option.bind_eq_some_iff] at hres
        obtain ⟨act, _, ⟨env1, p1⟩, hr, _, _, hres'⟩ := hres
        cases hres'
        refine readLedgerTyped_nativesExcept reads s.env s.pub h ?_ hr
        intro v ty ev hm
        cases ty with
        | wire wt => cases wt with
          | native => exact Or.inl rfl
          | _ => exact Or.inr (hsub v (List.mem_filterMap.mpr ⟨_, hm, rfl⟩))
        | bytes _ => exact Or.inr (hsub v (List.mem_filterMap.mpr ⟨_, hm, rfl⟩))

theorem execAll_nativesExcept {p : Prims} {typed : List Var} :
    ∀ (ss : List Stmt) (s s' : RunState),
      Env.NativesExcept s.env typed →
      (∀ st ∈ ss, ∀ v ∈ st.typedDefs, v ∈ typed) →
      execAll p ss s = some s' →
      Env.NativesExcept s'.env typed
  | [], s, s', h, _, he => by simp [execAll] at he; subst he; exact h
  | st :: rest, s, s', h, hsub, he => by
      simp only [execAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨s1, hs1, hrest⟩ := he
      have h1 := Stmt.exec_nativesExcept h (hsub st (by simp)) hs1
      exact execAll_nativesExcept rest s1 s' h1 (fun st' hm => hsub st' (List.mem_cons_of_mem _ hm)) hrest

theorem bindInputs_nativesExcept {p : Prims} {typed : List Var} :
    ∀ (ins : List Input) (env : Env) (xs : List Fr) {env' : Env},
      Env.NativesExcept env typed →
      (∀ i ∈ ins, (match i.ty with | .wire .native => none | _ => some i.var) = none ∨ i.var ∈ typed) →
      bindInputs p env ins xs = some env' →
      Env.NativesExcept env' typed
  | [], _, [], env', h, _, hb => by simp [bindInputs] at hb; subst hb; exact h
  | [], _, _ :: _, _, _, _, hb => by simp [bindInputs] at hb
  | i :: ins, env, [], env', h, hsub, hb => by
      simp only [bindInputs] at hb
      split at hb
      · cases hb
      · split at hb
        · cases hb
        · split at hb
          · cases hb
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
            obtain ⟨val, _, hrec⟩ := hb
            have h1 : Env.NativesExcept (env.setVal i.var val) typed := by
              rcases hsub i (by simp) with hnat | hm
              · cases hty : i.ty with
                | wire wt => cases wt <;> simp_all
                | bytes _ => simp [hty] at hnat
              · exact Env.nativesExcept_setVal_mem h hm val
            exact bindInputs_nativesExcept ins _ _ h1 (fun j hj => hsub j (List.mem_cons_of_mem _ hj)) hrec
  | i :: ins, env, x :: xs, env', h, hsub, hb => by
      simp only [bindInputs] at hb
      split at hb
      · exact bindInputs_nativesExcept ins (env.set i.var x) xs (Env.nativesExcept_set h i.var x)
          (fun j hj => hsub j (List.mem_cons_of_mem _ hj)) hb
      · split at hb
        · cases hb
        · split at hb
          · cases hb
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
            obtain ⟨val, _, hrec⟩ := hb
            have h1 : Env.NativesExcept (env.setVal i.var val) typed := by
              rcases hsub i (by simp) with hnat | hm
              · cases hty : i.ty with
                | wire wt => cases wt <;> simp_all
                | bytes _ => simp [hty] at hnat
              · exact Env.nativesExcept_setVal_mem h hm val
            exact bindInputs_nativesExcept ins _ _ h1 (fun j hj => hsub j (List.mem_cons_of_mem _ hj)) hrec

/-- Once a circuit's inputs are bound, every variable outside `c.typedVars` holds
    a native field element. -/
theorem Circuit.bindInputs_typedVars {p : Prims} (c : Circuit) {inputs : List Fr} {env : Env}
    (hb : bindInputs p (fun _ => .native 0) c.inputs inputs = some env) :
    Env.NativesExcept env c.typedVars := by
  refine bindInputs_nativesExcept c.inputs _ inputs (Env.nativesExcept_init _) ?_ hb
  intro i hi
  cases hty : i.ty with
  | wire wt => cases wt with
    | native => exact Or.inl rfl
    | _ =>
        refine Or.inr (List.mem_append_left _ (List.mem_filterMap.mpr ⟨i, hi, ?_⟩))
        simp [hty]
  | bytes _ =>
      refine Or.inr (List.mem_append_left _ (List.mem_filterMap.mpr ⟨i, hi, ?_⟩))
      simp [hty]

/-- A circuit's statements bind typed values only to variables in `c.typedVars`. -/
theorem Circuit.typedDefs_typedVars (c : Circuit) :
    ∀ st ∈ c.body.toList, ∀ v ∈ st.typedDefs, v ∈ c.typedVars :=
  fun st hm _ hv => List.mem_append_right _ (List.mem_flatMap.mpr ⟨st, hm, hv⟩)

/-- Run a circuit. Both transcripts must be consumed exactly. -/
def Circuit.run (p : Prims) (c : Circuit) (inputs priv pub : List Fr) : Option Outcome := do
  let env ← bindInputs p (fun _ => .native 0) c.inputs inputs
  let s ← execAll p c.body.toList { env, priv, pub }
  let outputs ← evalOutputs p s.env c.outputs
  if s.priv.isEmpty && s.pub.isEmpty then pure { outputs, groups := s.groups } else none

end Damp.IR
