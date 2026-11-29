/-
The obligations Midnight's ZKIR specification places on whoever produces a
circuit (§8.2 of the ZKIR v3 spec). Upstream's result that the evaluator and
the constraint system agree is stated for circuits that meet them; the
constraint system itself does not enforce them. They are decidable, and every
circuit Damp emits is checked against all three:

* O1, single assignment: `IrSource.checkSingleAssignment` in `Damp/Zkir/Basic.lean`;
* O2, value typing: every operand has the type its instruction expects, and
  every instruction is one Midnight's key generation can synthesize for those
  types (it refuses some combinations the off-circuit checker evaluates, such
  as `cond_select` on byte strings; test/keygen-types.sh compares the two on
  one probe circuit per instruction and type);
* O3, bit bounds: the widths given to range checks and comparisons are legal.

A fourth check is about the file rather than the spec: every immediate is one
Midnight's loader accepts (`IrSource.checkImmediates`), so the file written
reads back as the circuit the theorems are about (`IrSource.ofJson_toJson` in
`Damp/Proofs/ZkirJson.lean`).
-/
import Damp.Zkir.Basic

namespace Damp.Zkir

/-- O3: `bits < 255` for range checks and comparisons, `bits ≤ 248` for the
    split and rebuild instructions, and `bits ≥ 1` for the rebuild (it bounds
    its divisor by `255 - bits` bits). An illegal width leaves the constraint
    system satisfiable where the evaluator fails, so it must be ruled out here. -/
def IrSource.checkBitBounds (s : IrSource) : Except String Unit := do
  for i in s.instructions do
    match i with
    | .constrainBits _ n => unless n < 255 do throw s!"constrain_bits with illegal width {n}"
    | .lessThan _ _ _ n => unless n < 255 do throw s!"less_than with illegal width {n}"
    | .divModPowerOfTwo _ _ n => unless n ≤ 248 do throw s!"div_mod_power_of_two with illegal width {n}"
    | .reconstituteField _ _ _ n =>
        unless 0 < n && n ≤ 248 do throw s!"reconstitute_field with illegal width {n}"
    | _ => pure ()

private def WireTy.isField : WireTy → Bool
  | .native | .jubjubScalar | .foreignField _ _ => true
  | _ => false

private def WireTy.supportsAdd : WireTy → Bool
  | .bool | .byte => false
  | _ => true

private def WireTy.supportsNeg : WireTy → Bool
  | .byte => false
  | _ => true

private def WireTy.curveOfScalar? : WireTy → Option Curve
  | .jubjubScalar => some .jubjub
  | .foreignField c .scalar => some (.foreign c)
  | _ => none

private def WireTy.curveOfBase? : WireTy → Option Curve
  | .native => some .jubjub
  | .foreignField c .base => some (.foreign c)
  | _ => none

/-- The type of `to_bytes` of a value: 32 bytes for a field element and for a
    point of Jubjub or Curve25519, 33 for a point of Secp256k1 or Secp256r1. -/
private def WireTy.toBytesLen? : WireTy → Option Nat
  | .native | .jubjubScalar | .foreignField _ _ => some 32
  | .point .jubjub | .point (.foreign .curve25519) => some 32
  | .point (.foreign _) => some 33
  | .bool | .byte => none

private def IrType.byteLen? : IrType → Option Nat
  | .wire .byte => some 1
  | .bytes n => some n
  | _ => none

private def tyOf (tys : List (Ident × IrType)) : Operand → Except String IrType
  | .imm _ => pure .native
  | .var id =>
      match tys.lookup id with
      | some t => pure t
      | none => throw s!"register {id} read before it is bound"

private def need (tys : List (Ident × IrType)) (what : String) (t : IrType) (o : Operand) :
    Except String Unit := do
  unless (← tyOf tys o) == t do throw s!"{what}: operand of the wrong type"

/-- O2: every operand is bound with the type its instruction expects. -/
def IrSource.checkTyped (s : IrSource) : Except String Unit := do
  let mut tys : List (Ident × IrType) := []
  for (id, t) in s.inputs do
    unless t.valid do throw s!"input {id} has invalid type {t.toJson.compress}"
    tys := (id, t) :: tys
  for t in s.outputs do
    unless t.valid do throw s!"output has invalid type {t.toJson.compress}"
  for i in s.instructions do
    let nat (what : String) (os : List Operand) : Except String Unit :=
      os.forM (need tys what .native)
    match i with
    | .assert c => nat "assert" [c]
    | .condSelect out bit a b => do
        nat "cond_select" [bit]
        let ta ← tyOf tys a
        let tb ← tyOf tys b
        unless ta == tb do throw "cond_select: branch types do not match"
        -- Key generation has no selection of byte strings (it refuses `cond_select` on
        -- `Bytes<n>`), although the off-circuit checker evaluates one.
        if let .bytes _ := ta then throw "cond_select: byte string branches not allowed"
        tys := (out, ta) :: tys
    | .constrainBits v _ => nat "constrain_bits" [v]
    | .constrainEq a b => do
        let ta ← tyOf tys a
        let tb ← tyOf tys b
        unless ta == tb do throw "constrain_eq: operand types do not match"
    | .constrainToBoolean v => nat "constrain_to_boolean" [v]
    | .copy out v => do tys := (out, ← tyOf tys v) :: tys
    | .testEq out a b => do
        let ta ← tyOf tys a
        let tb ← tyOf tys b
        unless ta == tb do throw "test_eq: operand types do not match"
        tys := (out, .native) :: tys
    | .add out a b => do
        let ta ← tyOf tys a
        let tb ← tyOf tys b
        unless ta == tb do throw "add: operand types do not match"
        match ta with
        | .wire w =>
            unless w.supportsAdd do throw "add: operand type not allowed"
            tys := (out, ta) :: tys
        | .bytes _ => throw "add: byte operand not allowed"
    | .mul out a b => do
        let ta ← tyOf tys a
        let tb ← tyOf tys b
        unless ta == tb do throw "mul: operand types do not match"
        match ta with
        | .wire w =>
            unless w.isField do throw "mul: operand type not allowed"
            tys := (out, ta) :: tys
        | .bytes _ => throw "mul: byte operand not allowed"
    | .neg out a => do
        let ta ← tyOf tys a
        match ta with
        | .wire w =>
            unless w.supportsNeg do throw "neg: operand type not allowed"
            tys := (out, ta) :: tys
        | .bytes _ => throw "neg: byte operand not allowed"
    | .inv out a => do
        let ta ← tyOf tys a
        match ta with
        | .wire w =>
            unless w.isField do throw "inv: operand type not allowed"
            tys := (out, ta) :: tys
        | .bytes _ => throw "inv: byte operand not allowed"
    | .not out a => do nat "not" [a]; tys := (out, .native) :: tys
    | .lessThan out a b _ => do nat "less_than" [a, b]; tys := (out, .native) :: tys
    | .divModPowerOfTwo outs v _ => do
        nat "div_mod_power_of_two" [v]
        unless outs.length == 2 do throw "div_mod_power_of_two: expected 2 outputs"
        tys := outs.map (·, IrType.native) ++ tys
    | .reconstituteField out d m _ => do
        nat "reconstitute_field" [d, m]
        tys := (out, .native) :: tys
    | .transientHash out is => do nat "transient_hash" is; tys := (out, .native) :: tys
    | .persistentHash out _ is => do nat "persistent_hash" is; tys := (out, .bytes 32) :: tys
    | .keccak256 out _ is => do nat "keccak256" is; tys := (out, .bytes 32) :: tys
    | .sha512 out _ is => do nat "sha512" is; tys := (out, .bytes 64) :: tys
    | .bytesIntoNatives outs b => do
        match ← tyOf tys b with
        | .bytes n =>
            let expected := max 1 ((n + 30) / 31)
            unless outs.length == expected do
              throw s!"bytes_into_natives: expected {expected} outputs for Bytes<{n}>"
            tys := outs.map (·, IrType.native) ++ tys
        | _ => throw "bytes_into_natives: expected Bytes operand"
    | .bytesFromNatives out is len => do
        unless (IrType.bytes len).valid do throw s!"bytes_from_natives: no type Bytes<{len}>"
        nat "bytes_from_natives" is
        let expected := (IrType.bytes len).encodedWidth
        unless is.length == expected do
          throw s!"bytes_from_natives: expected {expected} inputs for Bytes<{len}>"
        tys := (out, .bytes len) :: tys
    | .toBytes out inp => do
        match ← tyOf tys inp with
        | .wire w =>
            match w.toBytesLen? with
            | some n => tys := (out, .bytes n) :: tys
            | none => throw "to_bytes: expected a field element or a point"
        | .bytes _ => throw "to_bytes: expected a field element or a point"
    | .intoBytes32 out inp => do
        match ← tyOf tys inp with
        | .wire w =>
            unless w.toBytesLen? == some 32 do throw "into_bytes32: expected an operand of 32 bytes"
            tys := (out, .bytes 32) :: tys
        | .bytes _ => throw "into_bytes32: expected an operand of 32 bytes"
    | .fromBytes t out b => do
        match t with
        | .wire w =>
            match w.toBytesLen?, ← tyOf tys b with
            | none, _ => throw "from_bytes: expected a field or point target type"
            | some k, .bytes n =>
                -- A field element is read from any number of bytes, a point from exactly its own.
                unless w.isField || n == k do throw s!"from_bytes: a point of this type has {k} bytes"
                tys := (out, t) :: tys
            | some _, _ => throw "from_bytes: expected Bytes operand"
        | .bytes _ => throw "from_bytes: expected a field or point target type"
    | .fromBytes32 t out b => do
        match t with
        | .wire w =>
            unless w.toBytesLen? == some 32 do throw "from_bytes32: expected a target type of 32 bytes"
            need tys "from_bytes32" (.bytes 32) b
            tys := (out, t) :: tys
        | .bytes _ => throw "from_bytes32: expected a target type of 32 bytes"
    | .reverseBytes out b | .reverse out b => do
        match ← tyOf tys b with
        | .bytes n => tys := (out, .bytes n) :: tys
        | _ => throw "reverse: expected Bytes operand"
    | .bytes32IntoLowHigh (x, y) b => do
        need tys "bytes32_into_low_high" (.bytes 32) b
        tys := (x, .native) :: (y, .native) :: tys
    | .bytes32FromLowHigh out (x, y) => do
        nat "bytes32_from_low_high" [x, y]
        tys := (out, .bytes 32) :: tys
    | .slice out b start len => do
        match ← tyOf tys b with
        | .bytes n =>
            unless len > 0 && start + len ≤ n do throw "slice: invalid range"
            tys := (out, .bytes len) :: tys
        | _ => throw "slice: expected Bytes operand"
    | .nth out b idx => do
        match ← tyOf tys b with
        | .bytes n =>
            unless idx < n do throw "nth: index out of bounds"
            tys := (out, .wire .byte) :: tys
        | _ => throw "nth: expected Bytes operand"
    | .concat out is => do
        if is.isEmpty then throw "concat: expected non-empty inputs"
        let mut total := 0
        for o in is do
          match (← tyOf tys o).byteLen? with
          | some k => total := total + k
          | none => throw "concat: expected Byte or Bytes operand"
        unless total ≤ maxBytesLen do throw s!"concat: no type Bytes<{total}>"
        tys := (out, .bytes total) :: tys
    | .loadConstant t enc out => do
        unless t.valid do throw s!"load_constant: invalid type {t.toJson.compress}"
        unless enc.length == t.encodedWidth do
          throw s!"load_constant: expected {t.encodedWidth} field elements, got {enc.length}"
        tys := (out, t) :: tys
    | .and out is | .or out is | .xor out is => do
        if is.isEmpty then throw "boolean op: expected non-empty inputs"
        for o in is do need tys "boolean op" (.wire .bool) o
        tys := (out, .wire .bool) :: tys
    | .encode inp outs => do
        let t ← tyOf tys inp
        unless outs.length == t.encodedWidth do
          throw s!"encode: expected {t.encodedWidth} outputs for {t.toJson.compress}"
        tys := outs.map (·, IrType.native) ++ tys
    | .ecMul out a sc => do
        match ← tyOf tys a, ← tyOf tys sc with
        | .wire (.point c), .wire ws =>
            unless ws == c.scalarOf do throw "ec_mul: scalar curve mismatch"
            tys := (out, .wire (.point c)) :: tys
        | _, _ => throw "ec_mul: expected point and scalar"
    | .ecMulGenerator out sc => do
        match ← tyOf tys sc with
        | .wire ws =>
            match ws.curveOfScalar? with
            | some c => tys := (out, .wire (.point c)) :: tys
            | none => throw "ec_mul_generator: expected scalar operand"
        | _ => throw "ec_mul_generator: expected scalar operand"
    | .hashToCurve out is => do
        nat "hash_to_curve" is
        tys := (out, .wire (.point .jubjub)) :: tys
    | .intoCoordinates (x, y) pt => do
        match ← tyOf tys pt with
        | .wire (.point c) =>
            let bt : IrType := .wire c.baseOf
            tys := (x, bt) :: (y, bt) :: tys
        | _ => throw "into_coordinates: expected point operand"
    | .fromCoordinates out (x, y) => do
        match ← tyOf tys x, ← tyOf tys y with
        | .wire bx, .wire by_ =>
            unless bx == by_ do throw "from_coordinates: coordinate types do not match"
            match bx.curveOfBase? with
            | some c => tys := (out, .wire (.point c)) :: tys
            | none => throw "from_coordinates: expected base field coordinates"
        | _, _ => throw "from_coordinates: expected base field coordinates"
    | .jubjubScalarFromNative out n => do
        nat "jubjub_scalar_from_native" [n]
        tys := (out, .wire .jubjubScalar) :: tys
    | .privateInput t out g => do
        unless t.valid do throw "private_input: invalid type"
        nat "private_input" g.toList
        tys := (out, t) :: tys
    | .publicInput t out g => do
        unless t.valid do throw "public_input: invalid type"
        nat "public_input" g.toList
        tys := (out, t) :: tys
    | .impact g is => nat "impact" (g :: is)
    | .output vs => do
        unless vs.length == s.outputs.length do
          throw s!"output: expected {s.outputs.length} values, got {vs.length}"
        for (v, expectedTy) in vs.zip s.outputs do
          need tys "output" expectedTy v

/-- An operand the loader accepts: a register, or an immediate whose absolute
    value is below the field modulus (the loader reads an immediate as at most
    32 little-endian bytes and refuses a value that is not a field element). -/
def Operand.okB : Operand → Bool
  | .var _ => true
  | .imm v => decide (v.natAbs < Fr.modulus)

def Instr.immsOkB : Instr → Bool
  | .loadConstant _ enc _ => enc.all fun v => decide (v.natAbs < Fr.modulus)
  | _ => true

/-- Every immediate of the circuit is one the loader accepts, decided. -/
def IrSource.okB (s : IrSource) : Bool :=
  s.instructions.all fun i => i.uses.all Operand.okB && i.immsOkB

/-- Every immediate is one the loader accepts. The evaluator reads an
    immediate `c` as `Fr.ofInt c`, but the loader refuses `|c| ≥ p`, so such a
    circuit could not be loaded at all. -/
def IrSource.checkImmediates (s : IrSource) : Except String Unit :=
  if s.okB then pure ()
  else
    let bad := (s.instructions.toList.flatMap Instr.uses).find? (! ·.okB)
    let shown := match bad with
      | some (.imm v) => toString v
      | _ => "?"
    throw s!"the constant {shown} is not below the field modulus in absolute value;       a Field literal must be reduced modulo the field size"

/-- The three producer obligations, and immediates the loader accepts. -/
def IrSource.checkProducer (s : IrSource) : Except String Unit := do
  s.checkSingleAssignment
  s.checkTyped
  s.checkBitBounds
  s.checkImmediates

theorem IrSource.okB_of_checkImmediates {s : IrSource} (h : s.checkImmediates = .ok ()) : s.okB = true := by
  unfold IrSource.checkImmediates at h
  split at h
  · assumption
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- What `checkProducer` accepts has every immediate in range. -/
theorem IrSource.okB_of_checkProducer {s : IrSource} (h : s.checkProducer = .ok ()) : s.okB = true := by
  apply IrSource.okB_of_checkImmediates
  unfold IrSource.checkProducer at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h' : s.checkImmediates with
        | error e => rw [h'] at h; cases h
        | ok u => cases u; rfl

end Damp.Zkir
