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

`IrSource.checkInCircuit` (below) rules out a circuit whose off-circuit
meaning, which is what every theorem is about, relies on something the
synthesized constraint system does not enforce.

A fifth check is about the file rather than the spec: every immediate is one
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

/-! ## What the synthesized circuit enforces

`Instr.step` is Midnight's off-circuit checker (`preprocess`), and every
theorem about an emitted circuit is about it. The constraint system that key
generation synthesizes from the same file enforces less in a few places
(`docs/zkir-semantics.md`, "In the circuit"):

* `assert c` only forces `c ≠ 0`; off-circuit `c` must be exactly 1;
* `private_input`/`public_input` ignore their guard: a read whose guard is 0
  is 0 off-circuit but a value the prover chooses freely in the circuit (of
  its type: a `Bool` read is still one bit);
* an `impact` without inputs checks nothing about its guard;
* `less_than` with `bits` odd or below 4 accepts operands up to
  `2 ^ max (bits + bits % 2) 4` (the comparison stays exact);
* the width bounds of `constrain_bits`, `div_mod_power_of_two` and
  `reconstitute_field` are not checked (`checkBitBounds`).

`checkInCircuit` refuses a circuit whose off-circuit meaning depends on one of
these: the circuit then accepts only what `Instr.step` accepts, up to the
values of reads whose guard is 0, which reach nothing the verifier sees.
What is proved about it is in `Damp/Proofs/InCircuit.lean`. -/

/-- An operand, as the error messages show it. -/
private def showOperand : Operand → String
  | .var r => toString r
  | .imm v => toString v

private def regOf : Operand → List Ident
  | .var r => [r]
  | .imm _ => []

/-- Whether an operand is 0 or 1 in every assignment satisfying the circuit,
    given the registers `bits` that are. -/
def bitOperand (bits : List Ident) : Operand → Bool
  | .imm v => v == 0 || v == 1
  | .var r => bits.contains r

/-- Registers an instruction constrains to 0 or 1, wherever it stands: the
    results of `test_eq`, `less_than`, `not`, `and`, `or`, `xor` (each is a
    bit), the operand of `not`, of `constrain_to_boolean` and of
    `constrain_bits` with at most 1 bit, the condition of a `cond_select`, the
    guard of an `impact` with inputs (each is converted to a bit), and a
    `Bool` input. -/
def Instr.bitFacts : Instr → List Ident
  | .testEq o .. | .lessThan o .. | .and o _ | .or o _ | .xor o _ => [o]
  | .not o a => o :: regOf a
  | .constrainToBoolean v => regOf v
  | .constrainBits v n => if n ≤ 1 then regOf v else []
  | .condSelect _ bit _ _ => regOf bit
  | .impact g (_ :: _) => regOf g
  | .privateInput (.wire .bool) o _ | .publicInput (.wire .bool) o _ => [o]
  | _ => []

/-- The registers every assignment satisfying the circuit sets to 0 or 1:
    `Instr.bitFacts` of every instruction (a constraint holds wherever it
    stands), `Bool` circuit inputs, and then, in order, a `copy` of one, a
    `cond_select` between two, and a product of two. -/
def IrSource.inCircuitBits (s : IrSource) : List Ident :=
  let base := s.inputs.filterMap (fun (r, t) => if t == .wire .bool then some r else none) ++
    s.instructions.toList.flatMap Instr.bitFacts
  s.instructions.foldl (fun bits i => match i with
      | .copy o v => if bitOperand bits v then o :: bits else bits
      | .condSelect o _ a b | .mul o a b =>
          if bitOperand bits a && bitOperand bits b then o :: bits else bits
      | _ => bits) base

/-- Inclusive upper bounds on registers that the synthesized circuit enforces
    wherever the constraint stands (row numbers of the table in
    `docs/zkir-semantics.md` §9 / the third audit's 47-row table):
    `constrain_bits r n` gives `2 ^ n - 1` (row 4, canonical decomposition),
    `constrain_eq r k` gives `k` (row 5), an asserted `less_than r k` with `k` a
    constant gives `k - 1` (rows 2, 26: the comparison is exact and the asserted
    result is a bit), and a register 0 or 1 in the circuit gives 1. -/
def IrSource.globalBounds (s : IrSource) (bits : List Ident) : List (Ident × Nat) :=
  let is := s.instructions.toList
  let lts := is.filterMap fun | .lessThan o a b _ => some (o, a, b) | _ => none
  bits.map (·, 1) ++ is.flatMap fun
    | .constrainBits (.var r) n => [(r, 2 ^ n - 1)]
    | .constrainEq (.var r) (.imm k) | .constrainEq (.imm k) (.var r) => [(r, (Fr.ofInt k).val)]
    | .assert (.var t) =>
        match lts.lookup t with
        | some (.var r, .imm k) => if 0 < k then [(r, k.toNat - 1)] else []
        | _ => []
    | _ => []

/-- The least of the bounds listed for a register. -/
def boundOf (bs : List (Ident × Nat)) (r : Ident) : Option Nat :=
  bs.foldl (fun acc (r', b) => if r' == r then some (match acc with | some a => min a b | none => b) else acc) none

/-- An operand's bound: an immediate's canonical value, a register's least bound. -/
def operandBound (bs : List (Ident × Nat)) : Operand → Option Nat
  | .imm v => some (Fr.ofInt v).val
  | .var r => boundOf bs r

private def addB (x y : Option Nat) : Option Nat :=
  match x, y with
  | some a, some b => if a + b < Fr.modulus then some (a + b) else none
  | _, _ => none

private def mulB (x y : Option Nat) : Option Nat :=
  match x, y with
  | some a, some b => if a * b < Fr.modulus then some (a * b) else none
  | _, _ => none

/-- The bounds an instruction's results get from its operands' bounds `bs`,
    mirroring `Bounds.ub` at the IR level; each is what the circuit computes
    exactly (the synthesized gate is the operation itself):
    * `add`, `mul` (rows 21-23): the sum or product of the bounds when that is
      below the modulus, so nothing wraps;
    * `cond_select` (row 3), `copy` (row 7): the larger arm, the operand;
    * `test_eq`, `less_than`, `not`, `and`/`or`/`xor` (rows 20, 25, 26, 44-46): 1;
    * `div_mod_power_of_two v k` (row 14, canonical decomposition enforced):
      quotient `⌊B / 2 ^ k⌋`, remainder `min B (2 ^ k - 1)`;
    * `reconstitute_field d m k` (row 15, the canonical result is enforced):
      `B_d * 2 ^ k + B_m` below the modulus;
    * a `Bool` read gives 1 and a `Byte` read 255 (rows 28-29: typed inputs are
      assigned as range-checked small values, guard or not); a native read
      none: it is a free cell (a ledger read is pinned only by the verifier's
      transcript, which the circuit does not bound). -/
def Instr.resultBounds (bs : List (Ident × Nat)) : Instr → List (Ident × Nat)
  | .add o a b => (addB (operandBound bs a) (operandBound bs b)).toList.map (o, ·)
  | .mul o a b => (mulB (operandBound bs a) (operandBound bs b)).toList.map (o, ·)
  | .condSelect o _ a b =>
      match operandBound bs a, operandBound bs b with
      | some x, some y => [(o, max x y)]
      | _, _ => []
  | .copy o v => (operandBound bs v).toList.map (o, ·)
  | .testEq o .. | .lessThan o .. | .not o _ | .and o _ | .or o _ | .xor o _ => [(o, 1)]
  | .divModPowerOfTwo [q, r] v k =>
      match operandBound bs v with
      | some x => [(q, x / 2 ^ k), (r, min x (2 ^ k - 1))]
      | none => [(r, 2 ^ k - 1)]
  | .reconstituteField o d m k =>
      (addB (mulB (operandBound bs d) (some (2 ^ k))) (operandBound bs m)).toList.map (o, ·)
  | .privateInput (.wire .bool) o _ | .publicInput (.wire .bool) o _ => [(o, 1)]
  | .privateInput (.wire .byte) o _ | .publicInput (.wire .byte) o _ => [(o, 255)]
  | _ => []

/-- Pairs `(a, b)` with `a ≥ b` in every satisfying assignment: an asserted
    `not (less_than a b)` or `cond_select (less_than a b) 0 1`, or
    `constrain_eq (less_than a b) 0` (rows 2, 3, 5, 25, 26: the comparison is
    exact, and its negation asserted is 1). This is `Uint.sub`'s check. -/
def IrSource.geFacts (s : IrSource) : List (Operand × Operand) :=
  let is := s.instructions.toList
  let defOf (r : Ident) : Option Instr := is.find? fun i => i.defs == [r]
  let ltOf : Operand → List (Operand × Operand)
    | .var u => match defOf u with
      | some (.lessThan _ a b _) => [(a, b)]
      | _ => []
    | .imm _ => []
  is.flatMap fun
    | .assert (.var t) =>
        match defOf t with
        | some (.not _ u) => ltOf u
        | some (.condSelect _ u (.imm 0) (.imm 1)) => ltOf u
        | _ => []
    | .constrainEq t (.imm 0) | .constrainEq (.imm 0) t => ltOf t
    | _ => []

/-- `a + (-b)` with `a ≥ b` enforced is `a - b` without wrapping, so at most
    `a`'s bound (rows 21-23: `add` and `neg` are exact field operations). -/
def subBound (s : IrSource) (ges : List (Operand × Operand)) (bs : List (Ident × Nat)) :
    Instr → List (Ident × Nat)
  | .add o x y =>
      let negOf : Operand → Option Operand
        | .var n => match s.instructions.toList.find? (fun i => i.defs == [n]) with
          | some (.neg _ b) => some b
          | _ => none
        | .imm _ => none
      let one (a nb : Operand) : List (Ident × Nat) :=
        match negOf nb with
        | some b => if ges.contains (a, b) then (operandBound bs a).toList.map (o, ·) else []
        | none => []
      one x y ++ one y x
  | _ => []

/-- Upper bounds on registers in every assignment satisfying the circuit:
    `globalBounds`, then, in order, `Instr.resultBounds` (and `subBound`) of
    each instruction from the bounds known for its operands. Inputs of type
    `Bool` are bits. -/
def IrSource.inCircuitBounds (s : IrSource) (bits : List Ident) : List (Ident × Nat) :=
  let ges := s.geFacts
  s.instructions.foldl (fun bs i => subBound s ges bs i ++ i.resultBounds bs ++ bs) (s.globalBounds bits)

/-- Registers holding a native `public_input` (a ledger read), or a `copy`,
    `cond_select`, sum or product of such registers and bounded values (the
    surface types, which set the comparison widths, bound them in a
    well-formed state). The circuit does
    not range-check them: the verifier's public transcript pins the value to
    the contract's on-chain state (row 28), which only the contract's own
    range-checked writes produce. So a comparison of one is what `check` says
    for every transcript of a well-formed state. This is a trust assumption
    about the ledger state, not something the circuit enforces; a guarded-off
    read is not pinned, and its uses are the taint analysis's (rule (b)). -/
def IrSource.pinnedReads (s : IrSource) (bounds : List (Ident × Nat)) : List Ident :=
  s.instructions.foldl (fun ps i =>
      let pin : Operand → Bool := fun | .var r => ps.contains r | .imm _ => false
      let ok : Operand → Bool := fun o => pin o || (operandBound bounds o).isSome
      match i with
      | .publicInput (.wire .native) o _ => o :: ps
      | .copy o v => if pin v then o :: ps else ps
      | .condSelect o _ a b | .add o a b | .mul o a b =>
          if ok a && ok b && (pin a || pin b) then o :: ps else ps
      | _ => ps) []

/-- Whether an operand is below `2 ^ n` in every assignment satisfying the
    circuit, or is a transcript-pinned ledger read (`pinnedReads`). -/
def fitsInCircuit (bounds : List (Ident × Nat)) (pinned : List Ident) (n : Nat) (o : Operand) : Bool :=
  (match o with | .var r => pinned.contains r | .imm _ => false) ||
  match operandBound bounds o with
  | some b => b < 2 ^ n
  | none => false

/-- What the circuit's constraints say about registers, wherever they stand,
    for relating guards in `checkInCircuit`. -/
structure Facts where
  /-- The instruction defining each register that is an instruction's only result. -/
  defs : List (Ident × Instr)
  /-- Registers equal to 1 in every satisfying assignment: an asserted
      register (an asserted operand is 0 or 1, check (a)), one constrained
      equal to 1, and `test_eq r k` where `r` is constrained equal to `k`. -/
  ones : List Ident
  /-- Guarded equalities `(g, a, b)`: `g ≠ 0` forces `a = b`. From
      `constrain_eq (g * (a + -b)) 0` and `constrain_eq (cond_select g a b) b`. -/
  eqs : List (Operand × Operand × Operand)

namespace Facts

def defOf (F : Facts) : Operand → Option Instr
  | .var r => F.defs.lookup r
  | .imm _ => none

private def isImm (k : Int) : Operand → Bool
  | .imm v => v == k
  | .var _ => false

/-- The facts of a circuit. -/
def ofSource (s : IrSource) : Facts :=
  let is := s.instructions.toList
  let defs := is.filterMap fun i => match i.defs with | [o] => some (o, i) | _ => none
  let look : Operand → Option Instr := fun
    | .var r => defs.lookup r
    | .imm _ => none
  let consts := is.filterMap fun | .constrainEq (.var r) (.imm k) => some (r, k) | _ => none
  let ones := consts.filterMap (fun (r, k) => if k == 1 then some r else none) ++
    is.filterMap (fun | .assert (.var r) => some r | _ => none) ++
    is.filterMap fun
      | .testEq o (.var r) (.imm k) => if consts.contains (r, k) then some o else none
      | _ => none
  let negOf (g a nb : Operand) : List (Operand × Operand × Operand) :=
    match look nb with
    | some (.neg _ b) => [(g, a, b)]
    | _ => []
  let diff (g d : Operand) : List (Operand × Operand × Operand) :=
    match look d with
    | some (.add _ x y) => negOf g x y ++ negOf g y x
    | _ => []
  let eqs := is.flatMap fun
    | .constrainEq x y =>
        (match look x with
          | some (.mul _ a b) => if isImm 0 y then diff a b ++ diff b a else []
          | some (.condSelect _ c a b) => if b == y then [(c, a, b)] else []
          | _ => []) ++
        (match look y with
          | some (.condSelect _ c a b) => if b == x then [(c, a, b)] else []
          | _ => [])
    | _ => []
  { defs, ones, eqs }

mutual
/-- `implies F n y x`: in every satisfying assignment `y ≠ 0` forces `x ≠ 0`:
    `y` is `x`; `x` is `test_eq a b` and `y` guards `a = b`; or `y` is a
    `cond_select` or product that is 0 unless something implying `x` holds.
    Looks through at most `n` definitions. -/
def implies (F : Facts) : Nat → Operand → Operand → Bool
  | 0, y, x => y == x
  | n + 1, y, x =>
      y == x ||
      (match F.defOf x with
        | some (.testEq _ a b) => F.eqs.any fun (g, a', b') => g == y && ((a', b') == (a, b) || (a', b') == (b, a))
        | _ => false) ||
      match F.defOf y with
      | some (.condSelect _ c a b) =>
          (isImm 0 b && (implies F n c x || implies F n a x)) ||
          (isImm 0 a && (impliedByZero F n c x || implies F n b x))
      | some (.mul _ a b) => implies F n a x || implies F n b x
      | _ => false
/-- `impliedByZero F n c x`: `c = 0` forces `x ≠ 0`: `x` is `not c` or
    `cond_select c 0 1`, or `c` is the negation of something implying `x`. -/
def impliedByZero (F : Facts) : Nat → Operand → Operand → Bool
  | 0, _, _ => false
  | n + 1, c, x =>
      (match F.defOf x with
        | some (.not _ c') => c' == c
        | some (.condSelect _ c' a b) => c' == c && isImm 0 a && isImm 1 b
        | _ => false) ||
      match F.defOf c with
      | some (.not _ y) => implies F n y x
      | some (.condSelect _ y a b) => isImm 0 a && isImm 1 b && implies F n y x
      | _ => false
end

/-- How many definitions the guard reasoning looks through. -/
def depth : Nat := 8

/-- What is left of the guard `x` once `c ≠ 0` is known: nothing if `c`
    implies `x`; for a conjunction `x = p ∧ q` (`cond_select p q 0` or a
    product), what is left of each; otherwise `x`. -/
def residual (F : Facts) (c : Operand) : Nat → Operand → List Operand
  | 0, x => if implies F depth c x then [] else [x]
  | n + 1, x =>
      if implies F depth c x then []
      else
        let parts := match F.defOf x with
          | some (.condSelect _ p q b) => if isImm 0 b then some (p, q) else none
          | some (.mul _ p q) => some (p, q)
          | _ => none
        match parts with
        | some (p, q) =>
            let rp := residual F c n p
            let rq := residual F c n q
            if rp == [p] && rq == [q] then [x] else rp ++ rq.filter (!rp.contains ·)
        | none => [x]

/-- `c ≠ 0` resolves every guard of `gs`. -/
def resolves (F : Facts) (c : Operand) (gs : List Operand) : Bool :=
  gs.all fun g => (F.residual c depth g).isEmpty

end Facts

/-- What the taint analysis of `checkInCircuit` knows at a point of the circuit. -/
structure Taint where
  /-- For a register, the guards `g` such that its value depends on a read
      under `g` that nothing since has masked: when `g` is 0 the circuit lets
      the prover choose it. Registers not listed have none. -/
  guards : List (Ident × List Operand) := []
  /-- Registers holding a guarded read itself. -/
  reads : List Ident := []
  /-- Results of `less_than r k` with `r` a guarded read and `0 < k < 2 ^ bits`:
      1 when the read is 0, as it is off-circuit when its guard is 0. -/
  zeroOk : List Ident := []

namespace Taint

def of (t : Taint) : Operand → List Operand
  | .var r => (t.guards.lookup r).getD []
  | .imm _ => []

def clean (t : Taint) (o : Operand) : Bool := (t.of o).isEmpty

def isRead (t : Taint) : Operand → Bool
  | .var r => t.reads.contains r
  | .imm _ => false

private def union (a b : List Operand) : List Operand := a ++ b.filter (!a.contains ·)

private def unions (ls : List (List Operand)) : List Operand := ls.foldl union []

def unionOf (t : Taint) (os : List Operand) : List Operand := unions (os.map t.of)

def set (t : Taint) (r : Ident) (gs : List Operand) : Taint :=
  if gs.isEmpty then t else { t with guards := (r, gs) :: t.guards }

/-- A guarded equality `constrain_eq a b` with `a = cond_select c x y`: when
    `c` is 0 it holds whatever the free values are (`y = b`), or it is
    `x = b` and `c = 0` resolves every guard involved; when `c` is not 0,
    every guard involved is resolved. -/
def guardedEq (F : Facts) (t : Taint) (a b : Operand) : Bool :=
  match F.defOf a with
  | some (.condSelect _ c x y) =>
      t.clean c &&
      ((y == b && F.resolves c (union (t.of x) (t.of b))) ||
       (x == b && (union (t.of y) (t.of b)).all (F.impliedByZero Facts.depth c ·)))
  | _ => false

/-- One instruction. A guarded read (guard neither 1 nor known to be 1) is
    tainted by its guard. A `cond_select c x y` keeps of the guards of `x`
    what `c ≠ 0` leaves unresolved (`Facts.residual`) and drops from `y`'s
    the guards that `c = 0` implies; a product does the same for each factor
    with the other; and either drops the guards its own result implies (it is
    0 when they are). A `cond_select` with a constant condition is the arm it
    picks. Every other result carries the guards of its operands. A tainted
    value may reach the verifier only through an `impact` whose guard
    resolves its guards (which hands the verifier 0 when the guard is 0); it
    may not be output or be a guard; it may be checked only by a guarded
    equality (`guardedEq`) or by a range check that 0 passes applied to the
    read itself (`constrain_bits`, `constrain_to_boolean`, `constrain_eq r 0`,
    an asserted `less_than r k` with `0 < k`), which only restrict the
    prover's choice where the off-circuit value passes too. An `impact`
    without inputs must have a constant guard: nothing in the circuit checks
    the guard then. -/
def step (F : Facts) (t : Taint) : Instr → Except String Taint
  | .privateInput _ o g | .publicInput _ o g =>
      match g with
      | none | some (.imm 1) => pure t
      | some (.var r) =>
          if F.ones.contains r then pure t
          else if t.clean (.var r) then pure { t.set o [.var r] with reads := o :: t.reads }
          else throw s!"the guard {r} of the read {o} depends on a guarded read"
      | some g => pure { t.set o [g] with reads := o :: t.reads }
  | .condSelect o bit a b =>
      let gs := match bit with
        | .imm v => if v == 0 then t.of b else t.of a
        | _ => union (t.of bit) (union (unions ((t.of a).map (F.residual bit Facts.depth)))
            ((t.of b).filter (!F.impliedByZero Facts.depth bit ·)))
      pure (t.set o (gs.filter (!F.implies Facts.depth (.var o) ·)))
  | .mul o a b =>
      let gs := union (unions ((t.of a).map (F.residual b Facts.depth)))
        (unions ((t.of b).map (F.residual a Facts.depth)))
      pure (t.set o (gs.filter (!F.implies Facts.depth (.var o) ·)))
  | .impact g is => do
      unless t.clean g do throw s!"the guard {showOperand g} of an impact depends on a guarded read"
      if is.isEmpty then
        if let .var r := g then throw s!"an impact without inputs under the guard {r}"
      -- Under the constant guard 0 the verifier is handed 0 whatever the inputs are.
      for x in is do
        unless g == .imm 0 || F.resolves g (t.of x) do
          throw s!"impact under {showOperand g} reads {showOperand x}, which depends on a read under another guard"
      pure t
  | .output vs => do
      for v in vs do
        unless t.clean v do throw s!"output {showOperand v} depends on a guarded read"
      pure t
  | .assert c =>
      if t.clean c || (match c with | .var r => t.zeroOk.contains r | .imm _ => false) then pure t
      else throw s!"assert on {showOperand c}, which depends on a guarded read"
  | .constrainBits v _ | .constrainToBoolean v =>
      if t.clean v || t.isRead v then pure t
      else throw s!"range check of {showOperand v}, which depends on a guarded read"
  | .constrainEq a b =>
      if (t.clean a && t.clean b) || (t.isRead a && b == .imm 0) ||
          t.guardedEq F a b || t.guardedEq F b a then pure t
      else throw s!"constrain_eq on {showOperand a} and {showOperand b}, which depend on a guarded read"
  | .lessThan o a b n =>
      let t' := t.set o (t.unionOf [a, b])
      match b with
      | .imm k =>
          if t.isRead a && 0 < k && k < 2 ^ n then pure { t' with zeroOk := o :: t'.zeroOk }
          else pure t'
      | _ => pure t'
  | i => pure (i.defs.foldl (fun t' r => t'.set r (t.unionOf i.uses)) t)

end Taint

/-- The circuit means what `Instr.step` says it means (see above):
    (a) every `assert` operand is 0 or 1 in the circuit (`inCircuitBits`);
    (b) a value depending on a read whose guard is 0 reaches the verifier only
        masked by that guard, and is checked only as `Taint.step` allows;
    (c) every `impact` without inputs has a constant guard;
    (d) every operand of a `less_than` whose circuit bound differs from its
        width is below `2 ^ bits` in the circuit (`inCircuitBounds`,
        `fitsInCircuit`); the bit
        widths themselves are `checkBitBounds`. -/
def IrSource.checkInCircuit (s : IrSource) : Except String Unit := do
  let bits := s.inCircuitBits
  for i in s.instructions do
    if let .assert c := i then
      unless bitOperand bits c do
        throw s!"assert on {showOperand c}, which the circuit does not constrain to 0 or 1"
  let bounds := s.inCircuitBounds bits
  let pinned := s.pinnedReads bounds
  for i in s.instructions do
    if let .lessThan _ a b n := i then
      unless max (n + n % 2) 4 == n ||
          (fitsInCircuit bounds pinned n a && fitsInCircuit bounds pinned n b) do
        throw s!"less_than of {showOperand a} and {showOperand b} on {n} bits, which the circuit does not bound"
  let _ ← s.instructions.toList.foldlM (Taint.step (Facts.ofSource s)) {}

/-- The three producer obligations, what the synthesized circuit must enforce
    for its meaning to be `Instr.step`'s, and immediates the loader accepts. -/
def IrSource.checkProducer (s : IrSource) : Except String Unit := do
  s.checkSingleAssignment
  s.checkTyped
  s.checkBitBounds
  s.checkInCircuit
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
      · split at h
        · cases h
        · cases h' : s.checkImmediates with
          | error e => rw [h'] at h; cases h
          | ok u => cases u; rfl

end Damp.Zkir
