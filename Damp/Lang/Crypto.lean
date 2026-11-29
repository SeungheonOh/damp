/-
Curve points, scalars, base-field elements, the byte hashes and the signature
checks: the typed and cryptographic part of Compact's standard library.

A point, a scalar and an element of a foreign curve's base field are *typed*
values: one ZKIR wire each (`Point<Secp256k1>`, `Scalar<Jubjub>`, …), not a
list of field elements. Inside a circuit they stay typed: arguments, results,
witness values and ledger reads carry the wire type, `==.` is `test_eq`,
selection is `cond_select`, and the operations below are the ZKIR instructions
of the same name. They become field elements only where field elements are
wanted (the ledger, a hash), by an `encode` emitted right there
(`Value.encode`, `encoded`), as compactc 0.36.1 does.

An operation with one result is an expression, built without emitting
anything, like the operations on `Field`. An operation whose ZKIR instruction
has several outputs (`into_coordinates`, `encode`, `bytes_into_natives`) is a
`CircuitM` action that emits the instruction where it is called.

The five signature and address checks at the end are ordinary code over these
operations. Each follows the instruction sequence compactc inlines for the
standard-library circuit of the same name, in the same order, so that the
emitted circuits have the same verifier keys.
-/
import Damp.Lang.Contract

namespace Damp
open IR Zkir

/-! ## Typed values -/

/-- A value held as one ZKIR wire of type `w`. -/
structure Wire (w : WireTy) where
  expr : Expr
  deriving Inhabited

instance {w : WireTy} : Value (Wire w) where
  shape := .prim (.zkir (.wire w))
  toExprs x := [x.expr]
  ofExprs xs := ⟨xs.headD (.const 0)⟩

/-- A point of curve `c`. -/
abbrev Point (c : Curve) := Wire (.point c)
/-- An element of the scalar field of the foreign curve `c`. -/
abbrev Scalar (c : ForeignCurve) := Wire (.foreignField c .scalar)
/-- An element of the base field of the foreign curve `c` (Jubjub's base field is `Field`). -/
abbrev Base (c : ForeignCurve) := Wire (.foreignField c .base)

abbrev JubjubPoint := Point .jubjub
abbrev JubjubScalar := Wire .jubjubScalar
abbrev Secp256k1Point := Point (.foreign .secp256k1)
abbrev Secp256k1Scalar := Scalar .secp256k1
abbrev Secp256k1Base := Base .secp256k1
abbrev Secp256r1Point := Point (.foreign .secp256r1)
abbrev Secp256r1Scalar := Scalar .secp256r1
abbrev Secp256r1Base := Base .secp256r1
abbrev Curve25519Point := Point (.foreign .curve25519)
abbrev Curve25519Scalar := Scalar .curve25519
abbrev Curve25519Base := Base .curve25519

/-- `w` is the scalar field of curve `c`. -/
class ScalarOf (w : WireTy) (c : outParam Curve) : Prop where
  eq : c.scalarOf = w

instance : ScalarOf .jubjubScalar .jubjub := ⟨rfl⟩
instance {c : ForeignCurve} : ScalarOf (.foreignField c .scalar) (.foreign c) := ⟨rfl⟩

/-! ## Curve arithmetic -/

/-- The sum of two points of one curve (`add`). -/
def ecAdd {c : Curve} (a b : Point c) : Point c := ⟨.zop .add [a.expr, b.expr]⟩

/-- `s · a` (`ec_mul`). -/
def ecMul {w : WireTy} {c : Curve} [ScalarOf w c] (a : Point c) (s : Wire w) : Point c :=
  ⟨.zop .ecMul [a.expr, s.expr]⟩

/-- `s · G`, `G` the generator of the curve whose scalar field `s` is in (`ec_mul_generator`). -/
def ecMulGenerator {w : WireTy} {c : Curve} [ScalarOf w c] (s : Wire w) : Point c :=
  ⟨.zop .ecMulGen [s.expr]⟩

/-- Both coordinates of a point, by one `into_coordinates`. -/
def Wire.coords {c : Curve} (p : Point c) : CircuitM (Expr × Expr) := do
  let vs ← unpackFresh .intoCoords p.expr 2
  return (.var (vs.getD 0 0), .var (vs.getD 1 0))

/-- The coordinates of a Jubjub point, as field elements. They are read off
    the point's encoding, which is its two coordinates. compactc emits
    `into_coordinates` here; the emitter cannot tell that this yields field
    elements for Jubjub and typed values for the other curves, and refuses its
    outputs wherever a field element is required (a ledger operand, a
    `const`). `encode` of a Jubjub point builds the same circuit (the verifier
    key is the same) and its outputs are field elements for the emitter too. -/
def Wire.jubjubCoords (p : JubjubPoint) : CircuitM (Field × Field) := do
  let vs ← unpackFresh .encode p.expr 2
  return (⟨.var (vs.getD 0 0)⟩, ⟨.var (vs.getD 1 0)⟩)

/-- The x coordinate of a Jubjub point. (Each call emits its own instruction, as in compactc.) -/
def jubjubPointX (p : JubjubPoint) : CircuitM Field := return (← p.jubjubCoords).1
/-- The y coordinate of a Jubjub point. -/
def jubjubPointY (p : JubjubPoint) : CircuitM Field := return (← p.jubjubCoords).2

/-- The x coordinate of a point of a foreign curve. -/
def pointX {c : ForeignCurve} (p : Point (.foreign c)) : CircuitM (Base c) := return ⟨(← p.coords).1⟩
/-- The y coordinate of a point of a foreign curve. -/
def pointY {c : ForeignCurve} (p : Point (.foreign c)) : CircuitM (Base c) := return ⟨(← p.coords).2⟩

def secp256k1PointX (p : Secp256k1Point) : CircuitM Secp256k1Base := pointX p
def secp256k1PointY (p : Secp256k1Point) : CircuitM Secp256k1Base := pointY p
def secp256r1PointX (p : Secp256r1Point) : CircuitM Secp256r1Base := pointX p
def secp256r1PointY (p : Secp256r1Point) : CircuitM Secp256r1Base := pointY p
def curve25519PointX (p : Curve25519Point) : CircuitM Curve25519Base := pointX p
def curve25519PointY (p : Curve25519Point) : CircuitM Curve25519Base := pointY p

/-- The Jubjub point with these coordinates (`from_coordinates`; not checked to be on the curve). -/
def constructJubjubPoint (x y : Field) : JubjubPoint := ⟨.zop .fromCoords [x.expr, y.expr]⟩

/-- The negation of a Jubjub point: its x coordinate negated. -/
def ecNeg (p : JubjubPoint) : CircuitM JubjubPoint := do
  let (x, y) ← p.coords
  return ⟨.zop .fromCoords [.zop .neg [x], y]⟩

/-- A Jubjub point determined by a value made of field elements
    (`hash_to_curve`; a value with a typed part is given as `(← encoded x)`). -/
def hashToCurve [Value α] (x : α) : JubjubPoint := ⟨.zop .hashToCurve (Value.nativeExprs x "hashToCurve")⟩

/-! ## Foreign-field arithmetic

`+`, `-`, `*` on two elements of one field, `neg` and `inv`: Compact has them
for the base and scalar fields of the three foreign curves, not for
`JubjubScalar`. -/

instance {c : ForeignCurve} {k : FieldKind} : Add (Wire (.foreignField c k)) :=
  ⟨fun a b => ⟨.zop .add [a.expr, b.expr]⟩⟩
instance {c : ForeignCurve} {k : FieldKind} : Mul (Wire (.foreignField c k)) :=
  ⟨fun a b => ⟨.zop .mul [a.expr, b.expr]⟩⟩
/-- Subtraction is negation and addition, as compactc writes it. -/
instance {c : ForeignCurve} {k : FieldKind} : Sub (Wire (.foreignField c k)) :=
  ⟨fun a b => ⟨.zop .add [a.expr, .zop .neg [b.expr]]⟩⟩

/-- `-a` in a foreign field. -/
def neg {c : ForeignCurve} {k : FieldKind} (a : Wire (.foreignField c k)) : Wire (.foreignField c k) :=
  ⟨.zop .neg [a.expr]⟩

/-- `1 / a` in a foreign field; the circuit fails for `a = 0`. -/
def inv {c : ForeignCurve} {k : FieldKind} (a : Wire (.foreignField c k)) : Wire (.foreignField c k) :=
  ⟨.zop .inv [a.expr]⟩

/-- `1 / a` in the native field (ZKIR's `inv`, which Compact does not expose
    for `Field`); the circuit fails for `a = 0`. -/
def Field.inv (a : Field) : Field := ⟨.zop .inv [a.expr]⟩

/-! ## Casts -/

/-- `x as JubjubScalar`: reduced modulo the order of Jubjub's scalar field. -/
def Field.toJubjubScalar (x : Field) : JubjubScalar := ⟨.zop .jubjubScalarFromNative [x.expr]⟩

/-- `x as JubjubScalar` for a `Uint`. -/
def Uint.toJubjubScalar (x : Uint m) : JubjubScalar := x.toField.toJubjubScalar

/-- `b as JubjubScalar`. compactc 0.36.1 emits no conversion here and ZKIR
    rejects the result; this is the conversion of 0 or 1. -/
def Boolean.toJubjubScalar (b : Boolean) : JubjubScalar := b.toField.toJubjubScalar

/-- `e as JubjubScalar` for an enumeration value, converted like `Boolean`'s. -/
def Enum.toJubjubScalar [EnumType α] (e : α) : JubjubScalar := (Enum.toField e).toJubjubScalar

/-- `s as Field`: the scalar's one-element encoding. -/
def Wire.toField (s : JubjubScalar) : CircuitM Field := do
  return ⟨.var ((← unpackFresh .encode s.expr 1).headD 0)⟩

/-- `s as Uint<..max>`: checked to be at most `max`. -/
def Wire.toUint (s : JubjubScalar) (max : Nat) : CircuitM (Uint max) := do (← s.toField).toUint max

/-- The limbs of a ZKIR byte string of `n` bytes, by `bytes_into_natives`
    (which yields the least significant limb first). -/
def bytesIntoNatives (e : Expr) (n : Nat) : CircuitM (Bytes n) := do
  return ⟨(← unpackFresh .bytesIntoNatives e (byteLimbs n)).reverse.map Expr.var⟩

namespace Bytes

/-- The bytes as one ZKIR byte string (`bytes_from_natives`, least significant limb first). -/
def packed (b : Bytes n) : Expr := .zop (.bytesFromNatives n) b.limbs.reverse

/-- `b as <foreign field>`: the 32 bytes as a number, least significant byte
    first, reduced modulo the field's order. -/
def toForeign {c : ForeignCurve} {k : FieldKind} (b : Bytes 32) : Wire (.foreignField c k) :=
  ⟨.zop (.fromBytes (.wire (.foreignField c k))) [b.packed]⟩

/-- `b as Curve25519Scalar` for 64 bytes (the only 64-byte cast Compact has). -/
def toCurve25519Scalar (b : Bytes 64) : Curve25519Scalar :=
  ⟨.zop (.fromBytes (.wire (.foreignField .curve25519 .scalar))) [b.packed]⟩

end Bytes

/-- `x as Bytes<32>` for an element of a foreign field: its 32 bytes, least significant first. -/
def Wire.toBytes {c : ForeignCurve} {k : FieldKind} (x : Wire (.foreignField c k)) : CircuitM (Bytes 32) :=
  bytesIntoNatives (.zop .toBytes [x.expr]) 32

/-- A constant of a foreign field: `n as Bytes<32>` converted. -/
def Wire.ofNat {c : ForeignCurve} {k : FieldKind} (n : Nat) : Wire (.foreignField c k) :=
  (Bytes.ofBytes 32 ((List.range 32).map fun i => UInt8.ofNat (n / 256 ^ i % 256))).toForeign

instance {c : ForeignCurve} {k : FieldKind} {n : Nat} : OfNat (Wire (.foreignField c k)) n := ⟨Wire.ofNat n⟩

/-! ## Byte hashes -/

/-- A hash of a value to bytes: the value's typed parts are `encode`d, the
    field elements hashed under the value's alignment, and the digest split
    into limbs. -/
def byteHash (kind : ByteHash) [Value α] (x : α) : CircuitM (Bytes kind.digestLen) := do
  let xs ← Value.encode x
  bytesIntoNatives (.zop (.byteHash kind (Value.shape α).aligns) xs) kind.digestLen

/-- The Keccak-256 hash of a value. -/
def keccak256 [Value α] (x : α) : CircuitM (Bytes 32) := byteHash .keccak256 x

/-- The SHA-512 hash of a value. -/
def sha512 [Value α] (x : α) : CircuitM (Bytes 64) := byteHash .sha512 x

/-! ## Bytes

compactc takes a `Bytes` value apart byte by byte with `div_mod_power_of_two`
and puts one together with one `reconstitute_field` per byte. The operations
that fix the order in which bytes are computed are actions, so that the
instructions come out in compactc's order. -/

namespace Bytes

/-- `b[i]`: byte `i` (`i` known while building), by two `div_mod_power_of_two`. -/
def index (b : Bytes n) (i : Nat) : Uint8 :=
  if i < n then
    ⟨.divmod false 8 (.divmod true (8 * (i % 31)) (b.limbs.getD (byteLimbs n - 1 - i / 31) (.const 0)))⟩
  else ⟨.invalid s!"byte {i} of a Bytes<{n}>: the index is out of range"⟩

/-- `v as Bytes<n>` as compactc builds it: each limb from its top byte down,
    one `reconstitute_field` per byte (`Bytes.ofVector` uses a `mul` and an `add`). -/
def fromVector (v : Vector Uint8 n) : Bytes n :=
  let limbs := byteLimbs n
  ⟨(List.range limbs).map fun j =>
    let base := 31 * (limbs - 1 - j)
    match (List.range (limbWidth n j)).reverse.map (fun i => (v.toList.getD (base + i) default).expr) with
    | [] => .const 0
    | top :: rest => rest.foldl (fun acc x => .zop (.reconstituteField 8) [acc, x]) top⟩

/-- `b as Vector<n, Uint<8>>`, every byte computed here, in compactc's order:
    the most significant limb first, each limb from its lowest byte. With
    `keep`, bytes nothing reads are computed all the same, as compactc
    computes them (`bindVal`, which the emitter never drops; the emitter then
    counts these bytes among the variables that may be typed). -/
def asVector (b : Bytes n) (hint : String := "t") (keep : Bool := false) : CircuitM (Vector Uint8 n) := do
  let limbs := byteLimbs n
  let mut bytes : List (Nat × Expr) := []
  for j in List.range limbs do
    let es := limbBytes (b.limbs.getD j (.const 0)) (limbWidth n j)
    for (i, e) in (List.range es.length).zip es do
      let v ← freshVar
      emit (if keep then .bindVal v hint e else .bind v hint e)
      bytes := (31 * (limbs - 1 - j) + i, .var v) :: bytes
  return Vector.ofFn fun i => ⟨(bytes.lookup i.val).getD (.const 0)⟩

/-- `Bytes[a, b, …]`: the bytes are computed here, in order, then put together. -/
def build (v : Vector Uint8 n) : CircuitM (Bytes n) := do
  let es ← v.toList.mapM fun x => val x
  return fromVector (Vector.ofFn fun (i : Fin n) => es.getD i.val default)

/-- `Bytes[...a, ...b]`: concatenation. Both are taken apart and the bytes put together again. -/
def append (a : Bytes m) (b : Bytes k) : CircuitM (Bytes (m + k)) := do
  let va ← a.asVector
  let vb ← b.asVector
  return fromVector (va ++ vb)

/-- `slice<len>(b, start)`: bytes `start … start + len - 1` (both known while building). -/
def slice (b : Bytes n) (start len : Nat) : CircuitM (Bytes len) := do
  unless start + len ≤ n do
    buildError s!"slice<{len}>(_, {start}) of a Bytes<{n}>: out of range"
  build (Vector.ofFn fun (i : Fin len) => b.index (start + i.val))

/-- `b as Field` for any length: the bytes as a number, which must be below the
    field's order (`reconstitute_field` checks it); limbs above the low two
    must be zero. -/
def asField (b : Bytes n) : CircuitM Field := do
  let limbs := byteLimbs n
  for j in List.range (limbs - 2) do
    require ⟨.eq (b.limbs.getD j (.const 0)) (.const 0)⟩ "cast from Bytes to Field: the value does not fit"
  match b.limbs.drop (limbs - 2) with
  | [] => return ⟨.const 0⟩
  | [x] => return ⟨x⟩
  | hi :: lo :: _ => return ⟨.zop (.reconstituteField 248) [hi, lo]⟩

end Bytes

/-! ## Signatures -/

/-- Compact's `JubjubSchnorrSignature`. -/
structure JubjubSchnorrSignature where
  announcement : JubjubPoint
  response : Field
  deriving Inhabited

instance : Value JubjubSchnorrSignature where
  shape := .struct "JubjubSchnorrSignature" ["announcement", "response"] [Value.shape JubjubPoint, .prim .field]
  toExprs s := [s.announcement.expr, s.response.expr]
  ofExprs xs := ⟨⟨xs.headD (.const 0)⟩, ⟨xs.getD 1 (.const 0)⟩⟩

/-- An ECDSA signature over the foreign curve `c`. -/
structure EcdsaSignature (c : ForeignCurve) where
  r : Scalar c
  s : Scalar c
  deriving Inhabited

instance {c : ForeignCurve} : Value (EcdsaSignature c) where
  shape := .struct (c.name ++ "EcdsaSignature") ["r", "s"] [Value.shape (Scalar c), Value.shape (Scalar c)]
  toExprs s := [s.r.expr, s.s.expr]
  ofExprs xs := ⟨⟨xs.headD (.const 0)⟩, ⟨xs.getD 1 (.const 0)⟩⟩

/-- Compact's `Secp256k1EcdsaSignature`. -/
abbrev Secp256k1EcdsaSignature := EcdsaSignature .secp256k1
/-- Compact's `Secp256r1EcdsaSignature`. -/
abbrev Secp256r1EcdsaSignature := EcdsaSignature .secp256r1

/-- Compact's `Ed25519Signature`. -/
structure Ed25519Signature where
  r : Curve25519Point
  s : Curve25519Scalar
  deriving Inhabited

instance : Value Ed25519Signature where
  shape := .struct "Ed25519Signature" ["r", "s"] [Value.shape Curve25519Point, Value.shape Curve25519Scalar]
  toExprs s := [s.r.expr, s.s.expr]
  ofExprs xs := ⟨⟨xs.headD (.const 0)⟩, ⟨xs.getD 1 (.const 0)⟩⟩

/-! ## The standard-library checks

compactc inlines each of these at every call, computing everything again; the
emitter shares equal expressions. So that a second use in one circuit emits
its constants again, as compactc's does, each use marks them differently
(`again`, by the number of checks the circuit has made so far). -/

/-- How many checks the circuit being built has made so far. -/
def checkCount : CircuitM Nat :=
  return ((← CircuitM.get).stmts.toList.filter fun | .assert .. => true | _ => false).length

/-- `e`, as a different expression for each `k`: the emitter computes it
    again instead of reusing an earlier copy. The value is that of `e`. -/
def again : Nat → Expr → Expr
  | 0, e => e
  | k + 1, e => .disclose (again k e)

/-- The identity of a curve, as `defaultExpr` builds it, marked as use `k`. -/
def identityExpr (k : Nat) : Curve → Expr
  | .jubjub => .zop .fromCoords [again k (.const 0), .const 1]
  | .foreign c =>
      .zop .ecMulGen [.zop (.fromBytes (.wire (.foreignField c .scalar))) [.zop .toBytes [again k (.const 0)]]]

/-- Fails unless `p` is not the identity of its curve. -/
def requireNotIdentity {c : Curve} (p : Point c) (msg : String) : CircuitM Unit := do
  require (Boolean.not ⟨.zop .testEq [p.expr, identityExpr (← checkCount) c]⟩) msg

/-- Whether `sig` is a Schnorr signature of `msg` under the Jubjub key `pk`:
    `response · G = announcement + c · pk`, `c` the transient hash of the
    announcement's and the key's coordinates and the message. Fails for the
    identity key. Compact's `jubjubSchnorrVerify<#n>`. -/
def jubjubSchnorrVerify (msg : Vector Field n) (sig : JubjubSchnorrSignature) (pk : JubjubPoint) :
    CircuitM Boolean := do
  requireNotIdentity pk "JubjubPoint identity is not a permitted jubjubSchnorrVerify verification key"
  -- The coordinates are only hashed, so `into_coordinates` is used, as compactc does.
  let annX : Field := ⟨(← sig.announcement.coords).1⟩
  let annY : Field := ⟨(← sig.announcement.coords).2⟩
  let pkX : Field := ⟨(← pk.coords).1⟩
  let pkY : Field := ⟨(← pk.coords).2⟩
  let cNative ← val (transientHash ((annX, annY, pkX, pkY), msg)) "cNative"
  let c ← val cNative.toJubjubScalar "c"
  let lhs : JubjubPoint ← val (ecMulGenerator sig.response.toJubjubScalar) "lhs"
  let rhs ← val (ecAdd sig.announcement (ecMul pk c)) "rhs"
  return cmpEq lhs rhs

/-- The 32 bytes in reverse order (the standard library's `reverseBytes32`). -/
def reverseBytes32 (b : Bytes 32) : CircuitM (Bytes 32) := do
  let v ← b.asVector "v"
  return Bytes.fromVector (Vector.ofFn fun (i : Fin 32) => v.toList.getD (31 - i.val) default)

/-- Whether `sig` is an ECDSA signature of the 32-byte digest `msgHash` (big
    endian) under the key `pk` on curve `c`: with `w = 1/s`, the x coordinate
    of `(z·w)·G + (r·w)·pk` is `r` modulo the curve's order. Fails for the
    identity key and for `s = 0`. As in Compact, `r` and `s` are not otherwise
    range-checked. -/
def ecdsaVerify {c : ForeignCurve} (name : String) (msgHash : Bytes 32) (sig : EcdsaSignature c)
    (pk : Point (.foreign c)) : CircuitM Boolean := do
  requireNotIdentity pk s!"{c.name}Point identity is not a permitted {name} verification key"
  let z : Scalar c ← val (← reverseBytes32 msgHash).toForeign "z"
  let w ← val (inv sig.s) "w"
  let u1 ← val (z * w) "u1"
  let u2 ← val (sig.r * w) "u2"
  let point : Point (.foreign c) ← val (ecAdd (ecMulGenerator u1) (ecMul pk u2)) "point"
  let x ← (← pointX point).toBytes
  return cmpEq (x.toForeign : Scalar c) sig.r

/-- Compact's `secp256k1EcdsaVerify`. -/
def secp256k1EcdsaVerify (msgHash : Bytes 32) (sig : Secp256k1EcdsaSignature) (pk : Secp256k1Point) :
    CircuitM Boolean := ecdsaVerify "secp256k1EcdsaVerify" msgHash sig pk

/-- Compact's `secp256r1EcdsaVerify`. -/
def secp256r1EcdsaVerify (msgHash : Bytes 32) (sig : Secp256r1EcdsaSignature) (pk : Secp256r1Point) :
    CircuitM Boolean := ecdsaVerify "secp256r1EcdsaVerify" msgHash sig pk

/-- A base-field element as 32 bytes, most significant first (the standard
    library's `secp256k1BaseBigEndian`). -/
def baseBigEndian {c : ForeignCurve} (b : Base c) : CircuitM (Vector Uint8 32) := do
  let v ← (← b.toBytes).asVector "vec"
  return Vector.ofFn fun (i : Fin 32) => v.toList.getD (31 - i.val) default

/-- The Ethereum address of a secp256k1 key: the last 20 bytes of the
    Keccak-256 hash of its coordinates, big endian. Fails for the identity.
    Compact's `secp256k1EthereumAddress`. -/
def secp256k1EthereumAddress (pk : Secp256k1Point) : CircuitM (Bytes 20) := do
  requireNotIdentity pk "Secp256k1Point identity is not a permitted input to secp256k1EthereumAddress"
  let x ← baseBigEndian (← secp256k1PointX pk)
  let y ← baseBigEndian (← secp256k1PointY pk)
  let hash ← keccak256 #v[x, y]
  hash.slice 12 20

/-- Whether the least significant byte `b` of a base-field element is odd:
    seven compare-and-subtract steps leave its lowest bit (the standard
    library's `curve25519BaseIsOdd`). `k` marks the constants (`again`). -/
def lowBitOf (k : Nat) (b : Expr) : CircuitM Expr := do
  let step (b : Expr) (m : Nat) : Expr :=
    .select (.lt 8 b (.const m)) b (.add b (.neg (again k (.const m))))
  let mut b := b
  for (m, hint) in [(128, "b6"), (64, "b5"), (32, "b4"), (16, "b3"), (8, "b2"), (4, "b1")] do
    let v ← freshVar
    emit (.bind v hint (step b m))
    b := .var v
  return .eq (step b 2) (.const 1)

/-- The 32-byte encoding of an Ed25519 point: its y coordinate, least
    significant byte first, with the parity of x in the top bit (the standard
    library's `ed25519Encode`). -/
def ed25519Encode (k : Nat) (p : Curve25519Point) : CircuitM (Bytes 32) := do
  let y ← (← (← curve25519PointY p).toBytes).asVector "y"
  let x ← (← (← curve25519PointX p).toBytes).asVector "t" (keep := true)
  let sign ← val (⟨.select (← lowBitOf k (x.toList.getD 0 default).expr) (.const 128) (.const 0)⟩ : Field) "sign"
  let last ← (⟨.add (y.toList.getD 31 default).expr sign.expr⟩ : Field).toUint 255
  val (Bytes.fromVector (Vector.ofFn fun (i : Fin 32) => if i.val = 31 then last else y.toList.getD i.val default))

/-- Whether `sig` is an Ed25519 signature of `msg` under the key `pk`:
    `s · G = r + k · pk`, `k` the SHA-512 hash of the encodings of `r` and
    `pk` and the message, as a scalar. Fails for a key whose x coordinate is 0
    (the identity). Compact's `ed25519Verify<#n>`; as there, without cofactor
    multiplication. -/
def ed25519Verify (msg : Bytes n) (sig : Ed25519Signature) (pk : Curve25519Point) : CircuitM Boolean := do
  let i ← checkCount
  let pkX ← (← curve25519PointX pk).toBytes
  require (cmpNe pkX (Bytes.zero 32)) "Curve25519Point identity is not a permitted ed25519Verify verification key"
  let encR ← ed25519Encode (2 * i) sig.r
  let encPk ← ed25519Encode (2 * i + 1) pk
  let k ← val (← sha512 ((encR, encPk), msg)).toCurve25519Scalar "k"
  return cmpEq (ecMulGenerator sig.s : Curve25519Point) (ecAdd sig.r (ecMul pk k))

/-! ## Byte strings, bytes and bits as typed values

ZKIR also has instructions over a byte string held as one value (`Bytes<n>`),
over single bytes and over typed booleans. compactc 0.36.1 emits none of
them: it keeps a `Bytes<n>` as field-element limbs and a `Boolean` as a field
element, as the rest of this interface does. They are reachable through three
more types of typed values, which can be circuit arguments and results,
witness values and ledger contents like every other. -/

/-- A ZKIR byte string of `n` bytes, held as one typed value. (`zkir-v3` of
    the 0.36.1 toolchain builds no keys for a `cond_select` between byte
    strings, so `select`, a value-returning `if` and a `requireSame` under a
    guard are reported for one when the circuit is checked (`Expr.selTy`):
    they are for the other typed values, and for the limbs of `toBytes`.) -/
structure ByteString (n : Nat) where
  expr : Expr
  deriving Inhabited

instance {n : Nat} : Value (ByteString n) where
  shape := .prim (.zkir (.bytes n))
  toExprs s := [s.expr]
  ofExprs xs := ⟨xs.headD (.const 0)⟩

/-- A ZKIR boolean. -/
abbrev Bit := Wire .bool
/-- A ZKIR byte. -/
abbrev Byte := Wire .byte

/-- The same value again (`copy`). -/
def Wire.copy {w : WireTy} (x : Wire w) : Wire w := ⟨.zop .copy [x.expr]⟩

/-- The bytes as one ZKIR byte string (`bytes_from_natives`). -/
def Bytes.toByteString (b : Bytes n) : ByteString n := ⟨b.packed⟩

/-- The bit of a constant. -/
def Bit.ofBool (b : Bool) : Bit := ⟨.zop (.loadConstant (.wire .bool) [if b then 1 else 0]) []⟩

/-- A `Boolean` as a ZKIR boolean (`cond_select` between the two constants). -/
def Boolean.toBit (b : Boolean) : Bit := ⟨.zop .condSelect [b.expr, (Bit.ofBool Bool.true).expr, (Bit.ofBool Bool.false).expr]⟩

/-- A ZKIR boolean as a `Boolean`: its encoding, one field element. -/
def Wire.toBoolean (b : Bit) : CircuitM Boolean := do
  return ⟨.var ((← unpackFresh .encode b.expr 1).getD 0 0)⟩

/-- A ZKIR byte as a `Uint<8>`: its encoding, one field element. -/
def Wire.toUint8 (b : Byte) : CircuitM Uint8 := do
  return ⟨.var ((← unpackFresh .encode b.expr 1).getD 0 0)⟩

/-- Conjunction of ZKIR booleans (`and`). -/
def Wire.and (a b : Bit) : Bit := ⟨.zop .boolAnd [a.expr, b.expr]⟩
/-- Disjunction (`or`). -/
def Wire.or (a b : Bit) : Bit := ⟨.zop .boolOr [a.expr, b.expr]⟩
/-- Exclusive or (`xor`). -/
def Wire.xor (a b : Bit) : Bit := ⟨.zop .boolXor [a.expr, b.expr]⟩
/-- Negation (`neg` of a ZKIR boolean). -/
def Wire.not (a : Bit) : Bit := ⟨.zop .neg [a.expr]⟩

/-- Whether a value of this type has 32 bytes for `into_bytes32`: a scalar, an
    element of a foreign field, a point of Jubjub or Curve25519 (its
    compressed form). A point of secp256k1 or secp256r1 has 33, and ZKIR has
    no bytes for a `Bool` or a `Byte` (`zkir-v3` 0.36.1 builds no keys for
    `into_bytes32` of these). -/
def _root_.Damp.Zkir.WireTy.hasBytes32 : WireTy → Bool
  | .bool | .byte | .point (.foreign .secp256k1) | .point (.foreign .secp256r1) => false
  | _ => true

/-- The 32 bytes of a scalar, of an element of a foreign field or of a point
    of Jubjub or Curve25519 (`into_bytes32`). For the other types this is a
    mistake reported when the circuit is checked (`WireTy.hasBytes32`). -/
def Wire.intoBytes32 {w : WireTy} (x : Wire w) : ByteString 32 :=
  if w.hasBytes32 then ⟨.zop .intoBytes32 [x.expr]⟩
  else ⟨.invalid s!"`into_bytes32` of a {w.zkirName}: ZKIR has no 32 bytes for a value of this type"⟩
/-- The 32 bytes of a field element, least significant first (`into_bytes32`). -/
def Field.intoBytes32 (x : Field) : ByteString 32 := ⟨.zop .intoBytes32 [x.expr]⟩

namespace ByteString

/-- The byte string as limbs (`bytes_into_natives`). -/
def toBytes (s : ByteString n) : CircuitM (Bytes n) := bytesIntoNatives s.expr n

/-- The bytes in the opposite order (`reverse`). -/
def reverse (s : ByteString n) : ByteString n := ⟨.zop .reverse [s.expr]⟩

/-- The bytes in the opposite order, by ZKIR's other instruction for it (`reverse_bytes`). -/
def reverseBytes (s : ByteString n) : ByteString n := ⟨.zop .reverseBytes [s.expr]⟩

/-- Bytes `start … start + len - 1` (`slice`; both known while building). -/
def slice (s : ByteString n) (start len : Nat) : ByteString len :=
  if 0 < len ∧ start + len ≤ n then ⟨.zop (.slice start len) [s.expr]⟩
  else ⟨.invalid s!"slice of {len} bytes at {start} of a byte string of {n}: empty or out of range"⟩

/-- Byte `i` (`nth`; `i` known while building). -/
def nth (s : ByteString n) (i : Nat) : Byte :=
  if i < n then ⟨.zop (.nth i) [s.expr]⟩
  else ⟨.invalid s!"byte {i} of a byte string of {n}: the index is out of range"⟩

/-- One byte string after the other (`concat`). -/
def append (a : ByteString m) (b : ByteString k) : ByteString (m + k) := ⟨.zop .concat [a.expr, b.expr]⟩

/-- The byte string of these bytes (`concat`). -/
def ofBytes (bs : Vector Byte n) : ByteString n := ⟨.zop .concat (bs.toList.map (·.expr))⟩

/-- The 32 bytes whose low 31 bytes are `lo` and whose top byte is `hi`
    (`bytes32_from_low_high`). -/
def ofLowHigh (lo hi : Field) : ByteString 32 := ⟨.zop .bytes32FromLowHigh [lo.expr, hi.expr]⟩

/-- The low 31 bytes and the top byte of 32 bytes, as field elements (`bytes32_into_low_high`). -/
def lowHigh (s : ByteString 32) : CircuitM (Field × Field) := do
  let vs ← unpackFresh .bytes32IntoLowHigh s.expr 2
  return (⟨.var (vs.getD 0 0)⟩, ⟨.var (vs.getD 1 0)⟩)

/-- The bytes as a number, least significant byte first, in a foreign field (`from_bytes`). -/
def toForeign {c : ForeignCurve} {k : FieldKind} (s : ByteString n) : Wire (.foreignField c k) :=
  ⟨.zop (.fromBytes (.wire (.foreignField c k))) [s.expr]⟩

/-- 32 bytes as a number in a foreign field (`from_bytes32`). -/
def toForeign32 {c : ForeignCurve} {k : FieldKind} (s : ByteString 32) : Wire (.foreignField c k) :=
  ⟨.zop (.fromBytes32 (.wire (.foreignField c k))) [s.expr]⟩

end ByteString

/-- Require `a` and `b` to be the same value: one `constrain_eq` per slot,
    whatever their types (compactc compares with `test_eq` and asserts the
    result). In a branch that is not taken nothing is required. -/
def requireSame [Value α] (a b : α) : CircuitM Unit := do
  let g ← currentGuard
  for (x, y) in (Value.typed a).zip (Value.toExprs b) do
    emit (.constrainEq (match g with | .const 1 => x.1 | g => Expr.selTy x.2 g x.1 y) y)

end Damp
