import Damp

/-! Typed ZKIR, broadly: every type of typed value as a circuit argument, a
result, a witness value and ledger content; equality, selection and defaults
of a structure with typed fields; typed values under a guard; the operations
on `Bytes`.

The first part is the Lean counterpart of `test/oracle/zkir_full.compact`.
The second part (from `packBytes` on) uses ZKIR instructions that compactc
0.36.1 never emits, so it has no Compact counterpart: byte strings, bytes and
booleans as typed values (`bytes_from_natives`, `slice`, `nth`, `concat`,
`reverse`, `reverse_bytes`, `into_bytes32`, `from_bytes32`,
`bytes32_from_low_high`, `bytes32_into_low_high`, `and`, `or`, `xor`, `copy`,
`load_constant`), `constrain_eq`, `inv` of a `Field`, hashes of the encoding
of a structure with typed fields, a ledger cell holding such a structure, and
a contract call with a typed argument and result. -/
namespace Examples.ZkirFull
open Damp

struct Tagged where
  tag : Field
  p : JubjubPoint

struct Mixed where
  a : Field
  b : Boolean
  p : JubjubPoint
  k : Secp256k1Scalar

interface Other where
  getPoint (k : Secp256k1Scalar) : Secp256k1Point

ledger
  c : Counter
  tagged : Cell Tagged
  kp : Cell Secp256k1Point
  m : Map Secp256k1Scalar Curve25519Point
  s : Set JubjubPoint
  other : Cell Other
  mixed : Cell Mixed
  bs : Cell (ByteString 32)
  bit : Cell Bit
  byte : Cell Byte

witness wMixed : Mixed
witness wPoint : Secp256k1Point
witness wAbout (p : Secp256k1Point) (x : Mixed) : Field
witness wBytes : ByteString 16
witness wBit : Bit

/-! ## With a Compact counterpart -/

circuit everyType (a : JubjubPoint) (b : JubjubScalar) (d : Secp256k1Point) (e : Secp256k1Scalar)
    (f : Secp256k1Base) (g : Secp256r1Point) (h : Secp256r1Scalar) (i : Secp256r1Base) (j : Curve25519Point)
    (k : Curve25519Scalar) (l : Curve25519Base) (n : Bytes 64) :
    JubjubPoint × JubjubScalar × Secp256k1Point × Secp256k1Scalar × Secp256k1Base × Secp256r1Point ×
      Secp256r1Scalar × Secp256r1Base × Curve25519Point × Curve25519Scalar × Curve25519Base × Bytes 64 := do
  c.increment 1
  return (a, b, d, e, f, g, h, i, j, k, l, n)

circuit everyWitness : Mixed := do
  c.increment 1
  return disclose (← wMixed)

circuit witnessArgs (p : Secp256k1Point) (x : Mixed) : Field := do
  c.increment 1
  return disclose (← wAbout p x)

circuit eqMixed (x y : Mixed) : Boolean := do
  c.increment 1
  return x ==. y

circuit selMixed (b : Boolean) (x y : Mixed) : Mixed := do
  c.increment 1
  return select b x y

circuit defMixed : Mixed := do
  c.increment 1
  return Value.zero Mixed

circuit setTagged (x : Tagged) : Unit :=
  tagged.write (disclose x)

circuit getTagged : Tagged := tagged.read

circuit condWitness (b : Boolean) (p : Secp256k1Point) : Secp256k1Point := do
  c.increment 1
  if% b then (do return disclose (← wPoint)) else pure p

circuit condRead (b : Boolean) (p : Secp256k1Point) : Secp256k1Point :=
  if% disclose b then kp.read else pure p

circuit condWrite (b : Boolean) (p : Secp256k1Point) : Unit := do
  if% disclose b then kp.write (disclose p)

circuit mapInsert (k : Secp256k1Scalar) (v : Curve25519Point) : Unit :=
  m.insert (disclose k) (disclose v)

circuit mapLookup (k : Secp256k1Scalar) : Curve25519Point :=
  m.lookup (disclose k)

circuit setInsert (p : JubjubPoint) : Unit :=
  s.insert (disclose p)

circuit setMember (p : JubjubPoint) : Boolean :=
  s.member (disclose p)

circuit sliceMid (x : Bytes 8) : Bytes 4 := do
  c.increment 1
  x.slice 2 4

circuit sliceAcross (x : Bytes 64) : Bytes 32 := do
  c.increment 1
  x.slice 16 32

circuit sliceTail (x : Bytes 32) : Bytes 20 := do
  c.increment 1
  x.slice 12 20

circuit index3 (x : Bytes 8) : Uint8 := do
  c.increment 1
  return x.index 3

circuit index35 (x : Bytes 40) : Uint8 := do
  c.increment 1
  return x.index 35

circuit concat (x y : Bytes 4) : Bytes 8 := do
  c.increment 1
  x.append y

circuit concat40 (x y : Bytes 20) : Bytes 40 := do
  c.increment 1
  x.append y

circuit build (x : Bytes 4) (u : Uint8) : Bytes 3 := do
  c.increment 1
  Bytes.build #v[x.index 0, u, 7]

circuit toVec (x : Bytes 4) : Vector Uint8 4 := do
  c.increment 1
  x.asVector

circuit fromVec (x : Vector Uint8 4) : Bytes 4 := do
  c.increment 1
  return Bytes.fromVector x

circuit reverse4 (x : Bytes 4) : Bytes 4 := do
  c.increment 1
  Bytes.build #v[x.index 3, x.index 2, x.index 1, x.index 0]

circuit eqBytes (x y : Bytes 33) : Boolean := do
  c.increment 1
  return x ==. y

circuit bytesToField (x : Bytes 32) : Field := do
  c.increment 1
  return x.toField

circuit bytes64ToField (x : Bytes 64) : Field := do
  c.increment 1
  x.asField

circuit fieldToBytes (x : Field) : Bytes 32 := do
  c.increment 1
  x.toBytes 32

circuit fieldToJubjubScalar (x : Field) : JubjubScalar := do
  c.increment 1
  return x.toJubjubScalar

circuit jubjubScalarToField (x : JubjubScalar) : Field := do
  c.increment 1
  x.toField

/-! ## Instructions compactc never emits -/

circuit packBytes (x : Bytes 40) : ByteString 40 := do
  c.increment 1
  return x.toByteString

circuit unpackBytes (x : ByteString 40) : Bytes 40 := do
  c.increment 1
  x.toBytes

circuit sliceReverse (x : ByteString 8) : ByteString 4 × ByteString 4 := do
  c.increment 1
  return ((x.slice 2 4).reverse, (x.slice 0 4).reverseBytes)

circuit nthConcat (x y : ByteString 4) : ByteString 10 := do
  c.increment 1
  return (x.append y).append (ByteString.ofBytes #v[x.nth 0, y.nth 3])

circuit byteOf (x : ByteString 4) : Byte × Uint8 := do
  c.increment 1
  const b := x.nth 1
  return (b.copy, ← b.toUint8)

circuit bits (a b : Bit) (d : Boolean) : Bit × Boolean := do
  c.increment 1
  const r := ((a.and b).or (a.xor d.toBit)).not
  return (r, ← r.toBoolean)

circuit lowHigh (x : ByteString 32) : ByteString 32 × Field := do
  c.increment 1
  let (lo, hi) ← x.lowHigh
  return (ByteString.ofLowHigh lo hi, lo)

circuit scalarBytes (x : Secp256k1Scalar) (f : Field) (y : ByteString 16) :
    Secp256k1Scalar × ByteString 32 × Secp256k1Base := do
  c.increment 1
  return (x.intoBytes32.toForeign32, f.intoBytes32, y.toForeign)

circuit same (a b : Secp256k1Point) (x y : ByteString 4) (on : Boolean) : Unit := do
  c.increment 1
  requireSame x y
  if% on then requireSame a b

circuit defaults : Bit × Byte × ByteString 5 := do
  c.increment 1
  return (Value.zero Bit, Value.zero Byte, Value.zero (ByteString 5))

circuit selectTyped (d : Boolean) (a b : Bit) (x y : Byte) (u v : ByteString 4) :
    Bit × Byte × Boolean × Boolean × Boolean := do
  c.increment 1
  return (select d a b, select d x y, a ==. b, x ==. y, u ==. v)

circuit storeTyped (x : ByteString 32) (b : Bit) (y : Byte) : Unit := do
  bs.write (disclose x)
  bit.write (disclose b)
  byte.write (disclose y)

circuit loadTyped : ByteString 32 × Bit × Byte := do
  return (← bs.read, ← bit.read, ← byte.read)

circuit typedWitnesses : ByteString 16 × Bit := do
  c.increment 1
  return (disclose (← wBytes), disclose (← wBit))

circuit fieldInverse (x : Field) : Field := do
  c.increment 1
  return x.inv

circuit hashEncoded (x : Mixed) : JubjubPoint × Field := do
  c.increment 1
  const e ← encoded x
  return (hashToCurve e, transientHash e)

circuit setMixed (x : Mixed) : Unit :=
  mixed.write (disclose x)

circuit getMixed : Mixed := mixed.read

-- A typed argument and result of a contract call are committed to by their
-- encodings. (compactc hashes them unencoded, and `zkir-v3` rejects its circuit.)
circuit callPoint (k : Secp256k1Scalar) : Secp256k1Point := do
  (← other.read).getPoint (disclose k)

contract zkir_full

/-! ## Refused

What `zkir-v3` builds no keys for is reported when the circuit is checked: a
selection between byte strings (it has no `cond_select` for them), and the 32
bytes of a value that has none (a `Bit`, a `Byte`, a point of secp256k1 or
secp256r1, whose compressed form is 33 bytes). -/

#guard (circuitProblem (mkCircuit "selectBytes" ["d", "x", "y"] fun (d : Boolean) (x y : ByteString 4) =>
  (do c.increment 1; return select d x y : CircuitM (ByteString 4)))).isSome
#guard (circuitProblem (mkCircuit "sameBytesIf" ["d", "x", "y"] fun (d : Boolean) (x y : ByteString 4) =>
  (do c.increment 1; if% d then requireSame x y : CircuitM Unit))).isSome
#guard (circuitProblem (mkCircuit "bitBytes" ["b"] fun (b : Bit) =>
  (do c.increment 1; return b.intoBytes32 : CircuitM (ByteString 32)))).isSome
#guard (circuitProblem (mkCircuit "pointBytes" ["p"] fun (p : Secp256k1Point) =>
  (do c.increment 1; return p.intoBytes32 : CircuitM (ByteString 32)))).isSome
#guard (circuitProblem (mkCircuit "jubjubBytes" ["p"] fun (p : JubjubPoint) =>
  (do c.increment 1; return p.intoBytes32 : CircuitM (ByteString 32)))).isNone

end Examples.ZkirFull
