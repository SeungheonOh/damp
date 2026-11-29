import Damp

/-! The Lean counterpart of `test/oracle/secp256k1.compact`: points, scalars
and base-field elements of secp256k1 as typed values (arithmetic, the casts,
comparison and selection, witnesses, ledger cells, maps, sets, lists and
Merkle trees holding them), ECDSA verification and Ethereum addresses.

A typed value is `encode`d where the ledger takes field elements. Damp does
that where the value is handed to the ledger operation; for `keyKnown`
compactc declares the query's result first (`test/oracle/known-differences`). -/
namespace Examples.Secp256k1
open Damp

ledger
  kp : Cell Secp256k1Point
  kb : Cell Secp256k1Base
  ks : Cell Secp256k1Scalar
  pk : Cell Secp256k1Point
  ok : Cell Boolean
  addr : Cell (Bytes 20)
  b32 : Cell (Bytes 32)
  f : Cell Field
  keys : Map Secp256k1Scalar Secp256k1Point
  seen : Set Secp256k1Point
  log : LedgerList Secp256k1Base
  tree : MerkleTree 4 Secp256k1Point

witness secretPoint : Secp256k1Point

circuit kAdd (a b : Secp256k1Point) : Secp256k1Point := do
  const r := ecAdd a b
  kp.write (disclose r)
  return r

circuit kMul (a : Secp256k1Point) (s : Secp256k1Scalar) : Secp256k1Point := do
  const r := ecMul a s
  kp.write (disclose r)
  return r

circuit kMulGen (s : Secp256k1Scalar) : Secp256k1Point := do
  const r : Secp256k1Point := ecMulGenerator s
  kp.write (disclose r)
  return r

circuit kX (a : Secp256k1Point) : Secp256k1Base := do
  const r ← secp256k1PointX a
  kb.write (disclose r)
  return r

circuit kY (a : Secp256k1Point) : Secp256k1Base := do
  const r ← secp256k1PointY a
  kb.write (disclose r)
  return r

circuit scalarAdd (x y : Secp256k1Scalar) : Secp256k1Scalar := do
  const r := x + y
  ks.write (disclose r)
  return r

circuit scalarSub (x y : Secp256k1Scalar) : Secp256k1Scalar := do
  const r := x - y
  ks.write (disclose r)
  return r

circuit scalarMul (x y : Secp256k1Scalar) : Secp256k1Scalar := do
  const r := x * y
  ks.write (disclose r)
  return r

circuit baseNeg (x : Secp256k1Base) : Secp256k1Base := do
  const r := neg x
  kb.write (disclose r)
  return r

circuit baseInv (x : Secp256k1Base) : Secp256k1Base := do
  const r := inv x
  kb.write (disclose r)
  return r

circuit scalarLit : Secp256k1Scalar := do
  const r : Secp256k1Scalar := 5
  ks.write (disclose r)
  return r

circuit bytesToScalar (x : Bytes 32) : Secp256k1Scalar := do
  const r : Secp256k1Scalar := x.toForeign
  ks.write (disclose r)
  return r

circuit scalarToBytes (x : Secp256k1Scalar) : Bytes 32 := do
  const r ← x.toBytes
  b32.write (disclose r)
  return r

circuit bytesToBase (x : Bytes 32) : Secp256k1Base := do
  const r : Secp256k1Base := x.toForeign
  kb.write (disclose r)
  return r

circuit scalarToField (x : Secp256k1Scalar) : Field := do
  const r := (← x.toBytes).toField
  f.write (disclose r)
  return r

circuit fieldToScalar (x : Field) : Secp256k1Scalar := do
  const r : Secp256k1Scalar := (← x.toBytes 32).toForeign
  ks.write (disclose r)
  return r

circuit pointEq (x y : Secp256k1Point) : Boolean := do
  const r := x ==. y
  ok.write (disclose r)
  return r

circuit pointSelect (c : Boolean) (x y : Secp256k1Point) : Secp256k1Point := do
  const r := select c x y
  kp.write (disclose r)
  return r

circuit pointDefault : Secp256k1Point := do
  const r := Value.zero Secp256k1Point
  kp.write (disclose r)
  return r

circuit fromWitness : Secp256k1Point := do
  const r := disclose (← secretPoint)
  kp.write r
  return r

circuit readPoint : Secp256k1Point := kp.read

circuit condWrite (c : Boolean) (p : Secp256k1Point) : Unit := do
  if% disclose c then kp.write (disclose p)

circuit keyInsert (k : Secp256k1Scalar) (v : Secp256k1Point) : Unit :=
  keys.insert (disclose k) (disclose v)

circuit keyLookup (k : Secp256k1Scalar) : Secp256k1Point :=
  keys.lookup (disclose k)

circuit keyKnown (k : Secp256k1Scalar) : Boolean :=
  keys.member (disclose k)

circuit seenInsert (p : Secp256k1Point) : Unit :=
  seen.insert (disclose p)

circuit logPush (x : Secp256k1Base) : Unit :=
  log.pushFront (disclose x)

circuit treeInsert (p : Secp256k1Point) : Unit :=
  tree.insert (disclose p)

circuit verifyArg (msgHash : Bytes 32) (sig : Secp256k1EcdsaSignature) (key : Secp256k1Point) : Boolean := do
  const r ← secp256k1EcdsaVerify msgHash sig key
  ok.write (disclose r)
  return r

circuit verifyLedger (msgHash : Bytes 32) (sig : Secp256k1EcdsaSignature) : Unit := do
  require (← secp256k1EcdsaVerify msgHash sig (← pk.read)) "bad ecdsa signature"

circuit setKey (key : Secp256k1Point) : Unit :=
  pk.write (disclose key)

circuit ethAddress (key : Secp256k1Point) : Bytes 20 := do
  const a ← secp256k1EthereumAddress key
  addr.write (disclose a)
  return a

contract secp256k1

end Examples.Secp256k1
