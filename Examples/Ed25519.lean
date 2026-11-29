import Damp

/-! The Lean counterpart of `test/oracle/ed25519.compact`: points, scalars and
base-field elements of Curve25519 in its twisted Edwards form, the 64-byte cast
to a scalar, and Ed25519 signature verification. -/
namespace Examples.Ed25519
open Damp

ledger
  cp : Cell Curve25519Point
  cb : Cell Curve25519Base
  cs : Cell Curve25519Scalar
  b32 : Cell (Bytes 32)
  pk : Cell Curve25519Point
  ok : Cell Boolean

circuit cAdd (a b : Curve25519Point) : Curve25519Point := do
  const r := ecAdd a b
  cp.write (disclose r)
  return r

circuit cMul (a : Curve25519Point) (s : Curve25519Scalar) : Curve25519Point := do
  const r := ecMul a s
  cp.write (disclose r)
  return r

circuit cMulGen (s : Curve25519Scalar) : Curve25519Point := do
  const r : Curve25519Point := ecMulGenerator s
  cp.write (disclose r)
  return r

circuit cX (a : Curve25519Point) : Curve25519Base := do
  const r ← curve25519PointX a
  cb.write (disclose r)
  return r

circuit cY (a : Curve25519Point) : Curve25519Base := do
  const r ← curve25519PointY a
  cb.write (disclose r)
  return r

circuit scalarAll (x y : Curve25519Scalar) : Curve25519Scalar := do
  const r := inv (neg (x * y - x) + y)
  cs.write (disclose r)
  return r

circuit bytesToBase (x : Bytes 32) : Curve25519Base := do
  const r : Curve25519Base := x.toForeign
  cb.write (disclose r)
  return r

circuit bytes64ToScalar (x : Bytes 64) : Curve25519Scalar := do
  const r := x.toCurve25519Scalar
  cs.write (disclose r)
  return r

circuit scalarToBytes (x : Curve25519Scalar) : Bytes 32 := do
  const r ← x.toBytes
  b32.write (disclose r)
  return r

circuit pointDefault : Curve25519Point := do
  const r := Value.zero Curve25519Point
  cp.write (disclose r)
  return r

circuit verifyArg (msg : Bytes 5) (sig : Ed25519Signature) (key : Curve25519Point) : Boolean := do
  const r ← ed25519Verify msg sig key
  ok.write (disclose r)
  return r

circuit verifyLedger (msg : Bytes 32) (sig : Ed25519Signature) : Unit := do
  require (← ed25519Verify msg sig (← pk.read)) "bad ed25519 signature"

circuit setKey (key : Curve25519Point) : Unit :=
  pk.write (disclose key)

contract ed25519

end Examples.Ed25519
