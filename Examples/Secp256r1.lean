import Damp

/-! The Lean counterpart of `test/oracle/secp256r1.compact`: points, scalars
and base-field elements of secp256r1 (P-256) and ECDSA verification over it. -/
namespace Examples.Secp256r1
open Damp

ledger
  rp : Cell Secp256r1Point
  rb : Cell Secp256r1Base
  rs : Cell Secp256r1Scalar
  pk : Cell Secp256r1Point
  ok : Cell Boolean

circuit rAdd (a b : Secp256r1Point) : Secp256r1Point := do
  const r := ecAdd a b
  rp.write (disclose r)
  return r

circuit rMul (a : Secp256r1Point) (s : Secp256r1Scalar) : Secp256r1Point := do
  const r := ecMul a s
  rp.write (disclose r)
  return r

circuit rMulGen (s : Secp256r1Scalar) : Secp256r1Point := do
  const r : Secp256r1Point := ecMulGenerator s
  rp.write (disclose r)
  return r

circuit rX (a : Secp256r1Point) : Secp256r1Base := do
  const r ← secp256r1PointX a
  rb.write (disclose r)
  return r

circuit rY (a : Secp256r1Point) : Secp256r1Base := do
  const r ← secp256r1PointY a
  rb.write (disclose r)
  return r

circuit baseAll (x y : Secp256r1Base) : Secp256r1Base := do
  const r := inv (neg (x * y - x) + y)
  rb.write (disclose r)
  return r

circuit bytesToScalar (x : Bytes 32) : Secp256r1Scalar := do
  const r : Secp256r1Scalar := x.toForeign
  rs.write (disclose r)
  return r

circuit scalarDefault : Secp256r1Scalar := do
  const r := Value.zero Secp256r1Scalar
  rs.write (disclose r)
  return r

circuit verifyArg (msgHash : Bytes 32) (sig : Secp256r1EcdsaSignature) (key : Secp256r1Point) : Boolean := do
  const r ← secp256r1EcdsaVerify msgHash sig key
  ok.write (disclose r)
  return r

circuit verifyLedger (msgHash : Bytes 32) (sig : Secp256r1EcdsaSignature) : Unit := do
  require (← secp256r1EcdsaVerify msgHash sig (← pk.read)) "bad ecdsa signature"

circuit setKey (key : Secp256r1Point) : Unit :=
  pk.write (disclose key)

contract secp256r1

end Examples.Secp256r1
