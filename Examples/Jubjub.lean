import Damp

/-! The Lean counterpart of `test/oracle/jubjub.compact`: arithmetic on the
embedded curve (points and scalars as typed values in arguments, results and
the ledger) and Schnorr signature verification.

`ecNeg` and the coordinate functions emit an instruction with two outputs
where they are called, so in `jCombo` the operands of the sum are named in the
order compactc computes them. -/
namespace Examples.Jubjub
open Damp

ledger
  jp : Cell JubjubPoint
  f : Cell Field
  pk : Cell JubjubPoint
  ok : Cell Boolean

circuit jAdd (a b : JubjubPoint) : JubjubPoint := do
  const r := ecAdd a b
  jp.write (disclose r)
  return r

circuit jMul (a : JubjubPoint) (s : JubjubScalar) : JubjubPoint := do
  const r := ecMul a s
  jp.write (disclose r)
  return r

circuit jMulGen (s : JubjubScalar) : JubjubPoint := do
  const r : JubjubPoint := ecMulGenerator s
  jp.write (disclose r)
  return r

circuit jNeg (a : JubjubPoint) : JubjubPoint := do
  const r ← ecNeg a
  jp.write (disclose r)
  return r

circuit jX (a : JubjubPoint) : Field := do
  const r ← jubjubPointX a
  f.write (disclose r)
  return r

circuit jY (a : JubjubPoint) : Field := do
  const r ← jubjubPointY a
  f.write (disclose r)
  return r

circuit jConstruct (x y : Field) : JubjubPoint := do
  const r := constructJubjubPoint x y
  jp.write (disclose r)
  return r

circuit jHashToCurve (x : Bytes 32) : JubjubPoint := do
  const r := hashToCurve x
  jp.write (disclose r)
  return r

circuit jMulField (a : JubjubPoint) (s : Field) : JubjubPoint := do
  const r := ecMul a s.toJubjubScalar
  jp.write (disclose r)
  return r

circuit jCombo (a b : JubjubPoint) (s t : JubjubScalar) : JubjubPoint := do
  const l := ecMul a s
  const g : JubjubPoint := ecMulGenerator t
  let nb ← ecNeg b
  const r := ecAdd l (ecAdd g nb)
  jp.write (disclose r)
  return r

circuit scalarToField (s : JubjubScalar) : Field := do
  const r ← s.toField
  f.write (disclose r)
  return r

circuit pointEq (a b : JubjubPoint) : Boolean := do
  const r := a ==. b
  ok.write (disclose r)
  return r

circuit pointSelect (c : Boolean) (a b : JubjubPoint) : JubjubPoint := do
  const r := select c a b
  jp.write (disclose r)
  return r

circuit verifyArg (msg : Vector Field 3) (sig : JubjubSchnorrSignature) (key : JubjubPoint) : Boolean := do
  const r ← jubjubSchnorrVerify msg sig key
  ok.write (disclose r)
  return r

circuit verifyLedger (msg : Vector Field 2) (sig : JubjubSchnorrSignature) : Unit := do
  require (← jubjubSchnorrVerify msg sig (← pk.read)) "bad schnorr signature"

circuit setKey (key : JubjubPoint) : Unit :=
  pk.write (disclose key)

contract jubjub

end Examples.Jubjub
