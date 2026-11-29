import Damp

/-! The Lean counterpart of `test/oracle/crypto_hashes.compact`: Keccak-256
and SHA-512 next to the persistent and transient hashes, of byte strings,
field elements, vectors and a structure with typed fields.

A byte hash `encode`s the typed parts of what it hashes, as compactc does.
`persistentHash` takes field elements only: compactc hands it the typed fields
of `Msg` unencoded, which ZKIR accepts for this instruction and no other
(`transientHash` of the same structure is rejected by `zkir-v3`); here the
structure is hashed as `(← encoded x)`, which emits the same instructions. -/
namespace Examples.CryptoHashes
open Damp

struct Msg where
  a : Field
  b : Boolean
  n : Uint64
  d : Bytes 40
  k : Secp256k1Scalar
  p : JubjubPoint

ledger
  h32 : Cell (Bytes 32)
  h64 : Cell (Bytes 64)
  hf : Cell Field

circuit keccakBytes32 (x : Bytes 32) : Bytes 32 := do
  const r ← keccak256 x
  h32.write (disclose r)
  return r

circuit keccakBytes5 (x : Bytes 5) : Bytes 32 := do
  const r ← keccak256 x
  h32.write (disclose r)
  return r

circuit keccakBytes100 (x : Bytes 100) : Bytes 32 := do
  const r ← keccak256 x
  h32.write (disclose r)
  return r

circuit keccakField (x : Field) : Bytes 32 := do
  const r ← keccak256 x
  h32.write (disclose r)
  return r

circuit keccakVecU8 (x : Vector Uint8 4) : Bytes 32 := do
  const r ← keccak256 x
  h32.write (disclose r)
  return r

circuit keccakStruct (x : Msg) : Bytes 32 := do
  const r ← keccak256 x
  h32.write (disclose r)
  return r

circuit keccakTwice (x : Bytes 32) : Bytes 32 := do
  const r ← keccak256 (← keccak256 x)
  h32.write (disclose r)
  return r

circuit sha512Bytes32 (x : Bytes 32) : Bytes 64 := do
  const r ← sha512 x
  h64.write (disclose r)
  return r

circuit sha512Bytes5 (x : Bytes 5) : Bytes 64 := do
  const r ← sha512 x
  h64.write (disclose r)
  return r

circuit sha512Struct (x : Msg) : Bytes 64 := do
  const r ← sha512 x
  h64.write (disclose r)
  return r

circuit sha512ToScalar (x : Bytes 32) : Curve25519Scalar := do
  const r ← sha512 x
  h64.write (disclose r)
  return r.toCurve25519Scalar

circuit persistentBytes32 (x : Bytes 32) : Bytes 32 := do
  const r := persistentHash x
  h32.write (disclose r)
  return r

circuit persistentStruct (x : Msg) : Bytes 32 := do
  const r := persistentHash (← encoded x)
  h32.write (disclose r)
  return r

circuit transientBytes32 (x : Bytes 32) : Field := do
  const r := transientHash x
  hf.write (disclose r)
  return r

circuit commitPersistent (x o : Bytes 32) : Bytes 32 := do
  const r := persistentCommit x o
  h32.write (disclose r)
  return r

circuit commitTransient (x : Bytes 32) (o : Field) : Field := do
  const r := transientCommit x o
  hf.write (disclose r)
  return r

circuit degrade (x : Bytes 32) : Field := do
  const r := degradeToTransient x
  hf.write (disclose r)
  return r

circuit upgrade (x : Field) : Bytes 32 := do
  const r := upgradeFromTransient x
  h32.write (disclose r)
  return r

contract crypto_hashes

end Examples.CryptoHashes
