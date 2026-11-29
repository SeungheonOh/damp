/-
Keccak-256 (Ethereum / FIPS 202 pre-standard 0x01 padding), on a list of bytes.

Core Lean only; every function is total and executable.
-/
namespace Damp.Crypto.Keccak256

private def rotl64 (x : UInt64) (n : Nat) : UInt64 :=
  let r := (n % 64).toUInt64
  if r == 0 then x else (x <<< r) ||| (x >>> (64 - r))

private def rc : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008
]

private def rotOffsets : Array Nat := #[
  0,  1,  62, 28, 27,
  36, 44, 6,  55, 20,
  3,  10, 43, 25, 39,
  41, 45, 15, 21, 8,
  18, 2,  61, 56, 14
]

private def piLane : Array Nat := #[
  0,  6,  12, 18, 24,
  3,  9,  10, 16, 22,
  1,  7,  13, 19, 20,
  4,  5,  11, 17, 23,
  2,  8,  14, 15, 21
]

private def keccakF (st : Array UInt64) : Array UInt64 := Id.run do
  let mut a := st
  for round in [0:24] do
    -- θ step
    let mut c : Array UInt64 := Array.replicate 5 0
    for x in [0:5] do
      c := c.set! x (a[x]! ^^^ a[x + 5]! ^^^ a[x + 10]! ^^^ a[x + 15]! ^^^ a[x + 20]!)
    let mut d : Array UInt64 := Array.replicate 5 0
    for x in [0:5] do
      d := d.set! x (c[(x + 4) % 5]! ^^^ rotl64 c[(x + 1) % 5]! 1)
    for y in [0:5] do
      for x in [0:5] do
        let idx := x + 5 * y
        a := a.set! idx (a[idx]! ^^^ d[x]!)
    -- ρ and π steps
    let mut b : Array UInt64 := Array.replicate 25 0
    for i in [0:25] do
      b := b.set! i (rotl64 a[piLane[i]!]! rotOffsets[piLane[i]!]!)
    -- χ step
    for y in [0:5] do
      let off := 5 * y
      for x in [0:5] do
        let v := b[off + x]! ^^^ ((~~~b[off + (x + 1) % 5]!) &&& b[off + (x + 2) % 5]!)
        a := a.set! (off + x) v
    -- ι step
    a := a.set! 0 (a[0]! ^^^ rc[round]!)
  return a

private def leUInt64 (msg : Array UInt8) (off : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc i => acc ||| (msg[off + i]!.toUInt64 <<< (8 * i).toUInt64)) 0

private def pad (msg : List UInt8) : Array UInt8 := Id.run do
  let rate := 136
  let rem := msg.length % rate
  let padLen := rate - rem
  let mut out := msg.toArray
  if padLen == 1 then
    out := out.push 0x81
  else
    out := out.push 0x01
    for _ in [0 : padLen - 2] do
      out := out.push 0x00
    out := out.push 0x80
  return out

/-- Keccak-256 of a byte string: 32 bytes. -/
def hash (msg : List UInt8) : List UInt8 := Id.run do
  let padded := pad msg
  let rateWords := 17 -- 136 bytes / 8
  let mut st : Array UInt64 := Array.replicate 25 0
  for block in [0 : padded.size / 136] do
    let base := block * 136
    for i in [0 : rateWords] do
      st := st.set! i (st[i]! ^^^ leUInt64 padded (base + 8 * i))
    st := keccakF st
  let mut out : List UInt8 := []
  for i in [0:4] do
    let w := st[i]!
    for j in [0:8] do
      out := out ++ [((w >>> (8 * j).toUInt64) &&& 0xff).toUInt8]
  return out

/-- Keccak-256 on bytes given as naturals (each taken mod 256). -/
def hashNat (msg : List Nat) : List Nat :=
  (hash (msg.map UInt8.ofNat)).map (·.toNat)

end Damp.Crypto.Keccak256
