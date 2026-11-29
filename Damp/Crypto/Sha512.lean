/-
SHA-512 (FIPS 180-4), on a list of bytes.

Round constants and initial hash value are computed from their definition in
FIPS 180-4 §4.2.3 and §5.3.5 (first 64 bits of fractional parts of cube roots
of the first 80 primes and square roots of the first 8 primes).

Core Lean only; every function is total and executable.
-/
namespace Damp.Crypto.Sha512

private def iroot (k n : Nat) : (bits : Nat) → Nat → Nat
  | 0, r => r
  | b + 1, r =>
      let r' := r + 2 ^ b
      iroot k n b (if r' ^ k ≤ n then r' else r)

private def isPrime (n : Nat) : Bool :=
  2 ≤ n && (List.range n).all fun d => d < 2 || d * d > n || n % d != 0

private def primes80 : List Nat := ((List.range 410).filter isPrime).take 80

private def fracBits64 (k p : Nat) : UInt64 :=
  UInt64.ofNat (iroot k (p * 2 ^ (64 * k)) (64 + 9) 0 % 2 ^ 64)

private def K : Array UInt64 := (primes80.map (fracBits64 3)).toArray

private def H0 : Array UInt64 := (primes80.take 8 |>.map (fracBits64 2)).toArray

private def rotr (x : UInt64) (n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))

private def bsig0 (x : UInt64) : UInt64 := rotr x 28 ^^^ rotr x 34 ^^^ rotr x 39
private def bsig1 (x : UInt64) : UInt64 := rotr x 14 ^^^ rotr x 18 ^^^ rotr x 41
private def ssig0 (x : UInt64) : UInt64 := rotr x 1 ^^^ rotr x 8 ^^^ (x >>> 7)
private def ssig1 (x : UInt64) : UInt64 := rotr x 19 ^^^ rotr x 61 ^^^ (x >>> 6)
private def ch (x y z : UInt64) : UInt64 := (x &&& y) ^^^ (~~~x &&& z)
private def maj (x y z : UInt64) : UInt64 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

private def word64 (msg : Array UInt8) (off : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc i => acc ||| (msg[off + i]!.toUInt64 <<< (56 - 8 * i).toUInt64)) 0

private def schedule (msg : Array UInt8) (off : Nat) : Array UInt64 := Id.run do
  let mut w : Array UInt64 := #[]
  for t in [0:16] do
    w := w.push (word64 msg (off + 8 * t))
  for t in [16:80] do
    w := w.push (ssig1 w[t-2]! + w[t-7]! + ssig0 w[t-15]! + w[t-16]!)
  return w

private def compress (h : Array UInt64) (msg : Array UInt8) (off : Nat) : Array UInt64 := Id.run do
  let w := schedule msg off
  let mut a := h[0]!; let mut b := h[1]!; let mut c := h[2]!; let mut d := h[3]!
  let mut e := h[4]!; let mut f := h[5]!; let mut g := h[6]!; let mut hh := h[7]!
  for t in [0:80] do
    let t1 := hh + bsig1 e + ch e f g + K[t]! + w[t]!
    let t2 := bsig0 a + maj a b c
    hh := g; g := f; f := e; e := d + t1
    d := c; c := b; b := a; a := t1 + t2
  return #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]

private def pad (msg : List UInt8) : List UInt8 :=
  let len := msg.length
  let zeros := (128 + 112 - (len + 1) % 128) % 128
  let bits := 8 * len
  msg ++ [0x80] ++ List.replicate zeros 0 ++
    (List.range 16).reverse.map fun i => UInt8.ofNat (bits / 2 ^ (8 * i) % 256)

/-- SHA-512 of a byte string: 64 bytes. -/
def hash (msg : List UInt8) : List UInt8 :=
  let m := (pad msg).toArray
  let h := (List.range (m.size / 128)).foldl (fun h i => compress h m (128 * i)) H0
  h.toList.flatMap fun (x : UInt64) =>
    (List.range 8).reverse.map fun i => ((x >>> (8 * i).toUInt64) &&& 0xff).toUInt8

/-- SHA-512 on bytes given as naturals (each taken mod 256). -/
def hashNat (msg : List Nat) : List Nat :=
  (hash (msg.map UInt8.ofNat)).map (·.toNat)

end Damp.Crypto.Sha512
