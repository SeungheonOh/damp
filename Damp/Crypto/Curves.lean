/-
Concrete elliptic-curve and foreign-field implementations for `Damp.Crypto.prims`.

Covers:
- Modular arithmetic (`ModP`, Tonelli-Shanks square root, Fermat inverse)
- Short Weierstrass curves (`Secp256k1`, `Secp256r1`)
- Twisted Edwards curves (`Jubjub`, `Curve25519`)
- Midnight's `hashToCurve` (variable-length Poseidon sponge + SVDW map +
  Weierstrass → Montgomery → Edwards + cofactor ×8)
- ZKIR v3.2 `encode`, `decode`, `toBytes`, `fromBytes` (including the `-1 mod p`
  foreign-field encoding and the compressed form of points)

A point of Jubjub or Curve25519 is a point of the prime-order subgroup: the
evaluator's point types are the subgroups, so wherever a point is made from
field elements or bytes (`decodeValue`, `fromCoords`, `fromBytesVal`) one that
is on the curve but outside the subgroup is refused.

Core Lean only; every function is total and executable.
-/
import Damp.Zkir.Semantics
import Damp.Crypto.Poseidon

namespace Damp.Crypto.Curves
open Damp Damp.Zkir

/-! ## Prime-field parameters -/

def jubjubScalarModulus : Nat :=
  0x0e7db4ea6533afa906673b0101343b00a6682093ccc81082d0970e5ed6f72cb7

def modulus : WireTy → Nat
  | .native => Fr.modulus
  | .jubjubScalar => jubjubScalarModulus
  | .foreignField .secp256k1 .base =>
      0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f
  | .foreignField .secp256k1 .scalar =>
      0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
  | .foreignField .secp256r1 .base =>
      0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
  | .foreignField .secp256r1 .scalar =>
      0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551
  | .foreignField .curve25519 .base =>
      0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed
  | .foreignField .curve25519 .scalar =>
      0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed
  | .bool | .byte | .point _ => 0

/-! ## Modular arithmetic -/

private def madd (p a b : Nat) : Nat := (a + b) % p
private def msub (p a b : Nat) : Nat := (a % p + p - b % p) % p
private def mneg (p a : Nat) : Nat := let r := a % p; if r == 0 then 0 else p - r
private def mmul (p a b : Nat) : Nat := (a * b) % p
private def mpow (p base exp : Nat) : Nat := natModPow base exp p

private def minv (p a : Nat) : Option Nat :=
  if a % p == 0 then none else some (mpow p a (p - 2))

private def factorTwo (n : Nat) : Nat × Nat :=
  let rec go (q s : Nat) : Nat × Nat :=
    if h : q > 0 ∧ q % 2 = 0 then go (q / 2) (s + 1) else (q, s)
  go n 0

private def findNonResidue (p : Nat) : Nat :=
  let exp := (p - 1) / 2
  let rec go (z fuel : Nat) : Nat :=
    match fuel with
    | 0 => z
    | fuel + 1 => if mpow p z exp == p - 1 then z else go (z + 1) fuel
  go 2 100

private def msqrt (p a : Nat) : Option Nat :=
  let n := a % p
  if n == 0 then some 0
  else if mpow p n ((p - 1) / 2) != 1 then none
  else if p % 4 == 3 then some (mpow p n ((p + 1) / 4))
  else
    let (q, s) := factorTwo (p - 1)
    let z := findNonResidue p
    let rec findI (t : Nat) (i limit : Nat) : Nat :=
      if hlim : i ≥ limit then i
      else if t == 1 then i
      else findI (mmul p t t) (i + 1) limit
    termination_by limit - i
    let rec loop (m c t r fuel : Nat) : Nat :=
      match fuel with
      | 0 => r
      | fuel + 1 =>
          if t == 1 then r
          else
            let i := findI t 0 m
            if i == 0 then r
            else
              let b := mpow p c (2 ^ (m - i - 1))
              let b2 := mmul p b b
              loop i b2 (mmul p t b2) (mmul p r b) fuel
    some (loop s (mpow p z q) (mpow p n q) (mpow p n ((q + 1) / 2)) s)

/-! ## Curve parameters -/

private structure SwParams where
  p : Nat
  a : Nat
  b : Nat
  gx : Nat
  gy : Nat

private def swParams : ForeignCurve → Option SwParams
  | .secp256k1 => some {
      p := modulus (.foreignField .secp256k1 .base)
      a := 0
      b := 7
      gx := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
      gy := 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8
    }
  | .secp256r1 =>
      let p := modulus (.foreignField .secp256r1 .base)
      some {
        p := p
        a := p - 3
        b := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
        gx := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
        gy := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5
      }
  | .curve25519 => none

private structure EdParams where
  p : Nat
  d : Nat
  gx : Nat
  gy : Nat
  /-- Order of the prime-order subgroup. -/
  r : Nat

private def jubjubParams : EdParams := {
  p := Fr.modulus
  d := 0x2a9318e74bfa2b48f5fd9207e6bd7fd4292d7f6d37579d2601065fd6d6343eb1
  gx := 28336281903124990867587793011069573392383982287722241916350956173377953689573
  gy := 39385640392217313770878525135509063452020585410343666726093009378539878503883
  r := jubjubScalarModulus
}

private def curve25519Params : EdParams := {
  p := modulus (.foreignField .curve25519 .base)
  d := 37095705934669439343138083508754565189542113879843219016388785533085940283555
  gx := 15112221349535400772501151409588531511454012693041857206046113283949847762202
  gy := 46316835694926478169428394003475163141307993866256225615783033603165251855960
  r := modulus (.foreignField .curve25519 .scalar)
}

private def edParams : Curve → Option EdParams
  | .jubjub => some jubjubParams
  | .foreign .curve25519 => some curve25519Params
  | _ => none

/-! ## Short Weierstrass group operations -/

private def swOnCurve (pm : SwParams) (x y : Nat) (id : Bool) : Bool :=
  if id then x == 0 && y == 0
  else
    x < pm.p && y < pm.p &&
      mmul pm.p y y == madd pm.p (madd pm.p (mpow pm.p x 3) (mmul pm.p pm.a x)) pm.b

private def swAdd (pm : SwParams) (p1 p2 : Nat × Nat × Bool) : Option (Nat × Nat × Bool) :=
  let (x1, y1, id1) := p1
  let (x2, y2, id2) := p2
  if id1 then some p2
  else if id2 then some p1
  else if x1 == x2 then
    if y1 != y2 || y1 == 0 then some (0, 0, true)
    else do
      let num := madd pm.p (mmul pm.p 3 (mmul pm.p x1 x1)) pm.a
      let den ← minv pm.p (mmul pm.p 2 y1)
      let lam := mmul pm.p num den
      let x3 := msub pm.p (msub pm.p (mmul pm.p lam lam) x1) x2
      let y3 := msub pm.p (mmul pm.p lam (msub pm.p x1 x3)) y1
      some (x3, y3, false)
  else do
    let num := msub pm.p y2 y1
    let den ← minv pm.p (msub pm.p x2 x1)
    let lam := mmul pm.p num den
    let x3 := msub pm.p (msub pm.p (mmul pm.p lam lam) x1) x2
    let y3 := msub pm.p (mmul pm.p lam (msub pm.p x1 x3)) y1
    some (x3, y3, false)

private def swMul (pm : SwParams) (pt : Nat × Nat × Bool) (s : Nat) : Option (Nat × Nat × Bool) :=
  let rec go (k : Nat) (base acc : Nat × Nat × Bool) : Option (Nat × Nat × Bool) :=
    if h : k = 0 then some acc
    else do
      let acc' ← if k % 2 = 1 then swAdd pm acc base else pure acc
      let base' ← swAdd pm base base
      go (k / 2) base' acc'
  go s pt (0, 0, true)

/-! ## Twisted Edwards group operations (`a = -1`) -/

private def edOnCurve (pm : EdParams) (x y : Nat) : Bool :=
  x < pm.p && y < pm.p &&
    let x2 := mmul pm.p x x
    let y2 := mmul pm.p y y
    msub pm.p y2 x2 == madd pm.p 1 (mmul pm.p pm.d (mmul pm.p x2 y2))

private def edAdd (pm : EdParams) (p1 p2 : Nat × Nat) : Option (Nat × Nat) :=
  let (x1, y1) := p1
  let (x2, y2) := p2
  let x1y2 := mmul pm.p x1 y2
  let y1x2 := mmul pm.p y1 x2
  let y1y2 := mmul pm.p y1 y2
  let x1x2 := mmul pm.p x1 x2
  let t := mmul pm.p pm.d (mmul pm.p x1x2 y1y2)
  do
    let dx ← minv pm.p (madd pm.p 1 t)
    let dy ← minv pm.p (msub pm.p 1 t)
    some (mmul pm.p (madd pm.p x1y2 y1x2) dx, mmul pm.p (madd pm.p y1y2 x1x2) dy)

private def edMul (pm : EdParams) (pt : Nat × Nat) (s : Nat) : Option (Nat × Nat) :=
  let rec go (k : Nat) (base acc : Nat × Nat) : Option (Nat × Nat) :=
    if h : k = 0 then some acc
    else do
      let acc' ← if k % 2 = 1 then edAdd pm acc base else pure acc
      let base' ← edAdd pm base base
      go (k / 2) base' acc'
  go s pt (0, 1)

/-- A point of the prime-order subgroup: on the curve, and sent to the identity
    by the subgroup's order. -/
private def edInSubgroup (pm : EdParams) (x y : Nat) : Bool :=
  edOnCurve pm x y && edMul pm (x, y) pm.r == some (0, 1)

/-! ## Unified curve dispatch -/

def ecAdd : Curve → Value → Value → Option Value
  | .jubjub, .point .jubjub x1 y1 _, .point .jubjub x2 y2 _ =>
      (edAdd jubjubParams (x1, y1) (x2, y2)).map fun (x, y) => .point .jubjub x y false
  | .foreign .curve25519, .point (.foreign .curve25519) x1 y1 _,
      .point (.foreign .curve25519) x2 y2 _ =>
      (edAdd curve25519Params (x1, y1) (x2, y2)).map fun (x, y) =>
        .point (.foreign .curve25519) x y false
  | .foreign fc, .point (.foreign fc1) x1 y1 id1, .point (.foreign fc2) x2 y2 id2 =>
      if fc == fc1 && fc == fc2 then do
        let pm ← swParams fc
        let (x, y, id) ← swAdd pm (x1, y1, id1) (x2, y2, id2)
        pure (.point (.foreign fc) x y id)
      else none
  | _, _, _ => none

def ecNeg : Curve → Value → Option Value
  | .jubjub, .point .jubjub x y _ =>
      some (.point .jubjub (mneg Fr.modulus x) y false)
  | .foreign .curve25519, .point (.foreign .curve25519) x y _ =>
      some (.point (.foreign .curve25519) (mneg curve25519Params.p x) y false)
  | .foreign fc, .point (.foreign fc1) x y id =>
      if fc == fc1 then do
        let pm ← swParams fc
        if id then pure (.point (.foreign fc) 0 0 true)
        else pure (.point (.foreign fc) x (mneg pm.p y) false)
      else none
  | _, _ => none

private def scalarVal? (c : Curve) : Value → Option Nat
  | .ffield w s => if w == c.scalarOf then some s else none
  | _ => none

def ecMul (c : Curve) (pt sc : Value) : Option Value := do
  let s ← scalarVal? c sc
  match c, pt with
  | .jubjub, .point .jubjub x y _ =>
      (edMul jubjubParams (x, y) s).map fun (rx, ry) => .point .jubjub rx ry false
  | .foreign .curve25519, .point (.foreign .curve25519) x y _ =>
      (edMul curve25519Params (x, y) s).map fun (rx, ry) =>
        .point (.foreign .curve25519) rx ry false
  | .foreign fc, .point (.foreign fc1) x y id =>
      if fc == fc1 then do
        let pm ← swParams fc
        let (rx, ry, rid) ← swMul pm (x, y, id) s
        pure (.point (.foreign fc) rx ry rid)
      else none
  | _, _ => none

def ecMulGen (c : Curve) (sc : Value) : Option Value := do
  let s ← scalarVal? c sc
  match c with
  | .jubjub =>
      (edMul jubjubParams (jubjubParams.gx, jubjubParams.gy) s).map fun (rx, ry) =>
        .point .jubjub rx ry false
  | .foreign .curve25519 =>
      (edMul curve25519Params (curve25519Params.gx, curve25519Params.gy) s).map fun (rx, ry) =>
        .point (.foreign .curve25519) rx ry false
  | .foreign fc => do
      let pm ← swParams fc
      let (rx, ry, rid) ← swMul pm (pm.gx, pm.gy, false) s
      pure (.point (.foreign fc) rx ry rid)

def fromCoords (c : Curve) (vx vy : Value) : Option Value :=
  match c, vx, vy with
  | .jubjub, .native x, .native y =>
      if edInSubgroup jubjubParams x.val y.val then some (.point .jubjub x.val y.val false) else none
  | .foreign .curve25519, .ffield (.foreignField .curve25519 .base) x,
      .ffield (.foreignField .curve25519 .base) y =>
      if edInSubgroup curve25519Params x y then some (.point (.foreign .curve25519) x y false) else none
  | .foreign fc, .ffield (.foreignField fc1 .base) x,
      .ffield (.foreignField fc2 .base) y =>
      if fc == fc1 && fc == fc2 then
        match swParams fc with
        | some pm => if swOnCurve pm x y false then some (.point (.foreign fc) x y false) else none
        | none => none
      else none
  | _, _, _ => none

def intoCoords : Value → Option (Value × Value)
  | .point .jubjub x y _ => some (.native (Fr.ofNat x), .native (Fr.ofNat y))
  | .point (.foreign .curve25519) x y _ =>
      some (.ffield (.foreignField .curve25519 .base) x, .ffield (.foreignField .curve25519 .base) y)
  | .point (.foreign fc) x y id =>
      if id then none
      else some (.ffield (.foreignField fc .base) x, .ffield (.foreignField fc .base) y)
  | _ => none

/-! ## Non-native field arithmetic -/

private def isNonNativeField : WireTy → Bool
  | .jubjubScalar | .foreignField _ _ => true
  | _ => false

def ffAdd (w : WireTy) (a b : Nat) : Option Nat :=
  if isNonNativeField w then some (madd (modulus w) a b) else none

def ffMul (w : WireTy) (a b : Nat) : Option Nat :=
  if isNonNativeField w then some (mmul (modulus w) a b) else none

def ffNeg (w : WireTy) (a : Nat) : Option Nat :=
  if isNonNativeField w then some (mneg (modulus w) a) else none

def ffInv (w : WireTy) (a : Nat) : Option Nat :=
  if isNonNativeField w then minv (modulus w) a else none

def jubjubScalarFromNative (x : Fr) : Nat := x.val % jubjubScalarModulus

/-! ## Encoding, decoding, and byte conversion -/

private def foreignShift : ForeignCurve → FieldKind → Nat
  | .curve25519, .scalar => 204
  | _, _ => 192

private def encodeForeign (c : ForeignCurve) (k : FieldKind) (v : Nat) : List Fr :=
  let p := modulus (.foreignField c k)
  let sh := foreignShift c k
  let vr := v % p
  let v' := if vr == 0 then p - 1 else vr - 1
  [Fr.ofNat (v' % 2 ^ sh), Fr.ofNat (v' / 2 ^ sh)]

private def decodeForeign (c : ForeignCurve) (k : FieldKind) (lo hi : Fr) : Option Nat :=
  let p := modulus (.foreignField c k)
  let sh := foreignShift c k
  if lo.val < 2 ^ sh then
    let v' := hi.val * 2 ^ sh + lo.val
    if v' < p then some (if v' == p - 1 then 0 else v' + 1)
    else none
  else none

def encodeValue : Value → Option (List Fr)
  | .native x => some [x]
  | .ffield .jubjubScalar v => some [Fr.ofNat v]
  | .ffield (.foreignField c k) v => some (encodeForeign c k v)
  | .point .jubjub x y _ => some [Fr.ofNat x, Fr.ofNat y]
  | .point (.foreign .curve25519) x y _ =>
      some (encodeForeign .curve25519 .base x ++ encodeForeign .curve25519 .base y)
  | .point (.foreign c) x y id =>
      let (x', y') := if id then (0, 0) else (x, y)
      some (encodeForeign c .base x' ++ encodeForeign c .base y' ++ [Fr.ofBool id])
  | _ => none

def decodeValue : WireTy → List Fr → Option Value
  | .native, [x] => some (.native x)
  | .jubjubScalar, [x] =>
      if x.val < jubjubScalarModulus then some (.ffield .jubjubScalar x.val) else none
  | .foreignField c k, [lo, hi] =>
      (decodeForeign c k lo hi).map (.ffield (.foreignField c k))
  | .point .jubjub, [fx, fy] =>
      if edInSubgroup jubjubParams fx.val fy.val then
        some (.point .jubjub fx.val fy.val false)
      else none
  | .point (.foreign .curve25519), [xlo, xhi, ylo, yhi] => do
      let x ← decodeForeign .curve25519 .base xlo xhi
      let y ← decodeForeign .curve25519 .base ylo yhi
      if edInSubgroup curve25519Params x y then
        some (.point (.foreign .curve25519) x y false)
      else none
  | .point (.foreign c), [xlo, xhi, ylo, yhi, fid] => do
      let x ← decodeForeign c .base xlo xhi
      let y ← decodeForeign c .base ylo yhi
      if fid = 1 then
        if x == 0 && y == 0 then some (.point (.foreign c) 0 0 true) else none
      else if fid = 0 then do
        let pm ← swParams c
        if swOnCurve pm x y false then some (.point (.foreign c) x y false) else none
      else none
  | _, _ => none

private def leBytes32 (n : Nat) : List Nat :=
  (List.range 32).map fun i => n / 256 ^ i % 256

private def leVal (bs : List Nat) : Nat :=
  bs.foldr (fun b acc => acc * 256 + b) 0

/-- `to_bytes`. A field element is its 32 little-endian bytes. A point is in
    compressed form: on Jubjub and Curve25519 the 32 little-endian bytes of `y`
    with the parity of `x` in the top bit; on Secp256k1 and Secp256r1 the 33
    bytes of SEC1 (`02` or `03` by the parity of `y`, then `x` big-endian), the
    identity being 33 zero bytes. -/
def toBytesVal : Value → Option (List Nat)
  | .native x => some (leBytes32 x.val)
  | .ffield _ v => some (leBytes32 v)
  | .point .jubjub x y _ | .point (.foreign .curve25519) x y _ =>
      some (leBytes32 (y + x % 2 * 2 ^ 255))
  | .point (.foreign _) x y id =>
      if id then some (List.replicate 33 0) else some ((2 + y % 2) :: (leBytes32 x).reverse)
  | _ => none

/-- The point of a twisted Edwards curve with `y` and the parity of `x` as 32
    bytes give them, if there is one. -/
private def edDecompress (pm : EdParams) (c : Curve) (bs : List Nat) : Option Value := do
  let n := leVal bs
  let y := n % 2 ^ 255
  let y2 := mmul pm.p y y
  let den ← minv pm.p (madd pm.p 1 (mmul pm.p pm.d y2))
  let x ← msqrt pm.p (mmul pm.p (msub pm.p y2 1) den)
  let x := if x % 2 == n / 2 ^ 255 % 2 then x else mneg pm.p x
  if edInSubgroup pm x y then some (.point c x y false) else none

/-- The point of a short Weierstrass curve with `x` and the parity of `y` as 33
    bytes give them, if there is one; the identity for 33 zero bytes. -/
private def swDecompress (pm : SwParams) (fc : ForeignCurve) (bs : List Nat) : Option Value :=
  if bs == List.replicate 33 0 then some (.point (.foreign fc) 0 0 true)
  else do
    let x := leVal bs.tail.reverse
    let y ← msqrt pm.p (madd pm.p (madd pm.p (mpow pm.p x 3) (mmul pm.p pm.a x)) pm.b)
    let y := if y % 2 == bs.headD 0 % 2 then y else mneg pm.p y
    if swOnCurve pm x y false then some (.point (.foreign fc) x y false) else none

/-- `from_bytes`. For a field type the bytes, of any length, are a
    little-endian number, reduced. For a point type they must be exactly the
    compressed form (`toBytesVal`) of a point of the type, which is the result:
    the candidate is found by a square root and kept only if it encodes back to
    the same bytes, so a coordinate that is not reduced, a wrong length or tag,
    and the sign bit on a point with `x = 0` are all refused. -/
def fromBytesVal (w : WireTy) (bs : List Nat) : Option Value :=
  let n := leVal bs
  match w with
  | .native => some (.native (Fr.ofNat n))
  | .jubjubScalar | .foreignField _ _ => some (.ffield w (n % modulus w))
  | .point c =>
      let cand := match c with
        | .jubjub => edDecompress jubjubParams c bs
        | .foreign .curve25519 => edDecompress curve25519Params c bs
        | .foreign fc => (swParams fc).bind fun pm => swDecompress pm fc bs
      cand.filter fun v => toBytesVal v == some bs
  | .bool | .byte => none

/-! ## Midnight's `hashToCurve` (Poseidon sponge + SVDW map + cofactor ×8) -/

private def spongeHash2 (xs : List Fr) : Fr × Fr :=
  let init : Poseidon.State := ⟨0, 0, Fr.ofNat (2 ^ 64)⟩
  let padded := xs ++ [Fr.ofNat xs.length]
  let rec absorbChunks (st : Poseidon.State) : List Fr → Poseidon.State
    | [] => st
    | [a] => Poseidon.permute ⟨st.c0 + a, st.c1, st.c2⟩
    | a :: b :: rest => absorbChunks (Poseidon.permute ⟨st.c0 + a, st.c1 + b, st.c2⟩) rest
  let final := absorbChunks init padded
  (final.c0, final.c1)

private def svdwZ : Nat :=
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffffff

private def svdwA : Nat :=
  0x739e8acf6e7266e8976220a0378a232820535e745e639334c50d34dcd4c20942

private def svdwB : Nat :=
  0x6ae5ca3c3f667667f4c60001b55614b0bbf51483ff8366ac7120c33b4c6628e1

private def montJ : Nat := 0xa002

private def montK : Nat :=
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffff5ffd

private def svdwMapToJubjub (u : Fr) : Nat × Nat :=
  let p := Fr.modulus
  let inv0 (x : Nat) : Nat := (minv p x).getD 0
  let twoInv := (p + 1) / 2
  let g (x : Nat) : Nat := madd p (mmul p (madd p (mmul p x x) svdwA) x) svdwB
  let c1 := g svdwZ
  let c2 := mmul p (mneg p svdwZ) twoInv
  let den := madd p (mmul p 3 (mmul p svdwZ svdwZ)) (mmul p 4 svdwA)
  let c3 :=
    let r := (msqrt p (mmul p (mneg p c1) den)).getD 0
    if r % 2 == 0 then r else mneg p r
  let c4 := mmul p (mmul p (mneg p 4) c1) (inv0 den)
  -- SVDW map to Weierstrass
  let u0 := u.val
  let tv1 := mmul p (mmul p u0 u0) c1
  let tv2 := madd p 1 tv1
  let tv1' := msub p 1 tv1
  let tv3 := inv0 (mmul p tv1' tv2)
  let tv4 := mmul p (mmul p (mmul p u0 tv1') tv3) c3
  let x1 := msub p c2 tv4
  let gx1 := g x1
  let e1 := mpow p gx1 ((p - 1) / 2) != p - 1
  let x2 := madd p c2 tv4
  let gx2 := g x2
  let e2 := (mpow p gx2 ((p - 1) / 2) != p - 1) && !e1
  let x3 :=
    let t := mmul p (mmul p tv2 tv2) tv3
    madd p (mmul p (mmul p t t) c4) svdwZ
  let wx := if e1 then x1 else if e2 then x2 else x3
  let wy0 := (msqrt p (g wx)).getD 0
  let wy := if (u0 % 2) == (wy0 % 2) then wy0 else mneg p wy0
  -- Weierstrass -> Montgomery
  let mx := msub p (mmul p wx montK) (mmul p montJ (inv0 3))
  let my := mmul p wy montK
  -- Montgomery -> Twisted Edwards
  let mtv1 := madd p mx 1
  let mtv2 := inv0 (mmul p mtv1 my)
  let ex := mmul p (mmul p mtv2 mtv1) mx
  let ey0 := mmul p (mmul p mtv2 my) (msub p mx 1)
  let ey := if mtv2 == 0 then 1 else ey0
  -- Clear cofactor (multiply by 8 = 3 doublings)
  let dbl (pt : Nat × Nat) : Nat × Nat := (edAdd jubjubParams pt pt).getD (0, 1)
  dbl (dbl (dbl (ex, ey)))

def hashToCurve (xs : List Fr) : Value :=
  let (x1, x2) := spongeHash2 xs
  let p1 := svdwMapToJubjub x1
  let p2 := svdwMapToJubjub x2
  let (rx, ry) := (edAdd jubjubParams p1 p2).getD (0, 1)
  .point .jubjub rx ry false

end Damp.Crypto.Curves
