/-
What a ZKIR circuit means: Midnight's reference evaluator, in Lean.

This follows `IrSource::preprocess` in midnight-zkir 3.2.1 (`zkir/src/ir_vm.rs`)
and §6 of the ZKIR v3 specification, for the instructions Damp emits. It is the
function the proof server runs to decide whether a call satisfies a circuit and
to compute the public inputs; upstream proves it agrees with the constraint
system. Everything Damp claims about circuits is stated against this file.

It is partial exactly where the Rust is: an instruction whose premise fails
yields `none`, meaning "this preimage does not satisfy this circuit".

The hashes and the curve and foreign-field arithmetic are parameters (`Prims`);
`Damp/Crypto/Prims.lean` gives the concrete ones. `executor/test/typed-ops.mjs`
runs every instruction on values of every type through the real evaluator and
compares.
-/
import Damp.Zkir.Basic

namespace Damp.Zkir

/-- Number of bits in a field element (`FR_BITS`). -/
def frBits : Nat := 255

/-- Runtime values (`IrValue`). -/
inductive Value where
  | native (x : Fr)
  | bool (b : Bool)
  | byte (v : Nat)
  | bytes (bs : List Nat)
  | point (c : Curve) (x y : Nat) (identity : Bool)
  | ffield (w : WireTy) (v : Nat)
  deriving DecidableEq, Inhabited

/-- Default value produced by an inactive `private_input` or `public_input`
    (verified against `midnight-zkir` 3.2.0). -/
def Value.defaultVal : IrType → Value
  | .wire .native => .native 0
  | .wire .bool => .bool false
  | .wire .byte => .byte 0
  | .wire (.point .jubjub) => .point .jubjub 0 1 false
  | .wire (.point (.foreign .curve25519)) => .point (.foreign .curve25519) 0 1 false
  | .wire (.point (.foreign c)) => .point (.foreign c) 0 0 true
  | .wire w => .ffield w 0
  | .bytes n => .bytes (List.replicate n 0)

def Value.typeMatches : IrType → Value → Bool
  | .wire .native, .native _ => true
  | .wire .bool, .bool _ => true
  | .wire .byte, .byte v => v < 256
  | .wire (.point c), .point c' _ _ _ => c == c'
  | .wire .jubjubScalar, .ffield .jubjubScalar _ => true
  | .wire (.foreignField c k), .ffield (.foreignField c' k') _ => c == c' && k == k'
  | .bytes n, .bytes bs => n > 0 && bs.length == n
  | _, _ => false

/-- The cryptographic functions, taken as given. -/
structure Prims where
  /-- Poseidon over native field elements. -/
  transientHash : List Fr → Fr
  /-- SHA-256 of the binary form of field elements read under an alignment;
      `none` when the elements do not fit that alignment. 32 bytes. -/
  persistentHash : Alignment → List Fr → Option (List Nat)
  /-- `transient_commit(values, opening)`. -/
  transientCommit : List Fr → Fr → Fr
  /-- Keccak-256 of aligned field elements. 32 bytes. -/
  keccak256 : Alignment → List Fr → Option (List Nat) := fun _ _ => none
  /-- SHA-512 of aligned field elements. 64 bytes. -/
  sha512 : Alignment → List Fr → Option (List Nat) := fun _ _ => none
  /-- Decode encoded field elements into a non-native wire value. -/
  decode : WireTy → List Fr → Option Value := fun _ _ => none
  /-- Encode a non-native wire value into native field elements. -/
  encode : Value → Option (List Fr) := fun _ => none
  /-- Elliptic curve addition on `c`. -/
  ecAdd : Curve → Value → Value → Option Value := fun _ _ _ => none
  /-- Elliptic curve negation on `c`. -/
  ecNeg : Curve → Value → Option Value := fun _ _ => none
  /-- Elliptic curve scalar multiplication `s * a` on `c`. -/
  ecMul : Curve → Value → Value → Option Value := fun _ _ _ => none
  /-- Elliptic curve generator scalar multiplication `s * G` on `c`. -/
  ecMulGen : Curve → Value → Option Value := fun _ _ => none
  /-- `hash_to_curve` from native field elements to `Point<Jubjub>`. -/
  hashToCurve : List Fr → Value := fun _ => .point .jubjub 0 1 false
  /-- Construct a curve point from base-field coordinates. -/
  fromCoords : Curve → Value → Value → Option Value := fun _ _ _ => none
  /-- Extract `(x, y)` base-field coordinates from a curve point. -/
  intoCoords : Value → Option (Value × Value) := fun _ => none
  /-- Non-native field arithmetic: `+`, `*`, `-`, `⁻¹`. -/
  ffAdd : WireTy → Nat → Nat → Option Nat := fun _ _ _ => none
  ffMul : WireTy → Nat → Nat → Option Nat := fun _ _ _ => none
  ffNeg : WireTy → Nat → Option Nat := fun _ _ => none
  ffInv : WireTy → Nat → Option Nat := fun _ _ => none
  /-- Native field element reduced into `Scalar<Jubjub>`. -/
  jubjubScalarFromNative : Fr → Nat := fun x => x.val
  /-- `to_bytes`: a native/JubjubScalar/foreign-field value as 32 little-endian
      bytes; a point in compressed form (32 bytes on Jubjub and Curve25519, 33
      on Secp256k1 and Secp256r1). -/
  toBytes : Value → Option (List Nat) := fun _ => none
  /-- `from_bytes`: little-endian bytes of any length, reduced, as a
      native/JubjubScalar/foreign-field value; the point with exactly this
      compressed form. -/
  fromBytes : WireTy → List Nat → Option Value := fun _ _ => none

def natModPow (base exp m : Nat) : Nat :=
  if m ≤ 1 then 0
  else
    let rec go (b e acc : Nat) : Nat :=
      if h : e = 0 then acc
      else
        let acc' := if e % 2 = 1 then (acc * b) % m else acc
        go ((b * b) % m) (e / 2) acc'
    go (base % m) exp 1

def curveOfScalar? : WireTy → Option Curve
  | .jubjubScalar => some .jubjub
  | .foreignField c .scalar => some (.foreign c)
  | _ => none

def curveOfBase? : WireTy → Option Curve
  | .native => some .jubjub
  | .foreignField c .base => some (.foreign c)
  | _ => none

/-- One `impact` instruction's contribution to the public-input vector. -/
structure Group where
  /-- False when the guard did not hold; the values are then all zero. -/
  active : Bool
  vals : List Fr
  deriving DecidableEq, Inhabited

abbrev Memory := Ident → Option Value

def Memory.set (m : Memory) (id : Ident) (v : Value) : Memory :=
  fun j => if j = id then some v else m j

structure State where
  mem : Memory
  /-- Unread part of the private transcript. -/
  priv : List Fr
  /-- Unread part of the public transcript's outputs (values read from the ledger). -/
  pub : List Fr
  /-- Public inputs declared so far, oldest first. -/
  groups : List Group := []
  outputs : List Fr := []

/-! ## Reading operands -/

/-- `resolve`: a register's value, or an immediate as a native element. -/
def resolve (m : Memory) : Operand → Option Value
  | .var id => m id
  | .imm v => some (.native (Fr.ofInt v))

/-- An operand that must be a native field element. -/
def native (m : Memory) (o : Operand) : Option Fr :=
  match resolve m o with
  | some (.native x) => some x
  | _ => none

def natives (m : Memory) : List Operand → Option (List Fr)
  | [] => some []
  | o :: os => do
      let x ← native m o
      let xs ← natives m os
      pure (x :: xs)

/-- `bool`: 0 is false, 1 is true, anything else is a failure. -/
def bool (m : Memory) (o : Operand) : Option Bool :=
  match native m o with
  | some x => if x = 0 then some false else if x = 1 then some true else none
  | none => none

/-- A native value that fits in `n` bits, where `n` is a legal bound. -/
def fitsBits (x : Fr) (n : Nat) : Bool := n < frBits && x.val < 2 ^ n

/-- `eval-guard`: an absent guard holds. -/
def evalGuard (m : Memory) : Option Operand → Option Bool
  | none => some true
  | some g => bool m g

/-- Bytes packed into native elements, 31 bytes each, least significant first. -/
def bytesToNatives (bs : List Nat) : List Fr :=
  if h : bs.length ≤ 31 then
    [Fr.ofNat (bs.foldr (fun b acc => acc * 256 + b) 0)]
  else
    Fr.ofNat ((bs.take 31).foldr (fun b acc => acc * 256 + b) 0) :: bytesToNatives (bs.drop 31)
termination_by bs.length
decreasing_by simp only [List.length_drop]; omega

/-- Unpack `len` little-endian bytes from 31-byte native limbs (least-significant limb first). -/
def nativesToBytes : Nat → List Fr → Option (List Nat)
  | 0, [] => some []
  | len, [x] =>
      if 0 < len ∧ len ≤ 31 ∧ x.val < 2 ^ (8 * len) then
        some ((List.range len).map fun i => x.val / 256 ^ i % 256)
      else none
  | len, x :: xs =>
      if len > 31 ∧ x.val < 2 ^ 248 then do
        let low := (List.range 31).map fun i => x.val / 256 ^ i % 256
        let rest ← nativesToBytes (len - 31) xs
        pure (low ++ rest)
      else none
  | _, _ => none

def encodeVal (p : Prims) : Value → Option (List Fr)
  | .native x => some [x]
  | .bool b => some [Fr.ofBool b]
  | .byte b => if b < 256 then some [Fr.ofNat b] else none
  | .bytes bs => if bs.isEmpty then none else some (bytesToNatives bs)
  | v => p.encode v

/-- `len` bytes from their 31-byte limbs (`nativesToBytes`), for a length
    `Bytes<len>` is a type for. -/
def bytesOfNatives (len : Nat) (xs : List Fr) : Option (List Nat) :=
  if (IrType.bytes len).valid then nativesToBytes len xs else none

def decodeVal (p : Prims) : IrType → List Fr → Option Value
  | .wire .native, [x] => some (.native x)
  | .wire .bool, [x] =>
      if x = 0 then some (.bool false) else if x = 1 then some (.bool true) else none
  | .wire .byte, [x] => if x.val < 256 then some (.byte x.val) else none
  | .wire w, xs => p.decode w xs
  | .bytes n, xs => (bytesOfNatives n xs).map .bytes

/-- Take `n` values from a transcript when the guard holds, or the default without reading. -/
def readOne (active : Bool) (stream : List Fr) : Option (Fr × List Fr) :=
  if active then
    match stream with
    | x :: rest => some (x, rest)
    | [] => none
  else some (0, stream)

def readVal (p : Prims) (t : IrType) (active : Bool) (stream : List Fr) : Option (Value × List Fr) :=
  match t with
  | .wire .native => do
      let (x, rest) ← readOne active stream
      pure (.native x, rest)
  | _ =>
      if active then
        let k := t.encodedWidth
        if stream.length < k then none
        else do
          let v ← decodeVal p t (stream.take k)
          pure (v, stream.drop k)
      else if t.valid then pure (Value.defaultVal t, stream)
      else none

/-! ## Instructions -/

/-- `cond_select`: the first value if `c`, otherwise the second. The two must
    have one type; for byte strings that includes the length. -/
def selectVal (c : Bool) : Value → Value → Option Value
  | .native u, .native v => some (.native (if c then u else v))
  | .bool u, .bool v => some (.bool (if c then u else v))
  | .byte u, .byte v => some (.byte (if c then u else v))
  | .bytes us, .bytes vs =>
      if us.length = vs.length then some (.bytes (if c then us else vs)) else none
  | .point c1 x1 y1 id1, .point c2 x2 y2 id2 =>
      if c1 = c2 then some (if c then .point c1 x1 y1 id1 else .point c2 x2 y2 id2) else none
  | .ffield w1 u, .ffield w2 v =>
      if w1 = w2 then some (.ffield w1 (if c then u else v)) else none
  | _, _ => none

/-- `test_eq`: whether two values of one kind are equal. Byte strings of
    different lengths are compared too, and are not equal. -/
def testEqVal : Value → Value → Option Bool
  | .native u, .native v => some (u = v)
  | .bool u, .bool v => some (u = v)
  | .byte u, .byte v => some (u = v)
  | .bytes us, .bytes vs => some (us = vs)
  | .point c1 x1 y1 id1, .point c2 x2 y2 id2 =>
      if c1 = c2 then some (x1 = x2 ∧ y1 = y2 ∧ id1 = id2) else none
  | .ffield w1 u, .ffield w2 v => if w1 = w2 then some (u = v) else none
  | _, _ => none

/-- `reconstitute_field`: `d * 2 ^ bits + m`, for `1 ≤ bits ≤ 248`, `m` below
    `2 ^ bits` and a result that is a field element. (The evaluator bounds `d`
    by `255 - bits` bits, a width it refuses when `bits` is 0.) -/
def reconstitute (bits : Nat) (d m : Fr) : Option Fr :=
  if 0 < bits && bits ≤ 248 && m.val < 2 ^ bits && d.val * 2 ^ bits + m.val < Fr.modulus then
    some (Fr.ofNat (d.val * 2 ^ bits + m.val))
  else none

/-- `into_bytes32`: `to_bytes`, when that gives exactly 32 bytes (a Secp256k1
    or Secp256r1 point has 33). -/
def toBytes32 (p : Prims) (v : Value) : Option (List Nat) :=
  (p.toBytes v).bind fun bs => if bs.length = 32 then some bs else none

/-- `bytes32_from_low_high`: 31 bytes of `lo`, then one of `hi`. On native
    elements, `lo` must be below `2 ^ 248` and `hi` below 256. The evaluator
    takes any two values `into_bytes32` accepts and reads their 32 bytes the
    same way: the last byte of `lo` and all but the first of `hi` must be 0. -/
def bytes32OfLowHigh (p : Prims) : Value → Value → Option (List Nat)
  | .native lo, .native hi => nativesToBytes 32 [lo, hi]
  | lo, hi => do
      let l ← toBytes32 p lo
      let h ← toBytes32 p hi
      if l.drop 31 == [0] && h.drop 1 == List.replicate 31 0 then some (l.take 31 ++ h.take 1)
      else none

/-- The byte string an instruction has built, unless it is longer than any
    `Bytes<N>` (`maxBytesLen`). -/
def bytesWithin (bs : List Nat) : Option Value :=
  if bs.length ≤ maxBytesLen then some (.bytes bs) else none

private def boolFold (s : State) (f : Bool → Bool → Bool) (init : Bool) :
    List Operand → Option Bool
  | [] => some init
  | o :: os => do
      match resolve s.mem o with
      | some (.bool b) => boolFold s f (f init b) os
      | _ => none

private def runBoolOp (out : Ident) (inputs : List Operand) (f : Bool → Bool → Bool)
    (s : State) : Option State := do
  match inputs with
  | [] => none
  | o :: os =>
      match resolve s.mem o with
      | some (.bool b) =>
          let r ← boolFold s f b os
          pure { s with mem := s.mem.set out (.bool r) }
      | _ => none

private def concatBytes (s : State) : List Operand → Option (List Nat)
  | [] => some []
  | o :: os => do
      let head ← match resolve s.mem o with
        | some (.byte b) => some [b]
        | some (.bytes bs) => some bs
        | _ => none
      let tail ← concatBytes s os
      pure (head ++ tail)

/-- Run one instruction. `none` is failure. -/
def Instr.step (p : Prims) (s : State) : Instr → Option State
  | .assert cond => do
      let b ← bool s.mem cond
      if b then pure s else none
  | .condSelect out bit a b => do
      let c ← bool s.mem bit
      let x ← resolve s.mem a
      let y ← resolve s.mem b
      let r ← selectVal c x y
      pure { s with mem := s.mem.set out r }
  | .constrainBits v n => do
      let x ← native s.mem v
      if fitsBits x n then pure s else none
  | .constrainEq a b => do
      let x ← resolve s.mem a
      let y ← resolve s.mem b
      if x = y then pure s else none
  | .constrainToBoolean v => do
      let _ ← bool s.mem v
      pure s
  | .copy out v => do
      let x ← resolve s.mem v
      pure { s with mem := s.mem.set out x }
  | .testEq out a b => do
      let x ← resolve s.mem a
      let y ← resolve s.mem b
      let r ← testEqVal x y
      pure { s with mem := s.mem.set out (.native (Fr.ofBool r)) }
  | .add out a b => do
      let va ← resolve s.mem a
      let vb ← resolve s.mem b
      match va, vb with
      | .native x, .native y => pure { s with mem := s.mem.set out (.native (x + y)) }
      | .point c .., .point c' .. =>
          if c = c' then do
            let r ← p.ecAdd c va vb
            pure { s with mem := s.mem.set out r }
          else none
      | .ffield w1 x, .ffield w2 y =>
          if w1 = w2 then do
            let r ← p.ffAdd w1 x y
            pure { s with mem := s.mem.set out (.ffield w1 r) }
          else none
      | _, _ => none
  | .mul out a b => do
      let va ← resolve s.mem a
      let vb ← resolve s.mem b
      match va, vb with
      | .native x, .native y => pure { s with mem := s.mem.set out (.native (x * y)) }
      | .ffield w1 x, .ffield w2 y =>
          if w1 = w2 then do
            let r ← p.ffMul w1 x y
            pure { s with mem := s.mem.set out (.ffield w1 r) }
          else none
      | _, _ => none
  | .neg out a => do
      let va ← resolve s.mem a
      match va with
      | .native x => pure { s with mem := s.mem.set out (.native (-x)) }
      | .bool b => pure { s with mem := s.mem.set out (.bool (!b)) }
      | .point c .. => do
          let r ← p.ecNeg c va
          pure { s with mem := s.mem.set out r }
      | .ffield w x => do
          let r ← p.ffNeg w x
          pure { s with mem := s.mem.set out (.ffield w r) }
      | _ => none
  | .inv out a => do
      let va ← resolve s.mem a
      match va with
      | .native x =>
          if x = 0 then none
          else pure { s with mem := s.mem.set out (.native (Fr.ofNat (natModPow x.val (Fr.modulus - 2) Fr.modulus))) }
      | .ffield w x => do
          let r ← p.ffInv w x
          pure { s with mem := s.mem.set out (.ffield w r) }
      | _ => none
  | .not out a => do
      let b ← bool s.mem a
      pure { s with mem := s.mem.set out (.native (Fr.ofBool (!b))) }
  | .lessThan out a b bits => do
      let x ← native s.mem a
      let y ← native s.mem b
      if fitsBits x bits && fitsBits y bits then
        pure { s with mem := s.mem.set out (.native (Fr.ofBool (x.val < y.val))) }
      else none
  | .divModPowerOfTwo outs v bits => do
      match outs with
      | [q, r] =>
          let x ← native s.mem v
          if bits ≤ 248 then
            pure { s with mem := (s.mem.set q (.native (Fr.ofNat (x.val / 2 ^ bits)))).set r
                                    (.native (Fr.ofNat (x.val % 2 ^ bits))) }
          else none
      | _ => none
  | .reconstituteField out divisor modulus bits => do
      let d ← native s.mem divisor
      let m ← native s.mem modulus
      let x ← reconstitute bits d m
      pure { s with mem := s.mem.set out (.native x) }
  | .transientHash out inputs => do
      let xs ← natives s.mem inputs
      pure { s with mem := s.mem.set out (.native (p.transientHash xs)) }
  | .persistentHash out alignment inputs => do
      let xs ← natives s.mem inputs
      let digest ← p.persistentHash alignment xs
      pure { s with mem := s.mem.set out (.bytes digest) }
  | .keccak256 out alignment inputs => do
      let xs ← natives s.mem inputs
      let digest ← p.keccak256 alignment xs
      pure { s with mem := s.mem.set out (.bytes digest) }
  | .sha512 out alignment inputs => do
      let xs ← natives s.mem inputs
      let digest ← p.sha512 alignment xs
      pure { s with mem := s.mem.set out (.bytes digest) }
  | .bytesIntoNatives outs bytes => do
      match resolve s.mem bytes with
      | some (.bytes bs) =>
          match outs, bytesToNatives bs with
          | [lo, hi], [x, y] => pure { s with mem := (s.mem.set lo (.native x)).set hi (.native y) }
          | _, ns =>
              if outs.length = ns.length then
                pure { s with mem := (outs.zip ns).foldl (fun m (o, x) => m.set o (.native x)) s.mem }
              else none
      | _ => none
  | .bytesFromNatives out inputs len => do
      let xs ← natives s.mem inputs
      let bs ← bytesOfNatives len xs
      pure { s with mem := s.mem.set out (.bytes bs) }
  | .toBytes out inp => do
      let v ← resolve s.mem inp
      let bs ← p.toBytes v
      pure { s with mem := s.mem.set out (.bytes bs) }
  | .intoBytes32 out inp => do
      let v ← resolve s.mem inp
      let bs ← toBytes32 p v
      pure { s with mem := s.mem.set out (.bytes bs) }
  | .fromBytes (.wire w) out b => do
      match resolve s.mem b with
      | some (.bytes bs) =>
          let v ← p.fromBytes w bs
          pure { s with mem := s.mem.set out v }
      | _ => none
  | .fromBytes (.bytes _) _ _ => none
  | .fromBytes32 (.wire w) out b => do
      match resolve s.mem b with
      | some (.bytes bs) =>
          if bs.length = 32 then do
            let v ← p.fromBytes w bs
            pure { s with mem := s.mem.set out v }
          else none
      | _ => none
  | .fromBytes32 (.bytes _) _ _ => none
  | .reverseBytes out b | .reverse out b => do
      match resolve s.mem b with
      | some (.bytes bs) => pure { s with mem := s.mem.set out (.bytes bs.reverse) }
      | _ => none
  | .bytes32IntoLowHigh (ox, oy) b => do
      match resolve s.mem b with
      | some (.bytes bs) =>
          if bs.length = 32 then
            match bytesToNatives bs with
            | [lo, hi] => pure { s with mem := (s.mem.set ox (.native lo)).set oy (.native hi) }
            | _ => none
          else none
      | _ => none
  | .bytes32FromLowHigh out (x, y) => do
      let lo ← resolve s.mem x
      let hi ← resolve s.mem y
      let bs ← bytes32OfLowHigh p lo hi
      pure { s with mem := s.mem.set out (.bytes bs) }
  | .slice out b start len => do
      match resolve s.mem b with
      | some (.bytes bs) =>
          if len > 0 ∧ start + len ≤ bs.length then
            pure { s with mem := s.mem.set out (.bytes ((bs.drop start).take len)) }
          else none
      | _ => none
  | .nth out b idx => do
      match resolve s.mem b with
      | some (.bytes bs) =>
          if h : idx < bs.length then
            pure { s with mem := s.mem.set out (.byte bs[idx]) }
          else none
      | _ => none
  | .concat out is => do
      if is.isEmpty then none
      else
        let bs ← concatBytes s is
        let v ← bytesWithin bs
        pure { s with mem := s.mem.set out v }
  | .loadConstant t enc out => do
      if t.valid && enc.length == t.encodedWidth then do
        let v ← decodeVal p t (enc.map Fr.ofInt)
        if v.typeMatches t then pure { s with mem := s.mem.set out v } else none
      else none
  | .and out is => runBoolOp out is (· && ·) s
  | .or out is => runBoolOp out is (· || ·) s
  | .xor out is => runBoolOp out is Bool.xor s
  | .encode inp outs => do
      let v ← resolve s.mem inp
      let fs ← encodeVal p v
      if outs.length = fs.length then
        pure { s with mem := (outs.zip fs).foldl (fun m (o, x) => m.set o (.native x)) s.mem }
      else none
  | .ecMul out a scalar => do
      let va ← resolve s.mem a
      let vs ← resolve s.mem scalar
      match va with
      | .point c .. => do
          let r ← p.ecMul c va vs
          pure { s with mem := s.mem.set out r }
      | _ => none
  | .ecMulGenerator out scalar => do
      let vs ← resolve s.mem scalar
      match vs with
      | .ffield w _ =>
          match curveOfScalar? w with
          | some c => do
              let r ← p.ecMulGen c vs
              pure { s with mem := s.mem.set out r }
          | none => none
      | _ => none
  | .hashToCurve out inputs => do
      let xs ← natives s.mem inputs
      pure { s with mem := s.mem.set out (p.hashToCurve xs) }
  | .intoCoordinates (ox, oy) pt => do
      let vp ← resolve s.mem pt
      let (vx, vy) ← p.intoCoords vp
      pure { s with mem := (s.mem.set ox vx).set oy vy }
  | .fromCoordinates out (x, y) => do
      let vx ← resolve s.mem x
      let vy ← resolve s.mem y
      let c ← match vx, vy with
        | .native _, .native _ => some .jubjub
        | .ffield w1 _, .ffield w2 _ => if w1 = w2 then curveOfBase? w1 else none
        | _, _ => none
      let r ← p.fromCoords c vx vy
      pure { s with mem := s.mem.set out r }
  | .jubjubScalarFromNative out n => do
      let x ← native s.mem n
      pure { s with mem := s.mem.set out (.ffield .jubjubScalar (p.jubjubScalarFromNative x)) }
  | .privateInput (.wire .native) out guard => do
      let active ← evalGuard s.mem guard
      let (x, rest) ← readOne active s.priv
      pure { s with mem := s.mem.set out (.native x), priv := rest }
  | .privateInput t out guard => do
      let active ← evalGuard s.mem guard
      let (v, rest) ← readVal p t active s.priv
      pure { s with mem := s.mem.set out v, priv := rest }
  | .publicInput (.wire .native) out guard => do
      let active ← evalGuard s.mem guard
      let (x, rest) ← readOne active s.pub
      pure { s with mem := s.mem.set out (.native x), pub := rest }
  | .publicInput t out guard => do
      let active ← evalGuard s.mem guard
      let (v, rest) ← readVal p t active s.pub
      pure { s with mem := s.mem.set out v, pub := rest }
  | .impact guard inputs => do
      let active ← bool s.mem guard
      if active then
        let xs ← natives s.mem inputs
        pure { s with groups := s.groups ++ [{ active := true, vals := xs }] }
      else
        pure { s with groups := s.groups ++ [{ active := false, vals := inputs.map fun _ => 0 }] }
  | .output vals => do
      let xs ← natives s.mem vals
      pure { s with outputs := s.outputs ++ xs }

/-- Run instructions in order. -/
def exec (p : Prims) : List Instr → State → Option State
  | [], s => some s
  | i :: is, s => do
      let s' ← i.step p s
      exec p is s'

/-! ## Whole circuits -/

/-- What the prover supplies (`ProofPreimage`), minus the binding input, which
    the circuit never looks at. -/
structure Preimage where
  inputs : List Fr
  privateTranscript : List Fr
  /-- Values read from the ledger. -/
  publicTranscriptOutputs : List Fr
  /-- Field encoding of the on-chain instructions that ran. -/
  publicTranscriptInputs : List Fr
  /-- `(commitment, opening)`, when the circuit binds its inputs and outputs. -/
  commitment : Option (Fr × Fr) := none

structure Outcome where
  outputs : List Fr
  groups : List Group
  deriving DecidableEq

def bindInputs (m : Memory) : List (Ident × IrType) → List Fr → Option Memory
  | [], [] => some m
  | (id, .native) :: ins, x :: xs => bindInputs (m.set id (.native x)) ins xs
  | _, _ => none

def bindInputsTyped (p : Prims) (m : Memory) : List (Ident × IrType) → List Fr → Option Memory
  | [], [] => some m
  | (id, .wire .native) :: ins, x :: xs => bindInputsTyped p (m.set id (.native x)) ins xs
  | (id, t) :: ins, xs =>
      if !t.valid then none
      else
        let k := t.encodedWidth
        if xs.length < k then none
        else do
          let v ← decodeVal p t (xs.take k)
          bindInputsTyped p (m.set id v) ins (xs.drop k)
  | _, _ => none

def outputValsTyped (p : Prims) (m : Memory) : List IrType → List Operand → Option (List Fr)
  | [], [] => some []
  | ty :: tys, o :: os => do
      let v ← resolve m o
      if v.typeMatches ty then
        let fs ← encodeVal p v
        let rest ← outputValsTyped p m tys os
        pure (fs ++ rest)
      else none
  | _, _ => none

def execTyped (p : Prims) (outTys : List IrType) : List Instr → State → Option State
  | [], s => some s
  | .output vals :: is, s => do
      let xs ← outputValsTyped p s.mem outTys vals
      execTyped p outTys is { s with outputs := s.outputs ++ xs }
  | i :: is, s => do
      let s' ← i.step p s
      execTyped p outTys is s'

/-- Every `output` lists exactly the declared outputs, which (as `output` only
    takes native values here) must all be native. The Rust checks this when it
    runs each `output`; as every instruction runs unless an earlier one fails,
    checking it up front accepts and rejects the same preimages. -/
def IrSource.outputsDeclared (src : IrSource) : Bool :=
  src.instructions.all fun
    | .output vals => vals.length == src.outputs.length
    | _ => true

/-- Run a circuit on inputs and the two transcripts it reads. Both must be
    consumed exactly (TC1, for the two transcripts read here). -/
def IrSource.run (p : Prims) (src : IrSource) (inputs priv pub : List Fr) : Option Outcome := do
  if !src.outputsDeclared then none
  let mem ← bindInputsTyped p (fun _ => none) src.inputs inputs
  let s ← execTyped p src.outputs src.instructions.toList { mem, priv, pub }
  if s.priv.isEmpty && s.pub.isEmpty then pure { outputs := s.outputs, groups := s.groups }
  else none

/-- The public inputs of the instructions that ran, in order. -/
def Outcome.activeInputs (o : Outcome) : List Fr :=
  (o.groups.filter (·.active)).flatMap (·.vals)

/-- `preprocess`: the run must also reproduce the public transcript it claims
    (the active-`impact` check and the rest of TC1) and, when the circuit asks
    for it, open the communications commitment (TC2). -/
def IrSource.preprocess (p : Prims) (src : IrSource) (pre : Preimage) : Option Outcome := do
  let o ← src.run p pre.inputs pre.privateTranscript pre.publicTranscriptOutputs
  if o.activeInputs ≠ pre.publicTranscriptInputs then none
  if src.commCommitment then
    match pre.commitment with
    | some (c, r) => if c = p.transientCommit (pre.inputs ++ o.outputs) r then pure o else none
    | none => none
  else pure o

end Damp.Zkir
