/-
ZKIR v3 as Lean data, with the JSON form Midnight's `zkir` tool reads.

Field names follow `midnight-zkir/zkir/src/ir.rs` (3.2.1). Key generation and
proving stay in the Rust tool; this file only describes and prints circuits.
-/
import Lean.Data.Json
import Damp.Field

namespace Damp.Zkir
open Lean (Json)

/-- A register. Printed as `%hint.id`; the emitter numbers registers in order,
    so `id` alone identifies one within a circuit. -/
structure Ident where
  hint : String
  id : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def Ident.toString (i : Ident) : String := s!"%{i.hint}.{i.id}"

instance : ToString Ident := ⟨Ident.toString⟩
instance : Coe Ident Json := ⟨fun i => .str i.toString⟩

/-- A named register, or a field immediate. A negative immediate denotes field negation. -/
inductive Operand where
  | var (name : Ident)
  | imm (v : Int)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The three foreign elliptic curves (not native to BLS12-381). -/
inductive ForeignCurve where
  | secp256k1
  | secp256r1
  | curve25519
  deriving Repr, BEq, DecidableEq, Inhabited

/-- All elliptic curves supported by ZKIR v3.2. -/
inductive Curve where
  | jubjub
  | foreign (c : ForeignCurve)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Base or scalar field of a foreign curve. -/
inductive FieldKind where
  | base
  | scalar
  deriving Repr, BEq, DecidableEq, Inhabited

/-- First-class typed wires in ZKIR v3.2 (all non-`Bytes<N>` types). -/
inductive WireTy where
  | native
  | bool
  | byte
  | point (c : Curve)
  | jubjubScalar
  | foreignField (c : ForeignCurve) (k : FieldKind)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Byte-returning hash instructions taking `(alignment, inputs)`. -/
inductive ByteHash where
  | persistent
  | keccak256
  | sha512
  deriving Repr, BEq, DecidableEq, Inhabited

def ForeignCurve.name : ForeignCurve → String
  | .secp256k1 => "Secp256k1"
  | .secp256r1 => "Secp256r1"
  | .curve25519 => "Curve25519"

def Curve.name : Curve → String
  | .jubjub => "Jubjub"
  | .foreign c => c.name

def WireTy.zkirName : WireTy → String
  | .native => "Scalar<BLS12-381>"
  | .bool => "Bool"
  | .byte => "Byte"
  | .point c => s!"Point<{c.name}>"
  | .jubjubScalar => "Scalar<Jubjub>"
  | .foreignField c .base => s!"Base<{c.name}>"
  | .foreignField c .scalar => s!"Scalar<{c.name}>"

def Curve.scalarOf : Curve → WireTy
  | .jubjub => .jubjubScalar
  | .foreign c => .foreignField c .scalar

def Curve.baseOf : Curve → WireTy
  | .jubjub => .native
  | .foreign c => .foreignField c .base

inductive IrType where
  | wire (w : WireTy)
  | bytes (n : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

namespace IrType
abbrev native : IrType := .wire .native
abbrev bytes32 : IrType := .bytes 32
abbrev jubjubPoint : IrType := .wire (.point .jubjub)
abbrev jubjubScalar : IrType := .wire .jubjubScalar
end IrType

/-- One atom of a field-aligned-binary alignment. -/
inductive AlignAtom where
  | bytes (n : Nat)
  | field
  | compress
  deriving Repr, DecidableEq, Inhabited

abbrev Alignment := List AlignAtom

/-- The alignment of a wire type when encoded to native field elements (`encode`). -/
def WireTy.encodedAlign : WireTy → Alignment
  | .native => [.field]
  | .bool => [.bytes 1]
  | .byte => [.bytes 1]
  | .jubjubScalar => [.field]
  | .point .jubjub => [.field, .field]
  | .foreignField .curve25519 .scalar => [.bytes 26, .bytes 7]
  | .foreignField _ _ => [.bytes 24, .bytes 8]
  | .point (.foreign .curve25519) => [.bytes 24, .bytes 8, .bytes 24, .bytes 8]
  | .point (.foreign _) => [.bytes 24, .bytes 8, .bytes 24, .bytes 8, .field]

/-- Number of native field elements produced by `encode` for a wire type. -/
def WireTy.encodedWidth (w : WireTy) : Nat := w.encodedAlign.length

/-- Number of native field elements produced by `encode` for an `IrType`. -/
def IrType.encodedWidth : IrType → Nat
  | .wire w => w.encodedWidth
  | .bytes n => max 1 ((n + 30) / 31)

/-- How many bytes each field element of an encoded `Bytes<n>` holds, in order:
    31 each, and the last one what is left (`encode` packs the bytes 31 at a
    time from the first). -/
def bytesLimbSizes (n : Nat) : List Nat :=
  (List.range ((n + 30) / 31)).map fun j => if j + 1 = (n + 30) / 31 then n - 31 * j else 31

/-- The alignment of a type when encoded to native field elements (`encode`):
    the atoms under which those elements are the field form of the value. A
    `Bytes<n>` is one `bytes` atom per element, as a single `bytes n` atom over
    31 bytes would have its elements in the opposite order. -/
def IrType.encodedAlign : IrType → Alignment
  | .wire w => w.encodedAlign
  | .bytes n => (bytesLimbSizes n).map .bytes

/-- The longest byte string ZKIR v3.2 has a type for (`MAX_BYTES_LEN`, 16 MiB). -/
def maxBytesLen : Nat := 2 ^ 24

/-- `Bytes<n>` is a type for `1 ≤ n ≤ maxBytesLen` only (the loader refuses any
    other); every wire type is valid. -/
def IrType.valid : IrType → Bool
  | .wire _ => true
  | .bytes n => decide (n > 0) && decide (n ≤ maxBytesLen)

/-- Number of bytes in a `ByteHash` digest. -/
def ByteHash.digestLen : ByteHash → Nat
  | .persistent => 32
  | .keccak256 => 32
  | .sha512 => 64

/-- Number of 31-byte field limbs holding a `ByteHash` digest. -/
def ByteHash.limbs (h : ByteHash) : Nat := (h.digestLen + 30) / 31

inductive Instr where
  | encode (input : Operand) (outputs : List Ident)
  | assert (cond : Operand)
  | condSelect (output : Ident) (bit a b : Operand)
  | constrainBits (val : Operand) (bits : Nat)
  | constrainEq (a b : Operand)
  | constrainToBoolean (val : Operand)
  | copy (output : Ident) (val : Operand)
  | impact (guard : Operand) (inputs : List Operand)
  | ecMul (output : Ident) (a scalar : Operand)
  | ecMulGenerator (output : Ident) (scalar : Operand)
  | hashToCurve (output : Ident) (inputs : List Operand)
  | intoCoordinates (outputs : Ident × Ident) (point : Operand)
  | fromCoordinates (output : Ident) (inputs : Operand × Operand)
  | divModPowerOfTwo (outputs : List Ident) (val : Operand) (bits : Nat)
  | reconstituteField (output : Ident) (divisor modulus : Operand) (bits : Nat)
  | transientHash (output : Ident) (inputs : List Operand)
  | persistentHash (output : Ident) (alignment : Alignment) (inputs : List Operand)
  | keccak256 (output : Ident) (alignment : Alignment) (inputs : List Operand)
  | sha512 (output : Ident) (alignment : Alignment) (inputs : List Operand)
  | testEq (output : Ident) (a b : Operand)
  | add (output : Ident) (a b : Operand)
  | mul (output : Ident) (a b : Operand)
  | neg (output : Ident) (a : Operand)
  | inv (output : Ident) (a : Operand)
  | not (output : Ident) (a : Operand)
  | lessThan (output : Ident) (a b : Operand) (bits : Nat)
  | jubjubScalarFromNative (output : Ident) (native : Operand)
  | publicInput (ty : IrType) (output : Ident) (guard : Option Operand)
  | privateInput (ty : IrType) (output : Ident) (guard : Option Operand)
  | output (vals : List Operand)
  | bytesIntoNatives (outputs : List Ident) (bytes : Operand)
  | bytesFromNatives (output : Ident) (inputs : List Operand) (len : Nat)
  | toBytes (output : Ident) (input : Operand)
  | fromBytes (ty : IrType) (output : Ident) (bytes : Operand)
  | intoBytes32 (output : Ident) (input : Operand)
  | fromBytes32 (ty : IrType) (output : Ident) (bytes : Operand)
  | reverseBytes (output : Ident) (bytes : Operand)
  | bytes32IntoLowHigh (outputs : Ident × Ident) (bytes : Operand)
  | bytes32FromLowHigh (output : Ident) (inputs : Operand × Operand)
  | slice (output : Ident) (bytes : Operand) (start len : Nat)
  | nth (output : Ident) (bytes : Operand) (index : Nat)
  | concat (output : Ident) (inputs : List Operand)
  | loadConstant (ty : IrType) (encoding : List Int) (output : Ident)
  | and (output : Ident) (inputs : List Operand)
  | or (output : Ident) (inputs : List Operand)
  | xor (output : Ident) (inputs : List Operand)
  | reverse (output : Ident) (bytes : Operand)
  deriving Repr, Inhabited

structure IrSource where
  inputs : List (Ident × IrType)
  outputs : List IrType
  commCommitment : Bool := true
  instructions : Array Instr
  deriving Repr, Inhabited

/-! ## Reading the structure -/

/-- Registers an instruction defines, in order. -/
def Instr.defs : Instr → List Ident
  | .encode _ os | .divModPowerOfTwo os _ _ | .bytesIntoNatives os _ => os
  | .intoCoordinates (x, y) _ | .bytes32IntoLowHigh (x, y) _ => [x, y]
  | .condSelect o .. | .copy o _ | .ecMul o .. | .ecMulGenerator o _ | .hashToCurve o _
  | .fromCoordinates o _ | .reconstituteField o .. | .transientHash o _
  | .persistentHash o .. | .keccak256 o .. | .sha512 o ..
  | .testEq o .. | .add o .. | .mul o .. | .neg o _ | .inv o _
  | .not o _ | .lessThan o .. | .jubjubScalarFromNative o _ | .publicInput _ o _
  | .privateInput _ o _ | .bytesFromNatives o .. | .toBytes o _ | .fromBytes _ o _
  | .intoBytes32 o _ | .fromBytes32 _ o _ | .reverseBytes o _ | .bytes32FromLowHigh o _
  | .slice o .. | .nth o .. | .concat o _ | .loadConstant _ _ o
  | .and o _ | .or o _ | .xor o _ | .reverse o _ => [o]
  | .assert _ | .constrainBits .. | .constrainEq .. | .constrainToBoolean _ | .impact ..
  | .output _ => []

/-- Operands an instruction reads. -/
def Instr.uses : Instr → List Operand
  | .encode i _ | .toBytes _ i | .fromBytes _ _ i
  | .intoBytes32 _ i | .fromBytes32 _ _ i | .reverseBytes _ i
  | .bytes32IntoLowHigh _ i | .slice _ i .. | .nth _ i _ | .reverse _ i => [i]
  | .assert c => [c]
  | .condSelect _ bit a b => [bit, a, b]
  | .constrainBits v _ | .constrainToBoolean v | .copy _ v | .divModPowerOfTwo _ v _ => [v]
  | .constrainEq a b | .testEq _ a b | .add _ a b | .mul _ a b | .lessThan _ a b _ => [a, b]
  | .impact g is => g :: is
  | .ecMul _ a s => [a, s]
  | .ecMulGenerator _ s => [s]
  | .hashToCurve _ is | .transientHash _ is | .persistentHash _ _ is
  | .keccak256 _ _ is | .sha512 _ _ is | .output is
  | .concat _ is | .and _ is | .or _ is | .xor _ is => is
  | .bytesFromNatives _ is _ => is
  | .intoCoordinates _ p => [p]
  | .fromCoordinates _ (x, y) | .bytes32FromLowHigh _ (x, y) => [x, y]
  | .reconstituteField _ d m _ => [d, m]
  | .neg _ a | .inv _ a | .not _ a | .jubjubScalarFromNative _ a | .bytesIntoNatives _ a => [a]
  | .publicInput _ _ g | .privateInput _ _ g => g.toList
  | .loadConstant .. => []

/--
Producer obligation O1 of the ZKIR spec (single assignment), plus scoping:
input names are distinct, no instruction rebinds a name, and every register is
bound before it is read. The upstream soundness result assumes this of the
compiler, so every emitted circuit is checked.
-/
def IrSource.checkSingleAssignment (s : IrSource) : Except String Unit := do
  let mut bound : List Ident := []
  for (n, _) in s.inputs do
    if bound.contains n then throw s!"duplicate input {n}"
    bound := n :: bound
  for i in s.instructions do
    for u in i.uses do
      if let .var n := u then
        unless bound.contains n do throw s!"register {n} read before it is bound"
    for d in i.defs do
      if bound.contains d then throw s!"register {d} bound twice"
      bound := d :: bound

/-! ## JSON -/

/-- Bytes of `n`, least significant first; at least one byte. -/
def leBytes (n : Nat) : List Nat :=
  if h : n < 256 then [n] else (n % 256) :: leBytes (n / 256)
termination_by n
decreasing_by omega

def hexByte (b : Nat) : String :=
  let h := Nat.toDigits 16 b
  String.ofList (if h.length < 2 then '0' :: h else h)

/-- Minimal little-endian hex, as the Rust loader expects: 1000 ↦ "e803". -/
def leHex (n : Nat) : String := String.join ((leBytes n).map hexByte)

def immToJson (v : Int) : Json :=
  .str ((if v < 0 then "-0x" else "0x") ++ leHex v.natAbs)

def Operand.toJson : Operand → Json
  | .var n => .str n.toString
  | .imm v => immToJson v

def IrType.toJson : IrType → Json
  | .wire w => Json.str w.zkirName
  | .bytes n => Json.str s!"Bytes<{n}>"

def AlignAtom.toJson (a : AlignAtom) : Json :=
  let v := match a with
    | .bytes n => Json.mkObj [("tag", "bytes"), ("length", n)]
    | .field => Json.mkObj [("tag", "field")]
    | .compress => Json.mkObj [("tag", "compress")]
  Json.mkObj [("tag", "atom"), ("value", v)]

private def ops (l : List Operand) : Json := .arr (l.map Operand.toJson).toArray
private def ids (l : List Ident) : Json := .arr (l.map fun i => Json.str i.toString).toArray
private def guardJson : Option Operand → Json
  | none => .null
  | some g => g.toJson
private def obj (op : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("op", Json.str op) :: fields)

def Instr.toJson : Instr → Json
  | .encode i os => obj "encode" [("input", i.toJson), ("outputs", ids os)]
  | .assert c => obj "assert" [("cond", c.toJson)]
  | .condSelect o bit a b =>
      obj "cond_select" [("output", o), ("bit", bit.toJson), ("a", a.toJson), ("b", b.toJson)]
  | .constrainBits v b => obj "constrain_bits" [("val", v.toJson), ("bits", b)]
  | .constrainEq a b => obj "constrain_eq" [("a", a.toJson), ("b", b.toJson)]
  | .constrainToBoolean v => obj "constrain_to_boolean" [("val", v.toJson)]
  | .copy o v => obj "copy" [("output", o), ("val", v.toJson)]
  | .impact g is => obj "impact" [("guard", g.toJson), ("inputs", ops is)]
  | .ecMul o a s => obj "ec_mul" [("output", o), ("a", a.toJson), ("scalar", s.toJson)]
  | .ecMulGenerator o s => obj "ec_mul_generator" [("output", o), ("scalar", s.toJson)]
  | .hashToCurve o is => obj "hash_to_curve" [("output", o), ("inputs", ops is)]
  | .intoCoordinates (x, y) p => obj "into_coordinates" [("outputs", ids [x, y]), ("point", p.toJson)]
  | .fromCoordinates o (x, y) => obj "from_coordinates" [("output", o), ("inputs", ops [x, y])]
  | .divModPowerOfTwo os v b =>
      obj "div_mod_power_of_two" [("outputs", ids os), ("val", v.toJson), ("bits", b)]
  | .reconstituteField o d m b =>
      obj "reconstitute_field" [("output", o), ("divisor", d.toJson), ("modulus", m.toJson), ("bits", b)]
  | .transientHash o is => obj "transient_hash" [("output", o), ("inputs", ops is)]
  | .persistentHash o al is =>
      obj "persistent_hash"
        [("output", o), ("alignment", .arr (al.map AlignAtom.toJson).toArray), ("inputs", ops is)]
  | .keccak256 o al is =>
      obj "keccak256"
        [("output", o), ("alignment", .arr (al.map AlignAtom.toJson).toArray), ("inputs", ops is)]
  | .sha512 o al is =>
      obj "sha512"
        [("output", o), ("alignment", .arr (al.map AlignAtom.toJson).toArray), ("inputs", ops is)]
  | .testEq o a b => obj "test_eq" [("output", o), ("a", a.toJson), ("b", b.toJson)]
  | .add o a b => obj "add" [("output", o), ("a", a.toJson), ("b", b.toJson)]
  | .mul o a b => obj "mul" [("output", o), ("a", a.toJson), ("b", b.toJson)]
  | .neg o a => obj "neg" [("output", o), ("a", a.toJson)]
  | .inv o a => obj "inv" [("output", o), ("a", a.toJson)]
  | .not o a => obj "not" [("output", o), ("a", a.toJson)]
  | .lessThan o a b bits =>
      obj "less_than" [("output", o), ("a", a.toJson), ("b", b.toJson), ("bits", bits)]
  | .jubjubScalarFromNative o n => obj "jubjub_scalar_from_native" [("output", o), ("native", n.toJson)]
  | .publicInput t o g => obj "public_input" [("type", t.toJson), ("output", o), ("guard", guardJson g)]
  | .privateInput t o g => obj "private_input" [("type", t.toJson), ("output", o), ("guard", guardJson g)]
  | .output vs => obj "output" [("vals", ops vs)]
  | .bytesIntoNatives os b => obj "bytes_into_natives" [("outputs", ids os), ("bytes", b.toJson)]
  | .bytesFromNatives o is len =>
      obj "bytes_from_natives" [("output", o), ("inputs", ops is), ("len", len)]
  | .toBytes o i => obj "to_bytes" [("output", o), ("input", i.toJson)]
  | .fromBytes t o b => obj "from_bytes" [("type", t.toJson), ("output", o), ("bytes", b.toJson)]
  | .intoBytes32 o i => obj "into_bytes32" [("output", o), ("input", i.toJson)]
  | .fromBytes32 t o b => obj "from_bytes32" [("type", t.toJson), ("output", o), ("bytes", b.toJson)]
  | .reverseBytes o b => obj "reverse_bytes" [("output", o), ("bytes", b.toJson)]
  | .bytes32IntoLowHigh (x, y) b =>
      obj "bytes32_into_low_high" [("outputs", ids [x, y]), ("bytes", b.toJson)]
  | .bytes32FromLowHigh o (x, y) =>
      obj "bytes32_from_low_high" [("output", o), ("inputs", ops [x, y])]
  | .slice o b start len =>
      obj "slice" [("output", o), ("bytes", b.toJson), ("start", start), ("len", len)]
  | .nth o b idx => obj "nth" [("output", o), ("bytes", b.toJson), ("index", idx)]
  | .concat o is => obj "concat" [("output", o), ("inputs", ops is)]
  | .loadConstant t enc o =>
      obj "load_constant"
        [("type", t.toJson), ("encoding", .arr (enc.map immToJson).toArray), ("output", o)]
  | .and o is => obj "and" [("output", o), ("inputs", ops is)]
  | .or o is => obj "or" [("output", o), ("inputs", ops is)]
  | .xor o is => obj "xor" [("output", o), ("inputs", ops is)]
  | .reverse o b => obj "reverse" [("output", o), ("bytes", b.toJson)]

def IrSource.toJson (s : IrSource) : Json :=
  Json.mkObj [
    ("version", Json.mkObj [("major", 3), ("minor", 1)]),
    ("do_communications_commitment", s.commCommitment),
    ("inputs", .arr (s.inputs.map fun (n, t) => Json.mkObj [("name", (n : Json)), ("type", t.toJson)]).toArray),
    ("outputs", .arr (s.outputs.map IrType.toJson).toArray),
    ("instructions", .arr (s.instructions.map Instr.toJson))]

end Damp.Zkir
