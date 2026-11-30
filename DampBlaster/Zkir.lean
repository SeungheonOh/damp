import Lean.Data.Json
import Damp.Zkir.Json
import Damp.Zkir.Semantics
import DampBlaster.Field

/-!
# ZKIR v3 and Impact AST + elaboration-time JSON loader

Parses `.zkir` JSON files (both `compactc` and `damp` outputs) at elaboration time
into a flat, concrete AST with dense `Nat` register indices and decoded Impact VM
opcodes, coalescing adjacent `impact` instructions with the same guard into a single
`Step.ledger` block.
-/

namespace DampBlaster
open Lean (Json)

/-- A ZKIR operand: either a dense register index or an immediate already
    reduced modulo `FR`. -/
inductive Operand where
  | reg (idx : Nat)
  | imm (val : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Field-aligned-binary alignment atom. -/
inductive AlignAtom where
  | bytes (n : Nat)
  | field
  | compress
  deriving Repr, DecidableEq, Inhabited

namespace AlignAtom

/-- Canonical `Nat` tag for `Query.phashLo`/`phashHi` oracle keys. -/
def code : AlignAtom → Nat
  | .bytes n => n + 2
  | .field => 0
  | .compress => 1

def listCode : List AlignAtom → Nat
  | [] => 0
  | a :: as => a.code + 257 * listCode as

end AlignAtom

/-- Decoded Impact VM instruction inside a `.zkir` `impact` op. -/
inductive ImpactOp where
  | lt | eq | size | and | or | neg | pop | add | sub | member | ckpt
  | popeq (cached : Bool) (align : List AlignAtom) (expected : List Operand)
  | addi (imm : Operand)
  | subi (imm : Operand)
  | push (storage : Bool) (align : List AlignAtom) (vals : List Operand)
  | pushNull (storage : Bool)
  | rem (cached : Bool)
  | dup (n : Nat)
  | swap (n : Nat)
  | idx (cached pushPath : Bool) (path : List (List AlignAtom × List Operand))
  | idxStack (pre : List (List AlignAtom × List Operand))
  | ins (cached : Bool) (n : Nat)
  | branch (skip : Nat)
  | jmp (skip : Nat)
  | unsupported (opcode : Int)
  deriving Repr, Inhabited

/-- One step of a parsed ZKIR circuit. -/
inductive Step where
  | constrainBits (v : Operand) (bits : Nat)
  | constrainToBoolean (v : Operand)
  | constrainEq (a b : Operand)
  | assert (c : Operand)
  | condSelect (out : Nat) (bit a b : Operand)
  | copy (out : Nat) (v : Operand)
  | testEq (out : Nat) (a b : Operand)
  | add (out : Nat) (a b : Operand)
  | mul (out : Nat) (a b : Operand)
  | neg (out : Nat) (a : Operand)
  | not (out : Nat) (a : Operand)
  | lessThan (out : Nat) (a b : Operand) (bits : Nat)
  | divModPowerOfTwo (qOut rOut : Nat) (v : Operand) (bits : Nat)
  | reconstituteField (out : Nat) (divisor modulus : Operand) (bits : Nat)
  | transientHash (out : Nat) (xs : List Operand)
  | persistentHash (out : Nat) (align : List AlignAtom) (xs : List Operand)
  | bytesIntoNatives (loOut hiOut : Nat) (bytesReg : Operand)
  | privateInput (out : Nat) (guard : Option Operand)
  | publicInput (out : Nat) (guard : Option Operand)
  | ledger (guard : Operand) (ops : List ImpactOp)
  | output (vals : List Operand)
  | unsupported (opName : String)
  deriving Repr, Inhabited

/-- A parsed `.zkir` circuit ready for symbolic execution. -/
structure ZkirCircuit where
  inputCount : Nat
  regCount : Nat
  steps : List Step
  deriving Repr, Inhabited

/-! ## Elaboration-time JSON parsing -/
namespace Parser

private def intToFr (v : Int) : Nat :=
  match v with
  | .ofNat n => n % FR
  | .negSucc n =>
      let m := (n + 1) % FR
      if m = 0 then 0 else FR - m

/-- Raw operand as parsed from ZKIR JSON, preserving signed integer literals for Impact decoding. -/
private inductive RawOp where
  | var (name : String)
  | imm (v : Int)

private def atomWidth : AlignAtom → Nat
  | .bytes n => max 1 ((n + 30) / 31)
  | .field | .compress => 1

private def alignWidth (al : List AlignAtom) : Nat :=
  al.foldl (fun acc a => acc + atomWidth a) 0

private abbrev RegEnv := List (String × Nat)

private def lookupReg (env : RegEnv) (name : String) : Except String Nat :=
  match env.lookup name with
  | some idx => pure idx
  | none => throw s!"unbound register '{name}'"

private def resolveRaw (env : RegEnv) : RawOp → Except String Operand
  | .var name => .reg <$> lookupReg env name
  | .imm v => pure (.imm (intToFr v))

private def decodeAtomCode : Int → Except String AlignAtom
  | -2 => pure .field
  | -1 => pure .compress
  | .ofNat n => pure (.bytes n)
  | other => throw s!"invalid alignment atom code {other}"

private def rawImmNat : RawOp → Except String Int
  | .imm v => pure v
  | .var s => throw s!"expected immediate in impact opcode, got register '{s}'"

private def decodeAligned (env : RegEnv) (xs : List RawOp) :
    Except String (List AlignAtom × List Operand × List RawOp) := do
  match xs with
  | [] => throw "truncated aligned value in impact"
  | lenOp :: rest =>
      let lenInt ← rawImmNat lenOp
      if lenInt < 0 then throw s!"negative alignment length {lenInt}"
      let len := lenInt.toNat
      if rest.length < len then throw "truncated alignment atoms in impact"
      let atomRaw := rest.take len
      let afterAtoms := rest.drop len
      let align ← atomRaw.mapM fun r => do decodeAtomCode (← rawImmNat r)
      let w := alignWidth align
      if afterAtoms.length < w then throw "truncated aligned operands in impact"
      let vals ← (afterAtoms.take w).mapM (resolveRaw env)
      pure (align, vals, afterAtoms.drop w)

private partial def decodeAlignedN (env : RegEnv) :
    Nat → List RawOp → Except String (List (List AlignAtom × List Operand) × List RawOp)
  | 0, rest => pure ([], rest)
  | n + 1, xs => do
      let (a, vs, rest) ← decodeAligned env xs
      let (more, rest') ← decodeAlignedN env n rest
      pure ((a, vs) :: more, rest')

private def decodeImpactOp (env : RegEnv) (raws : List RawOp) : Except String ImpactOp := do
  match raws with
  | [] => throw "empty impact inputs"
  | opRaw :: rest =>
      let opInt ← rawImmNat opRaw
      match opInt with
      | 0x01 => pure .lt
      | 0x02 => pure .eq
      | 0x04 => pure .size
      | 0x06 => pure .and
      | 0x07 => pure .or
      | 0x08 => pure .neg
      | 0x0b => pure .pop
      | 0x0c | 0x0d =>
          let cached := opInt == 0x0d
          let (align, vals, rem) ← decodeAligned env rest
          if !rem.isEmpty then throw "trailing operands after popeq"
          pure (.popeq cached align vals)
      | 0x0e =>
          match rest with
          | [x] => .addi <$> resolveRaw env x
          | _ => throw "invalid addi in impact"
      | 0x0f =>
          match rest with
          | [x] => .subi <$> resolveRaw env x
          | _ => throw "invalid subi in impact"
      | 0x10 | 0x11 =>
          let storage := opInt == 0x11
          match rest with
          | tagRaw :: more =>
              let tag ← rawImmNat tagRaw
              if tag == 0 && more.isEmpty then pure (.pushNull storage)
              else if tag == 1 then
                let (align, vals, rem) ← decodeAligned env more
                if !rem.isEmpty then throw "trailing operands after push cell"
                pure (.push storage align vals)
              else pure (.unsupported opInt)
          | [] => throw "truncated push in impact"
      | 0x12 =>
          match rest with
          | [x] => pure (.branch (← rawImmNat x).toNat)
          | _ => throw "invalid branch in impact"
      | 0x13 =>
          match rest with
          | [x] => pure (.jmp (← rawImmNat x).toNat)
          | _ => throw "invalid jmp in impact"
      | 0x14 => pure .add
      | 0x15 => pure .sub
      | 0x18 => pure .member
      | 0x19 => pure (.rem false)
      | 0x1a => pure (.rem true)
      | 0xff => pure .ckpt
      | _ =>
          if 0x30 ≤ opInt && opInt ≤ 0x3f then pure (.dup (opInt - 0x30).toNat)
          else if 0x40 ≤ opInt && opInt ≤ 0x4f then pure (.swap (opInt - 0x40).toNat)
          else if 0x50 ≤ opInt && opInt ≤ 0x8f then
            let cached := (0x60 ≤ opInt && opInt ≤ 0x6f) || (0x80 ≤ opInt && opInt ≤ 0x8f)
            let pushPath := 0x70 ≤ opInt
            let n := (opInt % 16).toNat
            if !pushPath && cached && rest.getLast?.isSome then
              -- Check whether it is `idxStack`: ends with `-1` and has `n` aligned prefix items.
              match rest.reverse with
              | .imm (-1) :: revPre =>
                  let (pre, rem) ← decodeAlignedN env n revPre.reverse
                  if rem.isEmpty then pure (.idxStack pre)
                  else
                    let (path, rem2) ← decodeAlignedN env (n + 1) rest
                    if !rem2.isEmpty then throw "trailing operands in idx"
                    pure (.idx cached pushPath path)
              | _ =>
                  let (path, rem) ← decodeAlignedN env (n + 1) rest
                  if !rem.isEmpty then throw "trailing operands in idx"
                  pure (.idx cached pushPath path)
            else
              let (path, rem) ← decodeAlignedN env (n + 1) rest
              if !rem.isEmpty then throw "trailing operands in idx"
              pure (.idx cached pushPath path)
          else if 0x90 ≤ opInt && opInt ≤ 0xaf then
            let cached := 0xa0 ≤ opInt
            let n := (opInt % 16).toNat
            pure (.ins cached n)
          else pure (.unsupported opInt)

private def coalesceLedger : List Step → List Step
  | [] => []
  | .ledger g ops₁ :: rest =>
      match coalesceLedger rest with
      | .ledger g' ops₂ :: rest' =>
          if g == g' then .ledger g (ops₁ ++ ops₂) :: rest'
          else .ledger g ops₁ :: .ledger g' ops₂ :: rest'
      | other => .ledger g ops₁ :: other
  | s :: rest => s :: coalesceLedger rest

/-! ## From Damp's ZKIR (`Damp.Zkir.IrSource`) to the model

The model interprets native field elements and the 32-byte digests of
`persistent_hash` only. The translation tracks the type of every register and
refuses (an error, never a silent skip) any instruction, operand type, input or
output type, or Impact opcode the model does not interpret. -/

/-- The type of a register in the model. -/
inductive RegTy where
  | native
  | bytes32
  deriving DecidableEq, Inhabited

/-- Registers: name, dense index, type. -/
private abbrev TEnv := List (String × Nat × RegTy)

private def tyOf (env : TEnv) : Damp.Zkir.Operand → Except String RegTy
  | .imm _ => pure .native
  | .var i =>
      match env.lookup i.toString with
      | some (_, t) => pure t
      | none => throw s!"unbound register {i}"

private def operandOf (env : TEnv) : Damp.Zkir.Operand → Except String Operand
  | .imm v => pure (.imm (intToFr v))
  | .var i =>
      match env.lookup i.toString with
      | some (k, _) => pure (.reg k)
      | none => throw s!"unbound register {i}"

/-- An operand the instruction `op` must read as a native field element. -/
private def nat (env : TEnv) (op : String) (o : Damp.Zkir.Operand) : Except String Operand := do
  match (← tyOf env o) with
  | .native => operandOf env o
  | .bytes32 => throw s!"{op}: operand {repr o} is a Bytes<32> value; DampBlaster's model interprets {op} on native field elements only"

private def nats (env : TEnv) (op : String) (os : List Damp.Zkir.Operand) : Except String (List Operand) :=
  os.mapM (nat env op)

private def toRawOp : Damp.Zkir.Operand → RawOp
  | .var i => .var i.toString
  | .imm v => .imm v

private def irTypeName : Damp.Zkir.IrType → String
  | .wire w => w.zkirName
  | .bytes n => s!"Bytes<{n}>"

private def refuse {α : Type} (what : String) : Except String α :=
  throw s!"{what} is outside DampBlaster's model (native field elements and persistent_hash digests only); refusing the circuit rather than ignoring it"

/-- `ckpt` is refused: Midnight may cut a call's transcript there and keep the
    part before it even when the part after it fails, which the model (where any
    failure fails the whole call) does not represent. -/
private def impactSupported : ImpactOp → Bool
  | .branch _ | .jmp _ | .ckpt | .unsupported _ => false
  | _ => true

private def impactName : ImpactOp → String
  | .branch _ => "branch"
  | .jmp _ => "jmp"
  | .ckpt => "ckpt"
  | .unsupported c => s!"opcode {c} (0x{String.ofList (Nat.toDigits 16 c.toNat)})"
  | _ => "?"

/-- The stack height after one Impact instruction, from height `h`, or `none` if
    it would read below the bottom. The model's VM stack holds only the contract
    state; the real one starts as `[context, effects, state]`, so an instruction
    that reaches below the state touches the call context or the effects. -/
private def impactHeight (h : Nat) : ImpactOp → Option Nat
  | .dup n => if n < h then some (h + 1) else none
  | .swap n => if n + 1 < h then some h else none
  | .pop | .popeq .. => if 1 ≤ h then some (h - 1) else none
  | .add | .sub | .lt | .eq | .and | .or | .member | .rem _ => if 2 ≤ h then some (h - 1) else none
  | .push .. | .pushNull _ => some (h + 1)
  | .addi _ | .subi _ | .neg | .size | .ckpt => if 1 ≤ h then some h else none
  | .idx _ pushPath path => if 1 ≤ h then some (if pushPath then h + 2 * path.length else h) else none
  | .idxStack _ => if 1 ≤ h then some h else none
  | .ins _ n => if 2 * n + 1 ≤ h then some (h - 2 * n) else none
  | .branch _ | .jmp _ | .unsupported _ => none

private def blockHeight : Nat → List ImpactOp → Option Nat
  | h, [] => some h
  | h, op :: ops => do blockHeight (← impactHeight h op) ops

/-- Every coalesced ledger block starts on the model's one-entry stack (the contract
    state), never reaches below it, and leaves exactly it. -/
private def checkBlocks : List Step → Except String Unit
  | [] => pure ()
  | .ledger _ ops :: rest =>
      match blockHeight 1 ops with
      | some 1 => checkBlocks rest
      | _ => refuse "an Impact program that touches the call context or the effects (or does not leave exactly the contract state on the stack)"
  | _ :: rest => checkBlocks rest

private structure TState where
  env : TEnv := []
  next : Nat := 0
  steps : List Step := []

private def TState.fresh (s : TState) (i : Damp.Zkir.Ident) (t : RegTy) : TState × Nat :=
  ({ s with env := (i.toString, s.next, t) :: s.env, next := s.next + 1 }, s.next)

private def TState.emit (s : TState) (st : Step) : TState := { s with steps := st :: s.steps }

private def translateInstr (s : TState) : Damp.Zkir.Instr → Except String TState
  | .assert c => return s.emit (.assert (← nat s.env "assert" c))
  | .constrainBits v n => return s.emit (.constrainBits (← nat s.env "constrain_bits" v) n)
  | .constrainToBoolean v => return s.emit (.constrainToBoolean (← nat s.env "constrain_to_boolean" v))
  | .constrainEq a b => return s.emit (.constrainEq (← nat s.env "constrain_eq" a) (← nat s.env "constrain_eq" b))
  | .condSelect o bit a b => do
      let bit ← nat s.env "cond_select" bit
      let ta ← tyOf s.env a
      let tb ← tyOf s.env b
      unless ta = tb do throw "cond_select: operands of different types"
      let (s, k) := s.fresh o ta
      return s.emit (.condSelect k bit (← operandOf s.env a) (← operandOf s.env b))
  | .copy o v => do
      let t ← tyOf s.env v
      let v ← operandOf s.env v
      let (s, k) := s.fresh o t
      return s.emit (.copy k v)
  | .testEq o a b => do
      let a ← nat s.env "test_eq" a
      let b ← nat s.env "test_eq" b
      let (s, k) := s.fresh o .native
      return s.emit (.testEq k a b)
  | .add o a b => do
      let a ← nat s.env "add" a
      let b ← nat s.env "add" b
      let (s, k) := s.fresh o .native
      return s.emit (.add k a b)
  | .mul o a b => do
      let a ← nat s.env "mul" a
      let b ← nat s.env "mul" b
      let (s, k) := s.fresh o .native
      return s.emit (.mul k a b)
  | .neg o a => do
      let a ← nat s.env "neg" a
      let (s, k) := s.fresh o .native
      return s.emit (.neg k a)
  | .not o a => do
      let a ← nat s.env "not" a
      let (s, k) := s.fresh o .native
      return s.emit (.not k a)
  | .lessThan o a b bits => do
      let a ← nat s.env "less_than" a
      let b ← nat s.env "less_than" b
      let (s, k) := s.fresh o .native
      return s.emit (.lessThan k a b bits)
  | .divModPowerOfTwo outs v bits => do
      let v ← nat s.env "div_mod_power_of_two" v
      match outs with
      | [q, r] =>
          let (s, kq) := s.fresh q .native
          let (s, kr) := s.fresh r .native
          return s.emit (.divModPowerOfTwo kq kr v bits)
      | _ => throw "div_mod_power_of_two must have 2 outputs"
  | .reconstituteField o d m bits => do
      let d ← nat s.env "reconstitute_field" d
      let m ← nat s.env "reconstitute_field" m
      let (s, k) := s.fresh o .native
      return s.emit (.reconstituteField k d m bits)
  | .transientHash o xs => do
      let xs ← nats s.env "transient_hash" xs
      let (s, k) := s.fresh o .native
      return s.emit (.transientHash k xs)
  | .persistentHash o al xs => do
      let xs ← nats s.env "persistent_hash" xs
      let al : List AlignAtom := al.map fun
        | .bytes n => .bytes n
        | .field => .field
        | .compress => .compress
      let (s, k) := s.fresh o .bytes32
      return s.emit (.persistentHash k al xs)
  | .bytesIntoNatives outs b => do
      unless (← tyOf s.env b) = .bytes32 do
        refuse "bytes_into_natives on a value that is not a persistent_hash digest"
      let b ← operandOf s.env b
      match outs with
      | [lo, hi] =>
          let (s, kl) := s.fresh lo .native
          let (s, kh) := s.fresh hi .native
          return s.emit (.bytesIntoNatives kl kh b)
      | _ => throw "bytes_into_natives on Bytes<32> must have 2 outputs"
  | .encode inp outs => do
      match (← tyOf s.env inp), outs with
      | .native, [o] =>
          let v ← operandOf s.env inp
          let (s, k) := s.fresh o .native
          return s.emit (.copy k v)
      | .bytes32, [lo, hi] =>
          let b ← operandOf s.env inp
          let (s, kl) := s.fresh lo .native
          let (s, kh) := s.fresh hi .native
          return s.emit (.bytesIntoNatives kl kh b)
      | _, _ => throw "encode: unexpected number of outputs"
  | .privateInput t o g => do
      unless t == .native do refuse s!"private_input of type {irTypeName t}"
      let g ← g.mapM (nat s.env "private_input guard")
      let (s, k) := s.fresh o .native
      return s.emit (.privateInput k g)
  | .publicInput t o g => do
      unless t == .native do refuse s!"public_input of type {irTypeName t}"
      let g ← g.mapM (nat s.env "public_input guard")
      let (s, k) := s.fresh o .native
      return s.emit (.publicInput k g)
  | .impact g inputs => do
      let g ← nat s.env "impact guard" g
      let _ ← nats s.env "impact" inputs
      let renv : RegEnv := s.env.map fun (n, k, _) => (n, k)
      let iop ← decodeImpactOp renv (inputs.map toRawOp)
      unless impactSupported iop do refuse s!"Impact instruction {impactName iop}"
      return s.emit (.ledger g [iop])
  | .output vs => return s.emit (.output (← nats s.env "output" vs))
  | i => refuse s!"ZKIR instruction {(Damp.Zkir.Instr.toJson i).getObjValD "op" |>.compress}"

/-- Translate a ZKIR circuit into the model, refusing what it does not interpret. -/
def ofIrSource (src : Damp.Zkir.IrSource) : Except String ZkirCircuit := do
  for (i, t) in src.inputs do
    unless t == .native do refuse s!"input {i} of type {irTypeName t}"
  for t in src.outputs do
    unless t == .native do refuse s!"output of type {irTypeName t}"
  unless src.outputsDeclared do
    throw "an output instruction does not list exactly the declared outputs"
  let mut s : TState := {}
  for (i, _) in src.inputs do
    s := (s.fresh i .native).1
  let inputCount := s.next
  for ins in src.instructions do
    s ← translateInstr s ins
  let steps := coalesceLedger s.steps.reverse
  checkBlocks steps
  pure { inputCount, regCount := s.next, steps }

/-- Parse ZKIR JSON (with Damp's reader, `Damp.Zkir.IrSource.parse`) and translate it. -/
def parseZkirJson (text : String) : Except String ZkirCircuit := do
  ofIrSource (← Damp.Zkir.IrSource.parse text)

end Parser
end DampBlaster
