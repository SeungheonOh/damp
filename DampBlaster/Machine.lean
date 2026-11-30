import DampBlaster.Ledger

/-!
# Symbolic ZKIR + verify-mode Impact VM interpreter

Executes a parsed `ZkirCircuit` symbolically over concrete `steps : List Step`.
Every symbolic value passed across recursive helpers is boxed in `Box` so Blaster
completely unrolls execution into an expression tree over `inputs` and `world`.
-/

namespace DampBlaster

/-- Register contents: native field element (`< FR`) or 256-bit digest from `persistent_hash`. -/
inductive RegVal where
  | native (x : Nat)
  | bytes32 (lo hi : Nat)
  deriving Inhabited

/-- Outcome of executing a ZKIR circuit against on-chain verify-mode Impact VM. -/
inductive Result where
  | success (ledger : LedgerOverlay) (outputs : List Nat)
  | fail
  | unsupported
  deriving Inhabited

private def getReg : List RegVal → Nat → RegVal
  | [], _ => .native 0
  | v :: _, 0 => v
  | _ :: vs, n + 1 => getReg vs n

private def setReg : List RegVal → Nat → Box RegVal → List RegVal
  | [], _, _ => []
  | _ :: vs, 0, ⟨v⟩ => v :: vs
  | v :: vs, n + 1, x => v :: setReg vs n x

private def evalNative (regs : List RegVal) : Box Operand → Option Nat
  | ⟨.imm v⟩ => some v
  | ⟨.reg idx⟩ =>
      match getReg regs idx with
      | .native x => some x
      | .bytes32 _ _ => none

private def evalNativeForce (regs : List RegVal) (op : Box Operand) : Nat :=
  match evalNative regs op with
  | some x => x
  | none => 0

private def evalNatives (regs : List RegVal) : List Operand → Option (List Nat)
  | [] => some []
  | o :: os =>
      match evalNative regs ⟨o⟩, evalNatives regs os with
      | some x, some xs => some (x :: xs)
      | _, _ => none

private def evalGuardOpt (regs : List RegVal) : Option Operand → Option Bool
  | none => some true
  | some g =>
      match evalNative regs ⟨g⟩ with
      | some 0 => some false
      | some 1 => some true
      | _ => none

/-- Which acceptance the model decides.
    * `circuit` (the default): what the circuit's constraints enforce, which is
      what a malicious prover must satisfy. An `assert c` only constrains `c ≠ 0`
      (`assert_non_zero`), and a `private_input`/`public_input` whose guard is off
      is an unconstrained cell (`Query.free`).
    * `preprocess`: what Midnight's `preprocess` (and Damp's `IrSource.run`)
      checks, i.e. what an honest prover's run satisfies: `assert c` needs `c = 1`,
      an inactive read is 0 and a guard must be 0 or 1. -/
inductive Mode where
  | circuit
  | preprocess
  deriving DecidableEq, Inhabited

inductive MachineState where
  | running (regs : List RegVal) (ledger : LedgerOverlay) (outputs : List Nat) (privIdx pubIdx : Nat)
  | halted (r : Result)

private def execStep (mode : Mode) (schema : List FieldKind) (world : Query → Nat) (step : Step)
    (regs : List RegVal) (ledger : LedgerOverlay) (outputs : List Nat) (privIdx pubIdx : Nat) :
    MachineState :=
  match step with
  | .constrainBits v bits =>
      match evalNative regs ⟨v⟩ with
      | some x =>
          if Fr.fitsBitsB x bits then .running regs ledger outputs privIdx pubIdx
          else .halted .fail
      | none => .halted .fail
  | .constrainToBoolean v =>
      match evalNative regs ⟨v⟩ with
      | some 0 | some 1 => .running regs ledger outputs privIdx pubIdx
      | _ => .halted .fail
  | .constrainEq a b =>
      match evalNative regs ⟨a⟩, evalNative regs ⟨b⟩ with
      | some x, some y =>
          if x = y then .running regs ledger outputs privIdx pubIdx
          else .halted .fail
      | _, _ => .halted .fail
  | .assert c =>
      match mode, evalNative regs ⟨c⟩ with
      | .preprocess, some 1 => .running regs ledger outputs privIdx pubIdx
      | .circuit, some x =>
          if x = 0 then .halted .fail else .running regs ledger outputs privIdx pubIdx
      | _, _ => .halted .fail
  | .condSelect out bit a b =>
      match evalNative regs ⟨bit⟩, getReg regs 0 with
      | some bitVal, _ =>
          let evalVal (op : Operand) : Option RegVal :=
            match op with
            | .imm v => some (.native v)
            | .reg idx => some (getReg regs idx)
          match evalVal a, evalVal b with
          | some (.native x), some (.native y) =>
              if bitVal = 1 then
                .running (setReg regs out ⟨.native x⟩) ledger outputs privIdx pubIdx
              else if bitVal = 0 then
                .running (setReg regs out ⟨.native y⟩) ledger outputs privIdx pubIdx
              else .halted .fail
          | some (.bytes32 lx hx), some (.bytes32 ly hy) =>
              if bitVal = 1 then
                .running (setReg regs out ⟨.bytes32 lx hx⟩) ledger outputs privIdx pubIdx
              else if bitVal = 0 then
                .running (setReg regs out ⟨.bytes32 ly hy⟩) ledger outputs privIdx pubIdx
              else .halted .fail
          | _, _ => .halted .fail
      | none, _ => .halted .fail
  | .copy out v =>
      let rv := match v with
        | .imm x => RegVal.native x
        | .reg idx => getReg regs idx
      .running (setReg regs out ⟨rv⟩) ledger outputs privIdx pubIdx
  | .testEq out a b =>
      match evalNative regs ⟨a⟩, evalNative regs ⟨b⟩ with
      | some x, some y =>
          .running (setReg regs out ⟨.native (if x = y then 1 else 0)⟩) ledger outputs privIdx pubIdx
      | _, _ => .halted .fail
  | .add out a b =>
      match evalNative regs ⟨a⟩, evalNative regs ⟨b⟩ with
      | some x, some y =>
          .running (setReg regs out ⟨.native (Fr.add x y)⟩) ledger outputs privIdx pubIdx
      | _, _ => .halted .fail
  | .mul out a b =>
      match evalNative regs ⟨a⟩, evalNative regs ⟨b⟩ with
      | some x, some y =>
          .running (setReg regs out ⟨.native (Fr.mul x y)⟩) ledger outputs privIdx pubIdx
      | _, _ => .halted .fail
  | .neg out a =>
      match evalNative regs ⟨a⟩ with
      | some x =>
          .running (setReg regs out ⟨.native (Fr.neg x)⟩) ledger outputs privIdx pubIdx
      | none => .halted .fail
  | .not out a =>
      match evalNative regs ⟨a⟩ with
      | some 0 => .running (setReg regs out ⟨.native 1⟩) ledger outputs privIdx pubIdx
      | some 1 => .running (setReg regs out ⟨.native 0⟩) ledger outputs privIdx pubIdx
      | _ => .halted .fail
  | .lessThan out a b bits =>
      match evalNative regs ⟨a⟩, evalNative regs ⟨b⟩ with
      | some x, some y =>
          if Fr.fitsBitsB x bits && Fr.fitsBitsB y bits then
            .running (setReg regs out ⟨.native (if x < y then 1 else 0)⟩) ledger outputs privIdx pubIdx
          else .halted .fail
      | _, _ => .halted .fail
  | .divModPowerOfTwo qOut rOut v bits =>
      match evalNative regs ⟨v⟩ with
      | some x =>
          if bits ≤ 248 then
            let q := (x / 2 ^ bits) % FR
            let r := (x % 2 ^ bits) % FR
            let regs' := setReg (setReg regs qOut ⟨.native q⟩) rOut ⟨.native r⟩
            .running regs' ledger outputs privIdx pubIdx
          else .halted .fail
      | none => .halted .fail
  | .reconstituteField out d m bits =>
      match evalNative regs ⟨d⟩, evalNative regs ⟨m⟩ with
      | some x, some y =>
          if 0 < bits ∧ bits ≤ 248 ∧ y < 2 ^ bits ∧ x * 2 ^ bits + y < FR then
            .running (setReg regs out ⟨.native (x * 2 ^ bits + y)⟩) ledger outputs privIdx pubIdx
          else .halted .fail
      | _, _ => .halted .fail
  | .transientHash out xs =>
      match evalNatives regs xs with
      | some vals =>
          let h := world (.thash vals)
          .running (setReg regs out ⟨.native h⟩) ledger outputs privIdx pubIdx
      | none => .halted .fail
  | .persistentHash out align xs =>
      match evalNatives regs xs with
      | some vals =>
          match packAlignedWith true align vals with
          | some _ =>
              let code := AlignAtom.listCode align
              let lo := world (.phashLo code vals)
              let hi := world (.phashHi code vals)
              .running (setReg regs out ⟨.bytes32 lo hi⟩) ledger outputs privIdx pubIdx
          | none => .halted .fail
      | none => .halted .fail
  | .bytesIntoNatives loOut hiOut bOp =>
      match bOp with
      | .reg idx =>
          match getReg regs idx with
          | .bytes32 lo hi =>
              let regs' := setReg (setReg regs loOut ⟨.native lo⟩) hiOut ⟨.native hi⟩
              .running regs' ledger outputs privIdx pubIdx
          | .native _ => .halted .fail
      | .imm _ => .halted .fail
  | .privateInput out guard =>
      match mode, evalGuardOpt regs guard with
      | _, some true =>
          let x := world (.privInput privIdx)
          if x < FR then
            .running (setReg regs out ⟨.native x⟩) ledger outputs (privIdx + 1) pubIdx
          else .halted .fail
      | .preprocess, some false =>
          .running (setReg regs out ⟨.native 0⟩) ledger outputs privIdx pubIdx
      | .preprocess, none => .halted .fail
      | .circuit, _ =>
          let x := world (.free out)
          if x < FR then .running (setReg regs out ⟨.native x⟩) ledger outputs privIdx pubIdx
          else .halted .fail
  | .publicInput out guard =>
      match mode, evalGuardOpt regs guard with
      | _, some true =>
          let x := world (.pubInput pubIdx)
          if x < FR then
            .running (setReg regs out ⟨.native x⟩) ledger outputs privIdx (pubIdx + 1)
          else .halted .fail
      | .preprocess, some false =>
          .running (setReg regs out ⟨.native 0⟩) ledger outputs privIdx pubIdx
      | .preprocess, none => .halted .fail
      | .circuit, _ =>
          let x := world (.free out)
          if x < FR then .running (setReg regs out ⟨.native x⟩) ledger outputs privIdx pubIdx
          else .halted .fail
  | .ledger guard ops =>
      match evalNative regs ⟨guard⟩ with
      | some 0 => .running regs ledger outputs privIdx pubIdx
      | some 1 =>
          match execLedgerBlock schema world (evalNativeForce regs) ops ledger with
          | some ledger' => .running regs ledger' outputs privIdx pubIdx
          | none => .halted .fail
      | _ => .halted .fail
  | .output vs =>
      match evalNatives regs vs with
      | some xs => .running regs ledger (outputs ++ xs) privIdx pubIdx
      | none => .halted .fail
  | .unsupported _ => .halted .unsupported

/-- Single-armed structural recursion over `steps` so Blaster unrolls execution
    completely without generating a large multi-case equation lemma. -/
def execSteps (mode : Mode) (schema : List FieldKind) (world : Query → Nat) (steps : List Step)
    (regs : Box (List RegVal)) (ledger : Box LedgerOverlay) (outputs : Box (List Nat))
    (privIdx pubIdx : Nat) : Result :=
  match steps, regs, ledger, outputs with
  | [], _, ⟨ow⟩, ⟨outs⟩ => .success ow outs
  | s :: rest, ⟨rs⟩, ⟨ow⟩, ⟨outs⟩ =>
      match execStep mode schema world s rs ow outs privIdx pubIdx with
      | .running regs' ledger' outputs' privIdx' pubIdx' =>
          execSteps mode schema world rest ⟨regs'⟩ ⟨ledger'⟩ ⟨outputs'⟩ privIdx' pubIdx'
      | .halted r => r

private def initRegs (inputs : List Nat) (regCount : Nat) : List RegVal :=
  let ins := inputs.map RegVal.native
  let pad := List.replicate (regCount - inputs.length) (RegVal.native 0)
  ins ++ pad

private def allFrB : List Nat → Bool
  | [] => true
  | x :: xs => decide (x < FR) && allFrB xs

/-- Execute a compiled ZKIR circuit on `inputs` against `world` (by default under
    the circuit's constraints, `Mode.circuit`). -/
def execute (schema : List FieldKind) (c : ZkirCircuit) (inputs : List Nat) (world : Query → Nat)
    (mode : Mode := .circuit) : Result :=
  if inputs.length = c.inputCount && allFrB inputs then
    execSteps mode schema world c.steps ⟨initRegs inputs c.regCount⟩ ⟨LedgerOverlay.empty⟩ ⟨[]⟩ 0 0
  else .fail

end DampBlaster
