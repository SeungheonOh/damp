import Lean
import Damp.Lang.Syntax
import DampBlaster.Command
import DampBlaster.Spec
import DampBlaster.Trace
import DampBlaster.Privacy
import DampBlaster.Compile

/-!
# Live in-file verification UX for Damp contracts

Provides:
* Named ledger accessors (`count.before world`, `count.after l world`,
  `balances.after l world k`, `World.witnessHash32 world`, ...),
* Elaboration-time live compilation terms `zkir%`, `schema%`, `schema_of%`, and `run%`
  so behavioral proofs and `#blaster` checks can sit directly below `circuit`
  declarations and immediately update/disprove on any edit.
-/

namespace DampBlaster

/-! ## Named ledger field accessors -/

section Accessors

@[reducible] def _root_.Damp.Counter.before (c : Damp.Counter) (world : Query → Nat) : Nat :=
  World.cell world c.index

@[reducible] def _root_.Damp.Counter.after (c : Damp.Counter) (l : LedgerOverlay) (world : Query → Nat) : Nat :=
  l.cell world c.index

@[reducible] def _root_.Damp.Counter.inState (c : Damp.Counter) (st : ChainState) : Nat :=
  st.cell c.index 0

@[reducible] def _root_.Damp.Cell.before {α : Type} (c : Damp.Cell α) (world : Query → Nat) : Nat :=
  World.cell world c.index

@[reducible] def _root_.Damp.Cell.after {α : Type} (c : Damp.Cell α) (l : LedgerOverlay) (world : Query → Nat) : Nat :=
  l.cell world c.index

@[reducible] def _root_.Damp.Cell.inState {α : Type} (c : Damp.Cell α) (st : ChainState) : Nat :=
  st.cell c.index 0

@[reducible] def _root_.Damp.Map.before {κ ν : Type} (m : Damp.Map κ ν) (world : Query → Nat) (k : Nat) : Nat :=
  World.mapVal world m.index k

@[reducible] def _root_.Damp.Map.after {κ ν : Type} (m : Damp.Map κ ν) (l : LedgerOverlay) (world : Query → Nat) (k : Nat) : Nat :=
  l.mapVal world m.index k

@[reducible] def _root_.Damp.Map.hasBefore {κ ν : Type} (m : Damp.Map κ ν) (world : Query → Nat) (k : Nat) : Bool :=
  World.mapHas world m.index k

@[reducible] def _root_.Damp.Map.hasAfter {κ ν : Type} (m : Damp.Map κ ν) (l : LedgerOverlay) (world : Query → Nat) (k : Nat) : Bool :=
  l.mapHas world m.index k

@[reducible] def _root_.Damp.Map.sizeBefore {κ ν : Type} (m : Damp.Map κ ν) (world : Query → Nat) : Nat :=
  World.mapSize world m.index

@[reducible] def _root_.Damp.Map.sizeAfter {κ ν : Type} (m : Damp.Map κ ν) (l : LedgerOverlay) (world : Query → Nat) : Nat :=
  l.mapSize world m.index

@[reducible] def _root_.Damp.Map.valInState {κ ν : Type} (m : Damp.Map κ ν) (st : ChainState) (k : Nat) : Nat :=
  st.mVal m.index k 0

@[reducible] def _root_.Damp.Map.hasInState {κ ν : Type} (m : Damp.Map κ ν) (st : ChainState) (k : Nat) : Bool :=
  st.mHas m.index k

@[reducible] def World.witnessHash32 (world : Query → Nat) (idx : Nat := 0) : Nat :=
  World.phash world (AlignAtom.listCode [.bytes 32]) [world (.privInput idx), world (.privInput (idx + 1))]

@[reducible] def World.witnessHash32Hi (world : Query → Nat) (idx : Nat := 0) : Nat :=
  world (.phashHi (AlignAtom.listCode [.bytes 32]) [world (.privInput idx), world (.privInput (idx + 1))])

@[reducible] def World.witnessHash32Lo (world : Query → Nat) (idx : Nat := 0) : Nat :=
  world (.phashLo (AlignAtom.listCode [.bytes 32]) [world (.privInput idx), world (.privInput (idx + 1))])

@[reducible] def _root_.Damp.Counter.unchanged (c : Damp.Counter) (l : LedgerOverlay) (w : Query → Nat) : Prop :=
  c.after l w = c.before w

@[reducible] def _root_.Damp.Cell.unchanged {α : Type} (c : Damp.Cell α) (l : LedgerOverlay) (w : Query → Nat) : Prop :=
  c.after l w = c.before w

@[reducible] def _root_.Damp.Map.unchangedAt {κ ν : Type} (m : Damp.Map κ ν) (l : LedgerOverlay) (w : Query → Nat) (k : Nat) : Prop :=
  m.hasAfter l w k = m.hasBefore w k ∧ m.after l w k = m.before w k

@[reducible] def _root_.Damp.Map.beforeOrZero {κ ν : Type} (m : Damp.Map κ ν) (w : Query → Nat) (k : Nat) : Nat :=
  if m.hasBefore w k then m.before w k else 0

@[reducible] def priv (w : Query → Nat) (i : Nat) : Nat := w (.privInput i)

@[reducible] def pub (w : Query → Nat) (i : Nat) : Nat := w (.pubInput i)

@[reducible] def thash (w : Query → Nat) (xs : List Nat) : Nat := w (.thash xs)

@[reducible] def witnessHash32 (w : Query → Nat) (idx : Nat := 0) : Nat :=
  World.witnessHash32 w idx

@[reducible] def witnessHash32Hi (w : Query → Nat) (idx : Nat := 0) : Nat :=
  World.witnessHash32Hi w idx

@[reducible] def witnessHash32Lo (w : Query → Nat) (idx : Nat := 0) : Nat :=
  World.witnessHash32Lo w idx

@[reducible] def same {α : Type} (f : (Query → Nat) → α) (w₁ w₂ : Query → Nat) : Prop :=
  f w₁ = f w₂

@[reducible] def both (P : (Query → Nat) → Prop) (w₁ w₂ : Query → Nat) : Prop :=
  P w₁ ∧ P w₂

end Accessors

/-! ## First-order specification wrapper (`CircuitCall`) -/

/-- A compiled circuit call (`schema`, `zkir`, `inputs`) with plain-Lean specification
    combinators (`ensures`, `alwaysFails`, `succeedsWith`, `neverDiscloses`, ...). -/
structure CircuitCall where
  schema : List FieldKind
  zkir : ZkirCircuit
  inputs : List Nat

namespace CircuitCall

@[reducible] def run (c : CircuitCall) (w : Query → Nat) : Result :=
  execute c.schema c.zkir c.inputs w

@[reducible] def ensures (c : CircuitCall)
    (P : (Query → Nat) → LedgerOverlay → List Nat → Prop) : Prop :=
  ∀ w : Query → Nat, World.WF w → (c.run w).onSuccess (P w)

@[reducible] def ensuresWhen (c : CircuitCall)
    (pre : (Query → Nat) → Prop)
    (P : (Query → Nat) → LedgerOverlay → List Nat → Prop) : Prop :=
  ∀ w : Query → Nat, World.WF w → pre w → (c.run w).onSuccess (P w)

@[reducible] def alwaysFails (c : CircuitCall) : Prop :=
  ∀ w : Query → Nat, World.WF w → (c.run w).isFailure

@[reducible] def alwaysFailsWhen (c : CircuitCall)
    (pre : (Query → Nat) → Prop) : Prop :=
  ∀ w : Query → Nat, World.WF w → pre w → (c.run w).isFailure

@[reducible] def succeedsWith (c : CircuitCall)
    (pre : (Query → Nat) → Prop)
    (P : (Query → Nat) → LedgerOverlay → List Nat → Prop) : Prop :=
  ∀ w : Query → Nat, World.WF w → pre w → (c.run w).succeedsWith (P w)

@[reducible] def neverDiscloses (c : CircuitCall) (c₂ : CircuitCall := c) : Prop :=
  ∀ w₁ w₂ : Query → Nat, World.WF w₁ → World.WF w₂ → World.samePublic w₁ w₂ →
    (c.run w₁).nonDisclosingWithOutputs (c₂.run w₂)

@[reducible] def neverDisclosesOnChain (c : CircuitCall) (c₂ : CircuitCall := c) : Prop :=
  ∀ w₁ w₂ : Query → Nat, World.WF w₁ → World.WF w₂ → World.samePublic w₁ w₂ →
    (c.run w₁).nonDisclosing (c₂.run w₂)

@[reducible] def neverDisclosesWhen (c : CircuitCall)
    (cond : (Query → Nat) → (Query → Nat) → Prop) (c₂ : CircuitCall := c) : Prop :=
  ∀ w₁ w₂ : Query → Nat, World.WF w₁ → World.WF w₂ → World.samePublic w₁ w₂ →
    cond w₁ w₂ → (c.run w₁).nonDisclosingWithOutputs (c₂.run w₂)

@[reducible] def stronglyHides (c : CircuitCall) (c₂ : CircuitCall := c) : Prop :=
  ∀ w₁ w₂ : Query → Nat, World.WF w₁ → World.WF w₂ → World.sameExceptPriv w₁ w₂ →
    (c.run w₁).strongNonDisclosing (c₂.run w₂)

@[reducible] def stronglyHidesWhen (c : CircuitCall)
    (cond : (Query → Nat) → (Query → Nat) → Prop) (c₂ : CircuitCall := c) : Prop :=
  ∀ w₁ w₂ : Query → Nat, World.WF w₁ → World.WF w₂ → World.sameExceptPriv w₁ w₂ →
    cond w₁ w₂ → (c.run w₁).strongNonDisclosing (c₂.run w₂)

@[reducible] def relates (c : CircuitCall)
    (P : (Query → Nat) → LedgerOverlay → List Nat → (Query → Nat) → LedgerOverlay → List Nat → Prop)
    (c₂ : CircuitCall := c) : Prop :=
  ∀ w₁ w₂ : Query → Nat, World.WF w₁ → World.WF w₂ → World.samePublic w₁ w₂ →
    (c.run w₁).relates (c₂.run w₂) (fun l₁ o₁ l₂ o₂ => P w₁ l₁ o₁ w₂ l₂ o₂)

@[reducible] def bothSucceedWith (c : CircuitCall)
    (cond : (Query → Nat) → (Query → Nat) → Prop)
    (P : (Query → Nat) → LedgerOverlay → List Nat → (Query → Nat) → LedgerOverlay → List Nat → Prop)
    (c₂ : CircuitCall := c) : Prop :=
  ∀ w₁ w₂ : Query → Nat, World.WF w₁ → World.WF w₂ → World.samePublic w₁ w₂ →
    cond w₁ w₂ → (c.run w₁).bothSucceedWith (c₂.run w₂) (fun l₁ o₁ l₂ o₂ => P w₁ l₁ o₁ w₂ l₂ o₂)

end CircuitCall

/-! ## Elaboration-time live circuit & schema compilation (`zkir%`, `schema%`, `run%`, `call%`) -/

declare_syntax_cat blasterOpt
syntax "(" &"noOpt" ")" : blasterOpt
syntax "(" &"O2" ")" : blasterOpt
syntax "(" &"O3" ")" : blasterOpt
syntax "(" &"ledgerOpt" ")" : blasterOpt
syntax "(" &"O2" &"ledgerOpt" ")" : blasterOpt
syntax "(" &"O3" &"ledgerOpt" ")" : blasterOpt

syntax (name := blasterZkirTerm) "zkir% " (blasterOpt)? ident : term
syntax (name := blasterSchemaTerm) "schema%" : term
syntax (name := blasterSchemaOfTerm) "schema_of% " ident : term
syntax (name := blasterRunTerm) "run% " (blasterOpt)? ident ppSpace term:arg ppSpace term:arg : term
syntax (name := blasterCallTerm) "call% " (blasterOpt)? ident (ppSpace term:arg)? : term

namespace ElabLive
open Lean Elab Term Meta

deriving instance ToExpr for FieldKind
deriving instance ToExpr for Damp.OptLevel

private def parseBlasterOpt (opt? : Option (TSyntax `blasterOpt)) :
    TermElabM (Damp.OptLevel × Bool × String) :=
  match opt? with
  | none => pure (.default, false, "default")
  | some o =>
      match o with
      | `(blasterOpt| (noOpt)) => pure (.none, false, "noOpt")
      | `(blasterOpt| (O2)) => pure (.full, false, "O2")
      | `(blasterOpt| (O3)) => pure (.max, false, "O3")
      | `(blasterOpt| (ledgerOpt)) => pure (.default, true, "ledgerOpt")
      | `(blasterOpt| (O2 ledgerOpt)) => pure (.full, true, "O2_ledgerOpt")
      | `(blasterOpt| (O3 ledgerOpt)) => pure (.max, true, "O3_ledgerOpt")
      | _ => throwUnsupportedSyntax

private unsafe def evalCompileUnsafe (level : Damp.OptLevel) (useLedgerOpt : Bool)
    (circName : Name) : TermElabM (Except String ZkirCircuit) := do
  let ty := mkApp2 (mkConst ``Except [Level.zero, Level.zero])
    (mkConst ``String) (mkConst ``ZkirCircuit)
  let expr := mkApp3 (mkConst ``DampBlaster.compileCircuit)
    (toExpr level) (toExpr useLedgerOpt) (mkConst circName)
  evalExpr (Except String ZkirCircuit) ty expr

@[implemented_by evalCompileUnsafe]
private opaque evalCompile (level : Damp.OptLevel) (useLedgerOpt : Bool)
    (circName : Name) : TermElabM (Except String ZkirCircuit)

private unsafe def evalSchemaUnsafe (fieldsName : Name) : TermElabM (Except String (List FieldKind)) := do
  let ty := mkApp2 (mkConst ``Except [Level.zero, Level.zero]) (mkConst ``String)
    (mkApp (mkConst ``List [Level.zero]) (mkConst ``FieldKind))
  let expr := mkApp (mkConst ``DampBlaster.schemaOf) (mkConst fieldsName)
  evalExpr (Except String (List FieldKind)) ty expr

@[implemented_by evalSchemaUnsafe]
private opaque evalSchema (fieldsName : Name) : TermElabM (Except String (List FieldKind))

/-- Resolve `c` to `(circName, circNamespace)` where `circName : Damp.IR.Circuit`. -/
private def resolveCircuitName (c : Ident) : TermElabM (Name × Name) := do
  let env ← getEnv
  -- First try `<id>.circuit` via standard resolution of `c` -> `...c` -> `...c.circuit`.
  try
    let baseName ← realizeGlobalConstNoOverload c
    let circName := baseName ++ `circuit
    if env.contains circName then
      return (circName, baseName.getPrefix)
    -- Maybe `c` itself is already a `Damp.IR.Circuit` (e.g. `inc.circuit`).
    let info ← getConstInfo baseName
    if info.type.isConstOf ``Damp.IR.Circuit then
      let ns :=
        if baseName.getString! == "circuit" then baseName.getPrefix.getPrefix
        else baseName.getPrefix
      return (baseName, ns)
    throwErrorAt c m!"'{c}' is neither a Damp circuit nor a `Damp.IR.Circuit`"
  catch _ =>
    let circIdent := mkIdentFrom c (c.getId ++ `circuit)
    let circName ← realizeGlobalConstNoOverload circIdent
    return (circName, circName.getPrefix.getPrefix)

private def mkSchemaExpr (fieldsName? : Option Name) : TermElabM Expr := do
  match fieldsName? with
  | none => return toExpr ([] : List FieldKind)
  | some fieldsName =>
      let auxName := fieldsName ++ `_blasterSchema
      if (← getEnv).contains auxName then
        return mkConst auxName
      let schema ← match ← withTheReader Core.Context (fun ctx => { ctx with maxRecDepth := 100000 }) <|
          evalSchema fieldsName with
        | .ok s => pure s
        | .error e => throwError m!"cannot verify with DampBlaster: {e}"
      let valExpr := toExpr schema
      try
        addDecl <| Declaration.defnDecl {
          name := auxName
          levelParams := []
          type := mkApp (mkConst ``List [Level.zero]) (mkConst ``FieldKind)
          value := valExpr
          hints := .abbrev
          safety := .safe
        }
        return mkConst auxName
      catch _ =>
        return valExpr

private def findLedgerFieldsInNs (ns : Name) : TermElabM (Option Name) := do
  let env ← getEnv
  let candidate := ns ++ `ledgerFields
  if env.contains candidate then return some candidate
  let cur ← getCurrNamespace
  let curCandidate := cur ++ `ledgerFields
  if env.contains curCandidate then return some curCandidate
  return none

private def mkZkirExpr (ref : Syntax) (opt? : Option (TSyntax `blasterOpt)) (c : Ident) :
    TermElabM (Expr × Name) := do
  let (level, useLedgerOpt, tag) ← parseBlasterOpt opt?
  let (circName, ns) ← resolveCircuitName c
  let auxName := circName ++ Name.mkSimple s!"_blasterZkir_{tag}"
  if (← getEnv).contains auxName then
    return (mkConst auxName, ns)
  let res ← withTheReader Core.Context (fun ctx => { ctx with maxRecDepth := 100000 }) <|
    evalCompile level useLedgerOpt circName
  let zkir ← match res with
    | .ok z => pure z
    | .error e => throwErrorAt ref m!"failed to compile '{c}' for Blaster: {e}"
  let valExpr := toExpr zkir
  try
    addDecl <| Declaration.defnDecl {
      name := auxName
      levelParams := []
      type := mkConst ``ZkirCircuit
      value := valExpr
      hints := .abbrev
      safety := .safe
    }
    return (mkConst auxName, ns)
  catch _ =>
    return (valExpr, ns)

@[term_elab blasterZkirTerm]
def elabZkirTerm : TermElab := fun stx expectedType? => do
  let opt? : Option (TSyntax `blasterOpt) :=
    if stx[1].isNone then none else some ⟨stx[1][0]⟩
  let c : Ident := ⟨stx[2]⟩
  let (zkirExpr, _) ← mkZkirExpr c opt? c
  ensureHasType expectedType? zkirExpr

@[term_elab blasterSchemaTerm]
def elabSchemaTerm : TermElab := fun _stx expectedType? => do
  let ns ← getCurrNamespace
  let fieldsName? ← findLedgerFieldsInNs ns
  let e ← mkSchemaExpr fieldsName?
  ensureHasType expectedType? e

@[term_elab blasterSchemaOfTerm]
def elabSchemaOfTerm : TermElab := fun stx expectedType? => do
  let id : Ident := ⟨stx[1]⟩
  let fieldsName ← realizeGlobalConstNoOverload id
  let e ← mkSchemaExpr (some fieldsName)
  ensureHasType expectedType? e

@[term_elab blasterRunTerm]
def elabRunTerm : TermElab := fun stx expectedType? => do
  let opt? : Option (TSyntax `blasterOpt) :=
    if stx[1].isNone then none else some ⟨stx[1][0]⟩
  let c : Ident := ⟨stx[2]⟩
  let inputsStx : Term := ⟨stx[3]⟩
  let worldStx : Term := ⟨stx[4]⟩
  let (zkirExpr, ns) ← mkZkirExpr c opt? c
  let fieldsName? ← findLedgerFieldsInNs ns
  let schemaExpr ← mkSchemaExpr fieldsName?
  let inputsExpr ← elabTermEnsuringType inputsStx
    (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat))
  let worldExpr ← elabTermEnsuringType worldStx
    (mkForall `q .default (mkConst ``Query) (mkConst ``Nat))
  let res := mkApp4 (mkConst ``DampBlaster.execute) schemaExpr zkirExpr inputsExpr worldExpr
  ensureHasType expectedType? res

@[term_elab blasterCallTerm]
def elabCallTerm : TermElab := fun stx expectedType? => do
  let opt? : Option (TSyntax `blasterOpt) :=
    if stx[1].isNone then none else some ⟨stx[1][0]⟩
  let c : Ident := ⟨stx[2]⟩
  let (zkirExpr, ns) ← mkZkirExpr c opt? c
  let fieldsName? ← findLedgerFieldsInNs ns
  let schemaExpr ← mkSchemaExpr fieldsName?
  let inputsExpr ←
    if stx[3].isNone then
      pure (toExpr ([] : List Nat))
    else
      let inputsStx : Term := ⟨stx[3][0]⟩
      elabTermEnsuringType inputsStx (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat))
  let res := mkApp3 (mkConst ``DampBlaster.CircuitCall.mk) schemaExpr zkirExpr inputsExpr
  ensureHasType expectedType? res

end ElabLive

end DampBlaster
