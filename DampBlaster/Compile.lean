import Damp.Compile.Build
import Damp.Lang.Ledger
import DampBlaster.Zkir
import DampBlaster.Ledger

/-!
# In-memory Damp IR → ZkirCircuit compiler

Compiles a `Damp.IR.Circuit` at a chosen `OptLevel` directly in Lean (without
writing `.zkir` files to disk) into a `DampBlaster.ZkirCircuit`, and derives the
`List FieldKind` ledger schema from `Damp.LedgerField` declarations.
-/

namespace DampBlaster

/-- Convert Damp's `LedgerField` declarations into the slot schema expected by
    the verify-mode Impact VM. Ledger ADTs the model does not represent (maps of
    ADTs, lists, Merkle trees) are refused: modelling them as something else
    would make every run that touches them fail, and every safety property about
    such a circuit vacuously true. -/
def schemaOf (fields : List Damp.LedgerField) : Except String (List FieldKind) :=
  fields.mapM fun f =>
    match f.kind with
    | .cell sh => pure (.cell sh.aligns.length)
    | .counter => pure (.cell 1)
    | .map key valShape =>
        if key.aligns.length = 1 then pure (.map valShape.aligns.length)
        else throw s!"ledger field '{f.name}' is a Map whose keys are not a single atom, which DampBlaster's ledger model does not represent"
    | .set elem =>
        if elem.aligns.length = 1 then pure .set
        else throw s!"ledger field '{f.name}' is a Set whose elements are not a single atom, which DampBlaster's ledger model does not represent"
    | .mapOf _ _ | .list _ | .merkleTree _ _ | .historicMerkleTree _ _ =>
        throw s!"ledger field '{f.name}' is a Map of ledger ADTs, a List or a Merkle tree, which DampBlaster's ledger model does not represent"

/-- Compile a `Damp.IR.Circuit` using Damp's own optimizer + ZKIR emitter and
    translate it into a `ZkirCircuit` for Blaster symbolic execution
    (`Parser.ofIrSource`, which refuses what the model does not interpret). -/
def compileCircuit (level : Damp.OptLevel := .default) (ledgerOpt : Bool := false)
    (c : Damp.IR.Circuit) : Except String ZkirCircuit := do
  let c' := Damp.buildPassWith level ledgerOpt c
  let src ← Damp.Emit.circuit c'
  Parser.ofIrSource src

end DampBlaster
