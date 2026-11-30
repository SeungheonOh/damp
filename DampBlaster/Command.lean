import Lean
import DampBlaster.Zkir

/-!
# Importing `.zkir` circuits at elaboration time

`#zkir_file Name "path/to/circuit.zkir"` parses the ZKIR JSON at elaboration time and
defines `Name : DampBlaster.ZkirCircuit`.
-/

namespace DampBlaster
open Lean Elab Command

deriving instance ToExpr for Operand
deriving instance ToExpr for AlignAtom
deriving instance ToExpr for ImpactOp
deriving instance ToExpr for Step
deriving instance ToExpr for ZkirCircuit

def defineZkir (name : Name) (text : String) (ref : Syntax) : CommandElabM Unit := do
  let c ← match Parser.parseZkirJson text with
    | .ok c => pure c
    | .error e => throwErrorAt ref m!"invalid ZKIR: {e}"
  let declName := (← getCurrNamespace) ++ name
  let decl := Declaration.defnDecl {
    name := declName, levelParams := [], type := mkConst ``ZkirCircuit,
    value := toExpr c, hints := .abbrev, safety := .safe }
  withScope (fun sc => { sc with opts := maxRecDepth.set sc.opts 100000 }) <|
    liftCoreM <| withTheReader Core.Context (fun ctx => { ctx with maxRecDepth := 100000 }) <|
      addAndCompile decl

syntax (name := zkirFile) "#zkir_file " ident str : command

@[command_elab zkirFile]
def elabZkirFile : CommandElab := fun stx => do
  let some path := stx[2].isStrLit? | throwUnsupportedSyntax
  let text ← match ← (IO.FS.readFile path).toBaseIO with
    | .ok s => pure s
    | .error e => throwErrorAt stx[2] m!"cannot read '{path}': {e}"
  defineZkir stx[1].getId text stx[2]

end DampBlaster
