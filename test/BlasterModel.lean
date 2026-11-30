/-
Differential test of DampBlaster's model (`DampBlaster.execute`) against Damp's
executor specification (`Damp.Exec`, with the ledger VM model
`Damp.Ledger.oracles` and the real hashes `Damp.Crypto.prims`).

For every circuit of the native example contracts that DampBlaster accepts, at
every optimization level, random calls (inputs, witness answers and initial
ledger states, biased towards range boundaries) are run through both:

* Damp: `Exec.run` on the circuit as optimized at that level. On success it
  gives the private transcript, the ledger reads (public transcript outputs),
  the outputs and the final ledger state. On failure the statements are
  replayed one by one to recover the transcripts read before the failure.
* DampBlaster: `execute` (in `Mode.preprocess`, which must agree exactly, and in
  `Mode.circuit`, which must accept every call Damp accepts, with the same
  outputs; the calls it accepts beyond those are counted and printed) on the
  circuit compiled at that level, with a `world`
  answering the initial ledger state from the same state, the transcripts
  from Damp's, and the hash queries from the real hashes.

Compared: success or failure, the outputs, and the final value of every ledger
slot (cells, map entries present before or written, membership, sizes). Each
successful call is also replayed with each ledger read changed (a prover
claiming a wrong value), which the real system rejects (the on-chain `popeq`
fails): DampBlaster must fail too.

Run with `test/blaster-model.sh` (`lake env lean --run test/BlasterModel.lean`).
-/
import DampBlaster.Compile
import DampBlaster.Machine
import Damp.Executor.Spec
import Damp.Ledger.Query
import Damp.Crypto.Prims
import Examples.Step
import Examples.Counter
import Examples.Shapes
import Examples.Loops
import Examples.Bytes
import Examples.Extras
import Examples.Vault
import Examples.Notes
import Examples.Structures
import Examples.StructuresNested
import Examples.Tuned
import Examples.Tokens
import Examples.CryptoHashes

open Damp Damp.IR Damp.Ledger

namespace BlasterModelTest

def contracts : List Contract :=
  [Examples.Step.contract, Examples.Counter.contract, Examples.Shapes.contract,
   Examples.Loops.contract, Examples.Bytes.contract, Examples.Extras.contract,
   Examples.Vault.contract, Examples.Notes.contract, Examples.Structures.contract,
   Examples.StructuresNested.contract, Examples.Tuned.contract, Examples.Tokens.contract,
   Examples.CryptoHashes.contract]

def levels : List (String × OptLevel × Bool) :=
  [("noOpt", .none, false), ("default", .default, false), ("O2", .full, false),
   ("O3", .max, false), ("ledgerOpt", .default, true), ("O3 ledgerOpt", .max, true)]

/-! ## Random values -/

def rand (n : Nat) : IO Nat := if n = 0 then pure 0 else IO.rand 0 (n - 1)

/-- A value below `2 ^ bits` (`none`: a field element), biased towards boundaries;
    with `over`, sometimes just out of range. -/
def genBits (bits : Option Nat) (over : Bool) : IO Nat := do
  let top := match bits with | some b => 2 ^ b | none => Fr.modulus
  let c ← rand 10
  let v ← match c with
    | 0 => pure 0
    | 1 => pure 1
    | 2 => rand (min top 4)
    | 3 => pure (top - 1)
    | 4 => pure (top / 2)
    | 5 => if over && top < Fr.modulus then pure top else rand top
    | 6 => if over then rand Fr.modulus else rand top
    | _ => rand (min top 300)
  pure (v % Fr.modulus)

def rangeBits : Option Range → Option Nat
  | none => none
  | some .zero => some 0
  | some .bool => some 1
  | some (.bits n) => some n
  | some (.below _ w) => some w

def genRanged (r : Option Range) : IO Nat := do
  let v ← genBits (rangeBits r) true
  match r with
  | some (.below b _) => do
      let c ← rand 4
      pure (if c = 0 then b else if c = 1 then b - 1 else v)
  | _ => pure v

/-- A ledger atom of a primitive type, within its type. -/
def genTy : Ty → IO Nat
  | .field => genBits none false
  | .bool => rand 2
  | .uint max => do
      let c ← rand 4
      if c = 0 then pure max else rand (min (max + 1) 1000)
  | .bytes n => genBits (some (8 * n)) false
  | .enum max => rand (max + 1)
  | .zkir _ => pure 0

/-! ## Ledger states -/

def keys : List Nat := [0, 1, 2, 3]

def genAV (sh : Shape) : IO AV := do
  let atoms ← sh.tys.mapM genTy
  pure ⟨sh.aligns, atoms⟩

def keyAV (sh : Shape) (k : Nat) : AV := ⟨sh.aligns, [k]⟩

def genField (f : LedgerField) : IO SV := do
  match f.kind with
  | .cell sh => return .cell (← genAV sh)
  | .counter => do
      let c ← rand 4
      let v ← if c = 0 then pure (2 ^ 64 - 1 - (← rand 3)) else rand 1000
      return .cell (AV.ofU64 v)
  | .map k v => do
      let mut es : List (AV × SV) := []
      for key in keys do
        if (← rand 2) = 0 then es := es ++ [(keyAV k key, .cell (← genAV v))]
      return .map es
  | .set k => do
      let mut es : List (AV × SV) := []
      for key in keys do
        if (← rand 2) = 0 then es := es ++ [(keyAV k key, .null)]
      return .map es
  | _ => return .null

def effects0 : SV := .array (List.replicate 9 (.map []))

def genState (c : Contract) : IO LedgerState := do
  let fs ← c.ledger.mapM genField
  pure { context := .null, effects := effects0, state := .array fs }

def slotOf (st : SV) (s : Nat) : SV :=
  match st with
  | .array es => es.getD s .null
  | _ => .null

def mapGet (v : SV) (k : Nat) : Option SV :=
  match v with
  | .map es => (es.find? fun (key, _) => key.atoms = [k]).map (·.2)
  | _ => none

def mapLen (v : SV) : Nat :=
  match v with
  | .map es => es.length
  | _ => 0

def atomsOf (v : SV) : List Nat :=
  match v with
  | .cell av => av.atoms
  | _ => []

/-! ## The world -/

def digestLimbs (al : Zkir.Alignment) (xs : List Nat) : List Nat :=
  match Crypto.persistentHash al (xs.map Fr.ofNat) with
  | some d => (Zkir.bytesToNatives d).map (·.val)
  | none => [0, 0]

def toZkirAlign (al : List DampBlaster.AlignAtom) : Zkir.Alignment :=
  al.map fun
    | .bytes n => .bytes n
    | .field => .field
    | .compress => .compress

/-- The alignments of the circuit's `persistent_hash`es, by their oracle code. -/
def phashAligns (z : DampBlaster.ZkirCircuit) : List (Nat × Zkir.Alignment) :=
  z.steps.filterMap fun
    | .persistentHash _ al _ => some (DampBlaster.AlignAtom.listCode al, toZkirAlign al)
    | _ => none

def world (st : SV) (aligns : List (Nat × Zkir.Alignment)) (priv pub : List Nat) :
    DampBlaster.Query → Nat
  | .cellAtom s i => (atomsOf (slotOf st s)).getD i 0
  | .mapHas s k => if (mapGet (slotOf st s) k).isSome then 1 else 0
  | .mapAtom s k i => match mapGet (slotOf st s) k with
      | some v => (atomsOf v).getD i 0
      | none => 0
  | .mapSize s => mapLen (slotOf st s)
  | .thash xs => (Crypto.prims.transientHash (xs.map Fr.ofNat)).val
  | .phashLo code xs => (digestLimbs ((aligns.lookup code).getD []) xs).getD 0 0
  | .phashHi code xs => (digestLimbs ((aligns.lookup code).getD []) xs).getD 1 0
  | .privInput i => priv.getD i 0
  | .pubInput i => pub.getD i 0
  | .free _ => 0

/-! ## Damp's side -/

/-- Witness answers: for each name, the answers still to give. -/
abbrev Answers := List (String × List (List Fr))

def witnessOracle : Exec.WitnessOracle Answers LedgerState :=
  Exec.liftWitness fun name _ ans =>
    match ans.lookup name with
    | some (a :: rest) => some (a, (name, rest) :: ans.filter (·.1 != name))
    | _ => none

def witnessDecls (c : Circuit) : List (String × List (Option Range)) :=
  c.body.toList.filterMap fun
    | .witness _ name _ outs _ => some (name, outs.map (·.2))
    | _ => none

def genAnswers (c : Circuit) : IO Answers := do
  let mut ans : Answers := []
  for (name, rs) in witnessDecls c do
    if (ans.lookup name).isNone then
      let mut l : List (List Fr) := []
      for _ in [0:6] do
        l := l ++ [← rs.mapM fun r => do pure (Fr.ofNat (← genRanged r))]
      ans := ans ++ [(name, l)]
  pure ans

def showAns (ans : Answers) : String :=
  toString (ans.map fun (p : String × List (List Fr)) => (p.1, p.2.map fun xs => xs.map Fr.val))

def hooks : Hooks := ⟨fun _ _ => none⟩

/-- Damp's outcome: success with (outputs, priv, pub, final state), or failure
    with the transcripts read before it. -/
inductive Ref where
  | ok (outs priv pub : List Nat) (st : SV)
  | fail (priv pub : List Nat)

/-- A witness whose answer is out of its range fails before it is recorded; the
    circuit still reads that answer from the private transcript. -/
def withFailedWitness (s : Exec.State Answers LedgerState) : Stmt → Exec.State Answers LedgerState
  | .witness _ name _ _ _ =>
      match s.private_.lookup name with
      | some (a :: _) => { s with priv := s.priv ++ a }
      | _ => s
  | _ => s

def runDamp (c : Circuit) (inputs : List Nat) (ans : Answers) (q : LedgerState) : Ref :=
  let O := oracles hooks witnessOracle
  let ins := inputs.map Fr.ofNat
  match Exec.run Crypto.prims O c ins ans q with
  | some r => .ok (r.outputs.map (·.val)) (r.priv.map (·.val)) (r.pub.map (·.val)) r.ledger.state
  | none =>
      match IR.bindInputs Crypto.prims (fun _ => .native 0) c.inputs ins with
      | none => .fail [] []
      | some env =>
          let s0 : Exec.State Answers LedgerState := ⟨env, [], [], [], ans, q⟩
          let s := c.body.toList.foldl (fun (acc : Option (Exec.State Answers LedgerState) × Exec.State Answers LedgerState) st =>
            match acc.1 with
            | none => acc
            | some s => match Exec.step Crypto.prims O s st with
              | some s' => (some s', s')
              | none => (none, withFailedWitness s st)) (some s0, s0)
          .fail (s.2.priv.map (·.val)) (s.2.pub.map (·.val))

/-! ## Comparison -/

def schemaKinds (sch : List DampBlaster.FieldKind) : List (Nat × DampBlaster.FieldKind) :=
  (List.range sch.length).zip sch

/-- Differences between Damp's final state and DampBlaster's overlay. -/
def ledgerDiffs (sch : List DampBlaster.FieldKind) (init final : SV) (w : DampBlaster.Query → Nat)
    (ow : DampBlaster.LedgerOverlay) : List String := Id.run do
  let mut ds : List String := []
  for (s, k) in schemaKinds sch do
    match k with
    | .cell n =>
        let a := ow.readCellAtoms w s n
        let b := atomsOf (slotOf final s)
        -- normalised atoms: Damp's cell has exactly the atoms; compare padded
        if a ≠ b then ds := ds ++ [s!"slot {s}: model {a}, Damp {b}"]
    | .map _ | .set =>
        let n := match k with | .map n => n | _ => 0
        let written := ow.mapWrites.map (fun (s', key, _) => (s', key)) |>.filter (·.1 = s) |>.map (·.2)
        for key in keys ++ written do
          let has := ow.mapHas w s key
          let has' := (mapGet (slotOf final s) key).isSome
          if has ≠ has' then ds := ds ++ [s!"slot {s} key {key}: member model {has}, Damp {has'}"]
          if has && n > 0 then
            let a := ow.readMapAtoms w s key n
            let b := match mapGet (slotOf final s) key with | some v => atomsOf v | none => []
            if a ≠ b then ds := ds ++ [s!"slot {s} key {key}: model {a}, Damp {b}"]
        let sz := ow.mapSize w s
        if sz ≠ mapLen (slotOf final s) then
          ds := ds ++ [s!"slot {s}: size model {sz}, Damp {mapLen (slotOf final s)}"]
  let _ := init
  return ds

structure Stats where
  runs : Nat := 0
  okBoth : Nat := 0
  failBoth : Nat := 0
  mutations : Nat := 0
  /-- Calls Damp's `preprocess` semantics rejects but the circuit's constraints
      accept (an `assert` on a value other than 0 or 1). -/
  circuitOnly : Nat := 0
  disagreements : Nat := 0
  skipped : List String := []

def showRes : DampBlaster.Result → String
  | .success _ outs => s!"success {outs}"
  | .fail => "fail"
  | .unsupported => "unsupported"

def checkCircuit (c : Contract) (sch : List DampBlaster.FieldKind) (circ : Circuit)
    (lname : String) (level : OptLevel) (lo : Bool) (n : Nat) (stats : IO.Ref Stats) : IO Unit := do
  let c' := buildPassWith level lo circ
  match DampBlaster.compileCircuit level lo circ with
  | .error e =>
      stats.modify fun s => { s with skipped := s.skipped ++ [s!"{c.name}.{circ.name} {lname}: {e}"] }
  | .ok z =>
    let aligns := phashAligns z
    for _ in [0:n] do
      let inputs ← c'.inputs.mapM fun i => genRanged i.range
      let ans ← genAnswers c'
      let q ← genState c
      let ref := runDamp c' inputs ans q
      let disagree (msg : String) : IO Unit := do
        stats.modify fun s => { s with disagreements := s.disagreements + 1 }
        IO.println s!"DISAGREE {c.name}.{circ.name} {lname} inputs={inputs} answers={showAns ans} state={repr q.state}: {msg}"
      stats.modify fun s => { s with runs := s.runs + 1 }
      match ref with
      | .ok outs priv pub st =>
          let w := world q.state aligns priv pub
          match DampBlaster.execute sch z inputs w .circuit with
          | .success _ outs' =>
              if outs ≠ outs' then disagree s!"circuit mode: outputs Damp {outs} model {outs'}"
          | r => disagree s!"Damp succeeds, circuit mode {showRes r}"
          match DampBlaster.execute sch z inputs w .preprocess with
          | .success ow outs' =>
              let ds := ledgerDiffs sch q.state st w ow
              if outs ≠ outs' then disagree s!"outputs Damp {outs} model {outs'}"
              else if !ds.isEmpty then disagree s!"ledger {ds}"
              else stats.modify fun s => { s with okBoth := s.okBoth + 1 }
          | r => disagree s!"Damp succeeds (priv {priv}, pub {pub}), model {showRes r}"
          -- a prover claiming a wrong ledger read must be rejected
          for j in List.range pub.length do
            let pub' := pub.set j ((pub.getD j 0 + 1) % Fr.modulus)
            stats.modify fun s => { s with mutations := s.mutations + 1 }
            match DampBlaster.execute sch z inputs (world q.state aligns priv pub') .preprocess with
            | .fail => pure ()
            | r => disagree s!"wrong read {j} accepted by the model: {showRes r}"
      | .fail priv pub =>
          let w := world q.state aligns priv pub
          match DampBlaster.execute sch z inputs w .preprocess with
          | .fail => stats.modify fun s => { s with failBoth := s.failBoth + 1 }
          | r => disagree s!"Damp fails (priv {priv}, pub {pub}), model {showRes r}"
          match DampBlaster.execute sch z inputs w .circuit with
          | .success .. =>
              stats.modify fun s => { s with circuitOnly := s.circuitOnly + 1 }
              IO.println s!"CIRCUIT-ONLY {c.name}.{circ.name} {lname} inputs={inputs} priv={priv} pub={pub}"
          | _ => pure ()

def main (args : List String) : IO UInt32 := do
  let n := (args.head? >>= String.toNat?).getD 40
  IO.setRandSeed 20261129
  let stats ← IO.mkRef ({} : Stats)
  for c in contracts do
    match DampBlaster.schemaOf c.ledger with
    | .error e =>
        stats.modify fun s => { s with skipped := s.skipped ++ [s!"{c.name}: {e}"] }
    | .ok sch =>
        for circ in c.circuits do
          for (lname, level, lo) in levels do
            checkCircuit c sch circ lname level lo n stats
  let s ← stats.get
  IO.println s!"runs {s.runs}: both succeed {s.okBoth}, both fail {s.failBoth}; wrong-read replays {s.mutations}; disagreements {s.disagreements}; accepted by the circuit's constraints only {s.circuitOnly}"
  IO.println s!"not compared ({s.skipped.length}, refused by DampBlaster):"
  for k in s.skipped do IO.println s!"  {k}"
  pure (if s.disagreements = 0 then 0 else 1)

end BlasterModelTest

def main (args : List String) : IO UInt32 := BlasterModelTest.main args
