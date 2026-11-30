import DampBlaster.Env
import DampBlaster.Zkir

/-!
# Verify-mode Impact VM and symbolic ledger overlay

Models on-chain Impact VM execution in verify mode:
* Initial contract state is queried from `world : Query → Nat`.
* Writes during a single circuit call accumulate in concrete-length overlay lists
  (`LedgerOverlay`), so Blaster unrolls every read/write without symbolic list traversals.
* `popeq` asserts that the popped VM value matches the prover-claimed `public_input`
  values packed under the instruction's alignment.
-/

namespace DampBlaster

/-- Schema of a contract's top-level ledger fields, in slot order `0, 1, ...`. -/
inductive FieldKind where
  /-- A `Cell` (or `Counter`) storing `nAtoms` atoms (1 for `Field`, `Boolean`,
      `Uint`, `Bytes 32`, `Counter`). -/
  | cell (nAtoms : Nat)
  /-- A `Map` whose values store `valAtoms` atoms. -/
  | map (valAtoms : Nat)
  /-- A `Set` (stored as a map to `null`). -/
  | set
  deriving Repr, DecidableEq, Inhabited

/-- Per-call ledger mutations accumulated by `ins` and `rem`, newest first,
    along with the active on-chain Impact public transcript `(opTag, args)`. -/
structure LedgerOverlay where
  cellWrites : List (Nat × List Nat) := []
  mapWrites : List (Nat × Nat × Option (List Nat)) := []
  mapSizes : List (Nat × Nat) := []
  transcript : List (Nat × List Nat) := []
  deriving Inhabited

namespace LedgerOverlay

def empty : LedgerOverlay := {}

private def lookupCell : List (Nat × List Nat) → Box Nat → Option (List Nat)
  | [], _ => none
  | (s, v) :: rest, ⟨slot⟩ => if s = slot then some v else lookupCell rest ⟨slot⟩

private def lookupMap : List (Nat × Nat × Option (List Nat)) → Box Nat → Box Nat → Option (Option (List Nat))
  | [], _, _ => none
  | (s, k, v) :: rest, ⟨slot⟩, ⟨key⟩ =>
      if s = slot ∧ k = key then some v else lookupMap rest ⟨slot⟩ ⟨key⟩

private def lookupSize : List (Nat × Nat) → Box Nat → Option Nat
  | [], _ => none
  | (s, sz) :: rest, ⟨slot⟩ => if s = slot then some sz else lookupSize rest ⟨slot⟩

/-- Read all atoms of top-level `Cell`/`Counter` at `slot`. -/
def readCellAtoms (world : Query → Nat) (ow : LedgerOverlay) (slot nAtoms : Nat) : List Nat :=
  match lookupCell ow.cellWrites ⟨slot⟩ with
  | some vs => vs
  | none => World.cellAtoms world slot nAtoms

/-- Read atom 0 of top-level `Cell`/`Counter` at `slot`. -/
def cell (ow : LedgerOverlay) (world : Query → Nat) (slot : Nat) : Nat :=
  match lookupCell ow.cellWrites ⟨slot⟩ with
  | some (v :: _) => v
  | some [] => 0
  | none => World.cell world slot

/-- Check membership in `Map`/`Set` at `slot` after overlay writes. -/
def mapHas (ow : LedgerOverlay) (world : Query → Nat) (slot key : Nat) : Bool :=
  match lookupMap ow.mapWrites ⟨slot⟩ ⟨key⟩ with
  | some (some _) => true
  | some none => false
  | none => World.mapHas world slot key

/-- Read atoms of `Map` entry `(slot, key)`. -/
def readMapAtoms (world : Query → Nat) (ow : LedgerOverlay) (slot key valAtoms : Nat) : List Nat :=
  match lookupMap ow.mapWrites ⟨slot⟩ ⟨key⟩ with
  | some (some vs) => vs
  | some none => []
  | none =>
      match valAtoms with
      | 0 => []
      | 1 => [World.mapVal world slot key]
      | 2 => [world (.mapAtom slot key 0), world (.mapAtom slot key 1)]
      | n => (List.range n).map (fun i => world (.mapAtom slot key i))

/-- Read atom 0 of `Map` entry `(slot, key)`. -/
def mapVal (ow : LedgerOverlay) (world : Query → Nat) (slot key : Nat) : Nat :=
  match lookupMap ow.mapWrites ⟨slot⟩ ⟨key⟩ with
  | some (some (v :: _)) => v
  | some (some []) => 0
  | some none => 0
  | none => World.mapVal world slot key

/-- Read size of `Map`/`Set` at `slot` after overlay writes. -/
def mapSize (ow : LedgerOverlay) (world : Query → Nat) (slot : Nat) : Nat :=
  match lookupSize ow.mapSizes ⟨slot⟩ with
  | some sz => sz
  | none => World.mapSize world slot

end LedgerOverlay

/-! ## Packing circuit field elements into aligned VM atoms -/

/-- Join `k` limbs of 248 bits, most significant first, onto `acc`. -/
def packLimbs : Nat → Nat → List Nat → Option (Nat × List Nat)
  | 0, acc, xs => some (acc, xs)
  | k + 1, acc, x :: xs => if x < U248 then packLimbs k (acc * U248 + x) xs else none
  | _ + 1, _, [] => none

/-- Pack ZKIR field elements according to an `AlignAtom` list. With `forHash`
    false this is how the executor builds an Impact VM operand (`AV.ofFields` in
    `Damp/Ledger/Vm.lean`); with `forHash` true it is how `persistent_hash` reads
    its inputs (`binaryRepr` in `Damp/Crypto/Prims.lean`), which fails where the
    VM operand would be truncated, refuses `compress`, and reads no element for
    `bytes 0`. Avoids `Nat.log2` and `termination_by` so Blaster evaluates it cleanly. -/
def packAlignedWith (forHash : Bool) : List AlignAtom → List Nat → Option (List Nat)
  | [], _ => some []
  | .field :: al, x :: xs =>
      if x < FR then
        match packAlignedWith forHash al xs with
        | some rest => some (x :: rest)
        | none => none
      else none
  | .compress :: al, x :: xs =>
      if forHash then none
      else
        match packAlignedWith forHash al xs with
        | some rest => some (x :: rest)
        | none => none
  | .bytes n :: al, xs =>
      if forHash ∧ n = 0 then
        match packAlignedWith forHash al xs with
        | some rs => some (0 :: rs)
        | none => none
      else if n ≤ 31 then
        match xs with
        | x :: rest =>
            if x < 2 ^ (8 * n) then
              match packAlignedWith forHash al rest with
              | some rs => some (x :: rs)
              | none => none
            else none
        | [] => none
      else
        -- `ceil(n / 31)` limbs of 31 bytes, most significant first (e.g. `Bytes 32`
        -- is `[hi, lo]`). Each limb must be below `2^248` (the executor would OR
        -- an oversized limb into the next one, where the model fails instead).
        -- The VM operand is the joined value kept to `n` bytes (`atomOfFields`);
        -- a hash input must fit in `n` bytes (`parseBytesAtom`).
        match packLimbs ((n + 30) / 31) 0 xs with
        | some (v, rest) =>
            if forHash ∧ 2 ^ (8 * n) ≤ v then none
            else
              match packAlignedWith forHash al rest with
              | some rs => some (v % 2 ^ (8 * n) :: rs)
              | none => none
        | none => none
  | _ :: _, [] => none

/-- An Impact VM operand from field elements (`AV.ofFields`). -/
def packAligned : List AlignAtom → List Nat → Option (List Nat) := packAlignedWith false

/-! ## Impact VM stack and execution -/

inductive StackVal where
  | rootState
  | mapRef (slot : Nat)
  | cell (atoms : List Nat)
  | null
  deriving Inhabited

/-- Visited cache paths from the initial contract state: `none` means a whole-slot
    visit (e.g. `Cell`/`Counter` at `slot`); `some k` means `(slot, k)` inside a `Map`. -/
abbrev VisitedList := List (Nat × Option Nat)

structure VmState where
  stack : List StackVal
  overlay : LedgerOverlay
  visited : VisitedList
  deriving Inhabited

private def visitContains : VisitedList → Box Nat → Box (Option Nat) → Bool
  | [], _, _ => false
  | (s', mk') :: rest, ⟨s⟩, ⟨mk⟩ =>
      if s' = s ∧ mk' = mk then true else visitContains rest ⟨s⟩ ⟨mk⟩

private def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

private def listSet {α : Type} : List α → Nat → Box α → List α
  | [], _, _ => []
  | _ :: xs, 0, ⟨v⟩ => v :: xs
  | x :: xs, n + 1, v => x :: listSet xs n v

private def atomToU64 : List Nat → Option Nat
  | [x] => if x < U64 then some x else none
  | _ => none

private def atomToBool : List Nat → Option Bool
  | [0] => some false
  | [1] => some true
  | _ => none

private def listEqNat : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (x = y) && listEqNat xs ys
  | _, _ => false

/-- Step down one key from a stack container (`rootState` or `mapRef`). -/
private def idxStep (schema : List FieldKind) (world : Query → Nat) (cached : Bool)
    (st : VmState) (curr : StackVal) (keyAtoms : List Nat) : Option (VmState × StackVal) :=
  match curr with
  | .rootState =>
      match keyAtoms with
      | [slot] =>
          if cached && !visitContains st.visited ⟨slot⟩ ⟨none⟩ then none
          else
            match listGet? schema slot with
            | some (.cell nAtoms) =>
                let st' := { st with visited := (slot, none) :: st.visited }
                some (st', .cell (st.overlay.readCellAtoms world slot nAtoms))
            | some (.map _) =>
                let st' := { st with visited := (slot, none) :: st.visited }
                some (st', .mapRef slot)
            | some .set =>
                let st' := { st with visited := (slot, none) :: st.visited }
                some (st', .mapRef slot)
            | none => none
      | _ => none
  | .mapRef slot =>
      match keyAtoms with
      | [k] =>
          if cached && !visitContains st.visited ⟨slot⟩ ⟨some k⟩ then none
          else
            match listGet? schema slot with
            | some (.map valAtoms) =>
                let st' := { st with visited := (slot, some k) :: st.visited }
                if st.overlay.mapHas world slot k then
                  some (st', .cell (st.overlay.readMapAtoms world slot k valAtoms))
                else
                  some (st', .null)
            | some .set =>
                let st' := { st with visited := (slot, some k) :: st.visited }
                if st.overlay.mapHas world slot k then some (st', .null)
                else some (st', .null)
            | _ => none
      | _ => none
  | _ => none

private def idxWalk (schema : List FieldKind) (world : Query → Nat) (cached pushPath : Bool)
    (resolveOp : Box Operand → Nat)
    (path : List (List AlignAtom × List Operand)) (st : VmState) (curr : StackVal) :
    Option (VmState × StackVal) :=
  match path with
  | [] => some (st, curr)
  | (al, ops) :: rest =>
      let vals := ops.map (fun o => resolveOp ⟨o⟩)
      match packAligned al vals with
      | none => none
      | some keyAtoms =>
          let st := if pushPath then
            { st with stack := .cell keyAtoms :: curr :: st.stack }
          else st
          match idxStep schema world cached st curr keyAtoms with
          | none => none
          | some (st', curr') => idxWalk schema world cached pushPath resolveOp rest st' curr'

private def insLoop (schema : List FieldKind) (world : Query → Nat) (cached : Bool) :
    Nat → VmState → StackVal → Option (VmState × StackVal)
  | 0, st, curr => some (st, curr)
  | n + 1, st, curr =>
      match st.stack with
      | .cell keyAtoms :: container :: stackRest =>
          let st := { st with stack := stackRest }
          match container with
          | .rootState =>
              match keyAtoms with
              | [slot] =>
                  if cached && !visitContains st.visited ⟨slot⟩ ⟨none⟩ then none
                  else
                    match listGet? schema slot, curr with
                    | some (.cell _), .cell valAtoms =>
                        let ow := { st.overlay with cellWrites := (slot, valAtoms) :: st.overlay.cellWrites }
                        insLoop schema world cached n { st with overlay := ow } .rootState
                    | some (.map _), .mapRef s =>
                        if s = slot then insLoop schema world cached n st .rootState else none
                    | some .set, .mapRef s =>
                        if s = slot then insLoop schema world cached n st .rootState else none
                    | _, _ => none
              | _ => none
          | .mapRef slot =>
              match keyAtoms with
              | [k] =>
                  if cached && !visitContains st.visited ⟨slot⟩ ⟨some k⟩ then none
                  else
                    match listGet? schema slot, curr with
                    | some (.map _), .cell valAtoms =>
                        let wasPresent := st.overlay.mapHas world slot k
                        let curSz := st.overlay.mapSize world slot
                        let nextSz := if wasPresent then curSz else curSz + 1
                        let ow := {
                          st.overlay with
                          mapWrites := (slot, k, some valAtoms) :: st.overlay.mapWrites
                          mapSizes := (slot, nextSz) :: st.overlay.mapSizes
                        }
                        insLoop schema world cached n { st with overlay := ow } (.mapRef slot)
                    | some .set, .null =>
                        let wasPresent := st.overlay.mapHas world slot k
                        let curSz := st.overlay.mapSize world slot
                        let nextSz := if wasPresent then curSz else curSz + 1
                        let ow := {
                          st.overlay with
                          mapWrites := (slot, k, some []) :: st.overlay.mapWrites
                          mapSizes := (slot, nextSz) :: st.overlay.mapSizes
                        }
                        insLoop schema world cached n { st with overlay := ow } (.mapRef slot)
                    | _, _ => none
              | _ => none
          | _ => none
      | _ => none

private def pushTranscript (ow : LedgerOverlay) (tag : Nat) (args : List Nat) : LedgerOverlay :=
  { ow with transcript := (tag, args) :: ow.transcript }

private def evalPathTranscript (resolveOp : Box Operand → Nat) :
    List (List AlignAtom × List Operand) → Option (List Nat)
  | [] => some []
  | (al, ops) :: rest =>
      let vals := ops.map (fun o => resolveOp ⟨o⟩)
      match packAligned al vals, evalPathTranscript resolveOp rest with
      | some atoms, some rs => some (AlignAtom.listCode al :: atoms ++ rs)
      | _, _ => none

private def idxTag (cached pushPath : Bool) : Nat :=
  match cached, pushPath with
  | false, false => 0x50
  | true, false => 0x60
  | false, true => 0x70
  | true, true => 0x80

/-- Execute one Impact VM instruction in verify mode, recording active ops in `transcript`. -/
private def execImpactOp (schema : List FieldKind) (world : Query → Nat)
    (resolveOp : Box Operand → Nat) (st : VmState) (op : ImpactOp) : Option VmState :=
  match op with
  | .dup n =>
      match listGet? st.stack n with
      | some e => some { st with stack := e :: st.stack, overlay := pushTranscript st.overlay (0x30 + n) [] }
      | none => none
  | .swap n =>
      match st.stack with
      | top :: rest =>
          match listGet? rest n with
          | some other =>
              let rest' := listSet rest n ⟨top⟩
              some { st with stack := other :: rest', overlay := pushTranscript st.overlay (0x40 + n) [] }
          | none => none
      | [] => none
  | .pop =>
      match st.stack with
      | _ :: rest => some { st with stack := rest, overlay := pushTranscript st.overlay 0x0b [] }
      | [] => none
  | .push storage al ops =>
      let vals := ops.map (fun o => resolveOp ⟨o⟩)
      match packAligned al vals with
      | some atoms =>
          let tag := if storage then 0x11 else 0x10
          some { st with stack := .cell atoms :: st.stack,
                           overlay := pushTranscript st.overlay tag (AlignAtom.listCode al :: atoms) }
      | none => none
  | .pushNull storage =>
      let tag := if storage then 0x110 else 0x100
      some { st with stack := .null :: st.stack, overlay := pushTranscript st.overlay tag [] }
  | .popeq cached al expectedOps =>
      let expectedVals := expectedOps.map (fun o => resolveOp ⟨o⟩)
      match packAligned al expectedVals, st.stack with
      | some expectedAtoms, .cell poppedAtoms :: rest =>
          if listEqNat poppedAtoms expectedAtoms then
            let tag := if cached then 0x0d else 0x0c
            some { st with stack := rest,
                             overlay := pushTranscript st.overlay tag (AlignAtom.listCode al :: expectedAtoms) }
          else none
      | _, _ => none
  | .addi immOp =>
      let imm := resolveOp ⟨immOp⟩
      match st.stack with
      | .cell atoms :: rest =>
          match atomToU64 atoms with
          | some a =>
              if imm < U32 ∧ a + imm < U64 then
                some { st with stack := .cell [a + imm] :: rest,
                                 overlay := pushTranscript st.overlay 0x0e [imm] }
              else none
          | none => none
      | _ => none
  | .subi immOp =>
      let imm := resolveOp ⟨immOp⟩
      match st.stack with
      | .cell atoms :: rest =>
          match atomToU64 atoms with
          | some a =>
              if imm < U32 ∧ imm ≤ a then
                some { st with stack := .cell [a - imm] :: rest,
                                 overlay := pushTranscript st.overlay 0x0f [imm] }
              else none
          | none => none
      | _ => none
  | .add =>
      match st.stack with
      | .cell aAtoms :: .cell bAtoms :: rest =>
          match atomToU64 aAtoms, atomToU64 bAtoms with
          | some a, some b =>
              if a + b < U64 then
                some { st with stack := .cell [a + b] :: rest,
                                 overlay := pushTranscript st.overlay 0x14 [] }
              else none
          | _, _ => none
      | _ => none
  | .sub =>
      match st.stack with
      | .cell aAtoms :: .cell bAtoms :: rest =>
          match atomToU64 aAtoms, atomToU64 bAtoms with
          | some a, some b =>
              if a ≤ b then
                some { st with stack := .cell [b - a] :: rest,
                                 overlay := pushTranscript st.overlay 0x15 [] }
              else none
          | _, _ => none
      | _ => none
  | .lt =>
      match st.stack with
      | .cell bAtoms :: .cell aAtoms :: rest =>
          match atomToU64 bAtoms, atomToU64 aAtoms with
          | some b, some a =>
              some { st with stack := .cell [if a < b then 1 else 0] :: rest,
                               overlay := pushTranscript st.overlay 0x01 [] }
          | _, _ => none
      | _ => none
  | .eq =>
      match st.stack with
      | .cell aAtoms :: .cell bAtoms :: rest =>
          some { st with stack := .cell [if listEqNat aAtoms bAtoms then 1 else 0] :: rest,
                           overlay := pushTranscript st.overlay 0x02 [] }
      | _ => none
  | .and =>
      match st.stack with
      | .cell aAtoms :: .cell bAtoms :: rest =>
          match atomToBool aAtoms, atomToBool bAtoms with
          | some a, some b =>
              some { st with stack := .cell [if a && b then 1 else 0] :: rest,
                               overlay := pushTranscript st.overlay 0x06 [] }
          | _, _ => none
      | _ => none
  | .or =>
      match st.stack with
      | .cell aAtoms :: .cell bAtoms :: rest =>
          match atomToBool aAtoms, atomToBool bAtoms with
          | some a, some b =>
              some { st with stack := .cell [if a || b then 1 else 0] :: rest,
                               overlay := pushTranscript st.overlay 0x07 [] }
          | _, _ => none
      | _ => none
  | .neg =>
      match st.stack with
      | .cell aAtoms :: rest =>
          match atomToBool aAtoms with
          | some a =>
              some { st with stack := .cell [if !a then 1 else 0] :: rest,
                               overlay := pushTranscript st.overlay 0x08 [] }
          | none => none
      | _ => none
  | .member =>
      match st.stack with
      | .cell [k] :: .mapRef slot :: rest =>
          let present := st.overlay.mapHas world slot k
          some { st with stack := .cell [if present then 1 else 0] :: rest,
                           overlay := pushTranscript st.overlay 0x18 [] }
      | _ => none
  | .size =>
      match st.stack with
      | .mapRef slot :: rest =>
          let sz := st.overlay.mapSize world slot
          some { st with stack := .cell [sz] :: rest,
                           overlay := pushTranscript st.overlay 0x04 [] }
      | _ => none
  | .rem cached =>
      match st.stack with
      | .cell [k] :: .mapRef slot :: rest =>
          if cached && !visitContains st.visited ⟨slot⟩ ⟨some k⟩ then none
          else
            let wasPresent := st.overlay.mapHas world slot k
            let curSz := st.overlay.mapSize world slot
            let nextSz := if wasPresent then curSz - 1 else curSz
            let tag := if cached then 0x1a else 0x19
            let ow := pushTranscript {
              st.overlay with
              mapWrites := (slot, k, none) :: st.overlay.mapWrites
              mapSizes := (slot, nextSz) :: st.overlay.mapSizes
            } tag []
            some { st with stack := .mapRef slot :: rest, overlay := ow }
      | _ => none
  | .idx cached pushPath path =>
      match st.stack, evalPathTranscript resolveOp path with
      | curr :: rest, some pathData =>
          match idxWalk schema world cached pushPath resolveOp path { st with stack := rest } curr with
          | some (st', curr') =>
              let tag := idxTag cached pushPath + (path.length - 1)
              some { st' with stack := curr' :: st'.stack,
                              overlay := pushTranscript st'.overlay tag pathData }
          | none => none
      | _, _ => none
  | .idxStack pre =>
      match st.stack, evalPathTranscript resolveOp pre with
      | .cell keyAtoms :: rest, some preData =>
          match idxWalk schema world true false resolveOp pre { st with stack := rest } .rootState with
          | some (st', curr') =>
              match idxStep schema world true st' curr' keyAtoms with
              | some (st'', res) =>
                  some { st'' with stack := res :: st''.stack,
                                   overlay := pushTranscript st''.overlay (0x60 + pre.length) preData }
              | none => none
          | none => none
      | _, _ => none
  | .ins cached n =>
      match st.stack with
      | curr :: rest =>
          match insLoop schema world cached n { st with stack := rest } curr with
          | some (st', curr') =>
              let tag := (if cached then 0xa0 else 0x90) + n
              some { st' with stack := curr' :: st'.stack,
                              overlay := pushTranscript st'.overlay tag [] }
          | none => none
      | [] => none
  | .ckpt => some { st with overlay := pushTranscript st.overlay 0xff [] }
  | .branch _ | .jmp _ | .unsupported _ => none

private def runImpactOps (schema : List FieldKind) (world : Query → Nat)
    (resolveOp : Box Operand → Nat) (ops : List ImpactOp) (st : VmState) : Option VmState :=
  match ops with
  | [] => some st
  | op :: rest =>
      match execImpactOp schema world resolveOp st op with
      | some st' => runImpactOps schema world resolveOp rest st'
      | none => none

/-- Execute one coalesced `Step.ledger` block on `overlay`, returning the updated
    `LedgerOverlay` iff the block completes and leaves `[.rootState]` on the stack. -/
def execLedgerBlock (schema : List FieldKind) (world : Query → Nat)
    (resolveOp : Box Operand → Nat) (ops : List ImpactOp) (ow : LedgerOverlay) :
    Option LedgerOverlay :=
  match runImpactOps schema world resolveOp ops { stack := [.rootState], overlay := ow, visited := [] } with
  | some st =>
      match st.stack with
      | [.rootState] => some st.overlay
      | _ => none
  | none => none

end DampBlaster
