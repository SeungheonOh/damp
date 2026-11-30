/-
Share persistent hashes across complementary guarded branches (`--O3`).

When two statements guarded by `c` and `!c` (under `Bounds.isBit` for `c`) compute
persistent hashes `.phash h al as` and `.phash h al bs` whose differing inputs
both fit their alignment byte slots — either statically via `Bounds.fits` or
because the inactive arm is known zero via `GuardZero` (witness/ledger reads
under `g`, or `select g x 0` / `select g 0 x`) — both hashes can be replaced by
`.phash h al (zipSel c as bs)`.

Sound for `Damp.Crypto.prims` (`Pass.SoundFor Crypto.prims`) because `Crypto.prims`
validates only byte-slot bit-widths (`AlignChecked`).
Proved in `Damp/Proofs/Optimize/ShareBranchPhash.lean`.
-/
import Damp.Optimize.ShareHashes
import Damp.Optimize.Bounds
import Damp.Optimize.GuardPhash

namespace Damp.IR
open Damp.Zkir (AlignAtom)

/-- Variables known to evaluate to `0` when a guard expression is `0` (`pos = true`)
    or `1` (`pos = false`). -/
abbrev GuardZero := List (Var × Expr × Bool)

namespace ShareBranchPhash

/-- Update `GuardZero` facts after executing `s`. -/
def GuardZero.after (GZ : GuardZero) (s : Stmt) : GuardZero :=
  let bs := s.binds
  let kept := GZ.filter fun (w, g, _) => !bs.contains w && g.vars.all (!bs.contains ·)
  let added := match s with
    | .witness g _ _ outs _ =>
        let ovs := outs.map Prod.fst
        if !outs.isEmpty && g.vars.all (!ovs.contains ·) then
          outs.map fun (v, _) => (v, g, true)
        else []
    | .ledger g reads ops =>
        if !(reads.isEmpty && ops.isEmpty) && g.vars.all (!reads.contains ·) then
          reads.map fun v => (v, g, true)
        else []
    | .bind v _ (.select g _ (.const 0)) =>
        if !g.vars.contains v then [(v, g, true)] else []
    | .bind v _ (.select g (.const 0) _) =>
        if !g.vars.contains v then [(v, g, false)] else []
    | _ => []
  added ++ kept

/-- `GuardZero.after` without the facts about the results of `s` when it is a
    witness call or ledger statement. Those results are 0 off-circuit when the
    guard is 0, but the synthesized circuit ignores the guard of
    `private_input`/`public_input` and leaves them free. `shareBranchPhash`
    uses them only to show that the merged hash fails where the two did (the
    merged hash still hashes the active arm, and a guarded-off result reaches
    the verifier only masked), so it may keep them; `HashBounds` turns facts
    into bounds the circuit must enforce, so it uses these. -/
def GuardZero.afterSelects (GZ : GuardZero) (s : Stmt) : GuardZero :=
  match s with
  | .witness .. | .ledger .. => (GuardZero.after GZ s).filter fun x => !s.binds.contains x.1
  | _ => GuardZero.after GZ s

/-- Check whether variable `v` is recorded in `GZ` as zero when `c` is `0` (`pos = true`)
    or `1` (`pos = false`). -/
def checkGuardZeroVar (D : Defs) (GZ : GuardZero) (c : Expr) (pos : Bool) (v : Var) : Bool :=
  GZ.any fun (w, g, p) =>
    w == v &&
      ((p == pos && D.resolve g == D.resolve c) ||
       (p != pos && (D.isNot g c || D.isNot c g)))

/-- Whether `e` is known to be `0` when `c` equals `0` (`pos = true`) or `1` (`pos = false`).
    Checks both the syntactic variable `e` (preserved when `WitnessIfMerge` binds
    `bind v "" (select g fv 0)` before `ShareBranchPhash`) and `D.resolve e`. -/
def isGuardZero (D : Defs) (GZ : GuardZero) (c : Expr) (pos : Bool) (e : Expr) : Bool :=
  (match e with
   | .var v => checkGuardZeroVar D GZ c pos v
   | _ => false) ||
  (match D.resolve e with
   | .var v => checkGuardZeroVar D GZ c pos v
   | _ => false)

/-- Collect `.phash` occurrences in value-insensitive expression contexts.
    Never descends into `.select`, `.lt`, `.divmod`, `.hash`, or `.phash` args. -/
def findPhashesExpr : Expr → List (Bool × List AlignAtom × List Expr)
  | .phash h al xs => [(h, al, xs)]
  | .add a b | .mul a b | .eq a b => findPhashesExpr a ++ findPhashesExpr b
  | .neg a | .disclose a => findPhashesExpr a
  | _ => []

/-- Rewrite matching `.phash` expressions in value-insensitive contexts (`rw (.const k) = .const k`). -/
def rwPhashesExpr (old new : Expr) : Expr → Expr
  | e@(.phash ..) => if e == old then new else e
  | .add a b => .add (rwPhashesExpr old new a) (rwPhashesExpr old new b)
  | .mul a b => .mul (rwPhashesExpr old new a) (rwPhashesExpr old new b)
  | .eq a b => .eq (rwPhashesExpr old new a) (rwPhashesExpr old new b)
  | .neg a => .neg (rwPhashesExpr old new a)
  | .disclose a => .disclose (rwPhashesExpr old new a)
  | e => e

/-- Guarded statement kinds whose `.phash` subexpressions can be replaced when
    only `isSome` matters in the inactive branch (`g = 0`). -/
inductive GuardedKind where
  | ledger (g : Expr) (reads : List Var) (ops : List (Impact.Op Expr))
  | constrainMul (g e : Expr)
  | constrainSel (g e : Expr)
  | constrainSelNeg (g e : Expr)
  | constrainAddSel (g e f other : Expr) (left : Bool)
  | constrainAddSelNeg (g t e other : Expr) (left : Bool)
  | assertSel (g e : Expr) (msg : String)
  | assertSelNeg (g e : Expr) (msg : String)

/-- Try matching `sel` as `.select g t f` with a `.phash` in either arm, building
    `.constrainAddSel` or `.constrainAddSelNeg`. -/
def classifyAddSelFrom (sel other : Expr) (left : Bool) : Option GuardedKind :=
  match sel with
  | .select g t f =>
      if !(findPhashesExpr t).isEmpty then some (.constrainAddSel g t f other left)
      else if !(findPhashesExpr f).isEmpty then some (.constrainAddSelNeg g t f other left)
      else none
  | _ => none

/-- Classify `.constrain (.add x y) .zero` when either operand is a `.select` whose
    active arm contains a `.phash` expression. -/
def classifyAddSel (x y : Expr) : Option GuardedKind :=
  match classifyAddSelFrom x y true with
  | some k => some k
  | none => classifyAddSelFrom y x false

/-- Classify a guarded statement if it has a valid guard form. -/
def classifyGuarded : Stmt → Option GuardedKind
  | .ledger g reads ops =>
      if !(reads.isEmpty && ops.isEmpty) then some (.ledger g reads ops) else none
  | .constrain (.mul g e) .zero => some (.constrainMul g e)
  | .constrain (.select g a b) .zero =>
      if b == .const 0 then some (.constrainSel g a)
      else if a == .const 0 then some (.constrainSelNeg g b)
      else none
  | .constrain (.add x y) .zero => classifyAddSel x y
  | .assert (.select g a b) msg =>
      if b == .const 1 then some (.assertSel g a msg)
      else if a == .const 1 then some (.assertSelNeg g b msg)
      else none
  | _ => none

/-- Guard expression of a classified statement. -/
def GuardedKind.guard : GuardedKind → Expr
  | .ledger g .. | .constrainMul g _ | .constrainSel g _
  | .constrainAddSel g .. | .assertSel g .. => g
  | .constrainSelNeg g _ | .constrainAddSelNeg g ..
  | .assertSelNeg g _ _ => .select g (.const 0) (.const 1)

/-- All `.phash` occurrences in a classified statement. -/
def GuardedKind.phashes : GuardedKind → List (Bool × List AlignAtom × List Expr)
  | .ledger _ _ ops => ops.flatMap fun op => (op.encode .const).flatMap findPhashesExpr
  | .constrainMul _ e | .constrainSel _ e | .constrainSelNeg _ e
  | .constrainAddSel _ e _ _ _ | .constrainAddSelNeg _ _ e _ _
  | .assertSel _ e _ | .assertSelNeg _ e _ => findPhashesExpr e

/-- Reconstruct the statement represented by a `GuardedKind`. -/
def GuardedKind.toStmt : GuardedKind → Stmt
  | .ledger g reads ops => .ledger g reads ops
  | .constrainMul g e => .constrain (.mul g e) .zero
  | .constrainSel g e => .constrain (.select g e (.const 0)) .zero
  | .constrainSelNeg g e => .constrain (.select g (.const 0) e) .zero
  | .constrainAddSel g e f other left =>
      let sel := Expr.select g e f
      .constrain (if left then .add sel other else .add other sel) .zero
  | .constrainAddSelNeg g t e other left =>
      let sel := Expr.select g t e
      .constrain (if left then .add sel other else .add other sel) .zero
  | .assertSel g e msg => .assert (.select g e (.const 1)) msg
  | .assertSelNeg g e msg => .assert (.select g (.const 1) e) msg

/-- Rewrite `old` → `new` on a classified `GuardedKind`. -/
def GuardedKind.rwStmt (old new : Expr) : GuardedKind → Stmt
  | .ledger g reads ops => .ledger g reads (ops.map (·.map (rwPhashesExpr old new)))
  | .constrainMul g e => .constrain (.mul g (rwPhashesExpr old new e)) .zero
  | .constrainSel g e => .constrain (.select g (rwPhashesExpr old new e) (.const 0)) .zero
  | .constrainSelNeg g e => .constrain (.select g (.const 0) (rwPhashesExpr old new e)) .zero
  | .constrainAddSel g e f other left =>
      let sel := Expr.select g (rwPhashesExpr old new e) f
      .constrain (if left then .add sel other else .add other sel) .zero
  | .constrainAddSelNeg g t e other left =>
      let sel := Expr.select g t (rwPhashesExpr old new e)
      .constrain (if left then .add sel other else .add other sel) .zero
  | .assertSel g e msg => .assert (.select g (rwPhashesExpr old new e) (.const 1)) msg
  | .assertSelNeg g e msg => .assert (.select g (.const 1) (rwPhashesExpr old new e)) msg

/-- Rewrite `old` → `new` inside a classified statement, keeping non-classified statements intact. -/
def rwGuardedStmt (old new : Expr) (s : Stmt) : Stmt :=
  match classifyGuarded s with
  | some k => k.rwStmt old new
  | none => s

/-- A planned complementary-branch `phash` merge between statements `i` and `j`. -/
structure BranchPair where
  i : Nat
  j : Nat
  c : Expr
  h : Bool
  al : List AlignAtom
  as : List Expr
  bs : List Expr

/-- State tracked forward when validating or applying a `BranchPair`:
    `(D, f, GZ)` before statement index `idx`. -/
def stateAt : Defs → Bounds.UB → GuardZero → Nat → List Stmt → Option (Defs × Bounds.UB × GuardZero × Stmt)
  | _, _, _, _, [] => none
  | D, f, GZ, 0, s :: _ => some (D, f, GZ, s)
  | D, f, GZ, n + 1, s :: rest =>
      stateAt (D.after s) (Bounds.stmt f s).2 (GuardZero.after GZ s) n rest

/-- Whether every variable in `vs` is absent from all `binds` in `stmts[lo..hi]`. -/
def noBindsInRange (vs : List Var) (lo hi : Nat) (stmts : List Stmt) : Bool :=
  let slice := (stmts.drop lo).take (hi - lo + 1)
  slice.all fun s => vs.all fun v => !s.binds.contains v

/-- Check byte-slot compatibility for `zipSel c as bs` under `(D, f, GZ)`. -/
def branchSlotsOk (D : Defs) (f : Bounds.UB) (GZ : GuardZero) (c : Expr) (al : List AlignAtom)
    (as bs : List Expr) : Bool :=
  let pairs := as.zip bs
  as.length == bs.length &&
    !(as == bs) &&
    pairs.all (fun (a, b) => a == b || (Bounds.totalB f a && Bounds.totalB f b)) &&
    (alignWidths al as).length == as.length &&
    ((alignWidths al as).zip bs).all fun ((a, ow), b) =>
      a == b ||
        match ow with
        | some w =>
            (Bounds.fits f w a || isGuardZero D GZ c true a) &&
            (Bounds.fits f w b || isGuardZero D GZ c false b)
        | none => false

/-- Check whether `pair` is valid on `stmts` (with the bounds `f0` known before the first
    statement), returning the rewritten statements at `i` and `j`. -/
def validatePair (f0 : Bounds.UB) (pair : BranchPair) (stmts : List Stmt) : Option (Stmt × Stmt) := do
  if !(pair.i < pair.j && pair.j < stmts.length) then none
  else
    let (Di, fi, GZi, si) ← stateAt [] f0 [] pair.i stmts
    let (Dj, _, _, sj) ← stateAt [] f0 [] pair.j stmts
    let ki ← classifyGuarded si
    let kj ← classifyGuarded sj
    if !((Di.resolve ki.guard == Di.resolve pair.c) && Bounds.isBit fi pair.c) then none
    else if !(Dj.isNot kj.guard pair.c || Dj.isNot pair.c kj.guard) then none
    else if !noBindsInRange (pair.c.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs)
        pair.i pair.j stmts then none
    else if !branchSlotsOk Di fi GZi pair.c pair.al pair.as pair.bs then none
    else if !(ki.phashes.contains (pair.h, pair.al, pair.as)) then none
    else if !(kj.phashes.contains (pair.h, pair.al, pair.bs)) then none
    else
      let oldi := Expr.phash pair.h pair.al pair.as
      let oldj := Expr.phash pair.h pair.al pair.bs
      let newE := Expr.phash pair.h pair.al (zipSel pair.c pair.as pair.bs)
      let si' := rwGuardedStmt oldi newE si
      let sj' := rwGuardedStmt oldj newE sj
      -- Ensure any ledger statement still has no ledger problem after rewrite.
      let okLedger := fun s : Stmt => s.ledgerProblem.isNone
      if okLedger si' && okLedger sj' then some (si', sj') else none

/-- Replace element `idx` in `xs` with `v`. -/
def setAt (xs : List Stmt) (idx : Nat) (v : Stmt) : List Stmt :=
  match idx, xs with
  | 0, _ :: rest => v :: rest
  | n + 1, x :: rest => x :: setAt rest n v
  | _, [] => []

/-- Apply a single verified `BranchPair` to `stmts` (re-verifying all soundness checks). -/
def applyPair (f0 : Bounds.UB) (pair : BranchPair) (stmts : List Stmt) : List Stmt :=
  match validatePair f0 pair stmts with
  | some (si', sj') => setAt (setAt stmts pair.i si') pair.j sj'
  | none => stmts

/-- Occurrence collected during planning: `(stmtIdx, D, f, GZ, inScope, guard, h, al, args)`. -/
structure Occ where
  idx : Nat
  D : Defs
  f : Bounds.UB
  GZ : GuardZero
  inScope : List Var
  g : Expr
  h : Bool
  al : List AlignAtom
  args : List Expr

/-- Scan all guarded `.phash` occurrences in `stmts` with initial inputs `inScope`. -/
def collectOccs (D : Defs) (f : Bounds.UB) (GZ : GuardZero) (inScope : List Var) (idx : Nat) :
    List Stmt → List Occ
  | [] => []
  | s :: rest =>
      let here := match classifyGuarded s with
        | some k =>
            (k.phashes).map fun (h, al, args) =>
              { idx, D, f, GZ, inScope, g := k.guard, h, al, args }
        | none => []
      here ++ collectOccs (D.after s) (Bounds.stmt f s).2 (GuardZero.after GZ s)
        (inScope ++ s.binds) (idx + 1) rest

/-- Deduplicate occurrences keeping the first entry per `(idx, h, al, args)`. -/
def dedupOccs : List Occ → List Occ
  | [] => []
  | o :: os =>
      let rest := dedupOccs os
      if rest.any (fun r => r.idx == o.idx && r.h == o.h && r.al == o.al && r.args == o.args)
      then rest else o :: rest

/-- Check if `o2` is a valid 1-to-1 complementary partner for `o1`. -/
def canPair (f0 : Bounds.UB) (stmts : List Stmt) (o1 o2 : Occ) : Option BranchPair :=
  if !(o1.idx < o2.idx && o1.h == o2.h && o1.al == o2.al) then none
  else
    let p : BranchPair :=
      { i := o1.idx, j := o2.idx, c := o1.g, h := o1.h, al := o1.al,
        as := o1.args, bs := o2.args }
    let vars := p.c.vars ++ Expr.varsList p.as ++ Expr.varsList p.bs
    if vars.all (fun v => o1.inScope.contains v) && (validatePair f0 p stmts).isSome then
      some p
    else none

/-- Pair occurrences 1-to-1 (consuming matched partner index+hash). -/
def pairOccs (f0 : Bounds.UB) (stmts : List Stmt) : Nat → List Occ → List BranchPair
  | 0, _ => []
  | _, [] => []
  | fuel + 1, o1 :: rest =>
      let rec findPartner : List Occ → List Occ → Option (BranchPair × List Occ)
        | [], _ => none
        | o2 :: tail, acc =>
            match canPair f0 stmts o1 o2 with
            | some p => some (p, acc.reverse ++ tail)
            | none => findPartner tail (o2 :: acc)
      match findPartner rest [] with
      | some (p, rest') => p :: pairOccs f0 stmts fuel rest'
      | none => pairOccs f0 stmts fuel rest

end ShareBranchPhash

/-- Share complementary-branch persistent hashes (`--O3`). -/
def Circuit.shareBranchPhash (c : Circuit) : Circuit :=
  let stmts := c.body.toList
  let initVars := c.inputs.map (·.var)
  let f0 := Bounds.init c.inputs []
  let occs := ShareBranchPhash.dedupOccs (ShareBranchPhash.collectOccs [] f0 [] initVars 0 stmts)
  let pairs := ShareBranchPhash.pairOccs f0 stmts occs.length occs
  let body' := pairs.foldl (fun acc p => ShareBranchPhash.applyPair f0 p acc) stmts
  { c with body := body'.toArray }

end Damp.IR
