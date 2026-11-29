/-
Share transient hashes (`shareBranchThash`) and value checks (`shareBranchCheck`)
across complementary guarded branches (`--O3`, `Pass.Sound`).

Unlike `Circuit.shareBranchPhash` (`Damp/Optimize/ShareBranchPhash.lean`), which
needs `Crypto.prims` alignment semantics for `.phash`, `Expr.hash` and `.constrain`
range checks depend only on argument totality (`Bounds.totalB`) and non-rebinding,
so both sub-passes hold for arbitrary `p : Prims` (`Pass.Sound`).
-/
import Damp.Optimize.Pass
import Damp.Optimize.ShareHashes
import Damp.Optimize.MergeChecks
import Damp.Optimize.Bounds

namespace Damp.IR

namespace ShareBranchOp

/-! ## Sub-pass A: `shareBranchThash` -/

/-- Collect `.hash` occurrences in value-insensitive expression contexts.
    Never descends into `.select`, `.lt`, `.divmod`, `.hash`, or `.phash` args. -/
def findHashesExpr : Expr → List (List Expr)
  | .hash xs => [xs]
  | .add a b | .mul a b | .eq a b => findHashesExpr a ++ findHashesExpr b
  | .neg a | .disclose a => findHashesExpr a
  | _ => []

/-- Rewrite matching `.hash` expressions in value-insensitive contexts (`rw (.const k) = .const k`). -/
def rwHashesExpr (old new : Expr) : Expr → Expr
  | e@(.hash _) => if e == old then new else e
  | .add a b => .add (rwHashesExpr old new a) (rwHashesExpr old new b)
  | .mul a b => .mul (rwHashesExpr old new a) (rwHashesExpr old new b)
  | .eq a b => .eq (rwHashesExpr old new a) (rwHashesExpr old new b)
  | .neg a => .neg (rwHashesExpr old new a)
  | .disclose a => .disclose (rwHashesExpr old new a)
  | e => e

/-- Guarded statement kinds whose `.hash` subexpressions only need `.isSome` preservation
    in the inactive branch. Excludes `.witness` because ZKIR omits witness args. -/
inductive GuardedKind where
  | ledger (g : Expr) (reads : List Var) (ops : List (Impact.Op Expr))
  | constrainMul (g e : Expr)
  | constrainSel (g e : Expr) (r : Range)
  | constrainSelNeg (g e : Expr) (r : Range)
  | assertSel (g e : Expr) (msg : String)
  | assertSelNeg (g e : Expr) (msg : String)
  | bindSel (v : Var) (hint : String) (g a b : Expr)

/-- Classify a guarded statement if its active arm can contain value-insensitive `.hash`es. -/
def classifyGuarded : Stmt → Option GuardedKind
  | .ledger g reads ops =>
      if !(reads.isEmpty && ops.isEmpty) then some (.ledger g reads ops) else none
  | .constrain (.mul g e) .zero => some (.constrainMul g e)
  | .constrain (.select g a b) r =>
      if b == .const 0 then some (.constrainSel g a r)
      else if a == .const 0 then some (.constrainSelNeg g b r)
      else none
  | .assert (.select g a b) msg =>
      if b == .const 1 then some (.assertSel g a msg)
      else if a == .const 1 then some (.assertSelNeg g b msg)
      else none
  | .bind v hint (.select g a b) => some (.bindSel v hint g a b)
  | _ => none

/-- Underlying guard bit expression and polarity (`true` = active when `1`). -/
def GuardedKind.guardPol : GuardedKind → Expr × Bool
  | .ledger g .. | .constrainMul g _ | .constrainSel g ..
  | .assertSel g .. | .bindSel _ _ g .. => (g, true)
  | .constrainSelNeg g .. | .assertSelNeg g .. => (g, false)

/-- Candidate `(pol, args)` occurrences in a classified statement (both arms of `bind (.select ...)`). -/
def GuardedKind.occs : GuardedKind → List (Bool × List Expr)
  | .ledger _ _ ops =>
      (ops.flatMap fun op => (op.encode .const).flatMap findHashesExpr).map (true, ·)
  | .constrainMul _ e | .constrainSel _ e _ | .assertSel _ e _ =>
      (findHashesExpr e).map (true, ·)
  | .constrainSelNeg _ e _ | .assertSelNeg _ e _ =>
      (findHashesExpr e).map (false, ·)
  | .bindSel _ _ _ a b =>
      (findHashesExpr a).map (true, ·) ++ (findHashesExpr b).map (false, ·)

/-- Reconstruct the statement represented by a `GuardedKind`. -/
def GuardedKind.toStmt : GuardedKind → Stmt
  | .ledger g reads ops => .ledger g reads ops
  | .constrainMul g e => .constrain (.mul g e) .zero
  | .constrainSel g e r => .constrain (.select g e (.const 0)) r
  | .constrainSelNeg g e r => .constrain (.select g (.const 0) e) r
  | .assertSel g e msg => .assert (.select g e (.const 1)) msg
  | .assertSelNeg g e msg => .assert (.select g (.const 1) e) msg
  | .bindSel v hint g a b => .bind v hint (.select g a b)

/-- Rewrite `old` → `new` on a classified `GuardedKind`. -/
def GuardedKind.rwStmt (pos : Bool) (old new : Expr) : GuardedKind → Stmt
  | .ledger g reads ops => .ledger g reads (ops.map (·.map (rwHashesExpr old new)))
  | .constrainMul g e => .constrain (.mul g (rwHashesExpr old new e)) .zero
  | .constrainSel g e r => .constrain (.select g (rwHashesExpr old new e) (.const 0)) r
  | .constrainSelNeg g e r => .constrain (.select g (.const 0) (rwHashesExpr old new e)) r
  | .assertSel g e msg => .assert (.select g (rwHashesExpr old new e) (.const 1)) msg
  | .assertSelNeg g e msg => .assert (.select g (.const 1) (rwHashesExpr old new e)) msg
  | .bindSel v hint g a b =>
      if pos then .bind v hint (.select g (rwHashesExpr old new a) b)
      else .bind v hint (.select g a (rwHashesExpr old new b))

/-- Rewrite `old` → `new` inside a classified statement, keeping non-classified statements intact. -/
def rwGuardedStmt (pos : Bool) (old new : Expr) (s : Stmt) : Stmt :=
  match classifyGuarded s with
  | some k => k.rwStmt pos old new
  | none => s

/-- A planned complementary-branch transient hash merge between statements `i` and `j`. -/
structure ThashPair where
  i : Nat
  j : Nat
  g : Expr
  pos1 : Bool
  pos2 : Bool
  as : List Expr
  bs : List Expr

/-- State `(D, f, s)` before statement index `idx`. -/
def stateAt : Defs → Bounds.UB → Nat → List Stmt → Option (Defs × Bounds.UB × Stmt)
  | _, _, _, [] => none
  | D, f, 0, s :: _ => some (D, f, s)
  | D, f, n + 1, s :: rest => stateAt (D.after s) (Bounds.stmt f s).2 n rest

/-- Whether every variable in `vs` is absent from all `binds` in `stmts[lo..hi]`. -/
def noBindsInRange (vs : List Var) (lo hi : Nat) (stmts : List Stmt) : Bool :=
  let slice := (stmts.drop lo).take (hi - lo + 1)
  slice.all fun s => vs.all fun v => !s.binds.contains v

/-- Whether two guards with polarities `(g1, pos1)` at `i` and `(g2, pos2)` at `Dj` are complementary. -/
def compGuards (Dj : Defs) (g1 : Expr) (pos1 : Bool) (g2 : Expr) (pos2 : Bool) : Bool :=
  if pos1 != pos2 then g2 == g1 || Dj.resolve g2 == g1
  else Dj.isNot g2 g1 || Dj.isNot g1 g2

/-- Total non-identical equal-length hash argument lists under `f`. -/
def thashMergeable (f : Bounds.UB) (as bs : List Expr) : Bool :=
  as.length == bs.length && !(Expr.sameList as bs) &&
    as.all (Bounds.totalB f) && bs.all (Bounds.totalB f)

/-- Check whether `pair` is valid on `stmts`, returning the rewritten statements at `i` and `j`. -/
def validatePair (f0 : Bounds.UB) (pair : ThashPair) (stmts : List Stmt) : Option (Stmt × Stmt) := do
  if !(pair.i < pair.j && pair.j < stmts.length) then none
  else
    let (_, fi, si) ← stateAt [] f0 pair.i stmts
    let (Dj, _, sj) ← stateAt [] f0 pair.j stmts
    let ki ← classifyGuarded si
    let kj ← classifyGuarded sj
    let (gi, _) := ki.guardPol
    let (gj, _) := kj.guardPol
    let pos1' := match si with | .bind _ _ (.select ..) => pair.pos1 | _ => ki.guardPol.2
    let pos2' := match sj with | .bind _ _ (.select ..) => pair.pos2 | _ => kj.guardPol.2
    if !(gi == pair.g && pos1' == pair.pos1 && pos2' == pair.pos2) then none
    else if !(Bounds.isBit fi pair.g && Bounds.totalB fi pair.g) then none
    else if !(compGuards Dj pair.g pair.pos1 gj pair.pos2) then none
    else if !noBindsInRange (pair.g.vars ++ Expr.varsList pair.as ++ Expr.varsList pair.bs)
        pair.i pair.j stmts then none
    else if !thashMergeable fi pair.as pair.bs then none
    else if !(ki.occs.contains (pair.pos1, pair.as)) then none
    else if !(kj.occs.contains (pair.pos2, pair.bs)) then none
    else
      let tArms := if pair.pos1 then pair.as else pair.bs
      let fArms := if pair.pos1 then pair.bs else pair.as
      let newE := Expr.hash (zipSel pair.g tArms fArms)
      let si' := rwGuardedStmt pair.pos1 (.hash pair.as) newE si
      let sj' := rwGuardedStmt pair.pos2 (.hash pair.bs) newE sj
      let okLedger := fun s : Stmt => s.ledgerProblem.isNone
      if okLedger si' && okLedger sj' then some (si', sj') else none

/-- Replace element `idx` in `xs` with `v`. -/
def setAt (xs : List Stmt) (idx : Nat) (v : Stmt) : List Stmt :=
  match idx, xs with
  | 0, _ :: rest => v :: rest
  | n + 1, x :: rest => x :: setAt rest n v
  | _, [] => []

/-- Apply a verified `ThashPair` to `stmts`. -/
def applyPair (f0 : Bounds.UB) (pair : ThashPair) (stmts : List Stmt) : List Stmt :=
  match validatePair f0 pair stmts with
  | some (si', sj') => setAt (setAt stmts pair.i si') pair.j sj'
  | none => stmts

/-- Collected `.hash` occurrence `(stmtIdx, f, inScope, g, pos, args)`. -/
structure Occ where
  idx : Nat
  f : Bounds.UB
  inScope : List Var
  g : Expr
  pos : Bool
  args : List Expr

/-- Scan guarded `.hash` occurrences in `stmts`. -/
def collectOccs (D : Defs) (f : Bounds.UB) (inScope : List Var) (idx : Nat) :
    List Stmt → List Occ
  | [] => []
  | s :: rest =>
      let here := match classifyGuarded s with
        | some k => k.occs.map fun (pos, args) => { idx, f, inScope, g := k.guardPol.1, pos, args }
        | none => []
      here ++ collectOccs (D.after s) (Bounds.stmt f s).2 (inScope ++ s.binds) (idx + 1) rest

/-- Deduplicate occurrences keeping the first entry per `(idx, pos, args)`. -/
def dedupOccs : List Occ → List Occ
  | [] => []
  | o :: os =>
      let rest := dedupOccs os
      if rest.any (fun r => r.idx == o.idx && r.pos == o.pos && r.args == o.args)
      then rest else o :: rest

/-- Check if `o2` pairs with `o1`. -/
def canPair (f0 : Bounds.UB) (stmts : List Stmt) (o1 o2 : Occ) : Option ThashPair :=
  if !(o1.idx < o2.idx) then none
  else
    let p : ThashPair :=
      { i := o1.idx, j := o2.idx, g := o1.g, pos1 := o1.pos, pos2 := o2.pos,
        as := o1.args, bs := o2.args }
    let vars := p.g.vars ++ Expr.varsList p.as ++ Expr.varsList p.bs
    if vars.all (fun v => o1.inScope.contains v) && (validatePair f0 p stmts).isSome then
      some p
    else none

/-- Pair occurrences 1-to-1 greedily. -/
def pairOccs (f0 : Bounds.UB) (stmts : List Stmt) : Nat → List Occ → List ThashPair
  | 0, _ => []
  | _, [] => []
  | fuel + 1, o1 :: rest =>
      let rec findPartner : List Occ → List Occ → Option (ThashPair × List Occ)
        | [], _ => none
        | o2 :: tail, acc =>
            match canPair f0 stmts o1 o2 with
            | some p => some (p, acc.reverse ++ tail)
            | none => findPartner tail (o2 :: acc)
      match findPartner rest [] with
      | some (p, rest') => p :: pairOccs f0 stmts fuel rest'
      | none => pairOccs f0 stmts fuel rest

/-- Share transient hashes across complementary guarded statements (`shareBranchThash`). -/
def shareBranchThash (c : Circuit) : Circuit :=
  let stmts := c.body.toList
  let initVars := c.inputs.map (·.var)
  let f0 := Bounds.init c.inputs []
  let occs := dedupOccs (collectOccs [] f0 initVars 0 stmts)
  let pairs := pairOccs f0 stmts occs.length occs
  let body' := pairs.foldl (fun acc p => applyPair f0 p acc) stmts
  { c with body := body'.toArray }

/-! ## Sub-pass B: `shareBranchCheck` -/

/-- Classify a guarded range constraint `constrain (select g a 0 | select g 0 a) r`
    with `r.holds 0 = true` and `Bounds.isBit f g`, `Bounds.totalB f g`, `Bounds.totalB f a`. -/
def classifyCheck (D : Defs) (f : Bounds.UB) : Stmt → Option (Expr × Bool × Expr × Range)
  | .constrain e r =>
      if !r.holds 0 then none
      else match D.resolve e with
        | .select g a b =>
            if b == .const 0 then
              if Bounds.isBit f g && Bounds.totalB f g && Bounds.totalB f a then
                some (g, true, a, r)
              else none
            else if a == .const 0 then
              if Bounds.isBit f g && Bounds.totalB f g && Bounds.totalB f b then
                some (g, false, b, r)
              else none
            else none
        | _ => none
  | _ => none

/-- Whether two check guards `(g1, pos1)` and `(g2, pos2)` are complementary under `D`. -/
def compChecks (D : Defs) (g1 : Expr) (pos1 : Bool) (g2 : Expr) (pos2 : Bool) : Bool :=
  if pos1 != pos2 then D.resolve g1 == D.resolve g2
  else D.isNot g2 g1 || D.isNot g1 g2

/-- Classify a bounded inequality check `assert (lt bits (select g a 0 | select g 0 a) k)`
    where `fitsBits (ofInt k) bits = true`, `0 < (ofInt k).val`, and `Bounds.isBit f g`,
    `Bounds.totalB f g`, `Bounds.totalB f a`. -/
def classifyLtCheck (D : Defs) (f : Bounds.UB) : Stmt → Option (Expr × Bool × Expr × Nat × Int)
  | .assert c _ =>
      match D.resolve c with
      | .lt bits lhs (.const k) =>
          if !(Zkir.fitsBits (Fr.ofInt k) bits && decide (0 < (Fr.ofInt k).val)) then none
          else match D.resolve lhs with
            | .select g a b =>
                if b == .const 0 then
                  if Bounds.isBit f g && Bounds.totalB f g && Bounds.totalB f a then
                    some (g, true, a, bits, k)
                  else none
                else if a == .const 0 then
                  if Bounds.isBit f g && Bounds.totalB f g && Bounds.totalB f b then
                    some (g, false, b, bits, k)
                  else none
                else none
            | _ => none
      | _ => none
  | _ => none

/-- Merge two complementary guarded bounded `.lt` checks at `(D, f)` and `Dt` (with `bound` variables
    introduced between `s` and `t`), emitting `.lt bits (.select g tArm fArm) k` (or `.lt bits tArm k`
    when `tArm == fArm`). -/
def mergeLtPairAt (D Dt : Defs) (f : Bounds.UB) (bound : List Var) (s t : Stmt) : Option Stmt := do
  let (g1, pos1, a1, bits1, k1) ← classifyLtCheck D f s
  let (g2, pos2, a2, bits2, k2) ← classifyLtCheck Dt f t
  if !(bits1 == bits2 && k1 == k2 && compChecks D g1 pos1 g2 pos2 &&
      (g2.vars ++ a2.vars).all (fun v => !bound.contains v)) then none
  else
    let (tArm, fArm) := if pos1 then (a1, a2) else (a2, a1)
    let body := if tArm == fArm then tArm else .select g1 tArm fArm
    pure (.assert (.lt bits1 body (.const k1)) "")

/-- Merge two complementary guarded bounded `.lt` checks at `(D, f)`. -/
def mergeLtPair (D : Defs) (f : Bounds.UB) (s t : Stmt) : Option Stmt :=
  mergeLtPairAt D D f [] s t

/-- Merge two complementary guarded value constraints at `(D, f)` and `Dt` (with `bound` variables
    introduced between `s` and `t`). -/
def mergeCheckPairAt (D Dt : Defs) (f : Bounds.UB) (bound : List Var) (s t : Stmt) : Option Stmt :=
  match classifyCheck D f s, classifyCheck Dt f t with
  | some (g1, pos1, a1, r1), some (g2, pos2, a2, r2) =>
      if !(r1.same r2 && compChecks D g1 pos1 g2 pos2 &&
          (g2.vars ++ a2.vars).all (fun v => !bound.contains v)) then none
      else
        let (tArm, fArm) := if pos1 then (a1, a2) else (a2, a1)
        let body := if tArm == fArm then tArm else .select g1 tArm fArm
        pure (.constrain body r1)
  | _, _ => mergeLtPairAt D Dt f bound s t

/-- Merge two complementary guarded value constraints into one check. -/
def mergeCheckPair (D : Defs) (f : Bounds.UB) (s t : Stmt) : Option Stmt :=
  mergeCheckPairAt D D f [] s t

/-- Find a later complementary guarded check `t` resolving `t` through accumulated `Dt`,
    ensuring `t`'s resolved guard and operand variables are not bound in `[s..t)`. -/
def findCheckPartner (D : Defs) (f : Bounds.UB) (s : Stmt) :
    Defs → List Var → List Stmt → Option (Stmt × List Stmt)
  | _, _, [] => none
  | Dt, bound, t :: ts =>
      let later := fun (_ : Unit) =>
        (findCheckPartner D f s (Dt.after t) (bound ++ t.binds) ts).map fun r => (r.1, t :: r.2)
      match mergeCheckPairAt D Dt f bound s t with
      | some m => some (m, ts)
      | none => later ()

/-- Merge complementary guarded value constraints across a list of statements. -/
def mergeCheckGo : Nat → Defs → Bounds.UB → List Stmt → List Stmt
  | 0, _, _, l => l
  | _ + 1, _, _, [] => []
  | n + 1, D, f, s :: rest =>
      if s.isCheck then
        match findCheckPartner D f s D [] rest with
        | some (m, rest') => m :: mergeCheckGo n D f rest'
        | none => s :: mergeCheckGo n D (Bounds.stmt f s).2 rest
      else s :: mergeCheckGo n (D.after s) (Bounds.stmt f s).2 rest

/-- Share complementary guarded value constraints (`shareBranchCheck`). -/
def shareBranchCheck (c : Circuit) : Circuit :=
  { c with body := (mergeCheckGo c.body.size [] (Bounds.init c.inputs []) c.body.toList).toArray }

end ShareBranchOp

/-- Share complementary-branch transient hashes and guarded value constraints (`--O3`, `Pass.Sound`). -/
def Circuit.shareBranchOp (c : Circuit) : Circuit :=
  ShareBranchOp.shareBranchCheck (ShareBranchOp.shareBranchThash c)

end Damp.IR
