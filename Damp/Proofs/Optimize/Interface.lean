/-
Every pass keeps the circuit's interface.

`Circuit.run` and `Exec.run` read a circuit's inputs (variable and type), body
and outputs, so `Pass.Sound` and `Pass.SoundLedger` say nothing about the
rest of what the build ships: the circuit's name, its argument and result
shapes, the inputs' names and ranges, the output types, the communications
commitment flag, the builder's `errors`, and the name and shape of each
witness call (the JS executor converts arguments, results and witness answers
with exactly those). `Pass.KeepsInterface` says a pass changes none of them:

* `name`, `args`, `inputs`, `result`, `commCommitment` and `errors` are those
  of the original circuit, and so are the output types;
* every witness call of the result has a name and shape (for a typed witness,
  also the types of its results) that some witness call of the original has
  (`Circuit.WitnessesIn`), and the result has a ledger statement only if the
  original has one (the mark `WSig.ledger`), so it needs a proof only if the
  original does (`Circuit.SameInterface.needsProof`). Not more in general: `simplify` drops a call
  whose guard is the constant 0, so a signature may disappear. The pass that
  merges calls, `witnessIfMerge` (two calls of the same witness under
  complementary guards become one), keeps every signature the other way too
  (`Circuit.witnessIfMerge_keepsCalls`), since it merges only calls of the
  same name and shape (`WitnessIfMerge.tryMergeWitnesses_same`); a merge of
  calls of different shapes would look, to the one-way statement, like
  dropping one of them.

Assertion messages are not part of it: a pass that merges two assertions
cannot keep both messages.

It composes like soundness (`Pass.KeepsInterface.comp`, `runPasses_keepsInterface`,
`Pass.KeepsInterface.choose`), and every pass of every level and of the
`--ledger-opt` lists has it (`maxPasses_keepsInterface`,
`ledgerPasses_keepsInterface`, `ledgerMaxPasses_keepsInterface`).
-/
import Damp.Optimize.Pipeline

namespace Damp.IR

/-! ## Witness signatures -/

/-- The signature of a statement the interface keeps. -/
inductive WSig where
  /-- A witness call: its name, the shape of its result, and for a typed call
      the types of its results. -/
  | call (name : String) (shape : Shape) (types : Option (List Zkir.IrType))
  /-- A ledger statement: what makes a circuit need a proof (`Circuit.needsProof`). -/
  | ledger

/-- What the JS executor and the build use of a statement: for a witness call
    its signature, for a ledger statement the mark `WSig.ledger`, so that a
    pass that keeps every signature also keeps whether the circuit needs a
    proof (`Circuit.SameInterface.needsProof`). -/
def Stmt.wsig : Stmt → Option WSig
  | .witness _ name _ _ shape => some (.call name shape none)
  | .witnessTyped _ name _ outs shape => some (.call name shape (some (outs.map (·.2.1))))
  | .ledger .. | .ledgerTyped .. => some .ledger
  | _ => none

section
variable {v : Var} {hint name msg : String} {e g c a b : Expr} {r : Range} {reads : List Var}
  {ops : List (Impact.Op Expr)} {args : List Expr} {shape : Shape} {op : UnpackOp} {vs : List Var}
@[simp] theorem Stmt.wsig_bind : (Stmt.bind v hint e).wsig = none := rfl
@[simp] theorem Stmt.wsig_assert : (Stmt.assert c msg).wsig = none := rfl
@[simp] theorem Stmt.wsig_constrain : (Stmt.constrain e r).wsig = none := rfl
@[simp] theorem Stmt.wsig_ledger : (Stmt.ledger g reads ops).wsig = some .ledger := rfl
@[simp] theorem Stmt.wsig_bindVal : (Stmt.bindVal v hint e).wsig = none := rfl
@[simp] theorem Stmt.wsig_constrainEq : (Stmt.constrainEq a b).wsig = none := rfl
@[simp] theorem Stmt.wsig_unpack : (Stmt.unpack op e vs).wsig = none := rfl
@[simp] theorem Stmt.wsig_ledgerTyped {reads : List (Var × Zkir.IrType × List Var)} :
    (Stmt.ledgerTyped g reads ops).wsig = some .ledger := rfl
@[simp] theorem Stmt.wsig_witness {outs : List (Var × Option Range)} :
    (Stmt.witness g name args outs shape).wsig = some (.call name shape none) := rfl
@[simp] theorem Stmt.wsig_witnessTyped {outs : List (Var × Zkir.IrType × Option Range)} :
    (Stmt.witnessTyped g name args outs shape).wsig = some (.call name shape (some (outs.map (·.2.1)))) := rfl
end

/-- Every witness call of `l'` has the signature of some witness call of `l`,
    and `l'` has a ledger statement only if `l` has one (`WSig.ledger`). -/
def WitIn (l' l : List Stmt) : Prop :=
  ∀ s ∈ l', ∀ w, s.wsig = some w → ∃ t ∈ l, t.wsig = some w

namespace WitIn

theorem refl (l : List Stmt) : WitIn l l := fun s hs _ hw => ⟨s, hs, hw⟩

theorem trans {l₁ l₂ l₃ : List Stmt} (h₁ : WitIn l₁ l₂) (h₂ : WitIn l₂ l₃) : WitIn l₁ l₃ :=
  fun s hs w hw => let ⟨t, ht, htw⟩ := h₁ s hs w hw; h₂ t ht w htw

theorem nil (l : List Stmt) : WitIn [] l := fun _ h => by simp at h

theorem mono {l' l₁ l₂ : List Stmt} (h : WitIn l' l₁) (hsub : ∀ s ∈ l₁, s ∈ l₂) : WitIn l' l₂ :=
  fun s hs w hw => let ⟨t, ht, htw⟩ := h s hs w hw; ⟨t, hsub t ht, htw⟩

theorem append {a b l : List Stmt} (ha : WitIn a l) (hb : WitIn b l) : WitIn (a ++ b) l :=
  fun s hs => (List.mem_append.mp hs).elim (ha s) (hb s)

theorem cons {s : Stmt} {a l : List Stmt} (hs : WitIn [s] l) (ha : WitIn a l) : WitIn (s :: a) l :=
  append (a := [s]) hs ha

theorem of_subset {l' l : List Stmt} (h : ∀ s ∈ l', s ∈ l) : WitIn l' l :=
  mono (refl l') h

/-- A statement that is no witness call. -/
theorem single_none {s : Stmt} (h : s.wsig = none) (l : List Stmt) : WitIn [s] l := by
  intro t ht w hw; simp only [List.mem_singleton] at ht; subst ht; simp [h] at hw

/-- A statement with the signature of one of `l`. -/
theorem single_of {s t : Stmt} {l : List Stmt} (h : s.wsig = t.wsig) (ht : t ∈ l) : WitIn [s] l := by
  intro u hu w hw; simp only [List.mem_singleton] at hu; subst hu; exact ⟨t, ht, h ▸ hw⟩

/-- Statements each with no witness call or with the signature of `t`. -/
theorem of_each {a : List Stmt} {t : Stmt} {l : List Stmt} (ht : t ∈ l)
    (h : ∀ s ∈ a, s.wsig = none ∨ s.wsig = t.wsig) : WitIn a l := by
  intro s hs w hw
  rcases h s hs with h | h
  · simp [h] at hw
  · exact ⟨t, ht, h ▸ hw⟩

/-- Pointwise: a list rewritten statement by statement. -/
theorem map {g : Stmt → Stmt} (h : ∀ s, (g s).wsig = none ∨ (g s).wsig = s.wsig) (l : List Stmt) :
    WitIn (l.map g) l := by
  intro s hs w hw
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  rcases h t with h | h
  · simp [h] at hw
  · exact ⟨t, ht, h ▸ hw⟩

/-- A list rewritten statement by statement into lists. -/
theorem flatMap {g : Stmt → List Stmt} (h : ∀ s, WitIn (g s) [s]) (l : List Stmt) :
    WitIn (l.flatMap g) l := by
  intro s hs w hw
  obtain ⟨t, ht, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨u, hu, huw⟩ := h t s hs w hw
  simp only [List.mem_singleton] at hu; subst hu
  exact ⟨u, ht, huw⟩

/-- The head's part and the rest's part of a list rewritten from the front. -/
theorem cons_step {a b : List Stmt} {st : Stmt} {rest : List Stmt} (ha : WitIn a [st]) (hb : WitIn b rest) :
    WitIn (a ++ b) (st :: rest) :=
  append (mono ha (by simp)) (mono hb (by simp_all))

end WitIn

/-- Every witness call of `c'` has the signature of some witness call of `c`,
    and `c'` has a ledger statement only if `c` has one. -/
def Circuit.WitnessesIn (c' c : Circuit) : Prop := WitIn c'.body.toList c.body.toList

/-! ## The interface -/

/-- `c'` has the interface of `c`: the same name, arguments, inputs, result,
    commitment flag, builder errors and output types, and no witness call
    whose signature `c` lacks. -/
structure Circuit.SameInterface (c' c : Circuit) : Prop where
  name : c'.name = c.name
  args : c'.args = c.args
  inputs : c'.inputs = c.inputs
  result : c'.result = c.result
  commCommitment : c'.commCommitment = c.commCommitment
  errors : c'.errors = c.errors
  outputTypes : c'.outputs.map Prod.snd = c.outputs.map Prod.snd
  witnesses : c'.WitnessesIn c

theorem Circuit.SameInterface.refl (c : Circuit) : c.SameInterface c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, WitIn.refl _⟩

theorem Circuit.SameInterface.trans {c₁ c₂ c₃ : Circuit} (h₁ : c₁.SameInterface c₂) (h₂ : c₂.SameInterface c₃) :
    c₁.SameInterface c₃ :=
  ⟨h₁.name.trans h₂.name, h₁.args.trans h₂.args, h₁.inputs.trans h₂.inputs, h₁.result.trans h₂.result,
   h₁.commCommitment.trans h₂.commCommitment, h₁.errors.trans h₂.errors,
   h₁.outputTypes.trans h₂.outputTypes, WitIn.trans h₁.witnesses h₂.witnesses⟩

/-- A circuit with its body and outputs replaced has the interface of the
    original when the new body asks no other witness and the outputs keep
    their types. -/
theorem Circuit.SameInterface.update (c : Circuit) (body : Array Stmt) (outputs : List (Expr × Zkir.IrType))
    (hb : WitIn body.toList c.body.toList) (ho : outputs.map Prod.snd = c.outputs.map Prod.snd) :
    ({ c with body := body, outputs := outputs } : Circuit).SameInterface c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, ho, hb⟩

theorem Circuit.SameInterface.updateBody (c : Circuit) (body : Array Stmt) (hb : WitIn body.toList c.body.toList) :
    ({ c with body := body } : Circuit).SameInterface c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb⟩

/-- A circuit needs a proof exactly when it has a statement with the mark of a
    ledger statement. -/
theorem Circuit.needsProof_iff_wsig (c : Circuit) :
    c.needsProof = true ↔ ∃ s ∈ c.body.toList, s.wsig = some .ledger := by
  unfold Circuit.needsProof
  rw [← Array.any_toList, List.any_eq_true]
  constructor <;> rintro ⟨s, hs, h⟩ <;> refine ⟨s, hs, ?_⟩ <;> cases s <;> simp_all [Stmt.wsig]

/-- A circuit with the interface of `c` needs a proof only if `c` does: a pass
    never makes a circuit provable that was not (the converse is not asked: a
    pass may remove a circuit's last ledger statement when it can never run). -/
theorem Circuit.SameInterface.needsProof {c' c : Circuit} (h : c'.SameInterface c) :
    c'.needsProof = true → c.needsProof = true := by
  rw [Circuit.needsProof_iff_wsig, Circuit.needsProof_iff_wsig]
  rintro ⟨s, hs, hw⟩
  exact h.witnesses s hs _ hw

/-- A pass that keeps the interface of every circuit. -/
def Pass.KeepsInterface (f : Pass) : Prop := ∀ c, (f c).SameInterface c

theorem Pass.KeepsInterface.id : Pass.KeepsInterface fun c => c := Circuit.SameInterface.refl

theorem Pass.KeepsInterface.comp {f g : Pass} (hf : Pass.KeepsInterface f) (hg : Pass.KeepsInterface g) :
    Pass.KeepsInterface fun c => g (f c) := fun c => (hg (f c)).trans (hf c)

theorem Pass.KeepsInterface.choose {f g : Pass} {better : Circuit → Circuit → Bool}
    (hf : Pass.KeepsInterface f) (hg : Pass.KeepsInterface g) :
    Pass.KeepsInterface (Pass.choose f g better) := fun c => by
  simp only [Pass.choose]; split
  · exact hf c
  · exact hg c

theorem runPasses_keepsInterface : ∀ (ps : List Pass), (∀ f ∈ ps, Pass.KeepsInterface f) →
    Pass.KeepsInterface (runPasses ps)
  | [], _ => Pass.KeepsInterface.id
  | f :: ps, h => fun c =>
      (runPasses_keepsInterface ps (fun g hg => h g (List.mem_cons_of_mem _ hg)) (f c)).trans
        (h f (List.mem_cons_self ..) c)

/-! ## Output types -/

theorem mapNativeOutputs_types (g : Expr → Expr) (os : List (Expr × Zkir.IrType)) :
    (IR.mapNativeOutputs g os).map Prod.snd = os.map Prod.snd := by
  fun_induction IR.mapNativeOutputs g os <;> simp_all

theorem rwOutputs_types (f : Facts) (os : List (Expr × Zkir.IrType)) :
    (rwOutputs f os).map Prod.snd = os.map Prod.snd := by
  fun_induction rwOutputs f os <;> simp_all

theorem Circuit.mapNativeOutputs_types (g : Expr → Expr) (c : Circuit) :
    (c.mapNativeOutputs g).map Prod.snd = c.outputs.map Prod.snd :=
  IR.mapNativeOutputs_types g c.outputs

/-! ## The passes -/

theorem Stmt.optimize_wit {f f' : Facts} {s : Stmt} {a : List Stmt} (h : s.optimize f = some (a, f')) :
    WitIn a [s] := by
  intro t ht w hw
  refine ⟨s, List.mem_singleton_self _, ?_⟩
  cases s <;> simp only [Stmt.optimize] at h <;> (repeat' split at h) <;> simp_all <;>
    (try (obtain ⟨rfl, -⟩ := h)) <;> simp_all

theorem Stmt.optimizeAll_wit : ∀ (f : Facts) (l : List Stmt) {a : List Stmt} {f' : Facts},
    Stmt.optimizeAll f l = some (a, f') → WitIn a l
  | _, [], a, _, h => by simp only [Stmt.optimizeAll, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact WitIn.nil _
  | f, s :: rest, a, f', h => by
      simp only [Stmt.optimizeAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨⟨a₁, f₁⟩, h₁, ⟨a₂, f₂⟩, h₂, he⟩ := h
      cases he
      exact WitIn.cons_step (Stmt.optimize_wit h₁) (Stmt.optimizeAll_wit f₁ rest h₂)

theorem Circuit.simplify_keepsInterface : Pass.KeepsInterface Circuit.simplify := fun c => by
  unfold Circuit.simplify
  split
  · next body f h =>
    exact Circuit.SameInterface.update c _ _ (by simpa using Stmt.optimizeAll_wit _ _ h) (rwOutputs_types f _)
  · exact Circuit.SameInterface.refl c

/-- A statement rewrite that keeps every witness call's signature. -/
def Stmt.KeepsWsig (g : Stmt → Stmt) : Prop := ∀ s, (g s).wsig = none ∨ (g s).wsig = s.wsig

theorem Circuit.SameInterface.mapBody {g : Stmt → Stmt} (hg : Stmt.KeepsWsig g) (c : Circuit) :
    ({ c with body := c.body.map g } : Circuit).SameInterface c :=
  Circuit.SameInterface.updateBody c _ (by simpa using WitIn.map hg c.body.toList)

theorem Circuit.SameInterface.mapBodyList {g : Stmt → Stmt} (hg : Stmt.KeepsWsig g) (c : Circuit) :
    ({ c with body := (c.body.toList.map g).toArray } : Circuit).SameInterface c :=
  Circuit.SameInterface.updateBody c _ (by simpa using WitIn.map hg c.body.toList)

theorem Stmt.mapExprs_keepsWsig (g : Expr → Expr) : Stmt.KeepsWsig (Stmt.mapExprs g) := fun s => by
  cases s <;> simp [Stmt.mapExprs, ]

theorem Circuit.mapExprs_keepsInterface (g : Expr → Expr) : Pass.KeepsInterface (Circuit.mapExprs g) := fun c =>
  Circuit.SameInterface.update c _ _ (by simpa using WitIn.map (Stmt.mapExprs_keepsWsig _) c.body.toList)
    (Circuit.mapNativeOutputs_types _ c)

/-- Proves `Stmt.KeepsWsig g` for a rewrite `g` that changes only some kinds of statement. -/
macro "keepsWsig" g:ident : tactic =>
  `(tactic| (intro s; cases s <;> simp only [$g:ident] <;> (repeat' split) <;> simp))

theorem Circuit.foldDivmod_keepsInterface : Pass.KeepsInterface Circuit.foldDivmod :=
  Circuit.mapExprs_keepsInterface _
theorem Circuit.foldHashes_keepsInterface (p : Zkir.Prims) : Pass.KeepsInterface (Circuit.foldHashes p) :=
  Circuit.mapExprs_keepsInterface _
theorem Circuit.algebra_keepsInterface : Pass.KeepsInterface Circuit.algebra := fun c =>
  Circuit.mapExprs_keepsInterface _ c
theorem Circuit.shareSelects_keepsInterface : Pass.KeepsInterface Circuit.shareSelects :=
  Circuit.mapExprs_keepsInterface _
theorem Circuit.commuteOpt_keepsInterface : Pass.KeepsInterface Circuit.commuteOpt :=
  Pass.KeepsInterface.choose (Circuit.mapExprs_keepsInterface _) Pass.KeepsInterface.id

theorem Circuit.assertEq_keepsInterface : Pass.KeepsInterface Circuit.assertEq :=
  Circuit.SameInterface.mapBody (by keepsWsig Stmt.assertEq)
theorem Circuit.assertZero_keepsInterface : Pass.KeepsInterface Circuit.assertZero :=
  Circuit.SameInterface.mapBody (by keepsWsig Stmt.assertZero)
theorem Circuit.ledgerNormPushCell_keepsInterface : Pass.KeepsInterface Circuit.ledgerNormPushCell :=
  Circuit.SameInterface.mapBody (by keepsWsig LedgerQueryReuse.normPushCellStmt)
theorem Circuit.ledgerEffectsBatch_keepsInterface : Pass.KeepsInterface Circuit.ledgerEffectsBatch :=
  Circuit.SameInterface.mapBodyList (by keepsWsig LedgerEffectsBatch.batchStmt)
theorem Circuit.ledgerBatchPath_keepsInterface : Pass.KeepsInterface Circuit.ledgerBatchPath :=
  Circuit.SameInterface.mapBodyList (by keepsWsig LedgerBatchPath.batchStmt)
theorem Circuit.ledgerIntraDeadStore_keepsInterface : Pass.KeepsInterface Circuit.ledgerIntraDeadStore :=
  Circuit.SameInterface.mapBodyList (by keepsWsig LedgerIntraDeadStore.hoistDeadStmt)
theorem Circuit.ledgerPeephole_keepsInterface : Pass.KeepsInterface Circuit.ledgerPeephole :=
  Circuit.SameInterface.mapBodyList (by keepsWsig LedgerPeephole.peepStmt)
theorem Circuit.ledgerIdxFuse_keepsInterface : Pass.KeepsInterface Circuit.ledgerIdxFuse :=
  Circuit.SameInterface.mapBodyList (by keepsWsig LedgerIdxFuse.fuseStmt)

theorem Circuit.ledgerDupRead_keepsInterface : Pass.KeepsInterface Circuit.ledgerDupRead := fun c =>
  Circuit.SameInterface.updateBody c _ (by
    refine WitIn.flatMap (fun s => ?_) _
    cases s <;> simp only [LedgerDupRead.dedupStmt] <;> (repeat' split) <;>
      first
        | exact WitIn.refl _
        | exact WitIn.cons (fun u hu w hw => by
              simp only [List.mem_singleton] at hu; subst hu
              exact ⟨_, List.mem_singleton_self _, by simpa using hw⟩) (fun t ht w hw => by
            simp only [List.mem_map] at ht; obtain ⟨_, _, rfl⟩ := ht; simp at hw))

/-- Statements each no witness call or a witness call with the signature of `s`. -/
def SigsOf (a : List Stmt) (s : Stmt) : Prop := ∀ t ∈ a, t.wsig = none ∨ t.wsig = s.wsig

theorem SigsOf.witIn {a : List Stmt} {s : Stmt} (h : SigsOf a s) : WitIn a [s] :=
  WitIn.of_each (List.mem_singleton_self s) h

/-- Proves `SigsOf (g … s).1 s` by cases on the statement. -/
macro "sigsOf" s:ident g:ident : tactic =>
  `(tactic| (cases $s:ident <;> simp only [$g:ident] <;> (repeat' split) <;> simp_all [SigsOf]))

theorem Bounds.stmt_sigsOf (f : Bounds.UB) (s : Stmt) : SigsOf (Bounds.stmt f s).1 s := by
  sigsOf s Bounds.stmt

theorem Asserts.Known.stmt_sigsOf (K : Asserts.Known) (s : Stmt) : SigsOf (K.stmt s).1 s := by
  sigsOf s Asserts.Known.stmt

theorem Asserts.Known.stmts_wit (K : Asserts.Known) (l : List Stmt) : WitIn (K.stmts l).1 l := by
  fun_induction Asserts.Known.stmts K l with
  | case1 => exact WitIn.nil _
  | case2 K s rest r1 r2 ih => exact WitIn.cons_step (K.stmt_sigsOf s).witIn ih

theorem Circuit.asserts_keepsInterface : Pass.KeepsInterface Circuit.asserts := fun c =>
  Circuit.SameInterface.update c _ _ (by simpa using Asserts.Known.stmts_wit _ c.body.toList)
    (Circuit.mapNativeOutputs_types _ c)

theorem splitAssertWith_sigs (allowEq : Bool) (D : Defs) (f : Bounds.UB) (msg : String) (fuel : Nat) (e : Expr) :
    ∀ t ∈ splitAssertWith allowEq D f msg fuel e, t.wsig = none := by
  fun_induction splitAssertWith allowEq D f msg fuel e <;> (try simp_all) <;>
    (repeat' split) <;> (try simp_all) <;> intro t ht <;> rcases ht with ht | ht <;> simp_all

theorem assertSplitGoWith_wit (allowEq : Bool) (D : Defs) (f : Bounds.UB) (l : List Stmt) :
    WitIn (assertSplitGoWith allowEq D f l) l := by
  fun_induction assertSplitGoWith allowEq D f l with
  | case1 => exact WitIn.nil _
  | case2 D f c msg rest f' ih =>
      exact WitIn.cons_step (fun t ht w hw => by simp [splitAssertWith_sigs _ _ _ _ _ _ t ht] at hw) ih
  | case3 D f s rest _ ih => exact WitIn.cons_step (a := [s]) (WitIn.refl _) ih

theorem Circuit.assertSplit_keepsInterface : Pass.KeepsInterface Circuit.assertSplit := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using assertSplitGoWith_wit _ _ _ c.body.toList)
theorem Circuit.assertSplitMax_keepsInterface : Pass.KeepsInterface Circuit.assertSplitMax := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using assertSplitGoWith_wit _ _ _ c.body.toList)

theorem mergePair_wsig {D : Defs} {s t m : Stmt} (h : mergePair D s t = some m) : m.wsig = none := by
  unfold mergePair at h; (repeat' split at h) <;> simp_all <;> (try subst h) <;> simp

theorem findPartner_wit (D : Defs) (s : Stmt) :
    ∀ (bound : List Var) (l : List Stmt) {m : Stmt} {l' : List Stmt},
      findPartner D s bound l = some (m, l') → m.wsig = none ∧ ∀ u ∈ l', u ∈ l
  | _, [], _, _, h => by simp [findPartner] at h
  | bound, t :: ts, m, l', h => by
      unfold findPartner at h
      have later : ∀ {m l'}, (findPartner D s (bound ++ t.binds) ts).map (fun r => (r.1, t :: r.2)) = some (m, l') →
          m.wsig = none ∧ ∀ u ∈ l', u ∈ t :: ts := by
        intro m l' h
        obtain ⟨⟨m₀, l₀⟩, h₀, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        obtain ⟨hm, hl⟩ := findPartner_wit D s _ ts h₀
        exact ⟨hm, fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hl u hu)⟩
      split at h
      · next m₀ hm =>
        split at h
        · cases h; exact ⟨mergePair_wsig hm, fun u hu => List.mem_cons_of_mem _ hu⟩
        · exact later h
      · exact later h

theorem mergeGo_wit : ∀ (n : Nat) (D : Defs) (l : List Stmt), WitIn (mergeGo n D l) l
  | 0, _, l => by simp only [mergeGo]; exact WitIn.refl l
  | _ + 1, _, [] => by simp only [mergeGo]; exact WitIn.nil _
  | n + 1, D, s :: rest => by
      simp only [mergeGo]
      split
      · split
        · next m rest' hp =>
          obtain ⟨hm, hl⟩ := findPartner_wit D s [] rest hp
          exact WitIn.cons (WitIn.single_none hm _)
            (WitIn.mono (mergeGo_wit n D rest') (fun u hu => List.mem_cons_of_mem _ (hl u hu)))
        · exact WitIn.cons_step (a := [s]) (WitIn.refl _) (mergeGo_wit n D rest)
      · exact WitIn.cons_step (a := [s]) (WitIn.refl _) (mergeGo_wit n _ rest)

theorem Circuit.mergeChecks_keepsInterface : Pass.KeepsInterface Circuit.mergeChecks := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using mergeGo_wit _ _ c.body.toList)

theorem Bounds2.stmt_sigsOf (f : Bounds.UB) (R : Bounds2.Rel) (s : Stmt) : SigsOf (Bounds2.stmt f R s).1 s := by
  cases s <;> simp only [Bounds2.stmt] <;> (repeat' split) <;>
    first
      | exact Bounds.stmt_sigsOf _ _
      | simp [SigsOf]

theorem Bounds2.stmts_wit (f : Bounds.UB) (R : Bounds2.Rel) (l : List Stmt) : WitIn (Bounds2.stmts f R l).1 l := by
  fun_induction Bounds2.stmts f R l with
  | case1 => exact WitIn.nil _
  | case2 f R s rest r q ih => exact WitIn.cons_step (Bounds2.stmt_sigsOf f R s).witIn ih

theorem Circuit.bounds2_keepsInterface : Pass.KeepsInterface Circuit.bounds2 := fun c =>
  Circuit.SameInterface.update c _ _ (by simpa using Bounds2.stmts_wit _ _ c.body.toList)
    (Circuit.mapNativeOutputs_types _ c)

theorem Forward.stmt_wsig (elig : Var → Expr → Bool) (m : Forward.Map) (s : Stmt) :
    (Forward.stmt elig m s).1.wsig = s.wsig := by
  cases s <;> simp [Forward.stmt, ]

theorem Forward.go_wit (elig : Var → Expr → Bool) (m : Forward.Map) (l : List Stmt) :
    WitIn (Forward.go elig m l).1 l := by
  fun_induction Forward.go elig m l with
  | case1 => exact WitIn.nil _
  | case2 m s rest r q ih =>
      exact WitIn.cons_step (a := [_]) (WitIn.single_of (Forward.stmt_wsig elig m s) (List.mem_singleton_self _)) ih

theorem Circuit.forwardWith_keepsInterface (elig : Var → Expr → Bool) :
    Pass.KeepsInterface (Circuit.forwardWith elig) := fun c =>
  Circuit.SameInterface.update c _ _ (by simpa using Forward.go_wit _ _ c.body.toList) (by simp)

theorem Circuit.forward_keepsInterface : Pass.KeepsInterface Circuit.forward := fun c =>
  Circuit.forwardWith_keepsInterface _ c
theorem Circuit.forwardAll_keepsInterface : Pass.KeepsInterface Circuit.forwardAll := fun c =>
  Circuit.forwardWith_keepsInterface _ c
theorem Circuit.forwardPhash_keepsInterface : Pass.KeepsInterface Circuit.forwardPhash := fun c =>
  Circuit.forwardWith_keepsInterface _ c

theorem Circuit.forwardOpt_keepsInterface : Pass.KeepsInterface Circuit.forwardOpt :=
  Pass.KeepsInterface.choose
    (Pass.KeepsInterface.comp (Pass.KeepsInterface.comp Circuit.forward_keepsInterface Circuit.algebra_keepsInterface)
      Circuit.simplify_keepsInterface)
    Pass.KeepsInterface.id

theorem Circuit.forwardAllOpt_keepsInterface : Pass.KeepsInterface Circuit.forwardAllOpt :=
  Pass.KeepsInterface.choose
    (Pass.KeepsInterface.comp (Pass.KeepsInterface.comp Circuit.forwardAll_keepsInterface Circuit.algebra_keepsInterface)
      Circuit.simplify_keepsInterface)
    Pass.KeepsInterface.id

theorem BoolNorm.stmt_wsig (D : Defs) (f : Bounds.UB) (s : Stmt) : (BoolNorm.stmt D f s).1.wsig = s.wsig := by
  cases s <;> simp [BoolNorm.stmt, ]

theorem BoolNorm.stmts_wit (D : Defs) (f : Bounds.UB) (l : List Stmt) : WitIn (BoolNorm.stmts D f l).1 l := by
  fun_induction BoolNorm.stmts D f l with
  | case1 => exact WitIn.nil _
  | case2 D f s rest s' D' f' h rest' Dend fend h' ih =>
      have hs : (BoolNorm.stmt D f s).1 = s' := by rw [h]
      have hr : (BoolNorm.stmts D' f' rest).1 = rest' := by rw [h']
      rw [← hr] at *
      exact WitIn.cons_step (a := [s']) (WitIn.single_of (hs ▸ BoolNorm.stmt_wsig D f s) (List.mem_singleton_self _)) ih

theorem Circuit.boolNorm_keepsInterface : Pass.KeepsInterface Circuit.boolNorm := fun c =>
  Circuit.SameInterface.update c _ _ (by simpa using BoolNorm.stmts_wit _ _ c.body.toList)
    (Circuit.mapNativeOutputs_types _ c)

/-- `t` is no witness call or one with the signature of `s`. -/
def SigOf (t s : Stmt) : Prop := t.wsig = none ∨ t.wsig = s.wsig

theorem SigOf.witIn {t s : Stmt} (h : SigOf t s) : WitIn [t] [s] :=
  WitIn.of_each (List.mem_singleton_self s) (fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact h)

theorem SigOf.none {t s : Stmt} (h : t.wsig = none) : SigOf t s := Or.inl h

/-- Proves `SigOf (g … s).1 s` by cases on the statement. -/
macro "sigOf" s:ident g:ident : tactic =>
  `(tactic| (cases $s:ident <;> simp only [$g:ident] <;> (repeat' split) <;> simp_all [SigOf]))

/-- Takes apart an `Option` computation equal to `some _` down to the `some`. -/
macro "optCases" h:ident : tactic =>
  `(tactic| (repeat' (first
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at $h:ident)
      | (split at $h:ident)
      | (obtain ⟨_, _, $h:ident⟩ := $h:ident)
      | (cases $h:ident; done)
      | (subst $h:ident)
      | (exact ⟨_, _, rfl⟩))))

/-- A list rewritten from the front, one statement into one. -/
theorem WitIn.cons_one {t s : Stmt} {a rest : List Stmt} (h : SigOf t s) (ha : WitIn a rest) :
    WitIn (t :: a) (s :: rest) :=
  WitIn.cons_step (a := [t]) h.witIn ha

/-- A list rewritten from the front, one statement into at most one. -/
theorem WitIn.cons_opt {o : Option Stmt} {s : Stmt} {a rest : List Stmt} (h : ∀ t, o = some t → SigOf t s)
    (ha : WitIn a rest) : WitIn (match (generalizing := false) o with | some t => t :: a | none => a) (s :: rest) := by
  cases o with
  | none => exact WitIn.mono ha (by simp_all)
  | some t => exact WitIn.cons_one (h t rfl) ha

theorem BoolFold.stmt_sigOf (D : Defs) (f : Bounds.UB) (s : Stmt) : SigOf (BoolFold.stmt D f s).1 s := by
  sigOf s BoolFold.stmt

theorem BoolFold.stmts_wit (D : Defs) (f : Bounds.UB) (l : List Stmt) : WitIn (BoolFold.stmts D f l).1 l := by
  fun_induction BoolFold.stmts D f l with
  | case1 => exact WitIn.nil _
  | case2 D f s rest s' D' f' h rest' Dend fend h' ih =>
      have hs : (BoolFold.stmt D f s).1 = s' := by rw [h]
      have hr : (BoolFold.stmts D' f' rest).1 = rest' := by rw [h']
      rw [← hr] at *
      exact WitIn.cons_one (hs ▸ BoolFold.stmt_sigOf D f s) ih

theorem Circuit.boolFold_keepsInterface : Pass.KeepsInterface Circuit.boolFold := fun c =>
  Circuit.SameInterface.update c _ _ (by simpa using BoolFold.stmts_wit _ _ c.body.toList)
    (Circuit.mapNativeOutputs_types _ c)

theorem ShareDivmod.stmt_sigOf (D : Defs) (s : Stmt) : SigOf (ShareDivmod.stmt D s).1 s := by
  sigOf s ShareDivmod.stmt

theorem ShareDivmod.stmts_wit (D : Defs) (l : List Stmt) : WitIn (ShareDivmod.stmts D l).1 l := by
  fun_induction ShareDivmod.stmts D l with
  | case1 => exact WitIn.nil _
  | case2 D s rest s' D' h rest' Dend h' ih =>
      have hs : (ShareDivmod.stmt D s).1 = s' := by rw [h]
      have hr : (ShareDivmod.stmts D' rest).1 = rest' := by rw [h']
      rw [← hr] at *
      exact WitIn.cons_one (hs ▸ ShareDivmod.stmt_sigOf D s) ih

theorem Circuit.shareDivmod_keepsInterface : Pass.KeepsInterface Circuit.shareDivmod := fun c =>
  Circuit.SameInterface.update c _ _ (by simpa using ShareDivmod.stmts_wit _ c.body.toList)
    (Circuit.mapNativeOutputs_types _ c)

theorem Circuit.shareDivmodOpt_keepsInterface : Pass.KeepsInterface Circuit.shareDivmodOpt :=
  Pass.KeepsInterface.choose (Pass.KeepsInterface.comp Circuit.shareDivmod_keepsInterface Circuit.simplify_keepsInterface)
    Pass.KeepsInterface.id

theorem Circuit.shareDivmodFwdOpt_keepsInterface : Pass.KeepsInterface Circuit.shareDivmodFwdOpt :=
  Pass.KeepsInterface.choose
    (Pass.KeepsInterface.comp (Pass.KeepsInterface.comp Circuit.shareDivmod_keepsInterface Circuit.forward_keepsInterface)
      Circuit.simplify_keepsInterface)
    Pass.KeepsInterface.id

theorem GuardImply.stepStmt_sigOf (D : Defs) (f : Bounds.UB) (imp : GuardImply.Implies) (s : Stmt) :
    ∀ t, (GuardImply.stepStmt D f imp s).1 = some t → SigOf t s := by
  intro t ht
  cases s <;> simp only [GuardImply.stepStmt] at ht <;> (repeat' split at ht) <;>
    (try cases ht) <;> simp_all [SigOf]

theorem GuardImply.go_wit (D : Defs) (f : Bounds.UB) (imp : GuardImply.Implies) (l : List Stmt) :
    WitIn (GuardImply.go D f imp l).1 l := by
  fun_induction GuardImply.go D f imp l with
  | case1 => exact WitIn.nil _
  | case2 D f imp s rest sOpt D' f' imp' h rest' Dend fend impEnd h' body' ih =>
      have hs : (GuardImply.stepStmt D f imp s).1 = sOpt := by rw [h]
      have hr : (GuardImply.go D' f' imp' rest).1 = rest' := by rw [h']
      exact WitIn.cons_opt (fun t ht => GuardImply.stepStmt_sigOf D f imp s t (hs ▸ ht)) (hr ▸ ih)

theorem Circuit.guardImply_keepsInterface : Pass.KeepsInterface Circuit.guardImply := fun c =>
  Circuit.SameInterface.update c _ _ (by simpa using GuardImply.go_wit _ _ _ c.body.toList)
    (Circuit.mapNativeOutputs_types _ c)

theorem Option.orElse_some_cases {α : Type} {a : Option α} {b : Unit → Option α} {m : α}
    (h : a.orElse b = some m) : a = some m ∨ b () = some m := by
  cases a <;> simp_all [Option.orElse]

theorem GuardSelect.simpStmt_sigOf (D : Defs) (f : Bounds.UB) (GZ : GuardSelect.GuardZero) (s : Stmt) :
    SigOf (GuardSelect.simpStmt D f GZ s).1 s := by
  sigOf s GuardSelect.simpStmt

theorem GuardSelect.simpStmts_wit (D : Defs) (f : Bounds.UB) (GZ : GuardSelect.GuardZero) (l : List Stmt) :
    WitIn (GuardSelect.simpStmts D f GZ l).1 l := by
  fun_induction GuardSelect.simpStmts D f GZ l with
  | case1 => exact WitIn.nil _
  | case2 D f GZ s rest s' D' f' GZ' h rest' Dend fend GZend h' ih =>
      have hs : (GuardSelect.simpStmt D f GZ s).1 = s' := by rw [h]
      have hr : (GuardSelect.simpStmts D' f' GZ' rest).1 = rest' := by rw [h']
      exact WitIn.cons_one (hs ▸ GuardSelect.simpStmt_sigOf D f GZ s) (hr ▸ ih)

theorem GuardSelect.guardSimp_keepsInterface : Pass.KeepsInterface GuardSelect.guardSimp := fun c =>
  Circuit.SameInterface.update c _ _ (by simpa using GuardSelect.simpStmts_wit _ _ _ c.body.toList)
    (Circuit.mapNativeOutputs_types _ c)

theorem GuardSelect.mergeGuardedEqCmp_constrain {D : Defs} {f : Bounds.UB} {raw : Bool} {s t m : Stmt}
    (h : GuardSelect.mergeGuardedEqCmp D f raw s t = some m) : ∃ e r, m = .constrain e r := by
  unfold GuardSelect.mergeGuardedEqCmp at h
  optCases h

theorem GuardSelect.mergeGuardedPairWith_constrain {D : Defs} {f : Bounds.UB} {raw : Bool} {s t m : Stmt}
    (h : GuardSelect.mergeGuardedPairWith D f raw s t = some m) : ∃ e r, m = .constrain e r := by
  unfold GuardSelect.mergeGuardedPairWith at h
  rcases Option.orElse_some_cases h with h | h
  · optCases h
  · exact GuardSelect.mergeGuardedEqCmp_constrain h

theorem GuardSelect.mergeGuardedEqMul_constrain {D Dt : Defs} {f : Bounds.UB} {bound : List Var} {s t m : Stmt}
    (h : GuardSelect.mergeGuardedEqMul D Dt f bound s t = some m) : ∃ e r, m = .constrain e r := by
  unfold GuardSelect.mergeGuardedEqMul at h
  optCases h

theorem GuardSelect.mergePartnerAt_wsig {D Dt : Defs} {f : Bounds.UB} {bound : List Var} {s t m : Stmt}
    (h : GuardSelect.mergePartnerAt D Dt f bound s t = some m) : m.wsig = none := by
  unfold GuardSelect.mergePartnerAt at h
  have : ∃ e r, m = .constrain e r := by
    rcases Option.orElse_some_cases h with h | h
    · split at h
      · exact GuardSelect.mergeGuardedPairWith_constrain h
      · cases h
    · exact GuardSelect.mergeGuardedEqMul_constrain h
  obtain ⟨e, r, rfl⟩ := this; rfl

theorem GuardSelect.findPartner_wit (D : Defs) (f : Bounds.UB) (s : Stmt) :
    ∀ (Dt : Defs) (bound : List Var) (l : List Stmt) {m : Stmt} {l' : List Stmt},
      GuardSelect.findPartner D f s Dt bound l = some (m, l') → m.wsig = none ∧ ∀ u ∈ l', u ∈ l
  | _, _, [], _, _, h => by simp [GuardSelect.findPartner] at h
  | Dt, bound, t :: ts, m, l', h => by
      unfold GuardSelect.findPartner at h
      split at h
      · next m₀ hm => cases h; exact ⟨GuardSelect.mergePartnerAt_wsig hm, fun u hu => List.mem_cons_of_mem _ hu⟩
      · obtain ⟨⟨m₀, l₀⟩, h₀, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        obtain ⟨hm, hl⟩ := GuardSelect.findPartner_wit D f s _ _ ts h₀
        exact ⟨hm, fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hl u hu)⟩

theorem GuardSelect.mergeGo_wit : ∀ (n : Nat) (D : Defs) (f : Bounds.UB) (l : List Stmt),
    WitIn (GuardSelect.mergeGo n D f l) l
  | 0, _, _, l => by simp only [GuardSelect.mergeGo]; exact WitIn.refl l
  | _ + 1, _, _, [] => by simp only [GuardSelect.mergeGo]; exact WitIn.nil _
  | n + 1, D, f, s :: rest => by
      simp only [GuardSelect.mergeGo]
      split
      · split
        · next m rest' hp =>
          obtain ⟨hm, hl⟩ := GuardSelect.findPartner_wit D f s D [] rest hp
          exact WitIn.cons (WitIn.single_none hm _)
            (WitIn.mono (GuardSelect.mergeGo_wit n D f rest') (fun u hu => List.mem_cons_of_mem _ (hl u hu)))
        · exact WitIn.cons_step (a := [s]) (WitIn.refl _) (GuardSelect.mergeGo_wit n D _ rest)
      · exact WitIn.cons_step (a := [s]) (WitIn.refl _) (GuardSelect.mergeGo_wit n _ _ rest)

theorem GuardSelect.mergeGuardedEq_keepsInterface : Pass.KeepsInterface GuardSelect.mergeGuardedEq := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using GuardSelect.mergeGo_wit _ _ _ c.body.toList)

theorem Circuit.guardSelect_keepsInterface : Pass.KeepsInterface Circuit.guardSelect := fun c =>
  (GuardSelect.mergeGuardedEq_keepsInterface _).trans (GuardSelect.guardSimp_keepsInterface c)

theorem GuardSelect.simpGuardedStmt_sigOf (skipHash : Bool) (D : Defs) (f : Bounds.UB) (multi : List Var) (s : Stmt) :
    SigOf ((GuardSelect.simpGuardedStmt skipHash D f multi s).getD s) s := by
  cases h : GuardSelect.simpGuardedStmt skipHash D f multi s with
  | none => exact Or.inr rfl
  | some m =>
      have : ∃ e r, m = .constrain e r := by
        unfold GuardSelect.simpGuardedStmt at h
        optCases h
      obtain ⟨e, r, rfl⟩ := this
      exact Or.inl rfl

theorem GuardSelect.simpGuardedGo_wit (skipHash : Bool) (multi : List Var) (D : Defs) (f : Bounds.UB)
    (l : List Stmt) : WitIn (GuardSelect.simpGuardedGo skipHash multi D f l) l := by
  fun_induction GuardSelect.simpGuardedGo skipHash multi D f l with
  | case1 => exact WitIn.nil _
  | case2 D f s rest s' ih => exact WitIn.cons_one (GuardSelect.simpGuardedStmt_sigOf _ _ _ _ s) ih

theorem GuardSelect.simpGuardedEq_keepsInterface (skipHash : Bool) :
    Pass.KeepsInterface (GuardSelect.simpGuardedEq skipHash) := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using GuardSelect.simpGuardedGo_wit _ _ _ _ c.body.toList)

theorem Circuit.simpGuardedEq_keepsInterface : Pass.KeepsInterface Circuit.simpGuardedEq :=
  GuardSelect.simpGuardedEq_keepsInterface false
theorem Circuit.simpGuardedEqNoHash_keepsInterface : Pass.KeepsInterface Circuit.simpGuardedEqNoHash :=
  GuardSelect.simpGuardedEq_keepsInterface true

theorem ite_none_some {α : Type} {c : Prop} [Decidable c] {x : Option α} {y : α}
    (h : (if c then none else x) = some y) : x = some y := by
  split at h
  · cases h
  · exact h

theorem ite_some_none {α : Type} {c : Prop} [Decidable c] {x y : α}
    (h : (if c then some x else none) = some y) : x = y := by
  split at h
  · exact Option.some.inj h
  · cases h

/-- Replacing a statement of a list by one that is no witness call. -/
theorem WitIn.setAt {set : List Stmt → Nat → Stmt → List Stmt}
    (hset : ∀ xs i v, ∀ u ∈ set xs i v, u = v ∨ u ∈ xs) {v : Stmt} (hv : v.wsig = none) (xs : List Stmt) (i : Nat) :
    WitIn (set xs i v) xs := by
  intro u hu w hw
  rcases hset xs i v u hu with rfl | hu
  · simp [hv] at hw
  · exact ⟨u, hu, hw⟩

/-- Replacing two statements of a list, each by one that is no witness call or
    has the signature of a statement of the list. -/
theorem WitIn.setAt2 {set : List Stmt → Nat → Stmt → List Stmt}
    (hset : ∀ xs i v, ∀ u ∈ set xs i v, u = v ∨ u ∈ xs) {a b : Stmt} {l : List Stmt}
    (ha : a.wsig = none ∨ ∃ t ∈ l, t.wsig = a.wsig) (hb : b.wsig = none ∨ ∃ t ∈ l, t.wsig = b.wsig)
    (i j : Nat) : WitIn (set (set l i a) j b) l := by
  intro u hu w hw
  rcases hset _ j b u hu with rfl | hu
  · rcases hb with h | ⟨t, ht, htw⟩
    · simp [h] at hw
    · exact ⟨t, ht, htw ▸ hw⟩
  · rcases hset l i a u hu with rfl | hu
    · rcases ha with h | ⟨t, ht, htw⟩
      · simp [h] at hw
      · exact ⟨t, ht, htw ▸ hw⟩
    · exact ⟨u, hu, hw⟩

theorem ShareBranchOp.setAt_mem : ∀ (xs : List Stmt) (i : Nat) (v : Stmt), ∀ u ∈ ShareBranchOp.setAt xs i v, u = v ∨ u ∈ xs
  | [], i, v, u, h => by cases i <;> simp [ShareBranchOp.setAt] at h
  | x :: rest, 0, v, u, h => by
      simp only [ShareBranchOp.setAt, List.mem_cons] at h
      rcases h with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
  | x :: rest, n + 1, v, u, h => by
      simp only [ShareBranchOp.setAt, List.mem_cons] at h
      rcases h with h | h
      · exact .inr (h ▸ List.mem_cons_self ..)
      · rcases ShareBranchOp.setAt_mem rest n v u h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)

theorem ShareBranchPhash.setAt_mem : ∀ (xs : List Stmt) (i : Nat) (v : Stmt), ∀ u ∈ ShareBranchPhash.setAt xs i v, u = v ∨ u ∈ xs
  | [], i, v, u, h => by cases i <;> simp [ShareBranchPhash.setAt] at h
  | x :: rest, 0, v, u, h => by
      simp only [ShareBranchPhash.setAt, List.mem_cons] at h
      rcases h with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
  | x :: rest, n + 1, v, u, h => by
      simp only [ShareBranchPhash.setAt, List.mem_cons] at h
      rcases h with h | h
      · exact .inr (h ▸ List.mem_cons_self ..)
      · rcases ShareBranchPhash.setAt_mem rest n v u h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)

/-- Folding rewrites that each ask no other witness asks no other witness. -/
theorem WitIn.foldl {α : Type} (g : List Stmt → α → List Stmt) (hg : ∀ acc p, WitIn (g acc p) acc) :
    ∀ (ps : List α) (l : List Stmt), WitIn (ps.foldl g l) l
  | [], l => WitIn.refl l
  | p :: ps, l => (WitIn.foldl g hg ps (g l p)).trans (hg l p)

theorem ShareBranchOp.rwGuardedStmt_wsig {pos : Bool} {old new : Expr} {s : Stmt} {k : ShareBranchOp.GuardedKind}
    (h : ShareBranchOp.classifyGuarded s = some k) :
    (ShareBranchOp.rwGuardedStmt pos old new s).wsig = none ∨ (ShareBranchOp.rwGuardedStmt pos old new s).wsig = s.wsig := by
  simp only [ShareBranchOp.rwGuardedStmt, h]
  cases k with
  | ledger =>
      right
      cases s <;> simp only [ShareBranchOp.classifyGuarded] at h <;> (repeat' split at h) <;>
        simp_all [Stmt.wsig, ShareBranchOp.GuardedKind.rwStmt]
  | _ => left; simp only [ShareBranchOp.GuardedKind.rwStmt]; (repeat' split) <;> rfl

theorem ShareBranchOp.stateAt_mem : ∀ {D f n l x}, ShareBranchOp.stateAt D f n l = some x → x.2.2 ∈ l
  | _, _, _, [], _, h => by simp [ShareBranchOp.stateAt] at h
  | _, _, 0, _ :: _, _, h => by
      simp only [ShareBranchOp.stateAt, Option.some.injEq] at h; subst h; exact List.mem_cons_self ..
  | _, _, _ + 1, _ :: _, _, h => by
      simp only [ShareBranchOp.stateAt] at h
      exact List.mem_cons_of_mem _ (ShareBranchOp.stateAt_mem h)

theorem ShareBranchOp.validatePair_wsig {f0 : Bounds.UB} {p : ShareBranchOp.ThashPair} {l : List Stmt} {a b : Stmt}
    (h : ShareBranchOp.validatePair f0 p l = some (a, b)) :
    (a.wsig = none ∨ ∃ t ∈ l, t.wsig = a.wsig) ∧ (b.wsig = none ∨ ∃ t ∈ l, t.wsig = b.wsig) := by
  unfold ShareBranchOp.validatePair at h
  split at h
  · cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x1, hx1, x2, hx2, ki, hki, kj, hkj, h⟩ := h
  repeat (replace h := ite_none_some h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ite_some_none h)
  exact ⟨(ShareBranchOp.rwGuardedStmt_wsig hki).imp id fun e => ⟨_, ShareBranchOp.stateAt_mem hx1, e.symm⟩,
    (ShareBranchOp.rwGuardedStmt_wsig hkj).imp id fun e => ⟨_, ShareBranchOp.stateAt_mem hx2, e.symm⟩⟩


theorem ShareBranchOp.applyPair_wit (f0 : Bounds.UB) (p : ShareBranchOp.ThashPair) (l : List Stmt) :
    WitIn (ShareBranchOp.applyPair f0 p l) l := by
  unfold ShareBranchOp.applyPair
  split
  · next a b h =>
    obtain ⟨ha, hb⟩ := ShareBranchOp.validatePair_wsig h
    exact WitIn.setAt2 ShareBranchOp.setAt_mem ha hb _ _
  · exact WitIn.refl l

theorem ShareBranchOp.shareBranchThash_keepsInterface : Pass.KeepsInterface ShareBranchOp.shareBranchThash := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using WitIn.foldl _ (fun acc p => ShareBranchOp.applyPair_wit _ p acc) _ _)

theorem ShareBranchOp.mergeLtPairAt_wsig {D Dt : Defs} {f : Bounds.UB} {bound : List Var} {s t m : Stmt}
    (h : ShareBranchOp.mergeLtPairAt D Dt f bound s t = some m) : m.wsig = none := by
  unfold ShareBranchOp.mergeLtPairAt at h
  have : ∃ e r, m = .assert e r := by optCases h
  obtain ⟨_, _, rfl⟩ := this; rfl

theorem ShareBranchOp.mergeCheckPairAt_wsig {D Dt : Defs} {f : Bounds.UB} {bound : List Var} {s t m : Stmt}
    (h : ShareBranchOp.mergeCheckPairAt D Dt f bound s t = some m) : m.wsig = none := by
  unfold ShareBranchOp.mergeCheckPairAt at h
  split at h
  · have : ∃ e r, m = .constrain e r := by optCases h
    obtain ⟨_, _, rfl⟩ := this; rfl
  · exact ShareBranchOp.mergeLtPairAt_wsig h

theorem ShareBranchOp.findCheckPartner_wit (D : Defs) (f : Bounds.UB) (s : Stmt) :
    ∀ (Dt : Defs) (bound : List Var) (l : List Stmt) {m : Stmt} {l' : List Stmt},
      ShareBranchOp.findCheckPartner D f s Dt bound l = some (m, l') → m.wsig = none ∧ ∀ u ∈ l', u ∈ l
  | _, _, [], _, _, h => by simp [ShareBranchOp.findCheckPartner] at h
  | Dt, bound, t :: ts, m, l', h => by
      unfold ShareBranchOp.findCheckPartner at h
      split at h
      · next m₀ hm => cases h; exact ⟨ShareBranchOp.mergeCheckPairAt_wsig hm, fun u hu => List.mem_cons_of_mem _ hu⟩
      · obtain ⟨⟨m₀, l₀⟩, h₀, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        obtain ⟨hm, hl⟩ := ShareBranchOp.findCheckPartner_wit D f s _ _ ts h₀
        exact ⟨hm, fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hl u hu)⟩

theorem ShareBranchOp.mergeCheckGo_wit : ∀ (n : Nat) (D : Defs) (f : Bounds.UB) (l : List Stmt),
    WitIn (ShareBranchOp.mergeCheckGo n D f l) l
  | 0, _, _, l => by simp only [ShareBranchOp.mergeCheckGo]; exact WitIn.refl l
  | _ + 1, _, _, [] => by simp only [ShareBranchOp.mergeCheckGo]; exact WitIn.nil _
  | n + 1, D, f, s :: rest => by
      simp only [ShareBranchOp.mergeCheckGo]
      split
      · split
        · next m rest' hp =>
          obtain ⟨hm, hl⟩ := ShareBranchOp.findCheckPartner_wit D f s D [] rest hp
          exact WitIn.cons (WitIn.single_none hm _)
            (WitIn.mono (ShareBranchOp.mergeCheckGo_wit n D f rest') (fun u hu => List.mem_cons_of_mem _ (hl u hu)))
        · exact WitIn.cons_step (a := [s]) (WitIn.refl _) (ShareBranchOp.mergeCheckGo_wit n D _ rest)
      · exact WitIn.cons_step (a := [s]) (WitIn.refl _) (ShareBranchOp.mergeCheckGo_wit n _ _ rest)

theorem Circuit.shareBranchOp_keepsInterface : Pass.KeepsInterface Circuit.shareBranchOp := fun c =>
  (Circuit.SameInterface.updateBody _ _ (by simpa using ShareBranchOp.mergeCheckGo_wit _ _ _ _)).trans
    (ShareBranchOp.shareBranchThash_keepsInterface c)

theorem ShareBranchPhash.classifyAddSelFrom_ne_ledger {x y : Expr} {left : Bool} {g : Expr} {rs : List Var}
    {ops : List (Impact.Op Expr)} : ShareBranchPhash.classifyAddSelFrom x y left ≠ some (.ledger g rs ops) := by
  unfold ShareBranchPhash.classifyAddSelFrom
  split <;> (repeat' split) <;> simp

theorem ShareBranchPhash.classifyAddSel_ne_ledger {x y : Expr} {g : Expr} {rs : List Var}
    {ops : List (Impact.Op Expr)} : ShareBranchPhash.classifyAddSel x y ≠ some (.ledger g rs ops) := by
  unfold ShareBranchPhash.classifyAddSel
  split
  · next k hk => intro h; cases h; exact ShareBranchPhash.classifyAddSelFrom_ne_ledger hk
  · exact ShareBranchPhash.classifyAddSelFrom_ne_ledger

theorem ShareBranchPhash.rwGuardedStmt_wsig {old new : Expr} {s : Stmt} {k : ShareBranchPhash.GuardedKind}
    (h : ShareBranchPhash.classifyGuarded s = some k) :
    (ShareBranchPhash.rwGuardedStmt old new s).wsig = none ∨ (ShareBranchPhash.rwGuardedStmt old new s).wsig = s.wsig := by
  simp only [ShareBranchPhash.rwGuardedStmt, h]
  cases k with
  | ledger =>
      right
      cases s <;> simp only [ShareBranchPhash.classifyGuarded] at h <;> (repeat' split at h) <;>
        simp_all [Stmt.wsig, ShareBranchPhash.GuardedKind.rwStmt, ShareBranchPhash.classifyAddSel_ne_ledger]
  | _ => left; simp only [ShareBranchPhash.GuardedKind.rwStmt]; (repeat' split) <;> rfl

theorem ShareBranchPhash.stateAt_mem : ∀ {D f GZ n l x}, ShareBranchPhash.stateAt D f GZ n l = some x → x.2.2.2 ∈ l
  | _, _, _, _, [], _, h => by simp [ShareBranchPhash.stateAt] at h
  | _, _, _, 0, _ :: _, _, h => by
      simp only [ShareBranchPhash.stateAt, Option.some.injEq] at h; subst h; exact List.mem_cons_self ..
  | _, _, _, _ + 1, _ :: _, _, h => by
      simp only [ShareBranchPhash.stateAt] at h
      exact List.mem_cons_of_mem _ (ShareBranchPhash.stateAt_mem h)

theorem ShareBranchPhash.validatePair_wsig {f0 : Bounds.UB} {p : ShareBranchPhash.BranchPair} {l : List Stmt}
    {a b : Stmt} (h : ShareBranchPhash.validatePair f0 p l = some (a, b)) :
    (a.wsig = none ∨ ∃ t ∈ l, t.wsig = a.wsig) ∧ (b.wsig = none ∨ ∃ t ∈ l, t.wsig = b.wsig) := by
  unfold ShareBranchPhash.validatePair at h
  split at h
  · cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x1, hx1, x2, hx2, ki, hki, kj, hkj, h⟩ := h
  repeat (replace h := ite_none_some h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ite_some_none h)
  exact ⟨(ShareBranchPhash.rwGuardedStmt_wsig hki).imp id fun e => ⟨_, ShareBranchPhash.stateAt_mem hx1, e.symm⟩,
    (ShareBranchPhash.rwGuardedStmt_wsig hkj).imp id fun e => ⟨_, ShareBranchPhash.stateAt_mem hx2, e.symm⟩⟩


theorem ShareBranchPhash.applyPair_wit (f0 : Bounds.UB) (p : ShareBranchPhash.BranchPair) (l : List Stmt) :
    WitIn (ShareBranchPhash.applyPair f0 p l) l := by
  unfold ShareBranchPhash.applyPair
  split
  · next a b h =>
    obtain ⟨ha, hb⟩ := ShareBranchPhash.validatePair_wsig h
    exact WitIn.setAt2 ShareBranchPhash.setAt_mem ha hb _ _
  · exact WitIn.refl l

theorem Circuit.shareBranchPhash_keepsInterface : Pass.KeepsInterface Circuit.shareBranchPhash := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using WitIn.foldl _ (fun acc p => ShareBranchPhash.applyPair_wit _ p acc) _ _)

theorem shareStmt_sigOf (D : Defs) (rs : List Repl) (s : Stmt) : SigOf (shareStmt D rs s) s := by
  sigOf s shareStmt

theorem shareGo_wit (plan : Nat → List Repl) (D : Defs) (i : Nat) (l : List Stmt) :
    WitIn (shareGo plan D i l) l := by
  fun_induction shareGo plan D i l with
  | case1 => exact WitIn.nil _
  | case2 D i s rest ih => exact WitIn.cons_one (shareStmt_sigOf _ _ s) ih

theorem Circuit.shareGuarded_keepsInterface : Pass.KeepsInterface Circuit.shareGuarded := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using shareGo_wit _ _ _ c.body.toList)

theorem guardPhashStmt_sigOf (D : Defs) (S : List (Expr × Nat)) (s : Stmt) : SigOf (guardPhashStmt D S s) s := by
  sigOf s guardPhashStmt

theorem guardPhashGo_wit (D : Defs) (S : List (Expr × Nat)) (l : List Stmt) : WitIn (guardPhashGo D S l) l := by
  fun_induction guardPhashGo D S l with
  | case1 => exact WitIn.nil _
  | case2 D S s rest ih => exact WitIn.cons_one (guardPhashStmt_sigOf _ _ s) ih

theorem Circuit.guardPhash_keepsInterface : Pass.KeepsInterface Circuit.guardPhash := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using guardPhashGo_wit _ _ c.body.toList)

theorem deadPhashChecks_wsig (f : Bounds.UB) (al : List Zkir.AlignAtom) (xs : List Expr) :
    ∀ t ∈ deadPhashChecks f al xs, t.wsig = none := by
  intro t ht
  simp only [deadPhashChecks, List.mem_map] at ht
  obtain ⟨_, _, rfl⟩ := ht; rfl

/-- Statements none of which is a witness call ask no witness. -/
theorem WitIn.of_noneOrLedger {a l : List Stmt} (h : ∀ t ∈ a, t.wsig = none ∨ t.wsig = some .ledger)
    (hl : ∃ t ∈ l, t.wsig = some .ledger) : WitIn a l := by
  intro s hs w hw
  obtain ⟨t, ht, htw⟩ := hl
  rcases h s hs with h | h
  · simp [h] at hw
  · exact ⟨t, ht, htw.trans (h.symm.trans hw)⟩

theorem WitIn.of_none {a : List Stmt} (h : ∀ t ∈ a, t.wsig = none) (l : List Stmt) : WitIn a l :=
  fun t ht w hw => by simp [h t ht] at hw

theorem ZeroLedger.zeroExprChecks_wsig (f : Bounds.UB) (reads : List Var) (e : Expr) :
    ∀ t ∈ ZeroLedger.zeroExprChecks f reads e, t.wsig = none := by
  unfold ZeroLedger.zeroExprChecks
  split
  · split
    · exact deadPhashChecks_wsig _ _ _
    · simp
  · simp

theorem ZeroLedger.zeroLedgerPhashGo_wit (D : Defs) (f : Bounds.UB) (l : List Stmt) :
    WitIn (ZeroLedger.zeroLedgerPhashGo D f l) l := by
  fun_induction ZeroLedger.zeroLedgerPhashGo D f l <;> first
    | exact WitIn.nil _
    | exact WitIn.cons_one (Or.inr rfl) ‹_›
    | refine WitIn.append (WitIn.of_none ?_ _) (WitIn.cons_one (t := .ledger _ _ _) (Or.inr rfl) ‹_›)
      intro t ht
      obtain ⟨_, _, ht⟩ := List.mem_flatMap.mp ht
      exact ZeroLedger.zeroExprChecks_wsig _ _ _ t ht

theorem Circuit.zeroLedgerPhash_keepsInterface : Pass.KeepsInterface Circuit.zeroLedgerPhash := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using ZeroLedger.zeroLedgerPhashGo_wit _ _ c.body.toList)

theorem ZeroLedger.deadZeroLedgerGo_wit (D : Defs) (f : Bounds.UB) (l : List Stmt) :
    WitIn (ZeroLedger.deadZeroLedgerGo D f l) l := by
  fun_induction ZeroLedger.deadZeroLedgerGo D f l <;> first
    | exact WitIn.nil _
    | exact WitIn.cons_one (Or.inr rfl) ‹_›
    | exact WitIn.mono ‹WitIn _ _› (fun u hu => List.mem_cons_of_mem _ hu)

theorem Circuit.deadZeroLedger_keepsInterface : Pass.KeepsInterface Circuit.deadZeroLedger := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using ZeroLedger.deadZeroLedgerGo_wit _ _ c.body.toList)

theorem annotate_fst (f : Bounds.UB) : ∀ (l : List Stmt), (Emit.annotate f l).map Prod.fst = l
  | [] => rfl
  | s :: rest => by simp [Emit.annotate, annotate_fst _ rest]

/-- A backward scan whose step keeps the statement or replaces it by statements
    that are no witness calls. -/
theorem WitIn.foldr_kept (step : Stmt × Bounds.UB → DeadPhashAcc → DeadPhashAcc)
    (hstep : ∀ sf acc, ∃ new, (step sf acc).kept = new ++ acc.kept ∧ WitIn new [sf.1])
    (init : DeadPhashAcc) (hinit : init.kept = []) :
    ∀ ss : List (Stmt × Bounds.UB), WitIn (ss.foldr step init).kept (ss.map Prod.fst)
  | [] => by simp [hinit]; exact WitIn.nil _
  | sf :: ss => by
      obtain ⟨new, he, hw⟩ := hstep sf (ss.foldr step init)
      simp only [List.foldr_cons, List.map_cons, he]
      exact WitIn.cons_step hw (WitIn.foldr_kept step hstep init hinit ss)

theorem deadPhashStep_kept (sf : Stmt × Bounds.UB) (acc : DeadPhashAcc) :
    ∃ new, (deadPhashStep sf acc).kept = new ++ acc.kept ∧ WitIn new [sf.1] := by
  unfold deadPhashStep
  split
  · split
    · exact ⟨_, rfl, WitIn.of_none (deadPhashChecks_wsig _ _ _) _⟩
    · exact ⟨[sf.1], rfl, WitIn.refl _⟩
  · exact ⟨[sf.1], rfl, WitIn.refl _⟩

theorem Circuit.deadPhash_keepsInterface : Pass.KeepsInterface Circuit.deadPhash := fun c =>
  Circuit.SameInterface.updateBody c _ (by
    have := WitIn.foldr_kept deadPhashStep deadPhashStep_kept { kept := [], live := c.outputs.flatMap (·.1.vars) }
      rfl (Emit.annotate (Bounds.init c.inputs []) c.body.toList)
    rw [annotate_fst] at this
    simpa [deadPhashList] using this)

mutual
theorem DeadPhashExpr.exprPhashChecks_wsig (f : Bounds.UB) : ∀ (e : Expr),
    ∀ t ∈ DeadPhashExpr.exprPhashChecks f e, t.wsig = none
  | .var _, t, h | .const _, t, h | .invalid _, t, h | .zop .., t, h => by
      simp [DeadPhashExpr.exprPhashChecks] at h
  | .add a b, t, h | .mul a b, t, h | .lt _ a b, t, h | .eq a b, t, h => by
      simp only [DeadPhashExpr.exprPhashChecks, List.mem_append] at h
      rcases h with h | h
      · exact DeadPhashExpr.exprPhashChecks_wsig f a t h
      · exact DeadPhashExpr.exprPhashChecks_wsig f b t h
  | .neg a, t, h | .disclose a, t, h | .divmod _ _ a, t, h => by
      simp only [DeadPhashExpr.exprPhashChecks] at h
      exact DeadPhashExpr.exprPhashChecks_wsig f a t h
  | .select c a b, t, h => by
      simp only [DeadPhashExpr.exprPhashChecks, List.mem_append] at h
      rcases h with (h | h) | h
      · exact DeadPhashExpr.exprPhashChecks_wsig f c t h
      · exact DeadPhashExpr.exprPhashChecks_wsig f a t h
      · exact DeadPhashExpr.exprPhashChecks_wsig f b t h
  | .hash xs, t, h => by
      simp only [DeadPhashExpr.exprPhashChecks] at h
      exact DeadPhashExpr.exprPhashChecksList_wsig f xs t h
  | .phash _ al xs, t, h => by
      simp only [DeadPhashExpr.exprPhashChecks] at h
      exact deadPhashChecks_wsig f al xs t h
theorem DeadPhashExpr.exprPhashChecksList_wsig (f : Bounds.UB) : ∀ (xs : List Expr),
    ∀ t ∈ DeadPhashExpr.exprPhashChecksList f xs, t.wsig = none
  | [], t, h => by simp [DeadPhashExpr.exprPhashChecksList] at h
  | x :: xs, t, h => by
      simp only [DeadPhashExpr.exprPhashChecksList, List.mem_append] at h
      rcases h with h | h
      · exact DeadPhashExpr.exprPhashChecks_wsig f x t h
      · exact DeadPhashExpr.exprPhashChecksList_wsig f xs t h
end

theorem DeadPhashExpr.step_kept (sf : Stmt × Bounds.UB) (acc : DeadPhashAcc) :
    ∃ new, (DeadPhashExpr.step sf acc).kept = new ++ acc.kept ∧ WitIn new [sf.1] := by
  unfold DeadPhashExpr.step
  split
  · split
    · exact ⟨_, rfl, WitIn.of_none (DeadPhashExpr.exprPhashChecks_wsig _ _) _⟩
    · exact ⟨[sf.1], rfl, WitIn.refl _⟩
  · exact ⟨[sf.1], rfl, WitIn.refl _⟩

theorem Circuit.deadPhashExpr_keepsInterface : Pass.KeepsInterface Circuit.deadPhashExpr := fun c =>
  Circuit.SameInterface.updateBody c _ (by
    have := WitIn.foldr_kept DeadPhashExpr.step DeadPhashExpr.step_kept
      { kept := [], live := c.outputs.flatMap (·.1.vars) } rfl (Emit.annotate (Bounds.init c.inputs []) c.body.toList)
    rw [annotate_fst] at this
    simpa [DeadPhashExpr.foldGo] using this)

theorem HashBounds.stmt_sigsOf (D : Defs) (GZ : GuardZero) (f : Bounds.UB) (s : Stmt) :
    SigsOf (HashBounds.stmt D GZ f s).1 s := by
  sigsOf s HashBounds.stmt

theorem HashBounds.stmts_wit (D : Defs) (GZ : GuardZero) (f : Bounds.UB) (l : List Stmt) :
    WitIn (HashBounds.stmts D GZ f l).1 l := by
  fun_induction HashBounds.stmts D GZ f l with
  | case1 => exact WitIn.nil _
  | case2 D GZ f s rest out D' GZ' f' h rest' D'' GZ'' f'' h' ih =>
      have hs : (HashBounds.stmt D GZ f s).1 = out := by rw [h]
      have hr : (HashBounds.stmts D' GZ' f' rest).1 = rest' := by rw [h']
      exact WitIn.cons_step (hs ▸ (HashBounds.stmt_sigsOf D GZ f s).witIn) (hr ▸ ih)

theorem Circuit.hashBounds_keepsInterface : Pass.KeepsInterface Circuit.hashBounds := fun c =>
  Circuit.SameInterface.update c _ _ (by simpa using HashBounds.stmts_wit _ _ _ c.body.toList)
    (Circuit.mapNativeOutputs_types _ c)

theorem RangeOr.rewriteGuarded_sigOf (D : Defs) (f : Bounds.UB) (s : Stmt) (pos : Bool) (g body : Expr) :
    SigOf (RangeOr.rewriteGuarded D f s pos g body) s := by
  unfold RangeOr.rewriteGuarded; (repeat' split) <;> simp [SigOf]

theorem RangeOr.rewriteStmt_sigOf (D : Defs) (f : Bounds.UB) (s : Stmt) : SigOf (RangeOr.rewriteStmt D f s) s := by
  unfold RangeOr.rewriteStmt
  (repeat' split) <;> first | exact RangeOr.rewriteGuarded_sigOf .. | simp [SigOf]

theorem RangeOr.stmts_wit (D : Defs) (f : Bounds.UB) (l : List Stmt) : WitIn (RangeOr.stmts D f l) l := by
  fun_induction RangeOr.stmts D f l with
  | case1 => exact WitIn.nil _
  | case2 D f s rest ih => exact WitIn.cons_one (RangeOr.rewriteStmt_sigOf _ _ s) ih

theorem Circuit.rangeOr_keepsInterface : Pass.KeepsInterface Circuit.rangeOr := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using RangeOr.stmts_wit _ _ c.body.toList)

theorem hashRangesGo_wit (l : List Stmt) : WitIn (hashRangesGo l).1 l := by
  fun_induction hashRangesGo l <;> (try split) <;> first
    | exact WitIn.nil _
    | exact WitIn.cons_one (Or.inr rfl) ‹_›
    | exact WitIn.mono ‹WitIn _ _› (fun u hu => List.mem_cons_of_mem _ hu)

theorem Circuit.hashRanges_keepsInterface : Pass.KeepsInterface Circuit.hashRanges := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using hashRangesGo_wit c.body.toList)

theorem BackwardCheck.backwardCheckGo_wit (D : Defs) (l : List Stmt) :
    WitIn (BackwardCheck.backwardCheckGo D l) l := by
  fun_induction BackwardCheck.backwardCheckGo D l <;> first
    | exact WitIn.nil _
    | exact WitIn.cons_one (Or.inr rfl) ‹_›
    | exact WitIn.mono ‹WitIn _ _› (fun u hu => List.mem_cons_of_mem _ hu)

theorem Circuit.backwardCheck_keepsInterface : Pass.KeepsInterface Circuit.backwardCheck := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using BackwardCheck.backwardCheckGo_wit _ c.body.toList)

/-- The merged call of `tryMergeWitnesses` is the first call's witness, with its shape. -/
theorem WitnessIfMerge.tryMergeWitnesses_sigsOf {D : Defs} {f : Bounds.UB} {nextVar : Var}
    {g₁ : Expr} {name₁ : String} {args₁ : List Expr} {outs₁ : List (Var × Option Range)} {sh₁ : Shape}
    {g₂ : Expr} {name₂ : String} {args₂ : List Expr} {outs₂ : List (Var × Option Range)} {sh₂ : Shape}
    {block : List Stmt} {k : Nat}
    (h : WitnessIfMerge.tryMergeWitnesses D f nextVar g₁ name₁ args₁ outs₁ sh₁ g₂ name₂ args₂ outs₂ sh₂ =
      some (block, k)) :
    SigsOf block (.witness g₁ name₁ args₁ outs₁ sh₁) := by
  unfold WitnessIfMerge.tryMergeWitnesses at h
  split at h
  · split at h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      intro t ht
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at ht
      rcases ht with rfl | (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp
    · cases h
  · cases h

theorem WitnessIfMerge.findPartnerWith_spec (ledgerMode : Bool) (D₀ D₁ : Defs) (f₀ : Bounds.UB) (nextVar : Var)
    (g₁ : Expr) (name₁ : String) (args₁ : List Expr) (outs₁ : List (Var × Option Range)) (sh₁ : Shape) :
    ∀ (w : Nat) (l revMid : List Stmt) {pa : Bool} {block : List Stmt} {k : Nat} {mid tail : List Stmt},
      WitnessIfMerge.findPartnerWith ledgerMode D₀ D₁ f₀ nextVar g₁ name₁ args₁ outs₁ sh₁ w l revMid =
        some (pa, block, k, mid, tail) →
      SigsOf block (.witness g₁ name₁ args₁ outs₁ sh₁) ∧ (∀ u ∈ mid, u ∈ revMid ∨ u ∈ l) ∧ ∀ u ∈ tail, u ∈ l
  | _, [], _, _, _, _, _, _, h => by simp [WitnessIfMerge.findPartnerWith] at h
  | 0, _ :: _, _, _, _, _, _, _, h => by simp [WitnessIfMerge.findPartnerWith] at h
  | w + 1, t :: ts, revMid, pa, block, k, mid, tail, h => by
      have cont : WitnessIfMerge.findPartnerWith ledgerMode D₀ D₁ f₀ nextVar g₁ name₁ args₁ outs₁ sh₁ w ts (t :: revMid) =
          some (pa, block, k, mid, tail) →
          SigsOf block (.witness g₁ name₁ args₁ outs₁ sh₁) ∧ (∀ u ∈ mid, u ∈ revMid ∨ u ∈ t :: ts) ∧
            ∀ u ∈ tail, u ∈ t :: ts := by
        intro h
        obtain ⟨hb, hm, ht⟩ := WitnessIfMerge.findPartnerWith_spec ledgerMode D₀ D₁ f₀ nextVar g₁ name₁ args₁ outs₁ sh₁
          w ts (t :: revMid) h
        refine ⟨hb, fun u hu => ?_, fun u hu => List.mem_cons_of_mem _ (ht u hu)⟩
        rcases hm u hu with hu | hu
        · rcases List.mem_cons.mp hu with rfl | hu
          · exact .inr (List.mem_cons_self ..)
          · exact .inl hu
        · exact .inr (List.mem_cons_of_mem _ hu)
      have found : ∀ {pa' block' k' mid' tail'}, (pa', block', k', mid', tail') = (pa, block, k, mid, tail) →
          mid' = revMid.reverse → tail' = ts → SigsOf block' (.witness g₁ name₁ args₁ outs₁ sh₁) →
          SigsOf block (.witness g₁ name₁ args₁ outs₁ sh₁) ∧ (∀ u ∈ mid, u ∈ revMid ∨ u ∈ t :: ts) ∧
            ∀ u ∈ tail, u ∈ t :: ts := by
        intro pa' block' k' mid' tail' he hm ht hb
        cases he; subst hm; subst ht
        exact ⟨hb, fun u hu => .inl (List.mem_reverse.mp hu), fun u hu => List.mem_cons_of_mem _ hu⟩
      unfold WitnessIfMerge.findPartnerWith at h
      split at h
      · split at h
        · dsimp only at h
          repeat' split at h
          all_goals first
            | exact cont h
            | (cases h; done)
            | (cases h
               rename_i hres
               repeat' split at hres
               all_goals first
                 | (cases hres; done)
                 | (obtain ⟨⟨block', k'⟩, hm, he⟩ := Option.map_eq_some_iff.mp hres
                    exact found he rfl rfl (WitnessIfMerge.tryMergeWitnesses_sigsOf hm)))
        · exact cont h
      · exact cont h

theorem WitnessIfMerge.mergeGoWith_wit (ledgerMode : Bool) :
    ∀ (fuel : Nat) (D : Defs) (f : Bounds.UB) (nextVar : Var) (l : List Stmt),
      WitIn (WitnessIfMerge.mergeGoWith ledgerMode fuel D f nextVar l) l
  | 0, _, _, _, l => by simp only [WitnessIfMerge.mergeGoWith]; exact WitIn.refl l
  | _ + 1, _, _, _, [] => by simp only [WitnessIfMerge.mergeGoWith]; exact WitIn.nil _
  | fuel + 1, D, f, nextVar, s₁ :: rest => by
      simp only [WitnessIfMerge.mergeGoWith]
      split
      · next g₁ name₁ args₁ outs₁ sh₁ =>
        split
        · next pa block k mid tail hp =>
          obtain ⟨hb, hm, ht⟩ := WitnessIfMerge.findPartnerWith_spec ledgerMode _ _ _ _ _ _ _ _ _ _ _ [] hp
          have hb' : WitIn block (.witness g₁ name₁ args₁ outs₁ sh₁ :: rest) :=
            WitIn.mono hb.witIn (by simp)
          have hm' : ∀ u ∈ mid, u ∈ (Stmt.witness g₁ name₁ args₁ outs₁ sh₁ :: rest) := fun u hu => by
            rcases hm u hu with hu | hu
            · simp at hu
            · exact List.mem_cons_of_mem _ hu
          have ht' : ∀ u ∈ tail, u ∈ (Stmt.witness g₁ name₁ args₁ outs₁ sh₁ :: rest) :=
            fun u hu => List.mem_cons_of_mem _ (ht u hu)
          split
          · exact WitIn.append (WitIn.append (WitIn.of_subset hm') hb')
              (WitIn.mono (WitnessIfMerge.mergeGoWith_wit ledgerMode fuel _ _ _ tail) ht')
          · refine WitIn.append hb' (WitIn.mono (WitnessIfMerge.mergeGoWith_wit ledgerMode fuel _ _ _ (mid ++ tail)) ?_)
            intro u hu
            rcases List.mem_append.mp hu with hu | hu
            · exact hm' u hu
            · exact ht' u hu
        · exact WitIn.cons_one (Or.inr rfl) (WitnessIfMerge.mergeGoWith_wit ledgerMode fuel _ _ _ rest)
      · exact WitIn.cons_one (Or.inr rfl) (WitnessIfMerge.mergeGoWith_wit ledgerMode fuel _ _ _ rest)

theorem Circuit.witnessIfMerge_keepsInterface : Pass.KeepsInterface Circuit.witnessIfMerge := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using WitnessIfMerge.mergeGoWith_wit _ _ _ _ _ c.body.toList)

theorem Circuit.witnessIfMergeLedger_keepsInterface : Pass.KeepsInterface Circuit.witnessIfMergeLedger := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using WitnessIfMerge.mergeGoWith_wit _ _ _ _ _ c.body.toList)

/-! ### The ledger passes -/

/-- Closes the step of a list rewrite: the head kept, replaced by a statement
    that is no witness call, dropped, or the rest rewritten after a merge into
    a statement that is no witness call. -/
macro "witStep" : tactic =>
  `(tactic| first
    | exact WitIn.nil _
    | exact WitIn.cons_one (Or.inr rfl) ‹_›
    | exact WitIn.cons_one (Or.inl rfl) ‹_›
    | exact WitIn.mono ‹WitIn _ _› (fun u hu => List.mem_cons_of_mem _ hu)
    | exact (‹WitIn _ _›).trans (WitIn.cons (WitIn.single_none rfl _) (WitIn.of_subset (fun u hu => by simp [hu])))
    | exact WitIn.cons_one (Or.inr rfl) ((‹WitIn _ _›).trans (WitIn.of_subset (fun u hu => by simp [hu]))))

theorem bindReads_wsig (rs : List Var) (vals : List Expr) : ∀ t ∈ bindReads rs vals, t.wsig = none := by
  intro t ht
  simp only [bindReads, List.mem_map] at ht
  obtain ⟨_, _, rfl⟩ := ht; rfl

theorem ledgerReuseGoExt_wit (ext : Bool) (typed : List Var) (D : Defs) (fs : List LFact) (l : List Stmt) :
    WitIn (ledgerReuseGoExt ext typed D fs l) l := by
  fun_induction ledgerReuseGoExt ext typed D fs l <;> first
    | witStep
    | exact WitIn.append (WitIn.of_none (bindReads_wsig _ _) _)
        (WitIn.mono ‹WitIn _ _› (fun u hu => List.mem_cons_of_mem _ hu))

theorem Circuit.ledgerReuse_keepsInterface : Pass.KeepsInterface Circuit.ledgerReuse := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa [ledgerReuseGo] using ledgerReuseGoExt_wit _ _ _ _ c.body.toList)

theorem Circuit.ledgerReuseMax_keepsInterface : Pass.KeepsInterface Circuit.ledgerReuseMax := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using ledgerReuseGoExt_wit _ _ _ _ c.body.toList)

theorem deadStoreGo_wit (typed : List Var) (l : List Stmt) : WitIn (deadStoreGo typed l) l := by
  fun_induction deadStoreGo typed l <;> witStep

theorem Circuit.ledgerDeadStore_keepsInterface : Pass.KeepsInterface Circuit.ledgerDeadStore := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using deadStoreGo_wit _ c.body.toList)

/-- A split of `l` into the statements before one, that one, and the rest. -/
def PartsOf (l : List Stmt) (p : List Stmt × Stmt × List Stmt) : Prop :=
  (∀ u ∈ p.1, u ∈ l) ∧ p.2.1 ∈ l ∧ ∀ u ∈ p.2.2, u ∈ l

theorem findCtxRead_parts (g : Expr) (rs : List Var) (ops : List (Impact.Op Expr)) (n : Nat) (l : List Stmt)
    {p : List Stmt × Stmt × List Stmt} (h : findCtxRead g rs ops n l = some p) : PartsOf l p := by
  induction n generalizing l p with
  | zero => simp [findCtxRead] at h
  | succ n ih =>
      cases l with
      | nil => simp [findCtxRead] at h
      | cons x l =>
          unfold findCtxRead at h
          split at h
          · cases h; exact ⟨by simp, List.mem_cons_self .., fun u hu => List.mem_cons_of_mem _ hu⟩
          · obtain ⟨⟨mid, r, rest⟩, h₀, h⟩ := Option.bind_eq_some_iff.mp h
            cases ite_some_none h
            obtain ⟨hm, hr, ht⟩ := ih l h₀
            refine ⟨fun u hu => ?_, List.mem_cons_of_mem _ hr, fun u hu => List.mem_cons_of_mem _ (ht u hu)⟩
            rcases List.mem_cons.mp hu with rfl | hu
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hm u hu)

theorem hoistGo_wit : ∀ (fuel : Nat) (l : List Stmt), WitIn (hoistGo fuel l) l
  | 0, l => by simp only [hoistGo]; exact WitIn.refl l
  | _ + 1, [] => by simp only [hoistGo]; exact WitIn.nil _
  | fuel + 1, s :: rest => by
      simp only [hoistGo]
      split
      · split
        · next mid r rest' hp =>
          obtain ⟨hm, hr, ht⟩ := findCtxRead_parts _ _ _ _ _ hp
          refine WitIn.cons (WitIn.single_of rfl (List.mem_cons_self ..)) (WitIn.cons
            (WitIn.single_of rfl (List.mem_cons_of_mem _ hr)) ((hoistGo_wit fuel _).trans (WitIn.of_subset ?_)))
          intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · exact List.mem_cons_of_mem _ (hm u hu)
          · exact List.mem_cons_of_mem _ (ht u hu)
        · exact WitIn.cons_one (Or.inr rfl) (hoistGo_wit fuel rest)
      · exact WitIn.cons_one (Or.inr rfl) (hoistGo_wit fuel rest)

theorem Circuit.ledgerHoist_keepsInterface : Pass.KeepsInterface Circuit.ledgerHoist := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using hoistGo_wit _ c.body.toList)

theorem nextLedger_parts (n : Nat) (l : List Stmt) {p : List Stmt × Stmt × List Stmt}
    (h : nextLedger n l = some p) : PartsOf l p := by
  induction n generalizing l p with
  | zero => simp [nextLedger] at h
  | succ n ih =>
      cases l with
      | nil => simp [nextLedger] at h
      | cons x l =>
          unfold nextLedger at h
          split at h
          · cases h; exact ⟨by simp, List.mem_cons_self .., fun u hu => List.mem_cons_of_mem _ hu⟩
          · obtain ⟨⟨gap, r, rest⟩, h₀, he⟩ := Option.map_eq_some_iff.mp h
            cases he
            obtain ⟨hm, hr, ht⟩ := ih l h₀
            refine ⟨fun u hu => ?_, List.mem_cons_of_mem _ hr, fun u hu => List.mem_cons_of_mem _ (ht u hu)⟩
            rcases List.mem_cons.mp hu with rfl | hu
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hm u hu)

theorem mergeInto_wsig {g : Expr} {rs : List Var} {ops : List (Impact.Op Expr)} {t m : Stmt}
    (h : mergeInto g rs ops t = some m) : m.wsig = some .ledger := by
  unfold mergeInto at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

theorem lmergeGo_wit : ∀ (fuel : Nat) (l : List Stmt), WitIn (lmergeGo fuel l) l
  | 0, l => by simp only [lmergeGo]; exact WitIn.refl l
  | _ + 1, [] => by simp only [lmergeGo]; exact WitIn.nil _
  | fuel + 1, s :: rest => by
      simp only [lmergeGo]
      split
      · split
        · next gap l rest' hp =>
          obtain ⟨hm, _, ht⟩ := nextLedger_parts _ _ hp
          split
          · split
            · next m hm' =>
              refine (lmergeGo_wit fuel _).trans (WitIn.cons (WitIn.single_of (by rw [mergeInto_wsig hm']; rfl) (List.mem_cons_self ..))
                (WitIn.of_subset ?_))
              intro u hu
              rcases List.mem_append.mp hu with hu | hu
              · exact List.mem_cons_of_mem _ (hm u hu)
              · exact List.mem_cons_of_mem _ (ht u hu)
            · exact WitIn.cons_one (Or.inr rfl) (lmergeGo_wit fuel rest)
          · exact WitIn.cons_one (Or.inr rfl) (lmergeGo_wit fuel rest)
        · exact WitIn.cons_one (Or.inr rfl) (lmergeGo_wit fuel rest)
      · exact WitIn.cons_one (Or.inr rfl) (lmergeGo_wit fuel rest)

theorem Circuit.ledgerMerge_keepsInterface : Pass.KeepsInterface Circuit.ledgerMerge := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using lmergeGo_wit _ c.body.toList)

theorem LedgerQueryReuse.hitStmts_wsig (e : LedgerQueryReuse.QEntry) (g : Expr) (rs : List Var) :
    ∀ t ∈ LedgerQueryReuse.hitStmts e g rs, t.wsig = none := by
  intro t ht
  unfold LedgerQueryReuse.hitStmts at ht
  split at ht
  · simp only [List.mem_map] at ht; obtain ⟨_, _, rfl⟩ := ht; rfl
  · simp only [List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨_, _, rfl⟩ <;> rfl

theorem LedgerQueryReuse.go_wit (typed : List Var) (cache : List LedgerQueryReuse.QEntry) (l : List Stmt) :
    WitIn (LedgerQueryReuse.go typed cache l) l := by
  fun_induction LedgerQueryReuse.go typed cache l <;> first
    | witStep
    | exact WitIn.append (WitIn.of_none (LedgerQueryReuse.hitStmts_wsig _ _ _) _)
        (WitIn.mono ‹WitIn _ _› (fun u hu => List.mem_cons_of_mem _ hu))

theorem Circuit.ledgerQueryReuse_keepsInterface : Pass.KeepsInterface Circuit.ledgerQueryReuse := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using LedgerQueryReuse.go_wit _ _ c.body.toList)

theorem LedgerSink.bubbleLedger_mem (l : Stmt) (xs : List Stmt) :
    ∀ u ∈ LedgerSink.bubbleLedger l xs, u = l ∨ u ∈ xs := by
  fun_induction LedgerSink.bubbleLedger l xs <;> intro u hu <;> simp_all <;> grind

theorem LedgerSink.sinkGo_wit (l : List Stmt) : WitIn (LedgerSink.sinkGo l) l := by
  fun_induction LedgerSink.sinkGo l
  · exact WitIn.nil _
  · intro u hu w hw
    rcases LedgerSink.bubbleLedger_mem _ _ u hu with rfl | hu
    · exact ⟨_, List.mem_cons_self .., hw⟩
    · obtain ⟨t, ht, htw⟩ := ‹WitIn _ _› u hu w hw
      exact ⟨t, List.mem_cons_of_mem _ ht, htw⟩
  · witStep

theorem Circuit.ledgerSink_keepsInterface : Pass.KeepsInterface Circuit.ledgerSink := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using LedgerSink.sinkGo_wit c.body.toList)

theorem LedgerEffectsMerge.mergeGo_wit (l : List Stmt) : WitIn (LedgerEffectsMerge.mergeGo l) l := by
  fun_induction LedgerEffectsMerge.mergeGo l <;> first
    | witStep
    | exact (‹WitIn _ _›).trans (fun u hu w hw => by
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨_, List.mem_cons_self .., by simpa using hw⟩
        · exact ⟨u, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu), hw⟩)

theorem Circuit.ledgerEffectsMerge_keepsInterface : Pass.KeepsInterface Circuit.ledgerEffectsMerge := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using LedgerEffectsMerge.mergeGo_wit c.body.toList)

theorem LedgerCompMerge.mergeGo_wit (D : Defs) (f : Bounds.UB) (l : List Stmt) :
    WitIn (LedgerCompMerge.mergeGo D f l) l := by
  fun_induction LedgerCompMerge.mergeGo D f l <;> first
    | witStep
    | exact WitIn.cons (WitIn.single_none rfl _) (WitIn.mono ‹WitIn _ _› (by simp_all))
    | exact WitIn.cons (WitIn.single_of rfl (List.mem_cons_self ..)) (WitIn.mono ‹WitIn _ _› (by simp_all))
    | exact WitIn.refl _

theorem Circuit.ledgerCompMerge_keepsInterface : Pass.KeepsInterface Circuit.ledgerCompMerge := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using LedgerCompMerge.mergeGo_wit _ _ c.body.toList)

theorem LedgerIfMerge.tryMergeLedgers_wsig {typed : List Var} {D : Defs} {f : Bounds.UB} {nextVar : Var}
    {g₁ : Expr} {rs₁ : List Var} {ops₁ : List (Impact.Op Expr)} {g₂ : Expr} {rs₂ : List Var}
    {ops₂ : List (Impact.Op Expr)} {block : List Stmt} {k : Nat}
    (h : LedgerIfMerge.tryMergeLedgers typed D f nextVar g₁ rs₁ ops₁ g₂ rs₂ ops₂ = some (block, k)) :
    ∀ t ∈ block, t.wsig = none ∨ t.wsig = some .ledger := by
  unfold LedgerIfMerge.tryMergeLedgers at h
  repeat' (first | split at h | dsimp only at h)
  all_goals first
    | (cases h; done)
    | (obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
       intro t ht
       simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at ht
       rcases ht with rfl | (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp)

theorem LedgerIfMerge.findPartner_spec (typed : List Var) (D₀ : Defs) (f₀ : Bounds.UB) (nextVar : Var)
    (g₁ : Expr) (rs₁ : List Var) (ops₁ : List (Impact.Op Expr)) :
    ∀ (w : Nat) (l revMid : List Stmt) {pa : Bool} {block : List Stmt} {k : Nat} {mid tail : List Stmt},
      LedgerIfMerge.findPartner typed D₀ f₀ nextVar g₁ rs₁ ops₁ w l revMid = some (pa, block, k, mid, tail) →
      (∀ t ∈ block, t.wsig = none ∨ t.wsig = some .ledger) ∧ (∀ u ∈ mid, u ∈ revMid ∨ u ∈ l) ∧ ∀ u ∈ tail, u ∈ l
  | _, [], _, _, _, _, _, _, h => by simp [LedgerIfMerge.findPartner] at h
  | 0, _ :: _, _, _, _, _, _, _, h => by simp [LedgerIfMerge.findPartner] at h
  | w + 1, t :: ts, revMid, pa, block, k, mid, tail, h => by
      have found : ∀ {pa' block' k' mid' tail'}, (pa', block', k', mid', tail') = (pa, block, k, mid, tail) →
          mid' = revMid.reverse → tail' = ts → (∀ t ∈ block', t.wsig = none ∨ t.wsig = some .ledger) →
          (∀ t ∈ block, t.wsig = none ∨ t.wsig = some .ledger) ∧ (∀ u ∈ mid, u ∈ revMid ∨ u ∈ t :: ts) ∧ ∀ u ∈ tail, u ∈ t :: ts := by
        intro pa' block' k' mid' tail' he hm ht hb
        cases he; subst hm; subst ht
        exact ⟨hb, fun u hu => .inl (List.mem_reverse.mp hu), fun u hu => List.mem_cons_of_mem _ hu⟩
      unfold LedgerIfMerge.findPartner at h
      split at h
      · dsimp only at h
        rcases Option.orElse_some_cases h with h | h
        all_goals
          split at h
          · obtain ⟨⟨block', k'⟩, hm, he⟩ := Option.map_eq_some_iff.mp h
            exact found he rfl rfl (LedgerIfMerge.tryMergeLedgers_wsig hm)
          · cases h
      · split at h
        · cases h
        · obtain ⟨hb, hm, ht⟩ := LedgerIfMerge.findPartner_spec typed D₀ f₀ nextVar g₁ rs₁ ops₁ w ts (t :: revMid) h
          refine ⟨hb, fun u hu => ?_, fun u hu => List.mem_cons_of_mem _ (ht u hu)⟩
          rcases hm u hu with hu | hu
          · rcases List.mem_cons.mp hu with rfl | hu
            · exact .inr (List.mem_cons_self ..)
            · exact .inl hu
          · exact .inr (List.mem_cons_of_mem _ hu)

theorem LedgerIfMerge.mergeGo_wit (typed : List Var) :
    ∀ (fuel : Nat) (D : Defs) (f : Bounds.UB) (nextVar : Var) (l : List Stmt),
      WitIn (LedgerIfMerge.mergeGo typed fuel D f nextVar l) l
  | 0, _, _, _, l => by simp only [LedgerIfMerge.mergeGo]; exact WitIn.refl l
  | _ + 1, _, _, _, [] => by simp only [LedgerIfMerge.mergeGo]; exact WitIn.nil _
  | fuel + 1, D, f, nextVar, s₁ :: rest => by
      simp only [LedgerIfMerge.mergeGo]
      split
      · next g₁ rs₁ ops₁ =>
        split
        · next pa block k mid tail hp =>
          obtain ⟨hb, hm, ht⟩ := LedgerIfMerge.findPartner_spec typed _ _ _ _ _ _ _ _ [] hp
          have hm' : ∀ u ∈ mid, u ∈ Stmt.ledger g₁ rs₁ ops₁ :: rest := fun u hu => by
            rcases hm u hu with hu | hu
            · simp at hu
            · exact List.mem_cons_of_mem _ hu
          have ht' : ∀ u ∈ tail, u ∈ Stmt.ledger g₁ rs₁ ops₁ :: rest := fun u hu => List.mem_cons_of_mem _ (ht u hu)
          split
          · exact WitIn.append (WitIn.append (WitIn.of_subset hm') (WitIn.of_noneOrLedger hb ⟨_, List.mem_cons_self .., rfl⟩))
              (WitIn.mono (LedgerIfMerge.mergeGo_wit typed fuel _ _ _ tail) ht')
          · refine WitIn.append (WitIn.of_noneOrLedger hb ⟨_, List.mem_cons_self .., rfl⟩)
              (WitIn.mono (LedgerIfMerge.mergeGo_wit typed fuel _ _ _ (mid ++ tail)) ?_)
            intro u hu
            rcases List.mem_append.mp hu with hu | hu
            · exact hm' u hu
            · exact ht' u hu
        · exact WitIn.cons_one (Or.inr rfl) (LedgerIfMerge.mergeGo_wit typed fuel _ _ _ rest)
      · exact WitIn.cons_one (Or.inr rfl) (LedgerIfMerge.mergeGo_wit typed fuel _ _ _ rest)

theorem Circuit.ledgerIfMerge_keepsInterface : Pass.KeepsInterface Circuit.ledgerIfMerge := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using LedgerIfMerge.mergeGo_wit _ _ _ _ _ c.body.toList)

theorem LedgerInterleave.splitAtPhash_mem (l : List Stmt) :
    (∀ c ∈ (LedgerInterleave.splitAtPhash l).1, (∀ u ∈ c.1, u ∈ l) ∧ c.2 ∈ l) ∧
      ∀ u ∈ (LedgerInterleave.splitAtPhash l).2, u ∈ l := by
  fun_induction LedgerInterleave.splitAtPhash l <;> simp_all <;> grind

theorem LedgerInterleave.zipChunks_mem :
    ∀ (as bs : List (List Stmt × Stmt)), ∀ u ∈ LedgerInterleave.zipChunks as bs, ∃ c ∈ as ++ bs, u ∈ c.1 ∨ u = c.2
  | [], [], u, h => by simp [LedgerInterleave.zipChunks] at h
  | (pa, a) :: as, [], u, h => by
      simp only [LedgerInterleave.zipChunks, List.mem_append, List.mem_cons] at h
      rcases h with h | h | h
      · exact ⟨(pa, a), by simp, .inl h⟩
      · exact ⟨(pa, a), by simp, .inr h⟩
      · obtain ⟨c, hc, hu⟩ := LedgerInterleave.zipChunks_mem as [] u h
        exact ⟨c, by simp_all, hu⟩
  | [], (pb, b) :: bs, u, h => by
      simp only [LedgerInterleave.zipChunks, List.mem_append, List.mem_cons] at h
      rcases h with h | h | h
      · exact ⟨(pb, b), by simp, .inl h⟩
      · exact ⟨(pb, b), by simp, .inr h⟩
      · obtain ⟨c, hc, hu⟩ := LedgerInterleave.zipChunks_mem [] bs u h
        exact ⟨c, by simp_all, hu⟩
  | (pa, a) :: as, (pb, b) :: bs, u, h => by
      simp only [LedgerInterleave.zipChunks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((h | h) | h | h) | h
      · exact ⟨(pa, a), by simp, .inl h⟩
      · exact ⟨(pb, b), by simp, .inl h⟩
      · exact ⟨(pa, a), by simp, .inr h⟩
      · exact ⟨(pb, b), by simp, .inr h⟩
      · obtain ⟨c, hc, hu⟩ := LedgerInterleave.zipChunks_mem as bs u h
        refine ⟨c, ?_, hu⟩
        rcases List.mem_append.mp hc with hc | hc <;> simp [hc]

theorem LedgerInterleave.interleaveAtPhash_mem (A B : List Stmt) :
    ∀ u ∈ LedgerInterleave.interleaveAtPhash A B, u ∈ A ∨ u ∈ B := by
  intro u hu
  have ha := LedgerInterleave.splitAtPhash_mem A
  have hb := LedgerInterleave.splitAtPhash_mem B
  simp only [LedgerInterleave.interleaveAtPhash, List.mem_append] at hu
  rcases hu with (hu | hu) | hu
  · obtain ⟨c, hc, hu⟩ := LedgerInterleave.zipChunks_mem _ _ u hu
    rcases List.mem_append.mp hc with hc | hc
    · exact .inl (hu.elim (fun hu => (ha.1 c hc).1 u hu) (fun hu => hu ▸ (ha.1 c hc).2))
    · exact .inr (hu.elim (fun hu => (hb.1 c hc).1 u hu) (fun hu => hu ▸ (hb.1 c hc).2))
  · exact .inl (ha.2 u hu)
  · exact .inr (hb.2 u hu)

theorem LedgerInterleave.takeFirst_mem (g : Expr) (Dcur : Defs) (acc l : List Stmt) :
    ∀ u, u ∈ (LedgerInterleave.splitComplementary.takeFirst g Dcur acc l).1 ∨
      u ∈ (LedgerInterleave.splitComplementary.takeFirst g Dcur acc l).2 → u ∈ acc ∨ u ∈ l := by
  fun_induction LedgerInterleave.splitComplementary.takeFirst g Dcur acc l <;> simp_all <;> grind

theorem LedgerInterleave.takeSecond_mem (ng : Expr) (ab gv : List Var) (Dcur : Defs) (acc l : List Stmt) :
    ∀ u, u ∈ (LedgerInterleave.splitComplementary.takeSecond ng ab gv Dcur acc l).1 ∨
      u ∈ (LedgerInterleave.splitComplementary.takeSecond ng ab gv Dcur acc l).2 → u ∈ acc ∨ u ∈ l := by
  fun_induction LedgerInterleave.splitComplementary.takeSecond ng ab gv Dcur acc l <;> simp_all <;> grind

theorem LedgerInterleave.splitComplementary_mem {D : Defs} {g : Expr} {l : List Stmt}
    {A B rest : List Stmt} {ng : Expr} (h : LedgerInterleave.splitComplementary D g l = some (A, ng, B, rest)) :
    ∀ u, u ∈ A ∨ u ∈ B ∨ u ∈ rest → u ∈ l := by
  unfold LedgerInterleave.splitComplementary at h
  repeat' (first | split at h | dsimp only at h)
  all_goals first
    | (cases h; done)
    | skip
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  have h1 := LedgerInterleave.takeFirst_mem g D [] l
  rw [‹LedgerInterleave.splitComplementary.takeFirst g D [] l = _›] at h1
  intro u hu
  rcases hu with hu | hu
  · simpa using h1 u (.inl hu)
  · have h2 := LedgerInterleave.takeSecond_mem _ _ _ _ [] _ u hu
    simp only [List.not_mem_nil, false_or] at h2
    simpa using h1 u (.inr h2)

theorem LedgerInterleave.interleaveGo_wit : ∀ (fuel : Nat) (D : Defs) (f : Bounds.UB) (l : List Stmt),
    WitIn (LedgerInterleave.interleaveGo fuel D f l) l
  | 0, _, _, l => by simp only [LedgerInterleave.interleaveGo]; exact WitIn.refl l
  | _ + 1, _, _, [] => by simp only [LedgerInterleave.interleaveGo]; exact WitIn.nil _
  | fuel + 1, D, f, s :: rest => by
      simp only [LedgerInterleave.interleaveGo]
      split
      · next A B afterB hc =>
        have hparts : (∀ u ∈ A, u ∈ s :: rest) ∧ (∀ u ∈ B, u ∈ s :: rest) ∧ ∀ u ∈ afterB, u ∈ s :: rest := by
          repeat' split at hc
          all_goals first
            | (cases hc; done)
            | skip
          all_goals
            obtain ⟨rfl, rfl, rfl⟩ : _ = A ∧ _ = B ∧ _ = afterB := by simpa using hc
            have hm := LedgerInterleave.splitComplementary_mem ‹_›
            exact ⟨fun u hu => hm u (.inl hu), fun u hu => hm u (.inr (.inl hu)),
              fun u hu => hm u (.inr (.inr hu))⟩
        obtain ⟨hA, hB, hT⟩ := hparts
        refine WitIn.append (WitIn.of_subset fun u hu => ?_)
          (WitIn.mono (LedgerInterleave.interleaveGo_wit fuel _ _ afterB) hT)
        rcases LedgerInterleave.interleaveAtPhash_mem A B u hu with hu | hu
        · exact hA u hu
        · exact hB u hu
      · exact WitIn.cons_one (Or.inr rfl) (LedgerInterleave.interleaveGo_wit fuel _ _ rest)

theorem Circuit.ledgerInterleave_keepsInterface : Pass.KeepsInterface Circuit.ledgerInterleave := fun c =>
  Circuit.SameInterface.updateBody c _ (by simpa using LedgerInterleave.interleaveGo_wit _ _ _ c.body.toList)

/-! ### `witnessIfMerge` merges only calls with the same signature

Every call of the original is kept or merged into a call with its signature:
the two circuits make witness calls of exactly the same signatures
(`Circuit.witnessIfMerge_keepsCalls`). The pass merges two calls of the same
witness under complementary guards only when their shapes are the same
(`WitnessIfMerge.tryMergeWitnesses_same`). -/

theorem WitnessIfMerge.sameTy_eq : ∀ {a b : Ty}, WitnessIfMerge.sameTy a b = true → a = b
  | .field, .field, _ | .bool, .bool, _ => rfl
  | .uint _, .uint _, h | .enum _, .enum _, h | .bytes _, .bytes _, h => by
      simp only [WitnessIfMerge.sameTy, beq_iff_eq] at h; rw [h]
  | .field, .bool, h | .field, .uint _, h | .field, .enum _, h | .field, .bytes _, h | .field, .zkir _, h
  | .bool, .field, h | .bool, .uint _, h | .bool, .enum _, h | .bool, .bytes _, h | .bool, .zkir _, h
  | .uint _, .field, h | .uint _, .bool, h | .uint _, .enum _, h | .uint _, .bytes _, h | .uint _, .zkir _, h
  | .enum _, .field, h | .enum _, .bool, h | .enum _, .uint _, h | .enum _, .bytes _, h | .enum _, .zkir _, h
  | .bytes _, .field, h | .bytes _, .bool, h | .bytes _, .uint _, h | .bytes _, .enum _, h | .bytes _, .zkir _, h
  | .zkir _, _, h => by simp [WitnessIfMerge.sameTy] at h

mutual
theorem WitnessIfMerge.sameShape_eq : ∀ {a b : Shape}, WitnessIfMerge.sameShape a b = true → a = b
  | .prim _, .prim _, h => by
      simp only [WitnessIfMerge.sameShape] at h; rw [WitnessIfMerge.sameTy_eq h]
  | .struct _ _ _, .struct _ _ _, h => by
      simp only [WitnessIfMerge.sameShape, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      rw [WitnessIfMerge.sameShapes_eq h]
  | .tuple _, .tuple _, h => by
      simp only [WitnessIfMerge.sameShape] at h; rw [WitnessIfMerge.sameShapes_eq h]
  | .vector _ _, .vector _ _, h => by
      simp only [WitnessIfMerge.sameShape, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      rw [WitnessIfMerge.sameShape_eq h]
  | .prim _, .struct .., h | .prim _, .tuple _, h | .prim _, .vector .., h
  | .struct .., .prim _, h | .struct .., .tuple _, h | .struct .., .vector .., h
  | .tuple _, .prim _, h | .tuple _, .struct .., h | .tuple _, .vector .., h
  | .vector .., .prim _, h | .vector .., .struct .., h | .vector .., .tuple _, h => by
      simp [WitnessIfMerge.sameShape] at h
theorem WitnessIfMerge.sameShapes_eq : ∀ {a b : List Shape}, WitnessIfMerge.sameShapes a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
      simp only [WitnessIfMerge.sameShapes, Bool.and_eq_true] at h
      rw [WitnessIfMerge.sameShape_eq h.1, WitnessIfMerge.sameShapes_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [WitnessIfMerge.sameShapes] at h
end

/-- Two witness calls are merged only when they call the same witness with
    the same shape; the merged block makes a call with that signature. -/
theorem WitnessIfMerge.tryMergeWitnesses_same {D : Defs} {f : Bounds.UB} {nextVar : Var}
    {g₁ : Expr} {name₁ : String} {args₁ : List Expr} {outs₁ : List (Var × Option Range)} {sh₁ : Shape}
    {g₂ : Expr} {name₂ : String} {args₂ : List Expr} {outs₂ : List (Var × Option Range)} {sh₂ : Shape}
    {block : List Stmt} {k : Nat}
    (h : WitnessIfMerge.tryMergeWitnesses D f nextVar g₁ name₁ args₁ outs₁ sh₁ g₂ name₂ args₂ outs₂ sh₂ =
      some (block, k)) :
    name₁ = name₂ ∧ sh₁ = sh₂ ∧ ∃ b ∈ block, b.wsig = some (.call name₁ sh₁ none) := by
  unfold WitnessIfMerge.tryMergeWitnesses at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    refine ⟨hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, WitnessIfMerge.sameShape_eq hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, ?_⟩
    split at h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨_, List.mem_cons_self .., rfl⟩
    · cases h
  · cases h

theorem WitnessIfMerge.findPartnerWith_cover (ledgerMode : Bool) (D₀ D₁ : Defs) (f₀ : Bounds.UB) (nextVar : Var)
    (g₁ : Expr) (name₁ : String) (args₁ : List Expr) (outs₁ : List (Var × Option Range)) (sh₁ : Shape) :
    ∀ (w : Nat) (l revMid : List Stmt) {pa : Bool} {block : List Stmt} {k : Nat} {mid tail : List Stmt},
      WitnessIfMerge.findPartnerWith ledgerMode D₀ D₁ f₀ nextVar g₁ name₁ args₁ outs₁ sh₁ w l revMid =
        some (pa, block, k, mid, tail) →
      (∃ b ∈ block, b.wsig = some (.call name₁ sh₁ none)) ∧
        ∀ u, u ∈ revMid ∨ u ∈ l → u ∈ mid ∨ u.wsig = some (.call name₁ sh₁ none) ∨ u ∈ tail
  | _, [], _, _, _, _, _, _, h => by simp [WitnessIfMerge.findPartnerWith] at h
  | 0, _ :: _, _, _, _, _, _, _, h => by simp [WitnessIfMerge.findPartnerWith] at h
  | w + 1, t :: ts, revMid, pa, block, k, mid, tail, h => by
      have cont : WitnessIfMerge.findPartnerWith ledgerMode D₀ D₁ f₀ nextVar g₁ name₁ args₁ outs₁ sh₁ w ts
          (t :: revMid) = some (pa, block, k, mid, tail) →
          (∃ b ∈ block, b.wsig = some (.call name₁ sh₁ none)) ∧
            ∀ u, u ∈ revMid ∨ u ∈ t :: ts → u ∈ mid ∨ u.wsig = some (.call name₁ sh₁ none) ∨ u ∈ tail := by
        intro h
        obtain ⟨hb, hc⟩ := WitnessIfMerge.findPartnerWith_cover ledgerMode D₀ D₁ f₀ nextVar g₁ name₁ args₁ outs₁ sh₁
          w ts (t :: revMid) h
        refine ⟨hb, fun u hu => hc u ?_⟩
        rcases hu with hu | hu
        · exact .inl (List.mem_cons_of_mem _ hu)
        · rcases List.mem_cons.mp hu with rfl | hu
          · exact .inl (List.mem_cons_self ..)
          · exact .inr hu
      unfold WitnessIfMerge.findPartnerWith at h
      split at h
      · next g₂ name₂ args₂ outs₂ sh₂ =>
        split at h
        · dsimp only at h
          repeat' split at h
          all_goals first
            | exact cont h
            | (cases h; done)
            | (cases h
               rename_i hres
               repeat' split at hres
               all_goals first
                 | (cases hres; done)
                 | (obtain ⟨⟨block', k'⟩, hm, he⟩ := Option.map_eq_some_iff.mp hres
                    cases he
                    obtain ⟨hn, hs, hb⟩ := WitnessIfMerge.tryMergeWitnesses_same hm
                    subst hn; subst hs
                    refine ⟨hb, fun u hu => ?_⟩
                    rcases hu with hu | hu
                    · exact .inl (List.mem_reverse.mpr hu)
                    · rcases List.mem_cons.mp hu with rfl | hu
                      · exact .inr (.inl rfl)
                      · exact .inr (.inr hu)))
        · exact cont h
      · exact cont h

/-- Every call of the original is in the result, or merged into a call with
    its signature. -/
theorem WitnessIfMerge.mergeGoWith_keepsCalls (ledgerMode : Bool) :
    ∀ (fuel : Nat) (D : Defs) (f : Bounds.UB) (nextVar : Var) (l : List Stmt),
      WitIn l (WitnessIfMerge.mergeGoWith ledgerMode fuel D f nextVar l)
  | 0, _, _, _, l => by simp only [WitnessIfMerge.mergeGoWith]; exact WitIn.refl l
  | _ + 1, _, _, _, [] => by simp only [WitnessIfMerge.mergeGoWith]; exact WitIn.nil _
  | fuel + 1, D, f, nextVar, s₁ :: rest => by
      simp only [WitnessIfMerge.mergeGoWith]
      split
      · next g₁ name₁ args₁ outs₁ sh₁ =>
        split
        · next pa block k mid tail hp =>
          obtain ⟨⟨b, hb, hbw⟩, hc⟩ := WitnessIfMerge.findPartnerWith_cover ledgerMode _ _ _ _ _ _ _ _ _ _ _ [] hp
          have key : ∀ u ∈ Stmt.witness g₁ name₁ args₁ outs₁ sh₁ :: rest,
              u ∈ mid ∨ u.wsig = some (.call name₁ sh₁ none) ∨ u ∈ tail := by
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · exact .inr (.inl rfl)
            · exact hc u (.inr hu)
          split
          · intro u hu w hw
            rcases key u hu with h | h | h
            · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ h), hw⟩
            · exact ⟨b, List.mem_append_left _ (List.mem_append_right _ hb), hbw.trans (h.symm.trans hw)⟩
            · obtain ⟨t, ht, htw⟩ := WitnessIfMerge.mergeGoWith_keepsCalls ledgerMode fuel _ _ _ tail u h w hw
              exact ⟨t, List.mem_append_right _ ht, htw⟩
          · intro u hu w hw
            rcases key u hu with h | h | h
            · obtain ⟨t, ht, htw⟩ := WitnessIfMerge.mergeGoWith_keepsCalls ledgerMode fuel _ _ _ (mid ++ tail) u
                (List.mem_append_left _ h) w hw
              exact ⟨t, List.mem_append_right _ ht, htw⟩
            · exact ⟨b, List.mem_append_left _ hb, hbw.trans (h.symm.trans hw)⟩
            · obtain ⟨t, ht, htw⟩ := WitnessIfMerge.mergeGoWith_keepsCalls ledgerMode fuel _ _ _ (mid ++ tail) u
                (List.mem_append_right _ h) w hw
              exact ⟨t, List.mem_append_right _ ht, htw⟩
        · exact WitIn.cons_one (Or.inr rfl) (WitnessIfMerge.mergeGoWith_keepsCalls ledgerMode fuel _ _ _ rest)
      · exact WitIn.cons_one (Or.inr rfl) (WitnessIfMerge.mergeGoWith_keepsCalls ledgerMode fuel _ _ _ rest)

/-- `witnessIfMerge` makes witness calls of exactly the signatures the
    original makes: with `Circuit.witnessIfMerge_keepsInterface`, each way. -/
theorem Circuit.witnessIfMerge_keepsCalls (c : Circuit) : c.WitnessesIn c.witnessIfMerge := by
  simpa [Circuit.WitnessesIn, Circuit.witnessIfMerge] using WitnessIfMerge.mergeGoWith_keepsCalls _ _ _ _ _ c.body.toList

theorem Circuit.witnessIfMergeLedger_keepsCalls (c : Circuit) : c.WitnessesIn c.witnessIfMergeLedger := by
  simpa [Circuit.WitnessesIn, Circuit.witnessIfMergeLedger] using
    WitnessIfMerge.mergeGoWith_keepsCalls _ _ _ _ _ c.body.toList

/-! ## The pipelines -/

theorem defaultPasses_keepsInterface : ∀ f ∈ defaultPasses, Pass.KeepsInterface f := by
  simp only [defaultPasses, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    and_true]
  exact ⟨Circuit.simplify_keepsInterface, Circuit.foldDivmod_keepsInterface, Circuit.bounds2_keepsInterface,
    Circuit.simplify_keepsInterface, Circuit.algebra_keepsInterface, Circuit.commuteOpt_keepsInterface⟩

theorem fullPasses_keepsInterface : ∀ f ∈ fullPasses, Pass.KeepsInterface f := by
  simp only [fullPasses, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    and_true]
  exact ⟨Circuit.simplify_keepsInterface, Circuit.foldDivmod_keepsInterface,
    Circuit.asserts_keepsInterface, Circuit.mergeChecks_keepsInterface, Circuit.simplify_keepsInterface,
    Circuit.bounds2_keepsInterface, Circuit.simplify_keepsInterface, Circuit.algebra_keepsInterface,
    Circuit.forwardOpt_keepsInterface, Circuit.forwardAllOpt_keepsInterface, Circuit.boolNorm_keepsInterface,
    Circuit.assertSplit_keepsInterface, Circuit.simplify_keepsInterface,
    Circuit.commuteOpt_keepsInterface, Circuit.assertZero_keepsInterface⟩

theorem maxPassesWith_keepsInterface (p : Zkir.Prims) : ∀ f ∈ maxPassesWith p, Pass.KeepsInterface f := by
  intro f hf
  simp only [maxPassesWith, List.mem_cons] at hf
  rcases hf with rfl | rfl | hf
  · exact Circuit.simplify_keepsInterface
  · exact Circuit.foldHashes_keepsInterface p
  · exact fullPasses_keepsInterface f hf

theorem maxPasses_keepsInterface : ∀ f ∈ maxPasses, Pass.KeepsInterface f := by
  intro f hf
  simp only [maxPasses, List.mem_append] at hf
  rcases hf with hf | hf
  · exact maxPassesWith_keepsInterface _ f hf
  · revert f
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Circuit.witnessIfMerge_keepsInterface, Circuit.assertSplitMax_keepsInterface,
      Circuit.boolFold_keepsInterface, Circuit.shareSelects_keepsInterface, Circuit.shareGuarded_keepsInterface,
      Circuit.forwardPhash_keepsInterface, Circuit.shareBranchPhash_keepsInterface,
      Circuit.shareBranchOp_keepsInterface, Circuit.guardSelect_keepsInterface, Circuit.guardImply_keepsInterface,
      Circuit.witnessIfMerge_keepsInterface, Circuit.shareDivmodFwdOpt_keepsInterface,
      Circuit.shareSelects_keepsInterface, Circuit.guardPhash_keepsInterface,
      Circuit.zeroLedgerPhash_keepsInterface, Circuit.deadPhash_keepsInterface,
      Circuit.deadPhashExpr_keepsInterface, Circuit.hashBounds_keepsInterface, Circuit.bounds2_keepsInterface,
      Circuit.rangeOr_keepsInterface, Circuit.simplify_keepsInterface, Circuit.hashRanges_keepsInterface,
      Circuit.backwardCheck_keepsInterface, Circuit.simpGuardedEqNoHash_keepsInterface,
      Circuit.simplify_keepsInterface⟩

theorem Circuit.optimize_keepsInterface : Pass.KeepsInterface Circuit.optimize :=
  runPasses_keepsInterface _ defaultPasses_keepsInterface

theorem Circuit.optimizeFull_keepsInterface : Pass.KeepsInterface Circuit.optimizeFull :=
  runPasses_keepsInterface _ fullPasses_keepsInterface

theorem Circuit.optimizeMaxWith_keepsInterface (p : Zkir.Prims) : Pass.KeepsInterface (Circuit.optimizeMaxWith p) :=
  runPasses_keepsInterface _ (maxPassesWith_keepsInterface p)

theorem Circuit.optimizeMax_keepsInterface : Pass.KeepsInterface Circuit.optimizeMax :=
  runPasses_keepsInterface _ maxPasses_keepsInterface

theorem ledgerPasses_keepsInterface : ∀ f ∈ ledgerPasses, Pass.KeepsInterface f := by
  simp only [ledgerPasses, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    and_true]
  exact ⟨Circuit.ledgerReuse_keepsInterface, Circuit.optimizeFull_keepsInterface,
    Circuit.ledgerDeadStore_keepsInterface, Circuit.ledgerHoist_keepsInterface, Circuit.ledgerMerge_keepsInterface⟩

theorem ledgerMaxPasses_keepsInterface : ∀ f ∈ ledgerMaxPasses, Pass.KeepsInterface f := by
  simp only [ledgerMaxPasses, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    and_true]
  exact ⟨Circuit.ledgerNormPushCell_keepsInterface, Circuit.ledgerQueryReuse_keepsInterface,
    Circuit.ledgerReuseMax_keepsInterface, Circuit.witnessIfMergeLedger_keepsInterface,
    Circuit.ledgerInterleave_keepsInterface, Circuit.optimizeMax_keepsInterface,
    Circuit.ledgerQueryReuse_keepsInterface, Circuit.deadZeroLedger_keepsInterface,
    Circuit.ledgerReuseMax_keepsInterface, Circuit.simplify_keepsInterface,
    Circuit.ledgerDeadStore_keepsInterface, Circuit.ledgerSink_keepsInterface,
    Circuit.ledgerEffectsMerge_keepsInterface, Circuit.ledgerHoist_keepsInterface,
    Circuit.ledgerMerge_keepsInterface, Circuit.ledgerEffectsMerge_keepsInterface,
    Circuit.ledgerCompMerge_keepsInterface, Circuit.witnessIfMergeLedger_keepsInterface,
    Circuit.ledgerIfMerge_keepsInterface, Circuit.ledgerSink_keepsInterface, Circuit.ledgerMerge_keepsInterface,
    Circuit.ledgerEffectsMerge_keepsInterface, Circuit.ledgerPeephole_keepsInterface,
    Circuit.ledgerEffectsBatch_keepsInterface, Circuit.ledgerIntraDeadStore_keepsInterface,
    Circuit.ledgerBatchPath_keepsInterface, Circuit.ledgerDupRead_keepsInterface,
    Circuit.ledgerPeephole_keepsInterface, Circuit.ledgerIdxFuse_keepsInterface,
    Circuit.witnessIfMergeLedger_keepsInterface, Circuit.optimizeMax_keepsInterface,
    Circuit.simpGuardedEq_keepsInterface, Circuit.simplify_keepsInterface⟩

end Damp.IR
