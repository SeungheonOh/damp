/-
Soundness of a pass against the modelled ledger.

`Pass.Sound` (`Sound.lean`) asks a pass to keep what the executor does *for
every* ledger oracle: the ledger is a black box that may answer the same
question differently twice, so a sound pass must send the ledger exactly the
statements the original sends. That rules out every rewrite of the ledger
statements themselves: reading a field once instead of twice, using a value
just written instead of reading it back.

`Pass.SoundLedger` fixes the ledger oracle to the one Midnight's VM induces,
as modelled in `Damp/Ledger/` (`ledgerOracle H`, differentially tested
against the runtime by `test/vm.sh`), and constrains the witnesses only by what
the runtime's witnesses can do (`WitnessesOK`, `Damp/Executor/Witnesses.lean`:
`ownPublicKey`, `createZswapInput` and calls isolated from the ledger,
`createZswapOutput` writing call-context slot 1 only, a user's witness reading
the contract state and the call context). It asks: for every circuit, hash
functions, root hook, inputs, witness oracle meeting `WitnessesOK`, private
state, and every *well-formed* ledger state `σ` (`σ.WF`), the executor running
the rewritten circuit completes exactly when it completes on the original, and
then leaves

* the same outputs,
* the same private transcript (witness results),
* the same private state,
* the same ledger state: contract state, call context, effects, and the
  checkpoint log (`LedgerState.ckpts`).

The checkpoint log is what makes the place of `Kernel.checkpoint` part of the
comparison. A `ckpt` is where Midnight may cut the call's transcript into a
guaranteed and a fallible part: the guaranteed part's state change and effects
stand even if the fallible part fails. The model's `ckpt` therefore appends
the VM's stack at that point to a log (`Damp/Ledger/Vm.lean`), and two runs
leave the same log exactly when they pass the same number of checkpoints and,
at each in order, have made the same contract state and the same effects. A
pass that moves a write or a claim to the other side of a checkpoint, drops a
write before one because of an overwrite after it, or adds or removes a
checkpoint is not sound in this sense, although the final state and the final
effects of a completed call are the same.

What it does **not** promise, by design:

* the public transcript (`Result.pub`, the values the ledger reads returned)
  and the public inputs (`Result.groups`): the rewritten circuit sends fewer
  or different Impact programs, so its transcript is different, and so is its
  verifier key;
* gas, which is a function of the programs sent (and is not modelled), and
  with it which of several checkpoints Midnight cuts at (it fills the
  guaranteed part up to its budget): the log pins what every possible cut
  leaves, not the choice;
* the effects of the part after a cut *counted from nothing*. The log holds
  the effects claimed up to each checkpoint and the final state those at the
  end; the fallible part of a transaction declares what was claimed after
  the cut only. A claim after a checkpoint of something already claimed
  before it changes the second and not the first. No pass adds or drops such
  a claim, but the notion does not rule it out;
* on which side of a checkpoint an operation that changes neither the state
  nor the effects stands. That is a read (a `popeq`; the executor gathers what
  it reads without checking anything), but also every such operation that can
  fail: a lookup of a missing map key, an `idx` out of range, the checks inside
  a mint. The log does not see it, and a call that fails is `none` on both
  sides, so `[write; ckpt; failing op]` and `[write; failing op; ckpt]` are the
  same to this notion, while on chain the first keeps its guaranteed part and
  the second is rejected whole; a pass that answered a read after a
  checkpoint from one before it, or moved such an operation across one, would
  be sound in this sense. It matters on chain: within one transaction another
  call's part may run between this call's guaranteed and fallible parts, and
  the operation in the fallible part is what would notice. The passes
  therefore do neither, by their own rules: `ledgerReuse` forgets every fact
  at a statement with a `ckpt` (`keepsFactExt`), `ledgerQueryReuse` and
  `ledgerDupRead` take no query or read block with a `ckpt` and none across
  one, `ledgerHoist` stops at a plain or typed ledger statement with one
  (`Stmt.hasCkpt`, `findCtxRead_noCkpt`), `ledgerSink` exchanges two ledger
  statements only when neither has a `ckpt`, and `ledgerMerge` keeps the
  order. `ledgerSink` does sink a statement with a `ckpt` below a statement
  that is not a ledger statement and asks no user's witness: a binding, a
  requirement, an isolated witness such as a cross-contract call (the callee
  then runs before the caller's guaranteed part; what is logged is the same).
  Those rules are held by the examples (`Examples/OptLedger*.lean`) and by
  `test/ledger-opt.sh`, which compares each part's content and, for calls
  that fail, the checkpoints passed before the failure; by a theorem only for
  `ledgerHoist`: `Pass.CkptsSameLedger` (below) compares the checkpoint log a
  call reaches whether or not it completes, and
  `Circuit.ledgerHoist_ckptsSameLedger` proves it. `ledgerSink` does not have
  it: a requirement that fails after a sunk checkpoint fails before it
  (`Examples/OptLedgerSink.lean`); a requirement is checked in the circuit,
  so a call that fails one sends nothing and nothing on chain sees the move;
* anything about ledger oracles other than the model (a pass sound in this
  sense may be wrong against a ledger that answers two identical reads
  differently, which the real one does not);
* anything about a ledger state that is not well formed;
* anything about witnesses that do more than `WitnessesOK` allows.

The executor's own theorems still apply to the rewritten circuit as to any
circuit: what it records on `f c`, the ZKIR emitted for `f c` accepts
(`Exec.run_accepted_by_emitted`). So a build with such a pass ships a circuit
and an executor that agree with each other, and agree with the original on
everything above.

* A sound pass is sound against the ledger (`Pass.Sound.soundLedger`).
* Passes sound against the ledger compose (`Pass.SoundLedger.comp`,
  `runPasses_soundLedger`).
-/
import Damp.Proofs.Optimize.Sound
import Damp.Proofs.Ledger.Basic
import Damp.Executor.Witnesses
import Damp.Proofs.Optimize.Asks

namespace Damp.IR
open Damp.Zkir (Prims)
open Damp.Exec Damp.Ledger

/-- What a completed call leaves that `Pass.SoundLedger` keeps: the outputs,
    the private transcript, the private state and the ledger state (for the
    modelled ledger: contract state, call context, effects and the checkpoint
    log). Not the public transcript or the public inputs. -/
def _root_.Damp.Exec.Result.ledgerObservable {ω σ : Type} (r : Exec.Result ω σ) :
    List Fr × List Fr × ω × σ :=
  (r.outputs, r.priv, r.private_, r.ledger)

/-- The pass does not change what the executor does against the modelled
    ledger, with witnesses that do what the runtime's do (`WitnessesOK`), from
    any well-formed ledger state, except for the public transcript and the
    public inputs. -/
structure Pass.SoundLedger (f : Pass) : Prop where
  exec : ∀ {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState), WitnessesOK w →
    ∀ (c : Circuit) (inputs : List Fr) (private_ : ω) (σ : LedgerState), σ.WF →
    (Exec.run p (oracles H w) (f c) inputs private_ σ).map Result.ledgerObservable =
      (Exec.run p (oracles H w) c inputs private_ σ).map Result.ledgerObservable

theorem Result.ledgerObservable_of_observable {ω σ : Type} (r r' : Exec.Result ω σ)
    (h : r.observable = r'.observable) : r.ledgerObservable = r'.ledgerObservable := by
  simp only [Result.observable, Prod.mk.injEq] at h
  simp only [Result.ledgerObservable, h]

/-- A sound pass is sound against the ledger: it keeps more, for every oracle. -/
theorem Pass.Sound.soundLedger {f : Pass} (h : Pass.Sound f) : Pass.SoundLedger f := by
  refine ⟨fun {ω} H p w _ c inputs private_ σ _ => ?_⟩
  have e := h.exec p (oracles H w) c inputs private_ σ
  cases h1 : Exec.run p (oracles H w) (f c) inputs private_ σ <;>
    cases h2 : Exec.run p (oracles H w) c inputs private_ σ <;> rw [h1, h2] at e <;> simp at e ⊢
  exact Result.ledgerObservable_of_observable _ _ e

theorem Pass.SoundLedger.id : Pass.SoundLedger (fun c => c) := ⟨fun _ _ _ _ _ _ _ _ _ => rfl⟩

/-- Passes sound against the ledger compose. -/
theorem Pass.SoundLedger.comp {f g : Pass} (hf : Pass.SoundLedger f) (hg : Pass.SoundLedger g) :
    Pass.SoundLedger (fun c => g (f c)) := 
  ⟨fun H p w hw c i pr σ hσ => (hg.exec H p w hw (f c) i pr σ hσ).trans (hf.exec H p w hw c i pr σ hσ)⟩

/-- The questions of a failing call (`Pass.AsksPrefix`, `Damp/Proofs/Optimize/Asks.lean`)
    against the modelled ledger: with witnesses that do what the runtime's do
    (`WitnessesOK`), from any well-formed ledger state, the questions the
    executor asks the user's witnesses and other contracts on `f c` are an
    initial segment of those it asks on `c`, completed or not. A ledger pass
    can only have this property against the modelled ledger: against an
    arbitrary ledger oracle, moving a ledger statement at all changes which
    statement an oracle that fails at random fails at. -/
def Pass.AsksPrefixLedger (f : Pass) : Prop :=
  ∀ {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState), WitnessesOK w →
    ∀ (c : Circuit) (inputs : List Fr) (private_ : ω) (σ : LedgerState), σ.WF →
      runAsks p (oracles H w) (f c) inputs private_ σ <+: runAsks p (oracles H w) c inputs private_ σ

/-- The same questions, in the same order, completed or not. -/
def Pass.AsksSameLedger (f : Pass) : Prop :=
  ∀ {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState), WitnessesOK w →
    ∀ (c : Circuit) (inputs : List Fr) (private_ : ω) (σ : LedgerState), σ.WF →
      runAsks p (oracles H w) (f c) inputs private_ σ = runAsks p (oracles H w) c inputs private_ σ

theorem Pass.AsksSameLedger.asksPrefixLedger {f : Pass} (h : Pass.AsksSameLedger f) :
    Pass.AsksPrefixLedger f :=
  fun H p w hw c i pr σ hσ => by rw [h H p w hw c i pr σ hσ]; exact List.prefix_refl _

/-- A pass that asks an initial segment against every oracle does so against
    the modelled ledger. -/
theorem Pass.AsksPrefix.asksPrefixLedger {f : Pass} {p : Prims} (h : Pass.AsksPrefix p f) :
    ∀ {ω : Type} (H : Hooks) (w : WitnessOracle ω LedgerState), WitnessesOK w →
      ∀ (c : Circuit) (inputs : List Fr) (private_ : ω) (σ : LedgerState), σ.WF →
        runAsks p (oracles H w) (f c) inputs private_ σ <+: runAsks p (oracles H w) c inputs private_ σ :=
  fun H w _ c i pr σ _ => h (oracles H w) c i pr σ

/-- A list of passes sound against the ledger, applied in order, is sound against the ledger. -/
theorem runPasses_soundLedger (ps : List Pass) (h : ∀ f ∈ ps, Pass.SoundLedger f) :
    Pass.SoundLedger (runPasses ps) := by
  induction ps with
  | nil => exact Pass.SoundLedger.id
  | cons f ps ih =>
      have hf := h f (List.mem_cons_self ..)
      have hps := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
      exact Pass.SoundLedger.comp (f := f) (g := runPasses ps) hf hps

/-- A sound pass followed by passes sound against the ledger (the shape of a
    pipeline with the ledger passes appended). -/
theorem Pass.SoundLedger.after_sound {f g : Pass} (hf : Pass.Sound f) (hg : Pass.SoundLedger g) :
    Pass.SoundLedger (fun c => g (f c)) :=
  Pass.SoundLedger.comp hf.soundLedger hg

/-! ### The checkpoints a call reaches, completed or not

`Pass.SoundLedger` compares completed calls. A call whose fallible part fails is `none` on both
sides, so it does not see on which side of a checkpoint the failing operation stands: `[write;
ckpt; failing op]` and `[write; failing op; ckpt]` both fail, while on chain the first keeps its
guaranteed part and the second is rejected whole. `runCkpts` is the checkpoint log a run reaches
on the modelled ledger up to and including the statement that fails, if one does: the log of the
state before it, and the checkpoints the failing statement's own program executed before it
failed (`ckptsR`). `Pass.CkptsSameLedger f`: the optimized circuit reaches the same log as the
original, whether or not the call completes. With `Pass.SoundLedger` (the two complete together),
it says that a call that fails, fails after the same checkpoints, each with the same contract
state, effects and call context. -/

/-- The checkpoint log a VM program leaves from `s` (`runR`), up to the instruction at which it
    fails, if one does; a run that completes gives `runR`'s log. -/
def ckptsR (H : Hooks) : List ROp → VmState → List (List (SV × Bool))
  | [], s => s.ckpts
  | op :: rest, s =>
      match ROp.exec H s op with
      | none => s.ckpts
      | some (s', k) =>
          if k > rest.length || s'.stack.length > maxStackHeight then s'.ckpts
          else ckptsR H (rest.drop k) s'
termination_by ops => ops.length
decreasing_by simp_wf; omega

/-- The checkpoints a statement's own program executes from `s` before it fails or ends:
    nothing for a statement that is not a ledger statement, or whose request does not reach
    the VM (a guard that is not 1, an operand that does not evaluate). -/
def Stmt.reachedCkpts {ω : Type} (p : Prims) (H : Hooks) (s : Exec.State ω LedgerState) :
    Stmt → List (List (SV × Bool))
  | .ledger guard _ ops | .ledgerTyped guard _ ops =>
      match guard.eval p s.env with
      | some g =>
          if g = 1 then
            match Exec.request p s.env ops with
            | some req =>
                match req.mapM Op.toR with
                | some rops => ckptsR H rops s.ledger.vm
                | none => []
            | none => []
          else []
      | none => []
  | _ => []

/-- The checkpoint log a run of `stmts` from `s` reaches on the modelled ledger: the final
    state's, or, at the statement that fails, the log before it and what that statement's
    program recorded before failing. -/
def ckptsTo {ω : Type} (p : Prims) (H : Hooks) (w : WitnessOracle ω LedgerState) :
    List Stmt → Exec.State ω LedgerState → List (List (SV × Bool))
  | [], s => s.ledger.ckpts
  | st :: rest, s =>
      match Exec.step p (oracles H w) s st with
      | some s' => ckptsTo p H w rest s'
      | none => s.ledger.ckpts ++ Stmt.reachedCkpts p H s st

/-- The checkpoint log a call of `c` reaches, completed or not. -/
def _root_.Damp.Exec.runCkpts {ω : Type} (p : Prims) (H : Hooks) (w : WitnessOracle ω LedgerState)
    (c : Circuit) (inputs : List Fr) (private_ : ω) (σ : LedgerState) : List (List (SV × Bool)) :=
  match bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => σ.ckpts
  | some env => ckptsTo p H w c.body.toList { env, private_, ledger := σ }

/-- For every well-formed state and admissible witnesses, the optimized circuit reaches the same
    checkpoint log as the original, whether or not the call completes. -/
def Pass.CkptsSameLedger (f : Pass) : Prop :=
  ∀ (ω : Type) (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState), WitnessesOK w →
    ∀ (c : Circuit) (inputs : List Fr) (private_ : ω) (σ : LedgerState), σ.WF →
      Exec.runCkpts p H w (f c) inputs private_ σ = Exec.runCkpts p H w c inputs private_ σ

theorem Pass.CkptsSameLedger.id : Pass.CkptsSameLedger (fun c => c) := fun _ _ _ _ _ _ _ _ _ _ => rfl

theorem Pass.CkptsSameLedger.comp {f g : Pass} (hf : Pass.CkptsSameLedger f) (hg : Pass.CkptsSameLedger g) :
    Pass.CkptsSameLedger (fun c => g (f c)) :=
  fun ω H p w hw c i pr σ hσ => (hg ω H p w hw (f c) i pr σ hσ).trans (hf ω H p w hw c i pr σ hσ)

/-- A list of passes each reaching the same checkpoints reaches the same checkpoints. -/
theorem runPasses_ckptsSameLedger (ps : List Pass) (h : ∀ f ∈ ps, Pass.CkptsSameLedger f) :
    Pass.CkptsSameLedger (runPasses ps) := by
  induction ps with
  | nil => exact Pass.CkptsSameLedger.id
  | cons f ps ih =>
      have hf : Pass.CkptsSameLedger f := h f (List.mem_cons_self ..)
      have hps : Pass.CkptsSameLedger (runPasses ps) := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
      exact Pass.CkptsSameLedger.comp (f := f) (g := runPasses ps) hf hps

end Damp.IR
