/-
The questions a call asks its witnesses, whether or not it completes.

`Pass.Sound` and its relatives compare what a completed call leaves; about a
call that fails they say only that it fails. But a call that fails has still
run some of the user's code: every witness asked before the failing statement
(a user's witness, or a cross-contract call `call:…`, which runs another
contract's code) was run on the arguments it was given. `Exec.asks` lists those questions, in order, for
any run, up to and including the statement that fails; a witness that refuses
was still asked.

`Pass.AsksPrefix p f`: on every run, the questions the executor asks on `f c`
are an initial segment of those it asks on `c`. A pass with this property never
makes a witness answer a question the unoptimized circuit would not ask, with
arguments it would not be given, also when the call later fails; it may fail
earlier and ask fewer (a check moved up). `Pass.AsksSame` is the equality, for
a pass that fails at the same point or later without asking anything on the
way. Both compose along a list of passes (`runPasses_asksPrefix`).

A ledger statement is not a question in this sense: a call's ledger programs
run on a copy of the contract's state, which a call that fails discards
(`executor/src/executor.mjs`, `runCircuit`), so nothing it sends the ledger
before failing is observable.
-/
import Damp.Executor.Spec
import Damp.Optimize.Pass
import Damp.Optimize.HashRanges

namespace Damp.Exec
open Damp.IR
open Damp.Zkir (Prims)

variable {ω σ : Type}

/-- The question a statement asks a witness when run from `s`: the witness's
    name and its arguments, when its guard is 1 and its arguments evaluate
    (`step` asks exactly then, whether or not the witness has results). The
    runtime's built-in witnesses (`builtinWitness`) are not counted: the
    executor runs them on the call's own copy of the call context, so what
    they are asked in a call that fails is seen by nothing outside it. -/
def Stmt.ask (p : Prims) (s : State ω σ) : Stmt → Option (String × List Fr)
  | .witness guard name args _ _ =>
      if builtinWitness name then none else
      match guard.eval p s.env with
      | some g => if g = 1 then (Expr.evalList p s.env args).map (name, ·) else none
      | none => none
  | .witnessTyped guard name args _ _ =>
      if builtinWitness name then none else
      match guard.eval p s.env with
      | some g => if g = 1 then (encodeArgList p s.env args).map (name, ·) else none
      | none => none
  | .bind .. | .bindVal .. | .assert .. | .constrain .. | .constrainEq .. | .unpack ..
  | .ledger .. | .ledgerTyped .. => none

/-- The questions the statements ask the witnesses, run from `s`, in order, up
    to and including the statement that fails, if one does. -/
def asks (p : Prims) (O : Oracles ω σ) : List Stmt → State ω σ → List (String × List Fr)
  | [], _ => []
  | stmt :: rest, s =>
      (Stmt.ask p s stmt).toList ++
        match step p O s stmt with
        | none => []
        | some s' => asks p O rest s'

/-- The questions a call of `c` asks the witnesses, completed or not. -/
def runAsks (p : Prims) (O : Oracles ω σ) (c : Circuit) (inputs : List Fr) (private_ : ω) (ledger : σ) :
    List (String × List Fr) :=
  match bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => []
  | some env => asks p O c.body.toList { env, private_, ledger }

theorem asks_cons (p : Prims) (O : Oracles ω σ) (s : Stmt) (rest : List Stmt) (st : State ω σ) :
    asks p O (s :: rest) st =
      (Stmt.ask p st s).toList ++ ((step p O st s).bind fun st' =>
        match asks p O rest st' with
        | [] => none
        | l => some l).getD [] := by
  simp only [asks]
  congr 1
  cases step p O st s with
  | none => rfl
  | some st' =>
      simp only [Option.bind_some]
      cases asks p O rest st' <;> rfl

/-- A statement that asks no witness leaves the questions of the rest. -/
theorem asks_cons_of_ask_none {p : Prims} {O : Oracles ω σ} {s : Stmt} {rest : List Stmt} {st : State ω σ}
    (h : Stmt.ask p st s = none) :
    asks p O (s :: rest) st = match step p O st s with
      | none => []
      | some st' => asks p O rest st' := by
  simp [asks, h]

end Damp.Exec

namespace Damp.IR
open Damp.Exec
open Damp.Zkir (Prims)

/-- On every run, the questions the executor asks the witnesses on `f c` are
    an initial segment of those it asks on `c`, completed or not. -/
def Pass.AsksPrefix (p : Prims) (f : Pass) : Prop :=
  ∀ {ω σ : Type} (O : Oracles ω σ) (c : Circuit) (inputs : List Fr) (private_ : ω) (ledger : σ),
    runAsks p O (f c) inputs private_ ledger <+: runAsks p O c inputs private_ ledger

/-- On every run, the executor asks the witnesses the same questions on `f c`
    as on `c`, in the same order, completed or not. -/
def Pass.AsksSame (p : Prims) (f : Pass) : Prop :=
  ∀ {ω σ : Type} (O : Oracles ω σ) (c : Circuit) (inputs : List Fr) (private_ : ω) (ledger : σ),
    runAsks p O (f c) inputs private_ ledger = runAsks p O c inputs private_ ledger

theorem Pass.AsksSame.asksPrefix {p : Prims} {f : Pass} (h : Pass.AsksSame p f) : Pass.AsksPrefix p f :=
  fun O c inputs private_ ledger => by rw [h O c inputs private_ ledger]; exact List.prefix_refl _

theorem Pass.asksSame_id (p : Prims) : Pass.AsksSame p id := fun _ _ _ _ _ => rfl

theorem Pass.AsksPrefix.comp {p : Prims} {f g : Pass} (hf : Pass.AsksPrefix p f) (hg : Pass.AsksPrefix p g) :
    Pass.AsksPrefix p (fun c => g (f c)) :=
  fun O c inputs private_ ledger => (hg O (f c) inputs private_ ledger).trans (hf O c inputs private_ ledger)

/-- A list of passes each of which asks an initial segment asks an initial
    segment. -/
theorem runPasses_asksPrefix {p : Prims} :
    ∀ (ps : List Pass), (∀ f ∈ ps, Pass.AsksPrefix p f) → Pass.AsksPrefix p (runPasses ps)
  | [], _ => fun _ _ _ _ _ => List.prefix_refl _
  | f :: ps, h => fun O c inputs private_ ledger => by
      have ih : Pass.AsksPrefix p (runPasses ps) := runPasses_asksPrefix ps (fun g hg => h g (by simp [hg]))
      have hf : Pass.AsksPrefix p f := h f (by simp)
      simp only [runPasses, List.foldl_cons] at ih ⊢
      exact (ih O (f c) inputs private_ ledger).trans (hf O c inputs private_ ledger)

end Damp.IR
