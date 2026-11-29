/-
A circuit that does not need a proof has no public inputs.

`zkirFiles` writes a `.zkir` file (and the executor registers a verifier key)
only for a circuit with `Circuit.needsProof`: some `ledger` or `ledgerTyped`
statement. Those are the only statements that declare public inputs, so a
circuit without one has nothing to prove to the ledger: every run its ZKIR
semantics accepts has no public inputs (`Circuit.run_groups_of_needsProof`),
and nor does any call the executor completes on it
(`Exec.run_groups_of_needsProof`).

The optimizer may remove a circuit's last ledger statement when it can never
run (its guard is the constant 0); the shipped circuit then needs no proof
although the original did, as with compactc, which emits no ZKIR for such a
circuit either.
-/
import Damp.Proofs.Executor

namespace Damp.IR
open Damp.Zkir (Prims Outcome)

/-- A statement that is no ledger statement declares no public inputs. -/
theorem Stmt.exec_groups {p : Prims} {st : Stmt} {s s' : RunState}
    (hl : (match st with | .ledger .. | .ledgerTyped .. => true | _ => false) = false)
    (h : st.exec p s = some s') : s'.groups = s.groups := by
  cases st <;> simp only [Bool.true_eq_false] at hl <;>
    simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
  case bind => obtain ⟨_, _, rfl⟩ := h; rfl
  case assert =>
    obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · cases h; rfl
    · cases h
  case constrain =>
    obtain ⟨_, _, h⟩ := h
    split at h
    · cases h; rfl
    · cases h
  case witness =>
    obtain ⟨_, _, h⟩ := h
    split at h
    · cases h; rfl
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, _, _, rfl⟩ := h; rfl
  case bindVal => obtain ⟨_, _, rfl⟩ := h; rfl
  case constrainEq =>
    obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · cases h; rfl
    · cases h
  case unpack =>
    obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · cases h; rfl
    · cases h
  case witnessTyped =>
    obtain ⟨_, _, h⟩ := h
    split at h
    · cases h; rfl
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, _, _, rfl⟩ := h; rfl

theorem execAll_groups {p : Prims} :
    ∀ (l : List Stmt) {s s' : RunState},
      (∀ st ∈ l, (match st with | .ledger .. | .ledgerTyped .. => true | _ => false) = false) →
      execAll p l s = some s' → s'.groups = s.groups
  | [], _, _, _, h => by simp only [execAll, Option.some.injEq] at h; rw [h]
  | st :: rest, s, s', hl, h => by
      simp only [execAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨mid, hst, hrest⟩ := h
      rw [execAll_groups rest (fun t ht => hl t (List.mem_cons_of_mem _ ht)) hrest,
        Stmt.exec_groups (hl st (List.mem_cons_self ..)) hst]

theorem Circuit.needsProof_false {c : Circuit} (h : c.needsProof = false) :
    ∀ st ∈ c.body.toList, (match st with | .ledger .. | .ledgerTyped .. => true | _ => false) = false := by
  intro st hst
  simp only [Circuit.needsProof, ← Array.any_toList, List.any_eq_false] at h
  have := h st hst
  revert this
  cases st <;> simp

/-- **A circuit that needs no proof has no public inputs.** Every run of it
    the ZKIR semantics accepts declares none. -/
theorem Circuit.run_groups_of_needsProof {p : Prims} {c : Circuit} (h : c.needsProof = false)
    {inputs priv pub : List Fr} {o : Outcome} (hr : c.run p inputs priv pub = some o) : o.groups = [] := by
  simp only [Circuit.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
  obtain ⟨env, _, s, hs, outputs, _, hr⟩ := hr
  split at hr
  · simp only [Option.pure_def, Option.some.injEq] at hr
    subst hr
    exact execAll_groups _ (Circuit.needsProof_false h) hs
  · cases hr

end Damp.IR

namespace Damp.Exec
open Damp.IR
open Damp.Zkir (Prims)

/-- **Nor does the executor record any.** A call the executor completes on a
    circuit that needs no proof records no public inputs, whatever its oracles. -/
theorem run_groups_of_needsProof {ω σ : Type} {p : Prims} {O : Oracles ω σ} {c : Circuit}
    (h : c.needsProof = false) {inputs : List Fr} {w : ω} {l : σ} {r : Result ω σ}
    (hr : run p O c inputs w l = some r) : r.groups = [] :=
  Circuit.run_groups_of_needsProof h (run_accepted p O c inputs w l r hr)

end Damp.Exec
