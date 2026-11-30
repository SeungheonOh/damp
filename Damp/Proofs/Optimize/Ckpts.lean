/-
The checkpoint log a run reaches, completed or not (`ckptsTo`, `Exec.runCkpts`,
`Pass.CkptsSameLedger`, `Damp/Proofs/Optimize/LedgerSound.lean`): what the
statements that record no checkpoint do to it.

A statement records no checkpoint (`Stmt.noCkptStmt`) when it is not a ledger
statement, or its program has no `ckpt`. Such a statement leaves the log as it
was when it completes (`step_ckpts`: a witness of a `WitnessesOK` oracle keeps
it, a request without `ckpt` appends nothing), and adds nothing to it when it
fails (`reachedCkpts_nil`). So a block of them, followed by `rest`, reaches the
log of the state it starts in if it fails anywhere, and otherwise what `rest`
reaches (`ckptsTo_append`): which of its statements fails, and in which order
they run, does not matter.
-/
import Damp.Proofs.Optimize.LedgerMerge
import Damp.Proofs.Optimize.LedgerSound

namespace Damp.IR
open Damp.Impact Damp.Exec Damp.Ledger
open Damp.Zkir (Prims)

/-- A statement that records no checkpoint: not a ledger statement, or one whose program has
    no `ckpt`. -/
def Stmt.noCkptStmt : Stmt → Bool
  | .ledger _ _ ops | .ledgerTyped _ _ ops => noCkpt ops
  | _ => true

/-- A VM program without `ckpt` adds nothing to the log, whether it completes or fails. -/
theorem ckptsR_noCkpt (H : Hooks) : ∀ (n : Nat) (rops : List ROp), rops.length ≤ n → (∀ r ∈ rops, r ≠ .ckpt) →
    ∀ s, ckptsR H rops s = s.ckpts
  | _, [], _, _, s => by simp [ckptsR]
  | 0, _ :: _, hn, _, _ => by simp at hn
  | n + 1, r :: rest, hn, hr, s => by
      unfold ckptsR
      cases hex : ROp.exec H s r with
      | none => rfl
      | some sk =>
        obtain ⟨s1, k⟩ := sk
        have h1 := exec_ckpts_eq H (hr r (by simp)) hex
        simp only
        split
        · exact h1
        · rw [ckptsR_noCkpt H n (rest.drop k) (by simp at hn ⊢; omega)
            (fun r' hr' => hr r' (List.mem_cons_of_mem _ (List.mem_of_mem_drop hr'))) s1, h1]

/-- A statement that records no checkpoint records none before it fails. -/
theorem reachedCkpts_nil {ω : Type} (p : Prims) (H : Hooks) (s : Exec.State ω LedgerState) {st : Stmt}
    (h : st.noCkptStmt = true) : Stmt.reachedCkpts p H s st = [] := by
  cases st with
  | ledger g rs ops | ledgerTyped g rs ops =>
    simp only [Stmt.noCkptStmt] at h
    simp only [Stmt.reachedCkpts]
    split
    · split
      · split
        · rename_i req hreq
          split
          · rename_i rops hrops
            exact ckptsR_noCkpt H _ rops (Nat.le_refl _) (noCkpt_rops h hreq hrops) _
          · rfl
        · rfl
      · rfl
    · rfl
  | _ => rfl

/-- What a statement records before it fails depends on the environment and the ledger state only. -/
theorem reachedCkpts_congr {ω : Type} (p : Prims) (H : Hooks) {s t : Exec.State ω LedgerState} (st : Stmt)
    (he : s.env = t.env) (hl : s.ledger = t.ledger) : Stmt.reachedCkpts p H s st = Stmt.reachedCkpts p H t st := by
  cases st <;> simp only [Stmt.reachedCkpts, he, hl]

/-- A statement that records no checkpoint leaves the log as it was, with witnesses that do what
    the runtime's do. -/
theorem step_ckpts {ω : Type} (p : Prims) (H : Hooks) {w : WitnessOracle ω LedgerState} (hW : WitnessesOK w)
    {s t : Exec.State ω LedgerState} {st : Stmt} (hn : st.noCkptStmt = true)
    (h : Exec.step p (oracles H w) s st = some t) : t.ledger.ckpts = s.ledger.ckpts := by
  have hR : ∀ n args x l r x' l', w n args x l = some (r, x', l') → l'.ckpts = l.ckpts := by
    intro n args x l r x' l' hw
    by_cases hz : witnessClass n = .zswapOutput
    · exact ((hW.zswapOutput hz).step args x l r x' l' hw).2.2.2
    · rw [hW.keepsLedger hz args x l r x' l' hw]
  cases st with
  | ledger g rs ops =>
    simp only [Stmt.noCkptStmt] at hn
    rcases step_ledger_cases p _ h with ⟨_, rfl⟩ | ⟨gv, _, h⟩
    · rfl
    · rcases h with ⟨_, hl, _⟩ | ⟨_, req, xs, hreq, ho, _⟩
      · rw [hl]
      · exact ledgerOracle_ckpts_eq H hn hreq ho
  | ledgerTyped g rs ops =>
    simp only [Stmt.noCkptStmt] at hn
    rcases step_ledgerTyped_cases p _ h with ⟨_, rfl⟩ | ⟨gv, _, h⟩
    · rfl
    · rcases h with ⟨_, hl, _⟩ | ⟨_, req, xs, hreq, ho, _⟩
      · rw [hl]
      · exact ledgerOracle_ckpts_eq H hn hreq ho
  | witness g name args outs sh =>
    exact step_witness_rel p (oracles H w) (fun l l' => l'.ckpts = l.ckpts) (fun _ => rfl) (hR name) h
  | witnessTyped g name args outs sh =>
    exact step_asks_rel p (oracles H w) (fun l l' => l'.ckpts = l.ckpts) (fun _ => rfl) (hR name) rfl h
  | _ => rw [step_ledger_same p _ h (by simp) (by intros; simp_all) (by simp) (by intros; simp_all)]

/-- The log reached depends on what `Exec.State.obs` keeps only. -/
theorem ckptsTo_obs {ω : Type} (p : Prims) (H : Hooks) (w : WitnessOracle ω LedgerState) :
    ∀ (xs : List Stmt) {s t : Exec.State ω LedgerState}, s.obs = t.obs → ckptsTo p H w xs s = ckptsTo p H w xs t
  | [], s, t, h => by
      simp only [Exec.State.obs, Prod.mk.injEq] at h
      simp [ckptsTo, h.2.2.2]
  | st :: rest, s, t, h => by
      have e := step_obs p (oracles H w) h st
      have h' := h
      simp only [Exec.State.obs, Prod.mk.injEq] at h'
      simp only [ckptsTo]
      cases h1 : Exec.step p (oracles H w) s st <;> cases h2 : Exec.step p (oracles H w) t st <;>
        rw [h1, h2] at e <;> simp at e ⊢
      · rw [h'.2.2.2, reachedCkpts_congr p H st h'.1 h'.2.2.2]
      · exact ckptsTo_obs p H w rest e

/-- A block of statements that record no checkpoint, then `rest`: the log of the state the block
    starts in if it fails, what `rest` reaches otherwise. -/
theorem ckptsTo_append {ω : Type} (p : Prims) (H : Hooks) {w : WitnessOracle ω LedgerState} (hW : WitnessesOK w)
    (rest : List Stmt) :
    ∀ (B : List Stmt), (∀ x ∈ B, x.noCkptStmt = true) → ∀ s : Exec.State ω LedgerState,
      ckptsTo p H w (B ++ rest) s = match Exec.steps p (oracles H w) B s with
        | none => s.ledger.ckpts
        | some t => ckptsTo p H w rest t
  | [], _, s => rfl
  | x :: B, hB, s => by
      have hx := hB x (by simp)
      simp only [List.cons_append, ckptsTo, Exec.steps, Option.bind_eq_bind]
      cases h1 : Exec.step p (oracles H w) s x with
      | none => simp [reachedCkpts_nil p H s hx]
      | some s' =>
        simp only [Option.bind_some]
        rw [ckptsTo_append p H hW rest B (fun y hy => hB y (by simp [hy])) s']
        cases Exec.steps p (oracles H w) B s' with
        | none => exact step_ckpts p H hW hx h1
        | some t => rfl

end Damp.IR
