/-
What the synthesized circuit accepts, for the instructions where it accepts
more than the off-circuit checker `Zkir.Instr.step`, and when the two agree.

`Instr.InCircuit` is the in-circuit acceptance of one instruction. It covers:

* `assert c`: the circuit only forces `c ≠ 0` (`assert_non_zero`);
* a native `private_input` or `public_input` whose guard is 0: the circuit
  ignores the guard, so the register holds any value, and nothing is taken
  from the transcript.

Every other instruction, and these two otherwise, is taken as `Instr.step`
accepts it: that the constraint system means the same for them is read from
upstream's source (`docs/zkir-semantics.md`), not proved here. So is the gap
of `less_than` with odd or small widths and of an `impact` without inputs,
which `IrSource.checkInCircuit` rules out syntactically.

`RunIn.exec` is the bridge: an accepting in-circuit run in which every
`assert` met a value that is 0 or 1 and every guarded-off read got the value
0 is an accepting `Zkir.exec` run with the same final state.

Not proved: that `IrSource.checkInCircuit` implies those two side conditions.
Precisely, for `s.checkInCircuit = .ok ()` and single assignment, the claims
are (a) in every accepting in-circuit run each register of
`s.inCircuitBits` holds 0 or 1, so every `assert` meets a bit; (b) setting every
guarded-off read to 0 and recomputing yields again an accepting in-circuit run
with the same `groups` and `outputs` (`Taint.step` admits only uses that the
guard masks or that 0 satisfies). Both are enforced by the decidable check on
every emitted circuit, not proved.
-/
import Damp.Zkir.Checks
import Damp.Zkir.Semantics

namespace Damp.Zkir

/-- One instruction as the synthesized constraint system accepts it. -/
inductive Instr.InCircuit (p : Prims) : State → Instr → State → Prop
  | step {σ σ' : State} {i : Instr} : i.step p σ = some σ' → Instr.InCircuit p σ i σ'
  | assertNonZero {σ : State} {c : Operand} {x : Fr} :
      native σ.mem c = some x → x ≠ 0 → Instr.InCircuit p σ (.assert c) σ
  | privateFree {σ : State} {out : Ident} {g : Operand} (x : Fr) :
      bool σ.mem g = some false →
      Instr.InCircuit p σ (.privateInput (.wire .native) out (some g))
        { σ with mem := σ.mem.set out (.native x) }
  | publicFree {σ : State} {out : Ident} {g : Operand} (x : Fr) :
      bool σ.mem g = some false →
      Instr.InCircuit p σ (.publicInput (.wire .native) out (some g))
        { σ with mem := σ.mem.set out (.native x) }

/-- A run of instructions as the circuit accepts it. -/
inductive RunIn (p : Prims) : List Instr → State → State → Prop
  | nil (σ : State) : RunIn p [] σ σ
  | cons {i : Instr} {is : List Instr} {σ σ₁ σ₂ : State} :
      Instr.InCircuit p σ i σ₁ → RunIn p is σ₁ σ₂ → RunIn p (i :: is) σ σ₂

/-- The circuit accepts everything the off-circuit checker accepts. -/
theorem RunIn.of_exec (p : Prims) : ∀ (is : List Instr) (σ σ' : State),
    exec p is σ = some σ' → RunIn p is σ σ'
  | [], σ, σ', h => by cases h; exact .nil σ
  | i :: is, σ, σ', h => by
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨σ₁, h₁, h₂⟩ := h
      exact .cons (.step h₁) (of_exec p is σ₁ σ' h₂)

/-- The side conditions under which an in-circuit step is an off-circuit one:
    an asserted value is 0 or 1, and a guarded-off read got 0. -/
def Instr.Faithful (σ : State) : Instr → State → Prop
  | .assert c, _ => ∃ b, bool σ.mem c = some b
  | .privateInput (.wire .native) out (some _), σ' => σ'.mem out = some (.native 0)
  | .publicInput (.wire .native) out (some _), σ' => σ'.mem out = some (.native 0)
  | _, _ => True

private theorem bool_some_of_native {m : Memory} {c : Operand} {x : Fr}
    (hx : native m c = some x) (hb : ∃ b, bool m c = some b) (h0 : x ≠ 0) :
    bool m c = some true := by
  obtain ⟨b, hb⟩ := hb
  simp only [bool, hx] at hb ⊢
  by_cases h1 : x = 1
  · subst h1; simp [h0]
  · simp [h0, h1] at hb

/-- One faithful in-circuit step is an off-circuit step. -/
theorem Instr.InCircuit.step_of_faithful {p : Prims} {σ σ' : State} {i : Instr}
    (h : Instr.InCircuit p σ i σ') (hf : Instr.Faithful σ i σ') : i.step p σ = some σ' := by
  cases h with
  | step h => exact h
  | assertNonZero hx h0 =>
      have hb := bool_some_of_native hx hf h0
      simp [Instr.step, hb]
  | privateFree x hg =>
      simp only [Instr.Faithful, Memory.set, ite_true, Option.some.injEq, Value.native.injEq] at hf
      subst hf
      simp [Instr.step, evalGuard, hg, readOne]
  | publicFree x hg =>
      simp only [Instr.Faithful, Memory.set, ite_true, Option.some.injEq, Value.native.injEq] at hf
      subst hf
      simp [Instr.step, evalGuard, hg, readOne]

/-- Every step of an in-circuit run is faithful. -/
inductive RunIn.Faithful (p : Prims) : List Instr → State → Prop
  | nil (σ : State) : RunIn.Faithful p [] σ
  | cons {i : Instr} {is : List Instr} {σ : State} :
      (∀ σ₁, Instr.InCircuit p σ i σ₁ → Instr.Faithful σ i σ₁) →
      (∀ σ₁, Instr.InCircuit p σ i σ₁ → RunIn.Faithful p is σ₁) →
      RunIn.Faithful p (i :: is) σ

/-- An accepting in-circuit run whose steps are all faithful (every asserted
    value is 0 or 1, every guarded-off read got 0) is an accepting run of the
    off-circuit checker, ending in the same state. -/
theorem RunIn.exec {p : Prims} : ∀ {is : List Instr} {σ σ' : State},
    RunIn p is σ σ' → RunIn.Faithful p is σ → Zkir.exec p is σ = some σ'
  | [], _, _, .nil _, _ => rfl
  | _ :: _, _, _, .cons h₁ h₂, .cons hf hr => by
      have hf₁ := hf _ h₁
      have hf₂ := hr _ h₁
      simp only [Zkir.exec, Option.bind_eq_bind, h₁.step_of_faithful hf₁, Option.bind_some]
      exact RunIn.exec h₂ hf₂

end Damp.Zkir
