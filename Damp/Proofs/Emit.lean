/-
The ZKIR emitter preserves the meaning of circuits.

`circuitCore_correct` says that running the ZKIR that `Emit.circuitCore`
produces for a circuit, under Midnight's evaluator (`Damp/Zkir/Semantics.lean`),
gives exactly what the IR semantics (`Damp/IR/Semantics.lean`) says the circuit
gives: the same outputs and public inputs, or failure on both sides.

The proof follows the emitter. An invariant (`Inv`) ties the emitter's state
(which register holds each variable and each shared expression) to an IR
environment and a ZKIR memory. Expressions (`Spec`), range checks, input reads,
ledger operands and statements each preserve it, and a run of a statement on
one side is matched by a run of its instructions on the other (`Sim`).

Registers hold typed values, as variables do. A typed operation is emitted as
the one instruction with the same meaning (`zopInstr_step`). A native
operation is emitted as an instruction that may also take typed operands, so
the emitter sees to it that an operand is native: it certainly is
(`isNative_spec`), or it is first multiplied by 1 (`Emit.coerce`,
`coerce_spec`). The instruction then fails on a typed value exactly where the
IR, which has native arithmetic only, has no value.
-/
import Damp.Compile.Emit
import Damp.IR.Semantics
import Damp.Proofs.Prune

set_option linter.unusedSimpArgs false

namespace Damp.Emit
open Damp.IR
open Damp.Zkir (Prims Memory Instr Operand Ident Value IrType native natives resolve evalGuard
  readOne readVal encodeVal exec)

/-! ## Small facts about lists and the ZKIR evaluator -/

/-- Looking up a key other than the first skips the first entry. -/
theorem lookup_cons_ne {α β : Type} [BEq α] [LawfulBEq α] {a k : α} {b : β} {l : List (α × β)}
    (h : a ≠ k) : ((k, b) :: l).lookup a = l.lookup a := by
  rw [List.lookup_cons]
  have : (a == k) = false := by simpa using h
  rw [this]

/-- Running a concatenation runs the first part, then the second. -/
theorem exec_append (p : Prims) :
    ∀ (is₁ is₂ : List Instr) (σ : Zkir.State), exec p (is₁ ++ is₂) σ = (exec p is₁ σ).bind (exec p is₂)
  | [], _, _ => rfl
  | i :: is, is₂, σ => by
      simp only [List.cons_append, Zkir.exec]
      cases i.step p σ with
      | none => rfl
      | some σ' => exact exec_append p is is₂ σ'

/-- Running one instruction is a single step. -/
theorem exec_single (p : Prims) (i : Instr) (σ : Zkir.State) : exec p [i] σ = i.step p σ := by
  simp only [Zkir.exec]
  cases i.step p σ <;> rfl

/-- Binding into `some` is mapping. -/
theorem bind_some_eq_map {α β : Type} {f g : α → β} (x : Option α) (h : ∀ a, f a = g a) :
    (x.bind fun a => some (f a)) = x.map g := by
  cases x <;> simp [h]

/-- A register holds a native element exactly when reading it as an operand gives that element. -/
theorem native_var {m : Memory} {r : Ident} {x : Fr} :
    native m (.var r) = some x ↔ m r = some (.native x) := by
  simp only [native, resolve]
  split <;> simp_all

/-- A native operand also resolves to its value. -/
theorem resolve_of_native {m : Memory} {o : Operand} {x : Fr} (h : native m o = some x) :
    resolve m o = some (.native x) := by
  simp only [native] at h
  split at h <;> simp_all

/-- `asBool` and `bool` read a condition the same way. -/
theorem bool_of_native {m : Memory} {o : Operand} {x : Fr} (h : native m o = some x) :
    Zkir.bool m o = asBool x := by
  simp only [Zkir.bool, h, asBool]

/-- A boolean stored as 0/1 reads back as itself. -/
theorem asBool_ofBool (b : Bool) : asBool (Fr.ofBool b) = some b := by
  cases b <;> simp [asBool, Fr.ofBool, Fr.zero_ne_one.symm]

/-- Decoding operands one at a time. -/
theorem natives_cons {m : Memory} {o : Operand} {os : List Operand} {x : Fr} {xs : List Fr}
    (h : native m o = some x) (hs : natives m os = some xs) : natives m (o :: os) = some (x :: xs) := by
  simp [natives, h, hs]

/-- Native operands decoded together give as many values as operands. -/
theorem natives_length {m : Memory} :
    ∀ {os : List Operand} {xs : List Fr}, natives m os = some xs → os.length = xs.length
  | [], xs, h => by cases h; rfl
  | o :: os, xs, h => by
      cases hx : native m o <;> cases hys : natives m os <;> simp_all [natives]
      subst h
      simp [natives_length hys]

/-- The values of operands, all or nothing. -/
def resolves (m : Memory) : List Operand → Option (List Value)
  | [] => some []
  | o :: os => do
      let v ← resolve m o
      let vs ← resolves m os
      pure (v :: vs)

/-- Reading operands one at a time. -/
theorem resolves_cons {m : Memory} {o : Operand} {os : List Operand} {x : Value} {xs : List Value}
    (h : resolve m o = some x) (hs : resolves m os = some xs) :
    resolves m (o :: os) = some (x :: xs) := by
  simp [resolves, h, hs]

/-- Reading a nonempty operand list reads its head and tail. -/
theorem resolves_cons_inv {m : Memory} {o : Operand} {os : List Operand} {vs : List Value}
    (h : resolves m (o :: os) = some vs) :
    ∃ x xs, resolve m o = some x ∧ resolves m os = some xs ∧ vs = x :: xs := by
  cases hx : resolve m o <;> cases hys : resolves m os <;> simp_all [resolves]

/-- Reading two operand lists reads their concatenation. -/
theorem resolves_append (m : Memory) :
    ∀ (os os' : List Operand) (xs xs' : List Value), resolves m os = some xs →
      resolves m os' = some xs' → resolves m (os ++ os') = some (xs ++ xs')
  | [], _, xs, _, h, h' => by cases h; simpa using h'
  | o :: os, os', xs, xs', h, h' => by
      obtain ⟨y, ys, hy, hys, rfl⟩ := resolves_cons_inv h
      exact resolves_cons hy (resolves_append m os os' ys xs' hys h')

/-- An operand read as a field element is its value, when that is native. -/
theorem native_of_resolve {m : Memory} {o : Operand} {v : Value} (h : resolve m o = some v) :
    native m o = v.asNative := by
  simp only [native, h]
  cases v <;> rfl

/-- An operand read as a condition is its value, when that is native and 0 or 1. -/
theorem bool_of_resolve {m : Memory} {o : Operand} {v : Value} (h : resolve m o = some v) :
    Zkir.bool m o = v.asNative.bind asBool := by
  simp only [Zkir.bool, native_of_resolve h]
  cases v.asNative <;> rfl

/-- Operands read as field elements are their values, when those are native. -/
theorem natives_of_resolves {m : Memory} :
    ∀ {os : List Operand} {vs : List Value}, resolves m os = some vs → natives m os = asNatives vs
  | [], _, h => by cases h; rfl
  | o :: os, _, h => by
      obtain ⟨x, xs, hx, hxs, rfl⟩ := resolves_cons_inv h
      simp only [natives, native_of_resolve hx, natives_of_resolves hxs]
      cases x with
      | native y => simp only [asNatives]; cases asNatives xs <;> rfl
      | _ => rfl

/-- A one-element list evaluates to its element's value. -/
theorem evalValList_single (p : Prims) (env : Env) (e : Expr) :
    Expr.evalValList p env [e] = (e.evalVal p env).map fun x => [x] := by
  simp only [Expr.evalValList, bind, Option.bind]
  cases e.evalVal p env <;> rfl

/-- Evaluating a concatenation evaluates both parts. -/
theorem evalValList_append (p : Prims) (env : Env) :
    ∀ xs ys : List Expr, Expr.evalValList p env (xs ++ ys) =
      (Expr.evalValList p env xs).bind fun a => (Expr.evalValList p env ys).map fun b => a ++ b
  | [], ys => by simp [Expr.evalValList]
  | x :: xs, ys => by
      simp only [List.cons_append, Expr.evalValList, evalValList_append p env xs ys, bind, Option.bind]
      cases x.evalVal p env with
      | none => rfl
      | some y =>
        cases Expr.evalValList p env xs with
        | none => rfl
        | some ys' => cases Expr.evalValList p env ys <;> rfl

/-- Variables of a concatenation are the variables of the parts. -/
theorem varsList_append : ∀ xs ys : List Expr,
    Expr.varsList (xs ++ ys) = Expr.varsList xs ++ Expr.varsList ys
  | [], _ => rfl
  | x :: xs, ys => by simp [Expr.varsList, varsList_append xs ys]


/-! ## Registers and the invariant -/

/-- Every register written in `m` is numbered below `n`. -/
def Fresh (n : Nat) (m : Memory) : Prop := ∀ r : Ident, m r ≠ none → r.id < n

/-- `m'` holds what `m` holds in every register numbered below `n`. -/
def MemEq (n : Nat) (m m' : Memory) : Prop := ∀ r : Ident, r.id < n → m' r = m r

/-- A memory agrees with itself. -/
theorem MemEq.refl (n : Nat) (m : Memory) : MemEq n m m := fun _ _ => rfl

/-- Agreement composes, on the smaller range. -/
theorem MemEq.trans {n n' : Nat} {m₁ m₂ m₃ : Memory} (h₁ : MemEq n m₁ m₂) (h₂ : MemEq n' m₂ m₃)
    (hn : n ≤ n') : MemEq n m₁ m₃ :=
  fun r hr => (h₂ r (by omega)).trans (h₁ r hr)

/-- Agreement on a range implies agreement on a smaller one. -/
theorem MemEq.mono {n n' : Nat} {m m' : Memory} (h : MemEq n' m m') (hn : n ≤ n') : MemEq n m m' :=
  fun r hr => h r (by omega)

/-- Writing a register numbered at least `n` leaves those below `n` alone. -/
theorem MemEq.set {n : Nat} {m : Memory} {r : Ident} {v : Value} (hn : n ≤ r.id) :
    MemEq n m (m.set r v) := by
  intro r' hr'
  simp only [Zkir.Memory.set]
  split
  · next h => subst h; omega
  · rfl

/-- An operand's value survives any change to registers numbered from `n` on,
    when every written register is below `n`. -/
theorem resolve_stable {n : Nat} {m m' : Memory} {o : Operand} {x : Value} (h : resolve m o = some x)
    (hf : Fresh n m) (he : MemEq n m m') : resolve m' o = some x := by
  cases o with
  | imm c => exact h
  | var r =>
    simp only [resolve] at h ⊢
    rw [he r (hf r (by simp [h]))]
    exact h

/-- `resolve_stable` for a list of operands. -/
theorem resolves_stable {n : Nat} {m m' : Memory} (hf : Fresh n m) (he : MemEq n m m') :
    ∀ {os : List Operand} {xs : List Value}, resolves m os = some xs → resolves m' os = some xs
  | [], _, h => h
  | o :: os, xs, h => by
      obtain ⟨y, ys, hy, hys, rfl⟩ := resolves_cons_inv h
      exact resolves_cons (resolve_stable hy hf he) (resolves_stable hf he hys)

/-- `resolve_stable` for an operand read as a field element. -/
theorem native_stable {n : Nat} {m m' : Memory} {o : Operand} {x : Fr} (h : native m o = some x)
    (hf : Fresh n m) (he : MemEq n m m') : native m' o = some x := by
  cases o with
  | imm c => exact h
  | var r =>
    rw [native_var] at h ⊢
    rw [he r (hf r (by simp [h]))]
    exact h

/-- `native_stable` for a list of operands. -/
theorem natives_stable {n : Nat} {m m' : Memory} (hf : Fresh n m) (he : MemEq n m m') :
    ∀ {os : List Operand} {xs : List Fr}, natives m os = some xs → natives m' os = some xs
  | [], _, h => h
  | o :: os, xs, h => by
      cases hx : native m o <;> cases hys : natives m os <;> simp_all [natives]
      rename_i x ys
      subst h
      exact natives_cons (native_stable hx hf he) (natives_stable hf he hys)

/-- A register just written holds what was written. -/
theorem resolve_set (m : Memory) (r : Ident) (v : Value) : resolve (m.set r v) (.var r) = some v := by
  simp [resolve, Zkir.Memory.set]

/-- What the emitter state promises about an IR environment and a ZKIR memory. -/
structure Inv (p : Prims) (s : State) (env : Env) (m : Memory) : Prop where
  /-- Each bound variable's register holds the variable's value. -/
  vars : ∀ v o, s.vars.lookup v = some o → resolve m o = some (env v)
  /-- Each shared expression has a value, and its register holds it. -/
  memo : ∀ e o, s.memo.lookup e = some o → ∃ x, e.evalVal p env = some x ∧ resolve m o = some x
  /-- Each shared expression mentions only bound variables. -/
  closed : ∀ e o, s.memo.lookup e = some o → ∀ v ∈ e.vars, s.vars.lookup v ≠ none
  /-- Registers from `s.next` on are unwritten. -/
  fresh : Fresh s.next m

/-- The invariant reads only the counter, the variables and the shared expressions. -/
theorem Inv.congr {p : Prims} {s s' : State} {env : Env} {m : Memory} (h : Inv p s env m)
    (hn : s.next ≤ s'.next) (hv : s'.vars = s.vars) (hm : s'.memo = s.memo) : Inv p s' env m where
  vars := by rw [hv]; exact h.vars
  memo := by rw [hm]; exact h.memo
  closed := by rw [hm, hv]; exact h.closed
  fresh := fun r hr => Nat.lt_of_lt_of_le (h.fresh r hr) hn

/-- Writing a fresh register and advancing the counter past it keeps the invariant. -/
theorem Inv.set {p : Prims} {s : State} {env : Env} {m : Memory} {r : Ident} {v : Value} {n : Nat}
    (h : Inv p s env m) (h₁ : s.next ≤ r.id) (h₂ : r.id < n) :
    Inv p { s with next := n } env (m.set r v) where
  vars := fun w o hw => resolve_stable (h.vars w o hw) h.fresh (MemEq.set h₁)
  memo := fun e o he => by
    obtain ⟨x, hx, ho⟩ := h.memo e o he
    exact ⟨x, hx, resolve_stable ho h.fresh (MemEq.set h₁)⟩
  closed := h.closed
  fresh := by
    intro r' hr'
    simp only [Zkir.Memory.set] at hr'
    split at hr'
    · next heq => subst heq; exact h₂
    · have := h.fresh r' hr'; show r'.id < n; omega

/-- Remembering an expression in a register holding its value keeps the invariant. -/
theorem Inv.memo_cons {p : Prims} {s : State} {env : Env} {m : Memory} {e : Expr} {o : Operand}
    {x : Value} (h : Inv p s env m) (he : e.evalVal p env = some x) (ho : resolve m o = some x)
    (hv : ∀ v ∈ e.vars, s.vars.lookup v ≠ none) :
    Inv p { s with memo := (e, o) :: s.memo } env m where
  vars := h.vars
  memo := by
    intro e' o' h'
    by_cases hee : e' = e
    · subst hee
      simp only [List.lookup_cons_self, Option.some.injEq] at h'
      subst h'
      exact ⟨x, he, ho⟩
    · rw [lookup_cons_ne hee] at h'
      exact h.memo e' o' h'
  closed := by
    intro e' o' h'
    by_cases hee : e' = e
    · subst hee; exact hv
    · rw [lookup_cons_ne hee] at h'
      exact h.closed e' o' h'
  fresh := h.fresh

/-- Binding an unbound variable to a register holding its new value keeps the
    invariant. Shared expressions keep their values because they cannot mention
    the variable. -/
theorem Inv.bind {p : Prims} {s : State} {env : Env} {m : Memory} {v : Var} {o : Operand} {x : Value}
    (h : Inv p s env m) (hv : s.vars.lookup v = none) (ho : resolve m o = some x) :
    Inv p { s with vars := (v, o) :: s.vars } (env.setVal v x) m where
  vars := by
    intro w o' hw
    by_cases hwv : w = v
    · subst hwv
      simp only [List.lookup_cons_self, Option.some.injEq] at hw
      subst hw
      simpa [Env.setVal] using ho
    · rw [lookup_cons_ne hwv] at hw
      simpa [Env.setVal, hwv] using h.vars w o' hw
  memo := by
    intro e o' he
    obtain ⟨y, hy, ho'⟩ := h.memo e o' he
    refine ⟨y, ?_, ho'⟩
    rw [evalVal_congr p e (e₂ := env)]
    · exact hy
    · intro w hw
      have hb := h.closed e o' he w hw
      have : w ≠ v := fun hwv => hb (hwv ▸ hv)
      simp [Env.setVal, this]
  closed := by
    intro e o' he w hw
    by_cases hwv : w = v
    · subst hwv; simp
    · rw [lookup_cons_ne hwv]; exact h.closed e o' he w hw
  fresh := h.fresh

/-- The invariant holds of the empty state and the empty memory. -/
theorem Inv.empty (p : Prims) (env : Env) : Inv p {} env (fun _ => none) where
  vars := by intro v o h; simp at h
  memo := by intro e o h; simp at h
  closed := by intro e o h; simp at h
  fresh := by intro r h; simp at h


/-! ## Expressions -/

/-- What the instructions emitted for a list of expressions achieve: from any
    memory the invariant relates to `env`, they fail exactly when some
    expression has no value; otherwise they write only fresh registers, leave
    the values in the result operands, and re-establish the invariant for the
    new emitter state, which has the same variables. The expressions' variables
    are bound. `typed` lists the variables that may hold a typed value. -/
def Spec (p : Prims) (typed : List Var) (xs : List Expr) (s : State) (os : List Operand)
    (is : List Instr) (s' : State) : Prop :=
  ∀ (env : Env) (σ : Zkir.State), Inv p s env σ.mem → Env.NativesExcept env typed →
    (Expr.evalValList p env xs = none → exec p is σ = none) ∧
    ∀ vs, Expr.evalValList p env xs = some vs →
      ∃ m', exec p is σ = some { σ with mem := m' } ∧ MemEq s.next σ.mem m' ∧ Inv p s' env m' ∧
        resolves m' os = some vs ∧ s.next ≤ s'.next ∧ s'.vars = s.vars ∧
        ∀ v ∈ Expr.varsList xs, s.vars.lookup v ≠ none

/-- `Spec` for a single expression, stated with `Expr.evalVal`. -/
def Spec1 (p : Prims) (typed : List Var) (e : Expr) (s : State) (o : Operand) (is : List Instr)
    (s' : State) : Prop :=
  ∀ (env : Env) (σ : Zkir.State), Inv p s env σ.mem → Env.NativesExcept env typed →
    (e.evalVal p env = none → exec p is σ = none) ∧
    ∀ x, e.evalVal p env = some x →
      ∃ m', exec p is σ = some { σ with mem := m' } ∧ MemEq s.next σ.mem m' ∧ Inv p s' env m' ∧
        resolve m' o = some x ∧ s.next ≤ s'.next ∧ s'.vars = s.vars ∧
        ∀ v ∈ e.vars, s.vars.lookup v ≠ none

variable {p : Prims} {typed : List Var}

/-- `Spec1` is `Spec` of a one-element list. -/
theorem Spec1.spec {e : Expr} {s s' : State} {o : Operand} {is : List Instr}
    (h : Spec1 p typed e s o is s') : Spec p typed [e] s [o] is s' := by
  intro env σ hinv hn
  obtain ⟨f, k⟩ := h env σ hinv hn
  rw [evalValList_single]
  refine ⟨fun hn => f (by cases he : e.evalVal p env <;> simp_all), fun vs hvs => ?_⟩
  cases he : e.evalVal p env with
  | none => simp [he] at hvs
  | some x =>
    simp only [he, Option.map_some, Option.some.injEq] at hvs
    subst hvs
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7⟩ := k x he
    exact ⟨m', h1, h2, h3, resolves_cons h4 rfl, h5, h6, by simpa [Expr.varsList] using h7⟩

/-- The empty list of expressions emits nothing. -/
theorem Spec.nil (p : Prims) (typed : List Var) (s : State) : Spec p typed [] s [] [] s := by
  intro env σ h _
  refine ⟨fun hn => by simp [Expr.evalValList] at hn, fun vs hvs => ?_⟩
  simp only [Expr.evalValList, Option.some.injEq] at hvs
  subst hvs
  exact ⟨σ.mem, rfl, MemEq.refl _ _, h, rfl, Nat.le_refl _, rfl, by simp [Expr.varsList]⟩

/-- The code for two lists of expressions, one after the other, computes both. -/
theorem Spec.append {xs ys : List Expr} {s s₁ s₂ : State} {os os' : List Operand}
    {is₁ is₂ : List Instr} (h₁ : Spec p typed xs s os is₁ s₁) (h₂ : Spec p typed ys s₁ os' is₂ s₂) :
    Spec p typed (xs ++ ys) s (os ++ os') (is₁ ++ is₂) s₂ := by
  intro env σ hinv hn
  obtain ⟨f₁, k₁⟩ := h₁ env σ hinv hn
  rw [evalValList_append, exec_append]
  cases hx : Expr.evalValList p env xs with
  | none => simp [f₁ hx]
  | some a =>
    obtain ⟨m₁, he₁, hm₁, hi₁, hn₁, hle₁, hv₁, hb₁⟩ := k₁ a hx
    obtain ⟨f₂, k₂⟩ := h₂ env { σ with mem := m₁ } hi₁ hn
    rw [he₁]
    simp only [Option.bind_some]
    cases hy : Expr.evalValList p env ys with
    | none => simp [f₂ hy]
    | some b =>
      obtain ⟨m₂, he₂, hm₂, hi₂, hn₂, hle₂, hv₂, hb₂⟩ := k₂ b hy
      refine ⟨fun hn => by simp at hn, fun vs hvs => ?_⟩
      simp only [Option.map_some, Option.some.injEq] at hvs
      subst hvs
      refine ⟨m₂, he₂, hm₁.trans hm₂ hle₁, hi₂,
        resolves_append _ _ _ _ _ (resolves_stable hi₁.fresh hm₂ hn₁) hn₂, by omega, hv₂.trans hv₁, ?_⟩
      rw [varsList_append]
      intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact hb₁ v hv
      · rw [← hv₁]; exact hb₂ v hv

/-- A shared expression costs nothing: its register already holds its value. -/
theorem spec1_memo {e : Expr} {s : State} {o : Operand} (h : s.memo.lookup e = some o) :
    Spec1 p typed e s o [] s := by
  intro env σ hinv _
  obtain ⟨x, hx, ho⟩ := hinv.memo e o h
  refine ⟨fun hn => by simp [hx] at hn, fun y hy => ?_⟩
  rw [hx, Option.some.injEq] at hy
  subst hy
  exact ⟨σ.mem, rfl, MemEq.refl _ _, hinv, ho, Nat.le_refl _, rfl, hinv.closed e o h⟩

/-- A variable is read from its register. -/
theorem spec1_var {v : Var} {s : State} {o : Operand} (h : s.vars.lookup v = some o) :
    Spec1 p typed (.var v) s o [] s := by
  intro env σ hinv _
  refine ⟨fun hn => by simp [Expr.evalVal] at hn, fun y hy => ?_⟩
  simp only [Expr.evalVal, Option.some.injEq] at hy
  subst hy
  refine ⟨σ.mem, rfl, MemEq.refl _ _, hinv, hinv.vars v o h, Nat.le_refl _, rfl, ?_⟩
  intro w hw
  simp only [Expr.vars, List.mem_singleton] at hw
  subst hw
  rw [h]
  exact Option.some_ne_none _

/-- A constant is an immediate. -/
theorem spec1_const (p : Prims) (typed : List Var) (c : Int) (s : State) :
    Spec1 p typed (.const c) s (.imm c) [] s := by
  intro env σ hinv _
  refine ⟨fun hn => by simp [Expr.evalVal] at hn, fun y hy => ?_⟩
  simp only [Expr.evalVal, Option.some.injEq] at hy
  subst hy
  exact ⟨σ.mem, rfl, MemEq.refl _ _, hinv, rfl, Nat.le_refl _, rfl, by simp [Expr.vars]⟩

/-- `disclose` is transparent. -/
theorem Spec1.disclose {e : Expr} {s s' : State} {o : Operand} {is : List Instr}
    (h : Spec1 p typed e s o is s') : Spec1 p typed (.disclose e) s o is s' := by
  simpa only [Spec1, Expr.evalVal, Expr.vars] using h

/-- One new instruction computing an operation of the operands' values into a
    fresh register, remembered for sharing. -/
theorem spec1_finish {e : Expr} {xs : List Expr} {hint : String} {mk : Ident → Instr}
    {f : List Value → Option Value} {pre : List Instr} {os : List Operand} {s s₂ : State}
    (hsub : Spec p typed xs s os pre s₂)
    (heval : ∀ env, Env.NativesExcept env typed →
      e.evalVal p env = (Expr.evalValList p env xs).bind f)
    (hvars : e.vars = Expr.varsList xs)
    (hstep : ∀ (σ : Zkir.State) (out : Ident) (vs : List Value), resolves σ.mem os = some vs →
      (mk out).step p σ = (f vs).map fun z => { σ with mem := σ.mem.set out z }) :
    Spec1 p typed e s (finish e hint mk pre s₂).1 (finish e hint mk pre s₂).2.1
      (finish e hint mk pre s₂).2.2 := by
  intro env σ hinv hn
  obtain ⟨f₁, k₁⟩ := hsub env σ hinv hn
  simp only [finish]
  rw [heval env hn, exec_append]
  cases hx : Expr.evalValList p env xs with
  | none => simp [f₁ hx]
  | some vs =>
    obtain ⟨m₁, he₁, hm₁, hi₁, hn₁, hle₁, hv₁, hb₁⟩ := k₁ vs hx
    rw [he₁]
    simp only [Option.bind_some, exec_single]
    rw [hstep _ _ vs hn₁]
    cases hf : f vs with
    | none => simp
    | some z =>
      refine ⟨fun hn => by simp at hn, fun y hy => ?_⟩
      simp only [Option.some.injEq] at hy
      subst hy
      have hout := resolve_set m₁ ⟨hint, s₂.next⟩ z
      refine ⟨m₁.set ⟨hint, s₂.next⟩ z, rfl,
        hm₁.trans (MemEq.set (Nat.le_refl _)) hle₁, ?_, hout, by show s.next ≤ s₂.next + 1; omega, hv₁,
        hvars ▸ hb₁⟩
      have hi := hi₁.set (r := ⟨hint, s₂.next⟩) (v := z) (Nat.le_refl _) (Nat.lt_succ_self _)
      refine hi.memo_cons (by rw [heval env hn, hx]; exact hf) hout ?_
      intro v hv
      rw [hv₁]
      exact hb₁ v (hvars ▸ hv)

/-- The persistent hash: one hash, split into both halves, both remembered. -/
theorem spec1_phash {high : Bool} {align : List Zkir.AlignAtom} {xs : List Expr}
    {s s₁ : State} {os : List Operand} {pre : List Instr} (hsub : Spec p typed xs s os pre s₁) :
    Spec1 p typed (.phash high align xs) s
      (.var (if high then ⟨"t", s₁.next + 2⟩ else ⟨"t", s₁.next + 1⟩))
      (pre ++ [.persistentHash ⟨"bytes", s₁.next⟩ align os,
        .bytesIntoNatives [⟨"t", s₁.next + 1⟩, ⟨"t", s₁.next + 2⟩] (.var ⟨"bytes", s₁.next⟩)])
      { s₁ with next := s₁.next + 3, memo :=
          (Expr.phash true align xs, .var ⟨"t", s₁.next + 2⟩) ::
          (Expr.phash false align xs, .var ⟨"t", s₁.next + 1⟩) :: s₁.memo } := by
  intro env σ hinv hn
  obtain ⟨f₁, k₁⟩ := hsub env σ hinv hn
  rw [exec_append]
  cases hx : Expr.evalValList p env xs with
  | none => simp [Expr.evalVal, hx, f₁ hx]
  | some vs =>
    obtain ⟨m₁, he₁, hm₁, hi₁, hn₁, hle₁, hv₁, hb₁⟩ := k₁ vs hx
    have hnat := natives_of_resolves hn₁
    rw [he₁]
    simp only [Option.bind_some]
    cases hfs : asNatives vs with
    | none => simp [Expr.evalVal, hx, hfs, Zkir.exec, Zkir.Instr.step, hnat]
    | some fs =>
    cases hd : p.persistentHash align fs with
    | none =>
      simp [Expr.evalVal, hx, hfs, hd, Zkir.exec, Zkir.Instr.step, hnat]
    | some d =>
      simp [Expr.evalVal, hx, hfs, hd, Zkir.exec, Zkir.Instr.step, hnat, resolve, Zkir.Memory.set]
      rcases hb : Zkir.bytesToNatives d with _ | ⟨lo, _ | ⟨hi, _ | ⟨z, t⟩⟩⟩
      · simp
      · simp
      rotate_left
      · simp
      refine ⟨fun hn => by simp at hn, fun x hx' => ?_⟩
      simp only [Option.some.injEq] at hx'
      subst hx'
      -- The three registers written: the digest, then its two halves.
      let rb : Ident := ⟨"bytes", s₁.next⟩
      let rl : Ident := ⟨"t", s₁.next + 1⟩
      let rh : Ident := ⟨"t", s₁.next + 2⟩
      let m₃ := ((m₁.set rb (.bytes d)).set rl (.native lo)).set rh (.native hi)
      have hl : resolve m₃ (.var rl) = some (.native lo) := by
        simp [resolve, m₃, rl, rh, Zkir.Memory.set]
      have hh : resolve m₃ (.var rh) = some (.native hi) := resolve_set _ _ _
      have heval : ∀ b, (Expr.phash b align xs).evalVal p env =
          some (.native (if b then hi else lo)) := by
        intro b; simp [Expr.evalVal, hx, hfs, hd, hb]
      have hclosed : ∀ b, ∀ v ∈ (Expr.phash b align xs).vars, s₁.vars.lookup v ≠ none := by
        intro b v hv; rw [hv₁]; exact hb₁ v (by simpa [Expr.vars] using hv)
      have hi₃ : Inv p { s₁ with next := s₁.next + 3 } env m₃ :=
        ((hi₁.set (r := rb) (v := .bytes d) (Nat.le_refl _) (Nat.lt_succ_self _)).set
          (r := rl) (v := .native lo) (Nat.le_refl _) (Nat.lt_succ_self _)).set
          (r := rh) (v := .native hi) (Nat.le_refl _) (Nat.lt_succ_self _)
      refine ⟨m₃, rfl, ?_, ?_, ?_, by show s.next ≤ s₁.next + 3; omega, hv₁, ?_⟩
      · exact hm₁.trans ((MemEq.set (Nat.le_refl _)).trans ((MemEq.set (Nat.le_succ _)).trans
          (MemEq.set (Nat.le_succ_of_le (Nat.le_succ _))) (Nat.le_refl _)) (Nat.le_refl _)) hle₁
      · exact (hi₃.memo_cons (heval false) hl (hclosed false)).memo_cons (heval true) hh (hclosed true)
      · cases high <;> assumption
      · intro v hv
        have := hb₁ v (by simpa [Expr.vars] using hv)
        simpa using this

/-- Division by a power of two: one instruction yields quotient and remainder,
    both remembered. -/
theorem spec1_divmod {quot : Bool} {bits : Nat} {a : Expr} {s s₁ : State}
    {a' : Operand} {pre : List Instr} (hsub : Spec1 p typed a s a' pre s₁) :
    Spec1 p typed (.divmod quot bits a) s
      (.var (if quot then ⟨"tmp", s₁.next⟩ else ⟨"tmp", s₁.next + 1⟩))
      (pre ++ [.divModPowerOfTwo [⟨"tmp", s₁.next⟩, ⟨"tmp", s₁.next + 1⟩] a' bits])
      { s₁ with next := s₁.next + 2, memo :=
          (Expr.divmod true bits a, .var ⟨"tmp", s₁.next⟩) ::
          (Expr.divmod false bits a, .var ⟨"tmp", s₁.next + 1⟩) :: s₁.memo } := by
  intro env σ hinv hn
  obtain ⟨f₁, k₁⟩ := hsub env σ hinv hn
  rw [exec_append]
  cases hv : a.evalVal p env with
  | none => simp [Expr.evalVal, hv, f₁ hv]
  | some v =>
    obtain ⟨m₁, he₁, hm₁, hi₁, hr₁, hle₁, hv₁, hb₁⟩ := k₁ v hv
    have hn₁ := native_of_resolve hr₁
    rw [he₁]
    simp only [Option.bind_some]
    cases v with
    | native x =>
      rcases Nat.lt_or_ge 248 bits with hbits | hbits
      · have : ¬ bits ≤ 248 := by omega
        simp [Expr.evalVal, hv, this, Zkir.exec, Zkir.Instr.step, hn₁]
      simp [Expr.evalVal, hv, hbits, Zkir.exec, Zkir.Instr.step, hn₁]
      let rq : Ident := ⟨"tmp", s₁.next⟩
      let rr : Ident := ⟨"tmp", s₁.next + 1⟩
      let vq := Fr.ofNat (x.val / 2 ^ bits)
      let vr := Fr.ofNat (x.val % 2 ^ bits)
      let m₂ := (m₁.set rq (.native vq)).set rr (.native vr)
      have hq : resolve m₂ (.var rq) = some (.native vq) := by
        simp [resolve, m₂, rq, rr, Zkir.Memory.set]
      have hr : resolve m₂ (.var rr) = some (.native vr) := resolve_set _ _ _
      have heval : ∀ b, (Expr.divmod b bits a).evalVal p env =
          some (.native (if b then vq else vr)) := by
        intro b; cases b <;> simp [Expr.evalVal, hv, hbits, vq, vr]
      have hclosed : ∀ b, ∀ v ∈ (Expr.divmod b bits a).vars, s₁.vars.lookup v ≠ none := by
        intro b v hv; rw [hv₁]; exact hb₁ v (by simpa [Expr.vars] using hv)
      have hi₂ : Inv p { s₁ with next := s₁.next + 2 } env m₂ :=
        (hi₁.set (r := rq) (v := .native vq) (Nat.le_refl _) (Nat.lt_succ_self _)).set
          (r := rr) (v := .native vr) (Nat.le_refl _) (Nat.lt_succ_self _)
      refine ⟨?_, ?_, ?_, by omega, hv₁, ?_⟩
      · exact hm₁.trans ((MemEq.set (Nat.le_refl _)).trans (MemEq.set (Nat.le_succ _))
          (Nat.le_refl _)) hle₁
      · exact (hi₂.memo_cons (heval false) hr (hclosed false)).memo_cons (heval true) hq
          (hclosed true)
      · cases quot <;> simpa using (by assumption)
      · intro v hv
        have := hb₁ v (by simpa [Expr.vars] using hv)
        simpa using this
    | _ => simp [Expr.evalVal, hv, Zkir.exec, Zkir.Instr.step, hn₁]

/-! ### Typed operations and native values -/

/-- Evaluating a nonempty list evaluates its head and tail. -/
theorem evalValList_cons_inv {env : Env} {x : Expr} {xs : List Expr} {vs : List Value}
    (h : Expr.evalValList p env (x :: xs) = some vs) :
    ∃ v vs', x.evalVal p env = some v ∧ Expr.evalValList p env xs = some vs' ∧ vs = v :: vs' := by
  cases hx : x.evalVal p env <;> cases hys : Expr.evalValList p env xs <;>
    simp_all [Expr.evalValList]

/-- An expression that is certainly native has a native value, when the
    variables outside `typed` do. -/
theorem isNative_spec {env : Env} (hn : Env.NativesExcept env typed) :
    ∀ (e : Expr) {v : Value}, isNative typed e = true → e.evalVal p env = some v →
      ∃ x, v = .native x
  | .var w, v, h, hv => by
      simp only [Expr.evalVal, Option.some.injEq] at hv
      obtain ⟨x, hx⟩ := hn w (by simpa [isNative] using h)
      exact ⟨x, hv ▸ hx⟩
  | .disclose e, v, h, hv => isNative_spec hn e (by simpa [isNative] using h) (by simpa [Expr.evalVal] using hv)
  | .const _, v, _, hv => by simp only [Expr.evalVal, Option.some.injEq] at hv; exact ⟨_, hv.symm⟩
  | .invalid _, v, _, hv => by simp [Expr.evalVal] at hv
  | .add a b, v, _, hv | .mul a b, v, _, hv | .eq a b, v, _, hv | .lt _ a b, v, _, hv
  | .neg a, v, _, hv | .divmod _ _ a, v, _, hv | .select c a b, v, _, hv
  | .hash xs, v, _, hv | .phash _ _ xs, v, _, hv => by
      simp only [Expr.evalVal, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at hv
      obtain ⟨_, -, hv⟩ := hv
      repeat' first | (obtain ⟨_, -, hv⟩ : ∃ _, _ := hv) | split at hv
      all_goals first
        | exact ⟨_, (Option.some.inj hv).symm⟩
        | (obtain ⟨_, -, hv⟩ := Option.bind_eq_some_iff.1 hv; exact ⟨_, (Option.some.inj hv).symm⟩)
        | simp at hv
  | .zop op args, v, h, hv => by
      simp only [Expr.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨vs, hvs, hv⟩ := hv
      -- The operands that are certainly native have native values.
      have ih : ∀ a ∈ args, isNative typed a = true → ∀ va, a.evalVal p env = some va →
          ∃ x, va = .native x := fun a _ h' va hva => isNative_spec hn a h' hva
      cases op
      case testEq | not | reconstituteField =>
        rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;>
          simp only [ZOp.eval, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
            Option.map_eq_some_iff, reduceCtorEq] at hv
        all_goals repeat' first | (obtain ⟨_, -, hv⟩ : ∃ _, _ := hv) | split at hv
        all_goals first | exact ⟨_, (Option.some.inj hv).symm⟩ | exact ⟨_, hv.symm⟩ | simp at hv
      case loadConstant ty enc =>
        rcases ty with (_ | _ | _ | _ | _ | _) | _ <;> simp [isNative] at h
        rcases vs with _ | ⟨a, vs⟩ <;> simp only [ZOp.eval, reduceCtorEq] at hv
        split at hv
        · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at hv
          obtain ⟨v', -, hv⟩ := hv
          split at hv
          · next hm =>
            rw [← Option.some.inj hv]
            cases v' <;> simp [Value.typeMatches] at hm
            exact ⟨_, rfl⟩
          · cases hv
        · cases hv
      case inv | neg | copy =>
        rcases args with _ | ⟨a, _ | ⟨b, args⟩⟩ <;> simp [isNative] at h
        obtain ⟨va, _, hva, hr₁, rfl⟩ := evalValList_cons_inv hvs
        cases hr₁
        obtain ⟨x, rfl⟩ := ih a (by simp) h va hva
        simp only [ZOp.eval] at hv
        repeat' split at hv
        all_goals first | exact ⟨_, (Option.some.inj hv).symm⟩ | simp at hv
      case add | mul =>
        rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, args⟩⟩⟩ <;> simp [isNative] at h
        obtain ⟨va, _, hva, hr₁, rfl⟩ := evalValList_cons_inv hvs
        obtain ⟨vb, _, hvb, hr₂, rfl⟩ := evalValList_cons_inv hr₁
        cases hr₂
        rcases h with h | h
        · obtain ⟨x, rfl⟩ := ih a (by simp) h va hva
          cases vb <;> simp only [ZOp.eval, reduceCtorEq] at hv
          exact ⟨_, (Option.some.inj hv).symm⟩
        · obtain ⟨y, rfl⟩ := ih b (by simp) h vb hvb
          cases va <;> simp only [ZOp.eval, reduceCtorEq] at hv
          exact ⟨_, (Option.some.inj hv).symm⟩
      case condSelect =>
        rcases args with _ | ⟨c, _ | ⟨a, _ | ⟨b, _ | ⟨d, args⟩⟩⟩⟩ <;> simp [isNative] at h
        obtain ⟨vc, _, -, hr₁, rfl⟩ := evalValList_cons_inv hvs
        obtain ⟨va, _, hva, hr₂, rfl⟩ := evalValList_cons_inv hr₁
        obtain ⟨vb, _, hvb, hr₃, rfl⟩ := evalValList_cons_inv hr₂
        cases hr₃
        simp only [ZOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨_, -, hv⟩ := hv
        rcases h with h | h
        · obtain ⟨x, rfl⟩ := ih a (by simp) h va hva
          cases vb <;> first | exact ⟨_, (Option.some.inj hv).symm⟩ | cases hv
        · obtain ⟨y, rfl⟩ := ih b (by simp) h vb hvb
          cases va <;> first | exact ⟨_, (Option.some.inj hv).symm⟩ | cases hv
      all_goals simp [isNative] at h
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

/-- With one of two expressions certainly native, one of their values is native. -/
theorem native_or {env : Env} (hn : Env.NativesExcept env typed) {a b : Expr} {va vb : Value}
    (h : [a, b].any (isNative typed) = true) (ha : a.evalVal p env = some va)
    (hb : b.evalVal p env = some vb) : (∃ x, va = .native x) ∨ ∃ y, vb = .native y := by
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at h
  exact h.imp (isNative_spec hn a · ha) (isNative_spec hn b · hb)

/-- The boolean fold of `and`, `or` and `xor` gives the same result on operands
    as on their values. Stated for any step function and fold obeying the
    equations of the two semantics, which keep their folds private. -/
theorem boolOp_agree {σ : Zkir.State} {out : Ident} (f : Bool → Bool → Bool)
    {F : Bool → List Operand → Option Bool} {G : Bool → List Value → Option Bool}
    {step : List Operand → Option Zkir.State} {eval : List Value → Option Value}
    (hs0 : step [] = none)
    (hs1 : ∀ o os, step (o :: os) = match resolve σ.mem o with
      | some (.bool b) => (F b os).bind fun r => some { σ with mem := σ.mem.set out (.bool r) }
      | _ => none)
    (hF0 : ∀ i, F i [] = some i)
    (hF1 : ∀ i o os, F i (o :: os) = match resolve σ.mem o with
      | some (.bool b) => F (f i b) os
      | _ => none)
    (he0 : eval [] = none)
    (he1 : ∀ v vs, eval (v :: vs) = match v with
      | .bool b => (G b vs).map .bool
      | _ => none)
    (hG0 : ∀ i, G i [] = some i)
    (hG1 : ∀ i v vs, G i (v :: vs) = match v with
      | .bool b => G (f i b) vs
      | _ => none)
    {os : List Operand} {vs : List Value} (hr : resolves σ.mem os = some vs) :
    step os = (eval vs).map fun z => { σ with mem := σ.mem.set out z } := by
  have key : ∀ (os : List Operand) (vs : List Value) (i : Bool), resolves σ.mem os = some vs →
      F i os = G i vs := by
    intro os
    induction os with
    | nil => intro vs i h; cases h; rw [hF0, hG0]
    | cons o os ih =>
      intro vs i h
      obtain ⟨v, vs', hv, hvs, rfl⟩ := resolves_cons_inv h
      rw [hF1, hG1, hv]
      cases v <;> first | rfl | exact ih _ _ hvs
  cases os with
  | nil => cases hr; rw [hs0, he0]; rfl
  | cons o os =>
    obtain ⟨v, vs', hv, hvs, rfl⟩ := resolves_cons_inv hr
    rw [hs1, he1, hv]
    cases v <;> first | rfl | (simp only []; rw [key os vs' _ hvs]; cases G _ vs' <;> rfl)

/-- `concat` gives the same bytes on operands as on their values (see `boolOp_agree`). -/
theorem concat_agree {σ : Zkir.State} {out : Ident}
    {F : List Operand → Option (List Nat)} {G : List Value → Option (List Nat)}
    {step : List Operand → Option Zkir.State} {eval : List Value → Option Value}
    (hs : ∀ os, step os = if os.isEmpty then none
      else (F os).bind fun bs => (Zkir.bytesWithin bs).bind fun v =>
        some { σ with mem := σ.mem.set out v })
    (hF0 : F [] = some [])
    (hF1 : ∀ o os, F (o :: os) = match resolve σ.mem o with
      | some (.byte b) => (F os).bind fun tail => some ([b] ++ tail)
      | some (.bytes bs) => (F os).bind fun tail => some (bs ++ tail)
      | _ => none)
    (he : ∀ vs, eval vs = if vs.isEmpty then none else (G vs).bind Zkir.bytesWithin)
    (hG0 : G [] = some [])
    (hG1 : ∀ v vs, G (v :: vs) = match v with
      | .byte b => (G vs).map (b :: ·)
      | .bytes bs => (G vs).map (bs ++ ·)
      | _ => none)
    {os : List Operand} {vs : List Value} (hr : resolves σ.mem os = some vs) :
    step os = (eval vs).map fun z => { σ with mem := σ.mem.set out z } := by
  have key : ∀ (os : List Operand) (vs : List Value), resolves σ.mem os = some vs →
      F os = G vs := by
    intro os
    induction os with
    | nil => intro vs h; cases h; rw [hF0, hG0]
    | cons o os ih =>
      intro vs h
      obtain ⟨v, vs', hv, hvs, rfl⟩ := resolves_cons_inv h
      rw [hF1, hG1, hv, ih _ hvs]
      cases v <;> first | rfl | (cases G vs' <;> rfl)
  rw [hs, he, key os vs hr]
  cases os with
  | nil => cases hr; rfl
  | cons o os =>
    obtain ⟨v, vs', -, -, rfl⟩ := resolves_cons_inv hr
    cases G (v :: vs') with
    | none => rfl
    | some bs => simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, Option.bind_some]; cases Zkir.bytesWithin bs <;> rfl

/-- The instruction emitted for a typed operation computes it: run on operands
    holding the argument values, it fails when the operation has no value and
    otherwise writes the value to its output register. -/
theorem zopInstr_step (p : Prims) {op : ZOp} {os : List Operand} {mk : Ident → Instr}
    {σ : Zkir.State} {vs : List Value} (out : Ident) (h : zopInstr op os = some mk)
    (hr : resolves σ.mem os = some vs) :
    (mk out).step p σ = (op.eval p vs).map fun z => { σ with mem := σ.mem.set out z } := by
  have hnat := natives_of_resolves hr
  cases op
  case boolAnd =>
    cases h
    exact boolOp_agree (· && ·) (step := fun os => (Instr.and out os).step p σ)
      (eval := ZOp.boolAnd.eval p) rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) rfl
      (fun v _ => by cases v <;> rfl) (fun _ => rfl) (fun _ v _ => by cases v <;> rfl) hr
  case boolOr =>
    cases h
    exact boolOp_agree (· || ·) (step := fun os => (Instr.or out os).step p σ)
      (eval := ZOp.boolOr.eval p) rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) rfl
      (fun v _ => by cases v <;> rfl) (fun _ => rfl) (fun _ v _ => by cases v <;> rfl) hr
  case boolXor =>
    cases h
    exact boolOp_agree Bool.xor (step := fun os => (Instr.xor out os).step p σ)
      (eval := ZOp.boolXor.eval p) rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) rfl
      (fun v _ => by cases v <;> rfl) (fun _ => rfl) (fun _ v _ => by cases v <;> rfl) hr
  case concat =>
    cases h
    exact concat_agree (step := fun os => (Instr.concat out os).step p σ)
      (eval := ZOp.concat.eval p) (fun _ => rfl) rfl (fun _ _ => rfl) (fun _ => rfl) rfl
      (fun v _ => by cases v <;> rfl) hr
  case byteHash kind align =>
    cases kind <;> cases h <;>
      simp only [Zkir.Instr.step, ZOp.eval, hnat, Option.bind_eq_bind, Option.pure_def] <;>
      cases asNatives vs <;> simp only [Option.bind_none, Option.bind_some, Option.map_none] <;>
      rename_i xs
    · cases p.persistentHash align xs <;> rfl
    · cases p.keccak256 align xs <;> rfl
    · cases p.sha512 align xs <;> rfl
  case bytesFromNatives len =>
    cases h
    simp only [Zkir.Instr.step, ZOp.eval, hnat, Option.bind_eq_bind, Option.pure_def]
    cases asNatives vs <;> simp only [Option.bind_none, Option.bind_some, Option.map_none]
    rename_i xs
    cases Zkir.bytesOfNatives len xs <;> rfl
  case hashToCurve =>
    cases h
    simp only [Zkir.Instr.step, ZOp.eval, hnat, Option.bind_eq_bind, Option.pure_def]
    cases asNatives vs <;> rfl
  case loadConstant ty enc =>
    rcases os with _ | ⟨a, os⟩ <;> cases h
    cases hr
    simp only [Zkir.Instr.step, ZOp.eval, Option.bind_eq_bind, Option.pure_def]
    split
    · cases Zkir.decodeVal p ty (enc.map Fr.ofInt) with
      | none => rfl
      | some v => simp only [Option.bind_some]; split <;> rfl
    · rfl
  case condSelect =>
    rcases os with _ | ⟨c, _ | ⟨a, _ | ⟨b, _ | ⟨d, os⟩⟩⟩⟩ <;> cases h
    obtain ⟨vc, _, hc, hr₁, rfl⟩ := resolves_cons_inv hr
    obtain ⟨va, _, ha, hr₂, rfl⟩ := resolves_cons_inv hr₁
    obtain ⟨vb, _, hb, hr₃, rfl⟩ := resolves_cons_inv hr₂
    cases hr₃
    simp only [Zkir.Instr.step, ZOp.eval, bool_of_resolve hc, ha, hb, Option.bind_eq_bind,
      Option.pure_def, Option.bind_some]
    cases vc.asNative.bind asBool with
    | none => rfl
    | some c => simp only [Option.bind_some]; cases Zkir.selectVal c va vb <;> rfl
  case testEq | bytes32FromLowHigh =>
    rcases os with _ | ⟨a, _ | ⟨b, _ | ⟨c, os⟩⟩⟩ <;> cases h
    obtain ⟨va, _, ha, hr₁, rfl⟩ := resolves_cons_inv hr
    obtain ⟨vb, _, hb, hr₂, rfl⟩ := resolves_cons_inv hr₁
    cases hr₂
    simp only [Zkir.Instr.step, ZOp.eval, ha, hb, Option.bind_eq_bind, Option.pure_def,
      Option.bind_some]
    first | (cases Zkir.testEqVal va vb <;> rfl) | (cases Zkir.bytes32OfLowHigh p va vb <;> rfl)
  case reconstituteField bits =>
    rcases os with _ | ⟨a, _ | ⟨b, _ | ⟨c, os⟩⟩⟩ <;> cases h
    obtain ⟨va, _, ha, hr₁, rfl⟩ := resolves_cons_inv hr
    obtain ⟨vb, _, hb, hr₂, rfl⟩ := resolves_cons_inv hr₁
    cases hr₂
    simp only [Zkir.Instr.step, ZOp.eval, native_of_resolve ha, native_of_resolve hb,
      Option.bind_eq_bind, Option.pure_def]
    cases va.asNative <;> cases vb.asNative <;> try rfl
    rename_i d m
    simp only [Option.bind_some]
    cases Zkir.reconstitute bits d m <;> rfl
  case add | mul | ecMul | fromCoords =>
    rcases os with _ | ⟨a, _ | ⟨b, _ | ⟨c, os⟩⟩⟩ <;> cases h
    obtain ⟨va, _, ha, hr₁, rfl⟩ := resolves_cons_inv hr
    obtain ⟨vb, _, hb, hr₂, rfl⟩ := resolves_cons_inv hr₁
    cases hr₂
    cases va <;> cases vb <;>
      simp [Zkir.Instr.step, ZOp.eval, native_of_resolve ha, native_of_resolve hb, ha, hb] <;>
      (try simp only [Option.bind, Option.map, Function.comp]) <;> (repeat' split) <;>
      first | rfl | simp_all
  case fromBytes ty | fromBytes32 ty =>
    rcases os with _ | ⟨a, _ | ⟨b, os⟩⟩ <;> cases h
    obtain ⟨va, _, ha, hr₁, rfl⟩ := resolves_cons_inv hr
    cases hr₁
    cases ty <;> cases va <;> simp [Zkir.Instr.step, ZOp.eval, ha] <;>
      (try simp only [Option.bind, Option.map, Function.comp]) <;> (repeat' split) <;>
      first | rfl | simp_all
  all_goals
    rcases os with _ | ⟨a, _ | ⟨b, os⟩⟩ <;> cases h
    obtain ⟨va, _, ha, hr₁, rfl⟩ := resolves_cons_inv hr
    cases hr₁
    cases va <;>
      simp [Zkir.Instr.step, ZOp.eval, native_of_resolve ha, bool_of_resolve ha, ha] <;>
      (try simp only [Option.bind, Option.map, Function.comp]) <;> (repeat' split) <;>
      first | rfl | simp_all

/-- `checked` mentions the variables of the expression. -/
theorem checked_vars (es : List Expr) (e : Expr) : (checked typed es e).vars = e.vars := by
  unfold checked
  split <;> simp [Expr.vars, Expr.varsList]

/-- The typed product with 1 is the expression's native value, if it has one. -/
theorem evalVal_mulOne (env : Env) (e : Expr) :
    (Expr.zop .mul [e, .const 1]).evalVal p env = (e.eval p env).map .native := by
  simp only [Expr.evalVal, Expr.evalValList, Expr.eval, Option.bind_eq_bind, Option.pure_def]
  cases e.evalVal p env with
  | none => rfl
  | some v => cases v <;> simp [ZOp.eval, Fr.ofInt_one, Fr.mul_one]

/-- An expression checked on its own account has the expression's native value, if it has one. -/
theorem checked_evalVal {env : Env} (hn : Env.NativesExcept env typed) (e : Expr) :
    (checked typed [e] e).evalVal p env = (e.eval p env).map .native := by
  unfold checked
  split
  · next h =>
    cases hv : e.evalVal p env with
    | none => simp [Expr.eval, hv]
    | some v =>
      obtain ⟨x, rfl⟩ := isNative_spec hn e (by simpa using h) hv
      simp [Expr.eval, hv]
  · exact evalVal_mulOne env e

/-- A checked expression without a value: the expression has no native value. -/
theorem checked_none {env : Env} {es : List Expr} {e : Expr}
    (h : (checked typed es e).evalVal p env = none) : e.eval p env = none := by
  unfold checked at h
  split at h
  · simp [Expr.eval, h]
  · rw [evalVal_mulOne] at h
    cases he : e.eval p env <;> simp_all

/-- A checked expression with a value: it is the expression's value. -/
theorem checked_some {env : Env} {es : List Expr} {e : Expr} {v : Value}
    (h : (checked typed es e).evalVal p env = some v) : e.evalVal p env = some v := by
  unfold checked at h
  split at h
  · exact h
  · rw [evalVal_mulOne, Expr.eval] at h
    cases he : e.evalVal p env with
    | none => simp [he] at h
    | some w => cases w <;> simp_all

/-- An expression checked next to another has a value: one of the two values is native. -/
theorem checked_bin {env : Env} (hn : Env.NativesExcept env typed) {a b : Expr} {va vb : Value}
    (ha : (checked typed [a, b] a).evalVal p env = some va) (hb : b.evalVal p env = some vb) :
    (∃ x, va = .native x) ∨ ∃ y, vb = .native y := by
  unfold checked at ha
  split at ha
  · next h => exact native_or hn h ha hb
  · rw [evalVal_mulOne] at ha
    cases he : a.eval p env <;> simp [he] at ha
    exact Or.inl ⟨_, ha.symm⟩

/-- A list starting with a checked expression evaluates its elements in order. -/
theorem evalValList_checked (env : Env) (es : List Expr) (a : Expr) (rest : List Expr) :
    Expr.evalValList p env (checked typed es a :: rest) =
      ((checked typed es a).evalVal p env).bind fun va =>
        (Expr.evalValList p env rest).map (va :: ·) := by
  simp only [Expr.evalValList, Option.bind_eq_bind, Option.pure_def]
  cases (checked typed es a).evalVal p env with
  | none => rfl
  | some va => cases Expr.evalValList p env rest <;> rfl

/-- Native addition, multiplication and equality are the typed operations on a
    checked first operand. -/
theorem evalVal_bin {env : Env} (hn : Env.NativesExcept env typed) (a b : Expr) :
    (Expr.add a b).evalVal p env =
      (Expr.evalValList p env [checked typed [a, b] a, b]).bind (ZOp.add.eval p) ∧
    (Expr.mul a b).evalVal p env =
      (Expr.evalValList p env [checked typed [a, b] a, b]).bind (ZOp.mul.eval p) ∧
    (Expr.eq a b).evalVal p env =
      (Expr.evalValList p env [checked typed [a, b] a, b]).bind (ZOp.testEq.eval p) := by
  rw [evalValList_checked, evalValList_single]
  simp only [Expr.evalVal, Option.bind_eq_bind, Option.pure_def]
  cases ha : (checked typed [a, b] a).evalVal p env with
  | none =>
    have hx := checked_none ha
    simp only [Expr.eval, Option.bind_eq_none_iff] at hx
    cases hva : a.evalVal p env with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some va =>
      have := hx va hva
      cases va <;> simp at this <;> cases b.evalVal p env <;> exact ⟨rfl, rfl, rfl⟩
  | some va =>
    rw [checked_some ha]
    cases hb : b.evalVal p env with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some vb =>
      rcases checked_bin hn ha hb with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · cases vb <;> exact ⟨rfl, rfl, rfl⟩
      · cases va <;> exact ⟨rfl, rfl, rfl⟩

/-- A native conditional is the typed one on a checked first branch. -/
theorem evalVal_select {env : Env} (hn : Env.NativesExcept env typed) (c a b : Expr) :
    (Expr.select c a b).evalVal p env =
      (Expr.evalValList p env [c, checked typed [a, b] a, b]).bind (ZOp.condSelect.eval p) := by
  simp only [Expr.evalVal, Expr.evalValList.eq_2 p env c, evalValList_checked, evalValList_single,
    Option.bind_eq_bind, Option.pure_def]
  cases hc : c.evalVal p env with
  | none => rfl
  | some vc =>
    cases ha : (checked typed [a, b] a).evalVal p env with
    | none =>
      have hx := checked_none ha
      simp only [Expr.eval, Option.bind_eq_none_iff] at hx
      cases hva : a.evalVal p env with
      | none => rfl
      | some va =>
        have := hx va hva
        cases va <;> simp at this <;> cases b.evalVal p env <;> first | rfl | (cases vc <;> rfl)
    | some va =>
      rw [checked_some ha]
      cases hb : b.evalVal p env with
      | none => rfl
      | some vb =>
        rcases checked_bin hn ha hb with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · cases vb <;> cases vc <;> simp [ZOp.eval] <;> (cases asBool _ <;> rfl)
        · cases va <;> cases vc <;> simp [ZOp.eval] <;> (cases asBool _ <;> rfl)

/-- Native negation is the typed one on a checked operand. -/
theorem evalVal_neg {env : Env} (hn : Env.NativesExcept env typed) (a : Expr) :
    (Expr.neg a).evalVal p env =
      (Expr.evalValList p env [checked typed [a] a]).bind (ZOp.neg.eval p) := by
  rw [evalValList_single, checked_evalVal hn]
  simp only [Expr.evalVal, Expr.eval, Option.bind_eq_bind, Option.pure_def]
  cases a.evalVal p env with
  | none => rfl
  | some va => cases va <;> rfl

/-- Compiling an expression and coercing its operand succeeded: the
    expression compiled, and the result is the coercion of what it gave. -/
theorem coerced_ok {es : List Expr} {hint : String} {e : Expr} {r : Res Operand} {o : Operand}
    {is : List Instr} {s' : State} (h : coerced typed es hint e r = .ok (o, is, s')) :
    ∃ o₀ is₀ s₀, r = .ok (o₀, is₀, s₀) ∧ coerce typed es hint e o₀ is₀ s₀ = (o, is, s') := by
  cases r with
  | error m => cases h
  | ok x =>
    obtain ⟨o₀, is₀, s₀⟩ := x
    exact ⟨o₀, is₀, s₀, rfl, by simpa [coerced] using h⟩

/-- The coerced code of an expression computes the checked expression. -/
theorem coerce_spec {es : List Expr} {hint : String} {e : Expr} {s s₀ s' : State}
    {o₀ o : Operand} {is₀ is : List Instr} (hsub : Spec1 p typed e s o₀ is₀ s₀)
    (h : coerce typed es hint e o₀ is₀ s₀ = (o, is, s')) :
    Spec1 p typed (checked typed es e) s o is s' := by
  unfold coerce at h
  unfold checked
  split at h
  · next hc =>
    simp only [hc, ↓reduceIte]
    cases h
    exact hsub
  · next hc =>
    simp only [hc, ↓reduceIte]
    have := spec1_finish (e := .zop .mul [e, .const 1]) (hint := hint)
      (mk := fun x => Instr.mul x o₀ (.imm 1)) (f := ZOp.mul.eval p)
      (hsub.spec.append (spec1_const p typed 1 s₀).spec) (fun env _ => rfl)
      (by simp [Expr.vars, Expr.varsList])
      (fun σ out vs hr => zopInstr_step p (op := .mul) (mk := fun x => Instr.mul x o₀ (.imm 1))
        out rfl hr)
    rw [List.append_nil, h] at this
    exact this

/-! ### The expression lemma -/

mutual
/-- The code emitted for an expression computes its value (`Spec1`). -/
theorem expr_spec (p : Prims) (typed : List Var) : ∀ (e : Expr) (hint : String) (s : State)
    (o : Operand) (is : List Instr) (s' : State),
    expr typed hint e s = .ok (o, is, s') → Spec1 p typed e s o is s'
  | .var v, _, s, o, is, s', h => by
      simp only [expr] at h
      split at h
      · next o' hv => cases h; exact spec1_var hv
      · cases h
  | .const c, _, s, o, is, s', h => by
      simp only [expr] at h; cases h; exact spec1_const p typed c s
  | .invalid _, _, _, _, _, _, h => by simp only [expr] at h; cases h
  | .disclose e, hint, s, o, is, s', h => by
      simp only [expr] at h; exact (expr_spec p typed e hint s o is s' h).disclose
  | .add a b, hint, s, o, is, s', h | .mul a b, hint, s, o, is, s', h
  | .eq a b, hint, s, o, is, s', h => by
      simp only [expr] at h
      split at h
      · next o' hm => cases h; exact spec1_memo hm
      split at h
      · cases h
      next a' is1 s1 hca =>
      split at h
      · cases h
      next b' is2 s2 hb =>
      simp only [Except.ok.injEq] at h
      obtain ⟨a₀, is₀, s₀, ha, hco⟩ := coerced_ok hca
      have hsub := (coerce_spec (expr_spec p typed a "t" s a₀ is₀ s₀ ha) hco).spec.append
        (expr_spec p typed b "t" s1 b' is2 s2 hb).spec
      first
      | (have := spec1_finish (e := .add a b) (hint := hint) (mk := fun x => Instr.add x a' b')
          (f := ZOp.add.eval p) hsub (fun env hn => (evalVal_bin hn a b).1)
          (by simp [Expr.vars, Expr.varsList, checked_vars]) (fun σ out vs hr => zopInstr_step p (op := .add) (mk := fun x => Instr.add x a' b') out rfl hr)
         rw [h] at this; exact this)
      | (have := spec1_finish (e := .mul a b) (hint := hint) (mk := fun x => Instr.mul x a' b')
          (f := ZOp.mul.eval p) hsub (fun env hn => (evalVal_bin hn a b).2.1)
          (by simp [Expr.vars, Expr.varsList, checked_vars]) (fun σ out vs hr => zopInstr_step p (op := .mul) (mk := fun x => Instr.mul x a' b') out rfl hr)
         rw [h] at this; exact this)
      | (have := spec1_finish (e := .eq a b) (hint := hint) (mk := fun x => Instr.testEq x a' b')
          (f := ZOp.testEq.eval p) hsub (fun env hn => (evalVal_bin hn a b).2.2)
          (by simp [Expr.vars, Expr.varsList, checked_vars]) (fun σ out vs hr => zopInstr_step p (op := .testEq) (mk := fun x => Instr.testEq x a' b') out rfl hr)
         rw [h] at this; exact this)
  | .lt bits a b, hint, s, o, is, s', h => by
      simp only [expr] at h
      split at h
      · next o' hm => cases h; exact spec1_memo hm
      split at h
      · cases h
      next a' is1 s1 ha =>
      split at h
      · cases h
      next b' is2 s2 hb =>
      simp only [Except.ok.injEq] at h
      have := spec1_finish (e := .lt bits a b) (hint := hint) (xs := [a, b]) (os := [a', b'])
        (mk := fun x => Instr.lessThan x a' b' bits)
        (f := fun vs => match vs with
          | [.native x, .native y] =>
              if Zkir.fitsBits x bits && Zkir.fitsBits y bits then
                some (.native (Fr.ofBool (x.val < y.val)))
              else none
          | _ => none)
        ((expr_spec p typed a "t" s a' is1 s1 ha).spec.append
          (expr_spec p typed b "t" s1 b' is2 s2 hb).spec)
        (fun env _ => by
          simp only [Expr.evalVal, Expr.evalValList, Option.bind_eq_bind, Option.pure_def]
          cases a.evalVal p env <;> cases b.evalVal p env <;> try rfl
          rename_i va vb
          cases va <;> cases vb <;> rfl)
        (by simp [Expr.vars, Expr.varsList])
        (fun σ out vs hr => by
          obtain ⟨va, _, hva, hr₁, rfl⟩ := resolves_cons_inv hr
          obtain ⟨vb, _, hvb, hr₂, rfl⟩ := resolves_cons_inv hr₁
          cases hr₂
          cases va <;> cases vb <;>
            simp [Zkir.Instr.step, native_of_resolve hva, native_of_resolve hvb] <;>
            split <;> simp_all)
      rw [h] at this; exact this
  | .neg a, hint, s, o, is, s', h => by
      simp only [expr] at h
      split at h
      · next o' hm => cases h; exact spec1_memo hm
      split at h
      · cases h
      next a' is1 s1 hca =>
      simp only [Except.ok.injEq] at h
      obtain ⟨a₀, is₀, s₀, ha, hco⟩ := coerced_ok hca
      have := spec1_finish (e := .neg a) (hint := hint) (mk := fun x => Instr.neg x a')
        (f := ZOp.neg.eval p) (coerce_spec (expr_spec p typed a "t" s a₀ is₀ s₀ ha) hco).spec
        (fun env hn => evalVal_neg hn a) (by simp [Expr.vars, Expr.varsList, checked_vars])
        (fun σ out vs hr => zopInstr_step p (op := .neg) (mk := fun x => Instr.neg x a') out rfl hr)
      rw [h] at this; exact this
  | .select c a b, hint, s, o, is, s', h => by
      simp only [expr] at h
      split at h
      · next o' hm => cases h; exact spec1_memo hm
      split at h
      · cases h
      next c' is0 s0 hc =>
      split at h
      · cases h
      next a' is1 s1 hca =>
      split at h
      · cases h
      next b' is2 s2 hb =>
      simp only [Except.ok.injEq] at h
      obtain ⟨a₀, is₀, s₀', ha, hco⟩ := coerced_ok hca
      have := spec1_finish (e := .select c a b) (hint := hint)
        (mk := fun x => Instr.condSelect x c' a' b') (f := ZOp.condSelect.eval p)
        (((expr_spec p typed c "t" s c' is0 s0 hc).spec.append
          (coerce_spec (expr_spec p typed a "t" s0 a₀ is₀ s₀' ha) hco).spec).append
          (expr_spec p typed b "t" s1 b' is2 s2 hb).spec)
        (fun env hn => evalVal_select hn c a b) (by simp [Expr.vars, Expr.varsList, checked_vars])
        (fun σ out vs hr => zopInstr_step p (op := .condSelect)
          (mk := fun x => Instr.condSelect x c' a' b') out rfl hr)
      rw [h] at this; exact this
  | .hash xs, hint, s, o, is, s', h => by
      simp only [expr] at h
      split at h
      · next o' hm => cases h; exact spec1_memo hm
      split at h
      · cases h
      next xs' is1 s1 hxs =>
      simp only [Except.ok.injEq] at h
      have := spec1_finish (e := .hash xs) (hint := hint) (xs := xs) (os := xs')
        (mk := fun x => Instr.transientHash x xs')
        (f := fun vs => (asNatives vs).map fun fs => .native (p.transientHash fs))
        (exprs_spec p typed xs s xs' is1 s1 hxs)
        (fun env _ => by
          simp only [Expr.evalVal, Option.bind_eq_bind, Option.pure_def]
          cases Expr.evalValList p env xs with
          | none => rfl
          | some vs => simp only [Option.bind_some]; cases asNatives vs <;> rfl)
        (by simp [Expr.vars])
        (fun σ out vs hr => by
          simp only [Zkir.Instr.step, natives_of_resolves hr]; cases asNatives vs <;> rfl)
      rw [h] at this; exact this
  | .phash high align xs, hint, s, o, is, s', h => by
      simp only [expr] at h
      split at h
      · next o' hm => cases h; exact spec1_memo hm
      split at h
      · cases h
      next xs' is1 s1 hxs =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact spec1_phash (exprs_spec p typed xs s xs' is1 s1 hxs)
  | .divmod quot bits a, hint, s, o, is, s', h => by
      simp only [expr] at h
      split at h
      · next o' hm => cases h; exact spec1_memo hm
      split at h
      · cases h
      next a' is1 s1 ha =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact spec1_divmod (expr_spec p typed a "t" s a' is1 s1 ha)
  | .zop op args, hint, s, o, is, s', h => by
      simp only [expr] at h
      split at h
      · next o' hm => cases h; exact spec1_memo hm
      split at h
      · cases h
      next os is1 s1 hargs =>
      split at h
      · next mk hmk =>
        simp only [Except.ok.injEq] at h
        have := spec1_finish (e := .zop op args) (hint := hint) (mk := mk) (f := op.eval p)
          (exprs_spec p typed args s os is1 s1 hargs) (fun env _ => rfl) (by simp [Expr.vars])
          (fun σ out vs hr => zopInstr_step p out hmk hr)
        rw [h] at this; exact this
      · cases h

/-- The code emitted for a list of expressions computes their values (`Spec`). -/
theorem exprs_spec (p : Prims) (typed : List Var) : ∀ (xs : List Expr) (s : State)
    (os : List Operand) (is : List Instr) (s' : State),
    exprs typed xs s = .ok (os, is, s') → Spec p typed xs s os is s'
  | [], s, os, is, s', h => by simp only [exprs] at h; cases h; exact Spec.nil p typed s
  | x :: xs, s, os, is, s', h => by
      simp only [exprs] at h
      split at h
      · cases h
      next x' is1 s1 hx =>
      split at h
      · cases h
      next xs' is2 s2 hxs =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact (expr_spec p typed x "t" s x' is1 s1 hx).spec.append
        (exprs_spec p typed xs s1 xs' is2 s2 hxs)
end

/-- The code for expressions read as field elements computes them, checked (`Spec`). -/
theorem nativeExprs_spec (p : Prims) (typed : List Var) : ∀ (xs : List Expr) (s : State)
    (os : List Operand) (is : List Instr) (s' : State), nativeExprs typed xs s = .ok (os, is, s') →
    Spec p typed (xs.map fun x => checked typed [x] x) s os is s'
  | [], s, os, is, s', h => by simp only [nativeExprs] at h; cases h; exact Spec.nil p typed s
  | x :: xs, s, os, is, s', h => by
      simp only [nativeExprs] at h
      split at h
      · cases h
      next x' is1 s1 hcx =>
      split at h
      · cases h
      next xs' is2 s2 hxs =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨x₀, is₀, s₀, hx, hco⟩ := coerced_ok hcx
      exact (coerce_spec (expr_spec p typed x "t" s x₀ is₀ s₀ hx) hco).spec.append
        (nativeExprs_spec p typed xs s1 xs' is2 s2 hxs)

/-- Checked expressions evaluate to the native values of the expressions. -/
theorem evalValList_checkedAll {env : Env} (hn : Env.NativesExcept env typed) :
    ∀ xs : List Expr, Expr.evalValList p env (xs.map fun x => checked typed [x] x) =
      (Expr.evalList p env xs).map (·.map .native)
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, Expr.evalValList, Expr.evalList, checked_evalVal hn,
        evalValList_checkedAll hn xs, Option.bind_eq_bind, Option.pure_def]
      cases x.eval p env with
      | none => rfl
      | some y => cases Expr.evalList p env xs <;> rfl

/-- Native values read back as the field elements they hold. -/
theorem asNatives_map_native : ∀ fs : List Fr, asNatives (fs.map .native) = some fs
  | [] => rfl
  | f :: fs => by simp [asNatives, asNatives_map_native fs]

/-- The coerced code for an expression the IR reads as a field element: both
    sides fail, or the code runs and the result operand holds that element. -/
theorem coerced_cases {e : Expr} {hint hint' : String} {s s' : State} {o : Operand}
    {is : List Instr} (h : coerced typed [e] hint e (expr typed hint' e s) = .ok (o, is, s'))
    {env : Env} {σ : Zkir.State} (hinv : Inv p s env σ.mem) (hn : Env.NativesExcept env typed) :
    (e.eval p env = none ∧ exec p is σ = none) ∨
    ∃ m' x, e.eval p env = some x ∧ exec p is σ = some { σ with mem := m' } ∧
      MemEq s.next σ.mem m' ∧ Inv p s' env m' ∧ resolve m' o = some (.native x) := by
  obtain ⟨o₀, is₀, s₀, he, hco⟩ := coerced_ok h
  obtain ⟨f, k⟩ := coerce_spec (expr_spec p typed e hint' s o₀ is₀ s₀ he) hco env σ hinv hn
  rw [checked_evalVal hn] at f k
  cases hx : e.eval p env with
  | none => exact Or.inl ⟨rfl, f (by simp [hx])⟩
  | some x =>
    obtain ⟨m', he', hm, hi, ho, -⟩ := k (.native x) (by simp [hx])
    exact Or.inr ⟨m', x, rfl, he', hm, hi, ho⟩

/-! ## Range checks -/

/-- An immediate reads as its field element. -/
theorem resolve_imm (m : Memory) (c : Int) : resolve m (.imm c) = some (.native (Fr.ofInt c)) := rfl

/-- The instructions checking a range fail exactly when the value is out of
    range, and otherwise change only fresh registers. -/
theorem constrain_spec {o : Operand} {r : Range} {s s' : State} {cs : List Instr}
    {env : Env} {σ : Zkir.State} {x : Fr} (h : constrain o r s = (cs, s'))
    (hinv : Inv p s env σ.mem) (ho : native σ.mem o = some x) :
    (r.holds x = false → exec p cs σ = none) ∧
    (r.holds x = true → ∃ m', exec p cs σ = some { σ with mem := m' } ∧ MemEq s.next σ.mem m' ∧
      Inv p s' env m' ∧ s.next ≤ s'.next) := by
  have hr := resolve_of_native ho
  cases r with
  | zero =>
    simp only [constrain, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun hf => ?_, fun ht => ⟨σ.mem, ?_, MemEq.refl _ _, hinv, Nat.le_refl _⟩⟩
    · simp only [Range.holds, decide_eq_false_iff_not] at hf
      simp [exec_single, Zkir.Instr.step, hr, resolve_imm, Fr.ofInt_zero, hf]
    · simp only [Range.holds, decide_eq_true_eq] at ht
      simp [exec_single, Zkir.Instr.step, hr, resolve_imm, Fr.ofInt_zero, ht]
  | bool =>
    simp only [constrain, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun hf => ?_, fun ht => ⟨σ.mem, ?_, MemEq.refl _ _, hinv, Nat.le_refl _⟩⟩
    · simp only [Range.holds, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hf
      simp [exec_single, Zkir.Instr.step, bool_of_native ho, asBool, hf.1, hf.2]
    · simp only [Range.holds, Bool.or_eq_true, decide_eq_true_eq] at ht
      rcases ht with h0 | h1
      · simp [exec_single, Zkir.Instr.step, bool_of_native ho, asBool, h0]
      · simp [exec_single, Zkir.Instr.step, bool_of_native ho, asBool, h1, Fr.zero_ne_one.symm]
  | bits n =>
    simp only [constrain, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun hf => ?_, fun ht => ⟨σ.mem, ?_, MemEq.refl _ _, hinv, Nat.le_refl _⟩⟩
    · simp only [Range.holds] at hf
      simp [exec_single, Zkir.Instr.step, ho, hf]
    · simp only [Range.holds] at ht
      simp [exec_single, Zkir.Instr.step, ho, ht]
  | below bound width =>
    simp only [constrain, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hb : native σ.mem (.imm (bound : Int)) = some (Fr.ofInt bound) := rfl
    have ht : ∀ v, native (σ.mem.set ⟨"tmp", s.next⟩ (.native v)) (.var ⟨"tmp", s.next⟩) = some v := by
      intro v; rw [native_var]; simp [Zkir.Memory.set]
    have htb : ∀ v, Zkir.bool (σ.mem.set ⟨"tmp", s.next⟩ (.native v)) (.var ⟨"tmp", s.next⟩) =
        asBool v := fun v => bool_of_native (ht v)
    have hfresh : MemEq s.next σ.mem (σ.mem.set ⟨"tmp", s.next⟩ (.native
        (Fr.ofBool (decide (x.val < (Fr.ofInt bound).val))))) := MemEq.set (Nat.le_refl _)
    refine ⟨fun hf => ?_, fun ht' => ⟨_, ?_, hfresh,
      hinv.set (r := ⟨"tmp", s.next⟩) (Nat.le_refl _) (Nat.lt_succ_self _), Nat.le_succ _⟩⟩
    · simp only [Range.holds, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hf
      simp only [Zkir.exec, Zkir.Instr.step, ho, hb, htb, asBool_ofBool]
      rcases hf with hf | hf <;> simp [hf] <;> intro _ _ <;> rw [htb, asBool_ofBool] <;> simp_all
    · simp only [Range.holds, Bool.and_eq_true, decide_eq_true_eq] at ht'
      simp [Zkir.exec, Zkir.Instr.step, ho, hb, htb, asBool_ofBool, ht']

/-- The instructions checking a range fail on a typed value. -/
theorem constrain_fail {o : Operand} {r : Range} {s : State} {σ : Zkir.State} {v : Value}
    (ho : resolve σ.mem o = some v) (hv : v.asNative = none) :
    exec p (constrain o r s).1 σ = none := by
  have hn : native σ.mem o = none := by rw [native_of_resolve ho, hv]
  cases r with
  | zero => cases v <;> simp_all [constrain, Zkir.exec, Zkir.Instr.step, resolve_imm]
  | bool => simp [constrain, Zkir.exec, Zkir.Instr.step, Zkir.bool, hn]
  | bits n => simp [constrain, Zkir.exec, Zkir.Instr.step, hn]
  | below b w => simp [constrain, Zkir.exec, Zkir.Instr.step, hn]

/-! ## Reading the transcripts -/

/-- The input instruction reading the private (`true`) or public (`false`) transcript. -/
def inputInstr : Bool → IrType → Ident → Option Operand → Instr
  | true, ty, o, g => .privateInput ty o g
  | false, ty, o, g => .publicInput ty o g

/-- The transcript an input instruction reads. -/
def getS : Bool → Zkir.State → List Fr
  | true, σ => σ.priv
  | false, σ => σ.pub

/-- A state with a new memory and a new remainder of that transcript. -/
def putS : Bool → Zkir.State → Memory → List Fr → Zkir.State
  | true, σ, m, l => { σ with mem := m, priv := l }
  | false, σ, m, l => { σ with mem := m, pub := l }

@[simp] theorem getS_putS (b : Bool) (σ : Zkir.State) (m : Memory) (l : List Fr) :
    getS b (putS b σ m l) = l := by cases b <;> rfl

@[simp] theorem putS_putS (b : Bool) (σ : Zkir.State) (m m' : Memory) (l l' : List Fr) :
    putS b (putS b σ m l) m' l' = putS b σ m' l' := by cases b <;> rfl

@[simp] theorem putS_mem (b : Bool) (σ : Zkir.State) (m : Memory) (l : List Fr) :
    (putS b σ m l).mem = m := by cases b <;> rfl

@[simp] theorem putS_with_mem (b : Bool) (σ : Zkir.State) (m m' : Memory) (l : List Fr) :
    { putS b σ m l with mem := m' } = putS b σ m' l := by cases b <;> rfl

/-- An input instruction: check the guard, read one value (or a default), store it. -/
theorem step_input (p : Prims) (b : Bool) (ty : IrType) (σ : Zkir.State) (out : Ident)
    (g : Option Operand) :
    (inputInstr b ty out g).step p σ = (evalGuard σ.mem g).bind fun active =>
      (readVal p ty active (getS b σ)).map fun r => putS b σ (σ.mem.set out r.1) r.2 := by
  have hnat : ∀ (active : Bool) (l : List Fr), readVal p (.wire .native) active l =
      (readOne active l).map fun r => (.native r.1, r.2) := by
    intro active l
    simp only [readVal, Option.bind_eq_bind, Option.pure_def]
    cases readOne active l <;> rfl
  cases b <;> rcases ty with (_ | _ | _ | _ | _ | _) | _ <;>
    simp only [inputInstr, Zkir.Instr.step, getS, putS, hnat, Option.bind_eq_bind,
      Option.pure_def] <;>
    cases evalGuard σ.mem g <;> try rfl
  all_goals
    simp only [Option.bind_some, Option.map_map]
    exact bind_some_eq_map _ fun _ => rfl

/-- Binding a variable succeeds only when it is unbound, and records its register. -/
theorem bindVar_ok {v : Var} {o : Operand} {s s' : State} (h : bindVar v o s = .ok s') :
    s.vars.lookup v = none ∧ s' = { s with vars := (v, o) :: s.vars } := by
  simp only [bindVar] at h
  split at h
  · cases h
  · next hn =>
    cases h
    refine ⟨?_, rfl⟩
    cases hl : s.vars.lookup v
    · rfl
    · simp [hl] at hn

/-- Whether a value passes an optional range check: only a native value can. -/
def rangeOk (v : Value) : Option Range → Bool
  | some r =>
      match v with
      | .native x => r.holds x
      | _ => false
  | none => true

/-- The optional range check after a read, as `reads` emits it. -/
def rangeCheck (o : Operand) (s : State) : Option Range → List Instr × State
  | some r => constrain o r s
  | none => ([], s)

/-- `reads`, one step, with the range check named. -/
theorem reads_cons (mk : IrType → Ident → Instr) (v : Var) (ty : IrType) (range : Option Range)
    (rest : List (Var × IrType × Option Range)) (s : State) :
    reads mk ((v, ty, range) :: rest) s =
      match bindVar v (.var ⟨"t", s.next⟩) { s with next := s.next + 1 } with
      | .error m => .error m
      | .ok s₁ =>
        match reads mk rest (rangeCheck (.var ⟨"t", s.next⟩) s₁ range).2 with
        | .error m => .error m
        | .ok ((), is, s₃) =>
            .ok ((), mk ty ⟨"t", s.next⟩ :: (rangeCheck (.var ⟨"t", s.next⟩) s₁ range).1 ++ is, s₃) := by
  simp only [reads]
  cases range <;> rfl

/-- The optional range check after a read, on both sides. -/
theorem optConstrain_spec {range : Option Range} {o : Operand} {s s' : State}
    {cs : List Instr} {env : Env} {σ : Zkir.State} {x : Value}
    (h : rangeCheck o s range = (cs, s'))
    (hinv : Inv p s env σ.mem) (ho : resolve σ.mem o = some x) :
    (rangeOk x range = false → exec p cs σ = none) ∧
    (rangeOk x range = true → ∃ m', exec p cs σ = some { σ with mem := m' } ∧
      MemEq s.next σ.mem m' ∧ Inv p s' env m' ∧ s.next ≤ s'.next) := by
  cases range with
  | some r =>
    cases x with
    | native y => exact constrain_spec h hinv (by rw [native_of_resolve ho]; rfl)
    | _ =>
      refine ⟨fun _ => ?_, fun ht => by simp [rangeOk] at ht⟩
      have := constrain_fail (p := p) (r := r) (s := s) ho rfl
      simp only [rangeCheck] at h
      rw [h] at this
      exact this
  | none =>
    simp only [rangeCheck, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun hf => by simp [rangeOk] at hf, fun _ => ⟨σ.mem, rfl, MemEq.refl _ _, hinv, Nat.le_refl _⟩⟩

/-- `IR.readAllTyped`, one step, with the range check as `rangeOk`. -/
theorem readAllTyped_cons (p : Prims) (active : Bool) (env : Env) (v : Var) (ty : IrType)
    (range : Option Range) (rest : List (Var × IrType × Option Range)) (l : List Fr) :
    readAllTyped p active env ((v, ty, range) :: rest) l =
      (readVal p ty active l).bind fun r =>
        if rangeOk r.1 range then readAllTyped p active (env.setVal v r.1) rest r.2 else none := by
  simp only [readAllTyped]
  cases readVal p ty active l with
  | none => rfl
  | some r =>
    obtain ⟨val, l'⟩ := r
    cases range with
    | none => simp [rangeOk]
    | some rg => cases val <;> simp [rangeOk] <;> split <;> simp_all

/-- The reads of a witness call: one input instruction per variable, each
    followed by its range check, against `IR.readAllTyped`. The guard must read
    the same in every memory that keeps the registers written so far. -/
theorem reads_spec (p : Prims) (b : Bool) (g : Option Operand) (active : Bool) :
    ∀ (outs : List (Var × IrType × Option Range)) (s s' : State) (is : List Instr) (env : Env)
      (m : Memory) (l : List Fr) (σ : Zkir.State),
    reads (fun ty o => inputInstr b ty o g) outs s = .ok ((), is, s') → Inv p s env m →
    (∀ m', MemEq s.next m m' → evalGuard m' g = some active) →
    (readAllTyped p active env outs l = none → exec p is (putS b σ m l) = none) ∧
    ∀ env' l', readAllTyped p active env outs l = some (env', l') →
      ∃ m', exec p is (putS b σ m l) = some (putS b σ m' l') ∧ MemEq s.next m m' ∧
        Inv p s' env' m' ∧ s.next ≤ s'.next
  | [], s, s', is, env, m, l, σ, h, hinv, _ => by
      simp only [reads, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      refine ⟨fun hn => by simp [readAllTyped] at hn, fun env' l' he => ?_⟩
      simp only [readAllTyped, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨m, rfl, MemEq.refl _ _, hinv, Nat.le_refl _⟩
  | (v, ty, range) :: rest, s, s', is, env, m, l, σ, h, hinv, hg => by
      rw [reads_cons] at h
      split at h
      · cases h
      next s₁ hbind =>
      generalize hc : rangeCheck (.var ⟨"t", s.next⟩) s₁ range = c at h
      obtain ⟨cs, s₂⟩ := c
      obtain ⟨hfree, rfl⟩ := bindVar_ok hbind
      split at h
      · cases h
      next is' s₃ hrest =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      rw [readAllTyped_cons, List.cons_append]
      simp only [Zkir.exec, step_input, putS_mem, hg m (MemEq.refl _ _), Option.bind_some, getS_putS]
      cases hr : readVal p ty active l with
      | none => simp
      | some r =>
      obtain ⟨x, l₁⟩ := r
      simp only [Option.map_some, Option.bind_some, putS_putS]
      have ho := resolve_set m ⟨"t", s.next⟩ x
      have hi₁ := (hinv.set (r := ⟨"t", s.next⟩) (v := x) (Nat.le_refl _)
        (Nat.lt_succ_self _)).bind (v := v) hfree ho
      obtain ⟨cf, ck⟩ := optConstrain_spec (σ := putS b σ (m.set ⟨"t", s.next⟩ x) l₁) hc
        (by simpa using hi₁) (by simpa using ho)
      dsimp only at hrest
      simp only [Bind.bind, Option.bind_some, exec_append]
      cases hok : rangeOk x range
      · simp [cf hok]
      obtain ⟨m₂, he₂, hm₂, hi₂, hle₂⟩ := ck hok
      simp only [ite_true, he₂, putS_with_mem, Option.bind_some]
      have hm₂' : MemEq s.next m m₂ :=
        (MemEq.set (r := ⟨"t", s.next⟩) (v := x) (Nat.le_refl _)).trans
          (n' := s.next + 1) (by simpa using hm₂) (Nat.le_succ _)
      have hle₂' : s.next ≤ s₂.next := Nat.le_of_succ_le hle₂
      obtain ⟨rf, rk⟩ := reads_spec p b g active rest s₂ s₃ is' (env.setVal v x) m₂ l₁ σ hrest hi₂
        (fun m' hm => hg m' (hm₂'.trans hm hle₂'))
      refine ⟨rf, fun env' l' he => ?_⟩
      obtain ⟨m₃, he₃, hm₃, hi₃, hle₃⟩ := rk env' l' he
      exact ⟨m₃, he₃, hm₂'.trans hm₃ hle₂', hi₃, Nat.le_trans hle₂' hle₃⟩

/-- With something to read and a guard that is not a boolean, the reads fail. -/
theorem reads_fail (p : Prims) (b : Bool) (g : Option Operand)
    {outs : List (Var × IrType × Option Range)} {s s' : State} {is : List Instr} {σ : Zkir.State}
    (h : reads (fun ty o => inputInstr b ty o g) outs s = .ok ((), is, s')) (hne : outs ≠ [])
    (hg : evalGuard σ.mem g = none) : exec p is σ = none := by
  cases outs with
  | nil => exact absurd rfl hne
  | cons out rest =>
    obtain ⟨v, ty, range⟩ := out
    rw [reads_cons] at h
    split at h
    · cases h
    split at h
    · cases h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    simp [exec_append, Zkir.exec, step_input, hg]

/-- A guard operand, printed as "no guard" when it is literally 1, reads as the
    guard's value does when that is native, under `asBool`. -/
theorem evalGuard_optGuard {m : Memory} {g : Operand} {v : Value} (h : resolve m g = some v) :
    evalGuard m (optGuard g) = v.asNative.bind asBool := by
  cases g with
  | var r => exact bool_of_resolve h
  | imm c =>
    by_cases hc : c = 1
    · subst hc
      cases h
      simp [optGuard, evalGuard, asBool, Fr.ofInt_one, Fr.zero_ne_one.symm]
    · have : optGuard (.imm c) = some (.imm c) := by
        unfold optGuard; split
        · next heq => cases heq; exact absurd rfl hc
        · rfl
      rw [this]
      exact bool_of_resolve h

/-! ## Unpacking into fresh registers -/

/-- Folding with the same step gives the same result. -/
theorem foldl_pointwise {α β : Type} {f g : α → β → α} (h : ∀ a b, f a b = g a b) :
    ∀ (l : List β) (a : α), l.foldl f a = l.foldl g a
  | [], _ => rfl
  | b :: l, a => by simp only [List.foldl_cons, h]; exact foldl_pointwise h l _

/-- Storing field elements as native values, one per key. -/
theorem foldl_zip_native {α β : Type} (set : α → β → Value → α) :
    ∀ (ks : List β) (fs : List Fr) (a : α),
      (ks.zip (fs.map Value.native)).foldl (fun a q => set a q.1 q.2) a =
        (ks.zip fs).foldl (fun a q => set a q.1 (.native q.2)) a
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | k :: ks, f :: fs, a => foldl_zip_native set ks fs (set a k (.native f))

/-- `bindFresh` yields one register per variable. -/
theorem bindFresh_length : ∀ (vs : List Var) (s s' : State) (ids : List Ident),
    bindFresh vs s = .ok (ids, s') → ids.length = vs.length
  | [], s, s', ids, h => by
      simp only [bindFresh, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      rfl
  | v :: vs, s, s', ids, h => by
      simp only [bindFresh] at h
      split at h
      · cases h
      split at h
      · cases h
      next ids' s₂ hrest =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      simp [bindFresh_length vs _ _ _ hrest]

/-- Writing one value per fresh register binds the variables to those values. -/
theorem bindFresh_spec : ∀ (vs : List Var) (s s' : State) (ids : List Ident) (env : Env)
    (m : Memory) (xs : List Value), bindFresh vs s = .ok (ids, s') → Inv p s env m →
    vs.length = xs.length →
    s.next ≤ s'.next ∧ MemEq s.next m ((ids.zip xs).foldl (fun m q => m.set q.1 q.2) m) ∧
      Inv p s' ((vs.zip xs).foldl (fun e q => e.setVal q.1 q.2) env)
        ((ids.zip xs).foldl (fun m q => m.set q.1 q.2) m)
  | [], s, s', ids, env, m, xs, h, hinv, _ => by
      simp only [bindFresh, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Nat.le_refl _, MemEq.refl _ _, hinv⟩
  | v :: vs, s, s', ids, env, m, xs, h, hinv, hl => by
      simp only [bindFresh] at h
      split at h
      · cases h
      next s₁ hb =>
      split at h
      · cases h
      next ids' s₂ hrest =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hfree, rfl⟩ := bindVar_ok hb
      cases xs with
      | nil => simp at hl
      | cons x xs =>
        have hi := (hinv.set (r := ⟨"t", s.next⟩) (v := x) (Nat.le_refl _)
          (Nat.lt_succ_self _)).bind (v := v) hfree (resolve_set _ _ _)
        obtain ⟨h1, h2, h3⟩ := bindFresh_spec vs _ s₂ ids' _ _ xs hrest hi (by simpa using hl)
        exact ⟨Nat.le_of_succ_le h1, (MemEq.set (Nat.le_refl _)).trans h2 (Nat.le_succ _), h3⟩

/-- The instruction emitted for an unpacking computes it: run on an operand
    holding the value, it fails when the unpacking has no value or yields
    another number of values than there are registers, and otherwise writes
    the values to the registers. -/
theorem unpackInstr_step {op : UnpackOp} {o : Operand} {ids : List Ident} {i : Instr}
    {σ : Zkir.State} {v : Value} (h : unpackInstr op o ids = some i)
    (ho : resolve σ.mem o = some v) :
    i.step p σ = (op.eval p v).bind fun vs =>
      if ids.length = vs.length then
        some { σ with mem := (ids.zip vs).foldl (fun m q => m.set q.1 q.2) σ.mem }
      else none := by
  have hfold : ∀ fs : List Fr, (ids.zip (fs.map Value.native)).foldl (fun m q => m.set q.1 q.2) σ.mem =
      (ids.zip fs).foldl (fun m (o, x) => m.set o (.native x)) σ.mem := fun fs =>
    (foldl_zip_native Zkir.Memory.set ids fs σ.mem).trans (foldl_pointwise (fun _ ⟨_, _⟩ => rfl) _ _)
  cases op
  case encode =>
    cases h
    simp only [Zkir.Instr.step, UnpackOp.eval, ho, Option.bind_eq_bind, Option.pure_def,
      Option.bind_some]
    cases encodeVal p v with
    | none => rfl
    | some fs => simp only [Option.bind_some, Option.map_some, List.length_map, hfold]
  case bytesIntoNatives =>
    cases h
    cases v <;> simp only [Zkir.Instr.step, UnpackOp.eval, ho, Option.bind_some, Option.bind_none]
    rename_i bs
    simp only [List.length_map, hfold]
    split
    · next lo hi x y hns => rw [hns]; rfl
    · rfl
  case bytes32IntoLowHigh =>
    rcases ids with _ | ⟨lo, _ | ⟨hi, _ | ⟨z, ids⟩⟩⟩ <;> cases h
    cases v <;> simp only [Zkir.Instr.step, UnpackOp.eval, ho, Option.bind_some, Option.bind_none]
    split
    · split <;> first | rfl | (split <;> simp_all)
    · rfl
  case intoCoords =>
    rcases ids with _ | ⟨x, _ | ⟨y, _ | ⟨z, ids⟩⟩⟩ <;> cases h
    simp only [Zkir.Instr.step, UnpackOp.eval, ho, Option.bind_eq_bind, Option.pure_def,
      Option.bind_some]
    cases p.intoCoords v <;> rfl

/-- Unpacking a value into fresh registers, one per output variable, against
    `UnpackOp.eval` and the binding of the outputs. -/
theorem unpack_spec {op : UnpackOp} {o : Operand} {outs : List Var} {s s' : State}
    {is : List Instr} {env : Env} {σ : Zkir.State} {v : Value}
    (h : unpack op o outs s = .ok ((), is, s')) (hinv : Inv p s env σ.mem)
    (ho : resolve σ.mem o = some v) :
    (op.eval p v = none → exec p is σ = none) ∧
    ∀ vs, op.eval p v = some vs →
      (outs.length ≠ vs.length → exec p is σ = none) ∧
      (outs.length = vs.length → ∃ m', exec p is σ = some { σ with mem := m' } ∧
        MemEq s.next σ.mem m' ∧
        Inv p s' ((outs.zip vs).foldl (fun e q => e.setVal q.1 q.2) env) m' ∧ s.next ≤ s'.next) := by
  unfold unpack at h
  split at h
  · cases h
  next ids s₁ hb =>
  split at h
  · next i hi =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    have hlen := bindFresh_length outs s s₁ ids hb
    rw [exec_single, unpackInstr_step hi ho, hlen]
    refine ⟨fun hn => by rw [hn]; rfl, fun vs hvs => ?_⟩
    rw [hvs]
    simp only [Option.bind_some]
    refine ⟨fun hne => by simp [hne], fun heq => ?_⟩
    obtain ⟨hle, hm, hi'⟩ := bindFresh_spec outs s s₁ ids env σ.mem vs hb hinv heq
    exact ⟨_, by simp [heq], hm, hi', hle⟩
  · cases h

/-! ## Typed ledger reads -/

/-- `IR.readLedgerTyped`, one step, with the bindings of the encoded variables as a fold over values. -/
theorem readLedgerTyped_cons (p : Prims) (active : Bool) (env : Env) (v : Var) (ty : IrType)
    (encVars : List Var) (rest : List (Var × IrType × List Var)) (l : List Fr) :
    readLedgerTyped p active env ((v, ty, encVars) :: rest) l =
      (readVal p ty active l).bind fun r =>
        if (ty == .native && encVars == [v]) = true then
          readLedgerTyped p active (env.setVal v r.1) rest r.2
        else (UnpackOp.encode.eval p r.1).bind fun vs =>
          if encVars.length = vs.length then
            readLedgerTyped p active
              ((encVars.zip vs).foldl (fun e q => e.setVal q.1 q.2) (env.setVal v r.1)) rest r.2
          else none := by
  simp only [readLedgerTyped, Option.bind_eq_bind]
  cases readVal p ty active l with
  | none => rfl
  | some r =>
    obtain ⟨val, l'⟩ := r
    simp only [Option.bind_some, UnpackOp.eval]
    split
    · rfl
    · cases encodeVal p val with
      | none => rfl
      | some fs =>
        simp only [Option.bind_some, Option.map_some, List.length_map,
          foldl_zip_native Env.setVal]
        split <;> first | rfl | congr 1

/-- The reads of a typed ledger statement: one `public_input` per read, each
    followed by the `encode` into its encoded variables where there is one,
    against `IR.readLedgerTyped`. The guard must read the same in every memory
    that keeps the registers written so far. -/
theorem ledgerReads_spec (p : Prims) (g : Option Operand) (active : Bool) :
    ∀ (rds : List (Var × IrType × List Var)) (s s' : State) (is : List Instr) (env : Env)
      (m : Memory) (l : List Fr) (σ : Zkir.State),
    ledgerReads g rds s = .ok ((), is, s') → Inv p s env m →
    (∀ m', MemEq s.next m m' → evalGuard m' g = some active) →
    (readLedgerTyped p active env rds l = none → exec p is (putS false σ m l) = none) ∧
    ∀ env' l', readLedgerTyped p active env rds l = some (env', l') →
      ∃ m', exec p is (putS false σ m l) = some (putS false σ m' l') ∧ MemEq s.next m m' ∧
        Inv p s' env' m' ∧ s.next ≤ s'.next
  | [], s, s', is, env, m, l, σ, h, hinv, _ => by
      simp only [ledgerReads, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      refine ⟨fun hn => by simp [readLedgerTyped] at hn, fun env' l' he => ?_⟩
      simp only [readLedgerTyped, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨m, rfl, MemEq.refl _ _, hinv, Nat.le_refl _⟩
  | (v, ty, encVars) :: rest, s, s', is, env, m, l, σ, h, hinv, hg => by
      simp only [ledgerReads] at h
      split at h
      · cases h
      next s₁ hbind =>
      obtain ⟨hfree, rfl⟩ := bindVar_ok hbind
      split at h
      · cases h
      next es s₂ henc =>
      split at h
      · cases h
      next is' s₃ hrest =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      rw [readLedgerTyped_cons, List.cons_append]
      have hin : Instr.publicInput ty ⟨"t", s.next⟩ g = inputInstr false ty ⟨"t", s.next⟩ g := rfl
      simp only [Zkir.exec, hin, step_input, putS_mem, hg m (MemEq.refl _ _), Option.bind_some,
        getS_putS]
      cases hr : readVal p ty active l with
      | none => simp
      | some r =>
      obtain ⟨x, l₁⟩ := r
      simp only [Option.map_some, Option.bind_some, putS_putS, Bind.bind, exec_append]
      have ho := resolve_set m ⟨"t", s.next⟩ x
      have hi₁ := (hinv.set (r := ⟨"t", s.next⟩) (v := x) (Nat.le_refl _)
        (Nat.lt_succ_self _)).bind (v := v) hfree ho
      have hm₁ : MemEq s.next m (m.set ⟨"t", s.next⟩ x) := MemEq.set (Nat.le_refl _)
      -- What is left once the value's encoding is bound, in an environment `env₂`.
      have hcont : ∀ (env₂ : Env) (m₂ : Memory), MemEq (s.next + 1) (m.set ⟨"t", s.next⟩ x) m₂ →
          Inv p s₂ env₂ m₂ → s.next + 1 ≤ s₂.next →
          (readLedgerTyped p active env₂ rest l₁ = none →
            exec p is' (putS false σ m₂ l₁) = none) ∧
          ∀ env' l', readLedgerTyped p active env₂ rest l₁ = some (env', l') →
            ∃ m', exec p is' (putS false σ m₂ l₁) = some (putS false σ m' l') ∧
              MemEq s.next m m' ∧ Inv p s₃ env' m' ∧ s.next ≤ s₃.next := by
        intro env₂ m₂ hm₂ hi₂ hle₂
        have hm₂' : MemEq s.next m m₂ := hm₁.trans hm₂ (Nat.le_succ _)
        have hle₂' : s.next ≤ s₂.next := Nat.le_of_succ_le hle₂
        obtain ⟨rf, rk⟩ := ledgerReads_spec p g active rest s₂ s₃ is' env₂ m₂ l₁ σ hrest hi₂
          (fun m' hm => hg m' (hm₂'.trans hm hle₂'))
        refine ⟨rf, fun env' l' he => ?_⟩
        obtain ⟨m₃, he₃, hm₃, hi₃, hle₃⟩ := rk env' l' he
        exact ⟨m₃, he₃, hm₂'.trans hm₃ hle₂', hi₃, Nat.le_trans hle₂' hle₃⟩
      split at henc
      · next hc =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at henc
        obtain ⟨-, rfl, rfl⟩ := henc
        simp only [hc, ite_true, Zkir.exec, Option.bind_some]
        exact hcont _ _ (MemEq.refl _ _) hi₁ (Nat.le_refl _)
      · next hc =>
        simp only [hc, Bool.false_eq_true, ite_false]
        obtain ⟨uf, uk⟩ := unpack_spec (σ := putS false σ (m.set ⟨"t", s.next⟩ x) l₁) henc
          (by simpa using hi₁) (by simpa using ho)
        cases hvs : UnpackOp.encode.eval p x with
        | none => simp [uf hvs]
        | some vs =>
          obtain ⟨une, ueq⟩ := uk vs hvs
          simp only [Option.bind_some]
          by_cases hlen : encVars.length = vs.length
          · obtain ⟨m₂, he₂, hm₂, hi₂, hle₂⟩ := ueq hlen
            simp only [hlen, ite_true, he₂, putS_with_mem, Option.bind_some]
            exact hcont _ _ (by simpa using hm₂) hi₂ hle₂
          · simp [hlen, une hlen]

/-- With something to read and a guard that is not a boolean, the ledger reads fail. -/
theorem ledgerReads_fail (p : Prims) (g : Option Operand) {rds : List (Var × IrType × List Var)}
    {s s' : State} {is : List Instr} {σ : Zkir.State}
    (h : ledgerReads g rds s = .ok ((), is, s')) (hne : rds ≠ [])
    (hg : evalGuard σ.mem g = none) : exec p is σ = none := by
  cases rds with
  | nil => exact absurd rfl hne
  | cons rd rest =>
    obtain ⟨v, ty, encVars⟩ := rd
    simp only [ledgerReads] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    have hin : ∀ o, Instr.publicInput ty o g = inputInstr false ty o g := fun _ => rfl
    simp [Zkir.exec, hin, step_input, hg]

/-! ## Ledger operands and public inputs -/

/-- Values of lists of expressions, all or nothing. -/
def evalLists (p : Prims) (env : Env) : List (List Expr) → Option (List (List Fr))
  | [] => some []
  | xs :: rest => do
      let v ← Expr.evalList p env xs
      let r ← evalLists p env rest
      pure (v :: r)

/-- Values of lists of native operands, all or nothing. -/
def nativesL (m : Memory) : List (List Operand) → Option (List (List Fr))
  | [] => some []
  | os :: rest => do
      let v ← natives m os
      let r ← nativesL m rest
      pure (v :: r)

/-- `native_stable` for lists of operand lists. -/
theorem nativesL_stable {n : Nat} {m m' : Memory} (hf : Fresh n m) (he : MemEq n m m') :
    ∀ {oss : List (List Operand)} {vss : List (List Fr)}, nativesL m oss = some vss →
      nativesL m' oss = some vss
  | [], _, h => h
  | os :: rest, vss, h => by
      cases hx : natives m os <;> cases hys : nativesL m rest <;> simp_all [nativesL]
      rename_i x ys
      subst h
      simp [natives_stable hf he hx, nativesL_stable hf he hys]

/-- The code for the operands of a ledger statement's instructions computes them. -/
theorem operands_spec (p : Prims) (typed : List Var) :
    ∀ (xss : List (List Expr)) (s s' : State) (oss : List (List Operand)) (is : List Instr)
      (env : Env) (σ : Zkir.State), operands typed xss s = .ok (oss, is, s') → Inv p s env σ.mem →
    Env.NativesExcept env typed →
    (evalLists p env xss = none → exec p is σ = none) ∧
    ∀ vss, evalLists p env xss = some vss →
      ∃ m', exec p is σ = some { σ with mem := m' } ∧ MemEq s.next σ.mem m' ∧ Inv p s' env m' ∧
        nativesL m' oss = some vss ∧ s.next ≤ s'.next
  | [], s, s', oss, is, env, σ, h, hinv, _ => by
      simp only [operands, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨fun hn => by simp [evalLists] at hn, fun vss hv => ?_⟩
      simp only [evalLists, Option.some.injEq] at hv
      subst hv
      exact ⟨σ.mem, rfl, MemEq.refl _ _, hinv, rfl, Nat.le_refl _⟩
  | xs :: rest, s, s', oss, is, env, σ, h, hinv, hnat => by
      simp only [operands] at h
      split at h
      · cases h
      next os is₁ s₁ hxs =>
      split at h
      · cases h
      next oss' is₂ s₂ hrest =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨f₁, k₁⟩ := nativeExprs_spec p typed xs s os is₁ s₁ hxs env σ hinv hnat
      rw [evalValList_checkedAll hnat] at f₁ k₁
      rw [exec_append]
      simp only [evalLists]
      cases hx : Expr.evalList p env xs with
      | none => simp [f₁ (by simp [hx])]
      | some v =>
      obtain ⟨m₁, he₁, hm₁, hi₁, hr₁, hle₁, -, -⟩ := k₁ (v.map .native) (by simp [hx])
      have hn₁ : natives m₁ os = some v := by
        rw [natives_of_resolves hr₁, asNatives_map_native]
      obtain ⟨f₂, k₂⟩ := operands_spec p typed rest s₁ s₂ oss' is₂ env { σ with mem := m₁ } hrest
        hi₁ hnat
      simp only [he₁, Option.bind_some]
      cases hr : evalLists p env rest with
      | none => simp [f₂ hr]
      | some r =>
      obtain ⟨m₂, he₂, hm₂, hi₂, hn₂, hle₂⟩ := k₂ r hr
      refine ⟨fun hn => by simp at hn, fun vss hv => ?_⟩
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hv
      subst hv
      refine ⟨m₂, he₂, hm₁.trans hm₂ hle₁, hi₂, ?_, Nat.le_trans hle₁ hle₂⟩
      simp [nativesL, natives_stable hi₁.fresh hm₂ hn₁, hn₂]

/-- The group of public inputs one `impact` declares. -/
def group (active : Bool) (vs : List Fr) : Zkir.Group :=
  { active, vals := if active then vs else vs.map fun _ => 0 }

/-- Zeros, one per operand, are zeros, one per value. -/
theorem map_zero_of_natives {m : Memory} {os : List Operand} {vs : List Fr}
    (h : natives m os = some vs) : os.map (fun _ => (0 : Fr)) = vs.map fun _ => 0 := by
  have hl := natives_length h
  clear h
  induction os generalizing vs with
  | nil => cases vs with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons o os ih => cases vs with
    | nil => simp at hl
    | cons v vs => simp only [List.map_cons, ih (by simpa using hl)]

/-- The `impact` instructions declare one group per ledger instruction. -/
theorem exec_impacts (p : Prims) (g : Operand) (active : Bool) :
    ∀ (oss : List (List Operand)) (vss : List (List Fr)) (σ : Zkir.State),
    Zkir.bool σ.mem g = some active → nativesL σ.mem oss = some vss →
    exec p (oss.map (Instr.impact g)) σ =
      some { σ with groups := σ.groups ++ vss.map (group active) }
  | [], vss, σ, _, h => by
      simp only [nativesL, Option.some.injEq] at h
      subst h
      simp [Zkir.exec]
  | os :: rest, vss, σ, hg, h => by
      cases hx : natives σ.mem os <;> cases hys : nativesL σ.mem rest <;> simp_all [nativesL]
      rename_i vs r
      subst h
      have ih := exec_impacts p g active rest r
        { σ with groups := σ.groups ++ [group active vs] } hg hys
      have hstep : (Instr.impact g os).step p σ =
          some { σ with groups := σ.groups ++ [group active vs] } := by
        cases active <;> simp [Zkir.Instr.step, hg, hx, group, map_zero_of_natives hx]
      simp only [Zkir.exec, hstep, Bind.bind, Option.bind_some, ih]
      simp

/-- The groups a ledger statement declares, through `evalLists`. -/
theorem ledgerGroups_eq (p : Prims) (env : Env) (active : Bool) :
    ∀ ops : List (Impact.Op Expr), ledgerGroups p env active ops =
      (evalLists p env (ops.map fun op => op.encode Expr.const)).map fun vss => vss.map (group active)
  | [] => rfl
  | op :: ops => by
      simp only [ledgerGroups, List.map_cons, evalLists, ledgerGroups_eq p env active ops]
      cases Expr.evalList p env (op.encode Expr.const) <;>
        cases evalLists p env (ops.map fun op => op.encode Expr.const) <;> rfl

/-! ## Statements -/

/-- An IR run state and a ZKIR state related through an emitter state: the
    invariant, the same transcripts left and the same groups, and no outputs yet. -/
structure Rel (p : Prims) (s : State) (ρ : RunState) (σ : Zkir.State) : Prop where
  inv : Inv p s ρ.env σ.mem
  priv : σ.priv = ρ.priv
  pub : σ.pub = ρ.pub
  groups : σ.groups = ρ.groups
  outputs : σ.outputs = []

/-- Both runs fail, or both succeed in related states. -/
def Sim (p : Prims) (s : State) : Option RunState → Option Zkir.State → Prop
  | none, none => True
  | some ρ, some σ => Rel p s ρ σ
  | _, _ => False

/-- The code for an expression the IR reads as a field element: both sides
    fail, or the code runs and the result operand, read as a field element, is
    what the IR reads (nothing, when the value is typed). -/
theorem expr_cases {e : Expr} {hint : String} {s s' : State} {o : Operand} {is : List Instr}
    (h : expr typed hint e s = .ok (o, is, s')) {env : Env} {σ : Zkir.State}
    (hinv : Inv p s env σ.mem) (hn : Env.NativesExcept env typed) :
    (e.eval p env = none ∧ exec p is σ = none) ∨
    ∃ m' v, exec p is σ = some { σ with mem := m' } ∧ MemEq s.next σ.mem m' ∧ Inv p s' env m' ∧
      e.evalVal p env = some v ∧ resolve m' o = some v ∧ e.eval p env = v.asNative ∧
      native m' o = v.asNative := by
  obtain ⟨f, k⟩ := expr_spec p typed e hint s o is s' h env σ hinv hn
  cases hv : e.evalVal p env with
  | none => exact Or.inl ⟨by simp [Expr.eval, hv], f hv⟩
  | some v =>
    obtain ⟨m', he', hm, hi, ho, -⟩ := k v hv
    exact Or.inr ⟨m', v, he', hm, hi, rfl, ho, by simp [Expr.eval, hv], native_of_resolve ho⟩

/-- `bind`: the expression's register becomes the variable's. -/
theorem stmt_bind {v : Var} {hint : String} {e : Expr} {s s' : State} {is : List Instr}
    {ρ : RunState} {σ : Zkir.State} (h : stmt typed (.bind v hint e) s = .ok ((), is, s'))
    (hr : Rel p s ρ σ) (hn : Env.NativesExcept ρ.env typed) :
    Sim p s' ((Stmt.bind v hint e).exec p ρ) (exec p is σ) := by
  simp only [stmt] at h
  split at h
  · cases h
  next o is₁ s₁ hce =>
  split at h
  · cases h
  next s₂ hb =>
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  obtain ⟨hfree, rfl⟩ := bindVar_ok hb
  rcases coerced_cases hce hr.inv hn with ⟨hx, hz⟩ | ⟨m', x, hx, he', -, hi, ho⟩
  · have e₁ : (Stmt.bind v hint e).exec p ρ = none := by simp [Stmt.exec, hx]
    rw [e₁, hz]; trivial
  · have e₁ : (Stmt.bind v hint e).exec p ρ = some { ρ with env := ρ.env.set v x } := by
      simp [Stmt.exec, hx]
    rw [e₁, he']
    exact ⟨hi.bind hfree ho, hr.priv, hr.pub, hr.groups, hr.outputs⟩

/-- `constrain_eq o 1` means what `assert o` means: both pass exactly when `o`
    holds the native 1. -/
theorem step_assertOne (p : Prims) (σ : Zkir.State) (bit : Bool) (o : Operand) :
    Zkir.Instr.step p σ (assertOne bit o) = Zkir.Instr.step p σ (.assert o) := by
  cases bit
  · simp only [assertOne, Bool.false_eq_true, ite_false, Zkir.Instr.step, Zkir.bool, Zkir.native,
      Option.bind_eq_bind]
    have h1 : Zkir.resolve σ.mem (.imm 1) = some (.native 1) := by simp [Zkir.resolve, Fr.ofInt_one]
    rw [h1]
    cases Zkir.resolve σ.mem o with
    | none => rfl
    | some v =>
      cases v with
      | native x =>
        by_cases h0 : x = 0
        · subst h0; simp [show (0 : Fr) ≠ 1 by decide]
        · by_cases h1 : x = 1
          · subst h1; simp [show (1 : Fr) ≠ 0 by decide]
          · simp [h0, h1]
      | _ => simp
  · rfl

/-- `assert`: one instruction requiring the condition's register to be 1. -/
theorem stmt_assert {cond : Expr} {msg : String} {s s' : State} {is : List Instr}
    {ρ : RunState} {σ : Zkir.State} (h : stmt typed (.assert cond msg) s = .ok ((), is, s'))
    (hr : Rel p s ρ σ) (hn : Env.NativesExcept ρ.env typed) :
    Sim p s' ((Stmt.assert cond msg).exec p ρ) (exec p is σ) := by
  simp only [stmt] at h
  split at h
  · cases h
  next o is₁ s₁ he =>
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  rw [exec_append]
  rcases expr_cases he hr.inv hn with ⟨hx, hz⟩ | ⟨m', val, he', -, hi, -, -, hx, ho⟩
  · have e₁ : (Stmt.assert cond msg).exec p ρ = none := by simp [Stmt.exec, hx]
    rw [e₁, hz]; trivial
  rw [he', Option.bind_some, exec_single, step_assertOne]
  cases hxv : val.asNative with
  | none =>
    rw [hxv] at hx ho
    have e₁ : (Stmt.assert cond msg).exec p ρ = none := by simp [Stmt.exec, hx]
    rw [e₁]
    simp [Zkir.Instr.step, Zkir.bool, ho, Sim]
  | some x =>
    rw [hxv] at hx ho
    simp only [Zkir.Instr.step, bool_of_native ho]
    cases hb : asBool x with
    | none =>
      have e₁ : (Stmt.assert cond msg).exec p ρ = none := by simp [Stmt.exec, hx, hb]
      rw [e₁]; trivial
    | some c =>
      cases c
      · have e₁ : (Stmt.assert cond msg).exec p ρ = none := by simp [Stmt.exec, hx, hb]
        rw [e₁]; trivial
      · have e₁ : (Stmt.assert cond msg).exec p ρ = some ρ := by simp [Stmt.exec, hx, hb]
        rw [e₁]
        exact ⟨hi, hr.priv, hr.pub, hr.groups, hr.outputs⟩

theorem zeroShift_spec {e : Expr} {r : Range} {a : Expr} {k : Int} (h : zeroShift e r = some (a, k)) :
    e = .add a (.const k) ∧ r = .zero := by
  unfold zeroShift at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- `x + k = 0` exactly when `x` is `-k`. -/
theorem add_eq_zero_iff_eq_neg (x y : Fr) : x + y = 0 ↔ x = -y := by
  have assoc : ∀ a b c : Fr, a + b + c = a + (b + c) := fun a b c => by
    apply Fr.ext
    show ((a.val + b.val) % Fr.modulus + c.val) % Fr.modulus =
      (a.val + (b.val + c.val) % Fr.modulus) % Fr.modulus
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  have addNeg : ∀ a : Fr, a + -a = 0 := fun a => by
    apply Fr.ext
    show (a.val + (Fr.modulus - a.val) % Fr.modulus) % Fr.modulus = (0 : Fr).val
    rw [Nat.add_mod_mod, Fr.val_zero]
    have h := a.isLt
    rw [show a.val + (Fr.modulus - a.val) = Fr.modulus by omega, Nat.mod_self]
  constructor
  · intro h
    calc x = x + (y + -y) := by rw [addNeg, Fr.add_zero]
      _ = (x + y) + -y := by rw [assoc]
      _ = -y := by rw [h, Fr.zero_add]
  · intro h
    rw [h]
    calc -y + y = -y + - -y := by rw [Fr.neg_neg]
      _ = 0 := addNeg _

theorem native_negImm (m : Memory) (k : Int) : resolve m (negImm k) = some (.native (-(Fr.ofInt k))) := by
  simp only [negImm, resolve_imm, Option.some.injEq]
  congr 1
  apply Fr.ext
  show (Fr.ofNat (-(Fr.ofInt k)).val).val = (-(Fr.ofInt k)).val
  exact Nat.mod_eq_of_lt (-(Fr.ofInt k)).isLt

/-- `constrain (a + k) zero`, emitted as `constrain_eq a (-k)`. -/
theorem stmt_constrain_shift {a : Expr} {k : Int} {s s' : State} {is : List Instr}
    {ρ : RunState} {σ : Zkir.State}
    (h : (match expr typed "t" a s with
          | .error m => .error m
          | .ok (o, is, s1) => .ok ((), is ++ [.constrainEq o (negImm k)], s1) : Res Unit) = .ok ((), is, s'))
    (hr : Rel p s ρ σ) (hnat : Env.NativesExcept ρ.env typed) :
    Sim p s' ((Stmt.constrain (.add a (.const k)) .zero).exec p ρ) (exec p is σ) := by
  split at h
  · cases h
  next o is₁ s₁ he =>
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  rw [exec_append]
  rcases expr_cases he hr.inv hnat with ⟨hx, hz⟩ | ⟨m', val, he', -, hi, -, hres, hx, ho⟩
  · have e₁ : (Stmt.constrain (.add a (.const k)) .zero).exec p ρ = none := by simp [Stmt.exec, hx]
    rw [e₁, hz]; trivial
  rw [he', Option.bind_some]
  have hn := native_negImm m' k
  cases hxv : val.asNative with
  | none =>
    rw [hxv] at hx
    have e₁ : (Stmt.constrain (.add a (.const k)) .zero).exec p ρ = none := by simp [Stmt.exec, hx]
    have e₂ : exec p [.constrainEq o (negImm k)] { σ with mem := m' } = none := by
      cases val <;> simp_all [exec_single, Zkir.Instr.step]
    rw [e₁, e₂]; trivial
  | some x =>
    rw [hxv] at hx ho
    have hres := resolve_of_native ho
    by_cases hz : x + Fr.ofInt k = 0
    · have hx' := (add_eq_zero_iff_eq_neg _ _).mp hz
      have e₁ : (Stmt.constrain (.add a (.const k)) .zero).exec p ρ = some ρ := by
        simp [Stmt.exec, hx, Range.holds, hz]
      rw [e₁]
      have e₂ : exec p [.constrainEq o (negImm k)] { σ with mem := m' } = some { σ with mem := m' } := by
        simp [exec_single, Zkir.Instr.step, hres, hn, hx']
      rw [e₂]
      exact ⟨hi, hr.priv, hr.pub, hr.groups, hr.outputs⟩
    · have hx' : ¬ x = -(Fr.ofInt k) := fun h' => hz ((add_eq_zero_iff_eq_neg _ _).mpr h')
      have e₁ : (Stmt.constrain (.add a (.const k)) .zero).exec p ρ = none := by
        simp [Stmt.exec, hx, Range.holds, hz]
      rw [e₁]
      have e₂ : exec p [.constrainEq o (negImm k)] { σ with mem := m' } = none := by
        simp [exec_single, Zkir.Instr.step, hres, hn, hx']
      rw [e₂]; trivial

theorem zeroDiff_spec {e : Expr} {r : Range} {a b : Expr} (h : zeroDiff e r = some (a, b)) :
    e = .add a (.neg b) ∧ r = .zero := by
  unfold zeroDiff at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- `x + -y = 0` exactly when `x = y`. -/
theorem add_neg_eq_zero_iff (x y : Fr) : x + -y = 0 ↔ x = y := by
  rw [add_eq_zero_iff_eq_neg, Fr.neg_neg]

/-- `constrain (a + -b) zero`, emitted as `constrain_eq a b`. -/
theorem stmt_constrain_diff {a b : Expr} {s s' : State} {is : List Instr}
    {ρ : RunState} {σ : Zkir.State}
    (h : (match coerced typed [a, b] "t" a (expr typed "t" a s) with
          | .error m => .error m
          | .ok (oa, is1, s1) =>
            match expr typed "t" b s1 with
            | .error m => .error m
            | .ok (ob, is2, s2) => .ok ((), is1 ++ is2 ++ [.constrainEq oa ob], s2) : Res Unit)
      = .ok ((), is, s'))
    (hr : Rel p s ρ σ) (hn : Env.NativesExcept ρ.env typed) :
    Sim p s' ((Stmt.constrain (.add a (.neg b)) .zero).exec p ρ) (exec p is σ) := by
  split at h
  · cases h
  next oa is₁ s₁ hca =>
  split at h
  · cases h
  next ob is₂ s₂ hb =>
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  obtain ⟨a₀, is₀, s₀, ha, hco⟩ := coerced_ok hca
  obtain ⟨fa, ka⟩ := coerce_spec (expr_spec p typed a "t" s a₀ is₀ s₀ ha) hco ρ.env σ hr.inv hn
  rw [exec_append, exec_append]
  cases hca' : (checked typed [a, b] a).evalVal p ρ.env with
  | none =>
    have hxa := checked_none hca'
    have e₁ : (Stmt.constrain (.add a (.neg b)) .zero).exec p ρ = none := by simp [Stmt.exec, hxa]
    rw [e₁, fa hca']; simp [Sim]
  | some va =>
  obtain ⟨m₁, he₁, -, hi₁, ho₁, -⟩ := ka va hca'
  have hva := checked_some hca'
  have hxa : a.eval p ρ.env = va.asNative := by simp [Expr.eval, hva]
  rw [he₁, Option.bind_some]
  rcases expr_cases hb (σ := { σ with mem := m₁ }) hi₁ hn with
    ⟨hxb, hz⟩ | ⟨m₂, vb, he₂, hm₂, hi₂, hvb, ho₂, hxb, -⟩
  · have e₁ : (Stmt.constrain (.add a (.neg b)) .zero).exec p ρ = none := by
      cases hxa' : a.eval p ρ.env <;> simp [Stmt.exec, hxa', hxb]
    rw [e₁, hz]; simp [Sim]
  rw [he₂, Option.bind_some]
  have hres₁ : resolve m₂ oa = some va := resolve_stable ho₁ hi₁.fresh hm₂
  by_cases hnn : ∃ xa xb, va = .native xa ∧ vb = .native xb
  · obtain ⟨xa, xb, rfl, rfl⟩ := hnn
    by_cases hz : xa + -xb = 0
    · have heq := (add_neg_eq_zero_iff xa xb).mp hz
      have e₁ : (Stmt.constrain (.add a (.neg b)) .zero).exec p ρ = some ρ := by
        simp [Stmt.exec, hxa, hxb, Range.holds, hz]
      rw [e₁]
      have e₂ : exec p [.constrainEq oa ob] { σ with mem := m₂ } = some { σ with mem := m₂ } := by
        simp [exec_single, Zkir.Instr.step, hres₁, ho₂, heq]
      rw [e₂]
      exact ⟨hi₂, hr.priv, hr.pub, hr.groups, hr.outputs⟩
    · have hne : ¬ xa = xb := fun h' => hz ((add_neg_eq_zero_iff xa xb).mpr h')
      have e₁ : (Stmt.constrain (.add a (.neg b)) .zero).exec p ρ = none := by
        simp [Stmt.exec, hxa, hxb, Range.holds, hz]
      rw [e₁]
      have e₂ : exec p [.constrainEq oa ob] { σ with mem := m₂ } = none := by
        simp [exec_single, Zkir.Instr.step, hres₁, ho₂, hne]
      rw [e₂]; trivial
  · -- One value is native and the other typed: the IR has no sum, and they differ.
    have hne : va ≠ vb := by
      rintro rfl
      rcases checked_bin hn hca' hvb with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> exact hnn ⟨x, x, rfl, rfl⟩
    have e₁ : (Stmt.constrain (.add a (.neg b)) .zero).exec p ρ = none := by
      rcases va with xa | _ | _ | _ | _ | _ <;> rcases vb with xb | _ | _ | _ | _ | _ <;>
        first | exact absurd ⟨_, _, rfl, rfl⟩ hnn | simp [Stmt.exec, hxa, hxb]
    have e₂ : exec p [.constrainEq oa ob] { σ with mem := m₂ } = none := by
      simp [exec_single, Zkir.Instr.step, hres₁, ho₂, hne]
    rw [e₁, e₂]; trivial

/-- `constrain`: the range check on the expression's register. -/
theorem stmt_constrain {e : Expr} {r : Range} {s s' : State} {is : List Instr}
    {ρ : RunState} {σ : Zkir.State} (h : stmt typed (.constrain e r) s = .ok ((), is, s'))
    (hr : Rel p s ρ σ) (hn : Env.NativesExcept ρ.env typed) :
    Sim p s' ((Stmt.constrain e r).exec p ρ) (exec p is σ) := by
  simp only [stmt] at h
  split at h
  · rename_i a k hz
    obtain ⟨rfl, rfl⟩ := zeroShift_spec hz
    exact stmt_constrain_shift h hr hn
  split at h
  · rename_i a b hd
    obtain ⟨rfl, rfl⟩ := zeroDiff_spec hd
    exact stmt_constrain_diff h hr hn
  split at h
  · cases h
  next o is₁ s₁ he =>
  generalize hc : constrain o r s₁ = c at h
  obtain ⟨cs, s₂⟩ := c
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  rw [exec_append]
  rcases expr_cases he hr.inv hn with ⟨hx, hz⟩ | ⟨m', val, he', -, hi, -, hres, hx, ho⟩
  · have e₁ : (Stmt.constrain e r).exec p ρ = none := by simp [Stmt.exec, hx]
    rw [e₁, hz]; trivial
  rw [he', Option.bind_some]
  cases hxv : val.asNative with
  | none =>
    rw [hxv] at hx
    have e₁ : (Stmt.constrain e r).exec p ρ = none := by simp [Stmt.exec, hx]
    have e₂ := constrain_fail (p := p) (r := r) (s := s₁) (σ := { σ with mem := m' }) hres hxv
    rw [hc] at e₂
    rw [e₁, e₂]; trivial
  | some x =>
    rw [hxv] at hx ho
    obtain ⟨cf, ck⟩ := constrain_spec (σ := { σ with mem := m' }) hc hi ho
    cases hh : r.holds x
    · have e₁ : (Stmt.constrain e r).exec p ρ = none := by simp [Stmt.exec, hx, hh]
      rw [e₁, cf hh]; trivial
    · obtain ⟨m'', he'', -, hi', -⟩ := ck hh
      have e₁ : (Stmt.constrain e r).exec p ρ = some ρ := by simp [Stmt.exec, hx, hh]
      rw [e₁, he'']
      exact ⟨hi', hr.priv, hr.pub, hr.groups, hr.outputs⟩

/-- A witness call: the guard, then one `private_input` per result with its range check. -/
theorem witnessCall_spec {guard : Expr} {name : String} {args : List Expr}
    {outs : List (Var × IrType × Option Range)} {shape : Shape} {s s' : State} {is : List Instr}
    {ρ : RunState} {σ : Zkir.State} (h : witnessCall typed guard outs s = .ok ((), is, s'))
    (hr : Rel p s ρ σ) (hn : Env.NativesExcept ρ.env typed) :
    Sim p s' ((Stmt.witnessTyped guard name args outs shape).exec p ρ) (exec p is σ) := by
  unfold witnessCall at h
  split at h
  · cases h
  next g is₁ s₁ he =>
  split at h
  · cases h
  next rs s₂ hreads =>
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  rw [exec_append]
  cases outs with
  | nil =>
    simp only [List.isEmpty_nil, ite_true] at he
    simp only [reads, Except.ok.injEq, Prod.mk.injEq] at hreads
    obtain ⟨-, rfl, rfl⟩ := hreads
    rcases coerced_cases he hr.inv hn with ⟨hx, hz⟩ | ⟨m₁, x, hx, he₁, -, hi₁, -⟩
    · have e₁ : (Stmt.witnessTyped guard name args [] shape).exec p ρ = none := by
        simp [Stmt.exec, hx]
      rw [e₁, hz]; trivial
    · have e₁ : (Stmt.witnessTyped guard name args [] shape).exec p ρ = some ρ := by
        simp [Stmt.exec, hx]
      rw [e₁, he₁]
      exact ⟨hi₁, hr.priv, hr.pub, hr.groups, hr.outputs⟩
  | cons out rest =>
  simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false] at he
  rcases expr_cases he hr.inv hn with ⟨hx, hz⟩ | ⟨m₁, gv, he₁, -, hi₁, hgv, hg, hge, -⟩
  · have e₁ : (Stmt.witnessTyped guard name args (out :: rest) shape).exec p ρ = none := by
      simp [Stmt.exec, hx]
    rw [e₁, hz]; trivial
  rw [he₁, Option.bind_some]
  have hσ : ({ σ with mem := m₁ } : Zkir.State) = putS true σ m₁ ρ.priv := by
    rw [← hr.priv]; rfl
  cases hact : gv.asNative.bind asBool with
  | none =>
    have e₁ : (Stmt.witnessTyped guard name args (out :: rest) shape).exec p ρ = none := by
      cases hxv : gv.asNative with
      | none => simp [Stmt.exec, hge, hxv]
      | some x => rw [hxv] at hact; simp [Stmt.exec, hge, hxv, show asBool x = none from hact]
    rw [e₁, reads_fail p true (optGuard g) hreads (List.cons_ne_nil _ _)
      (by rw [evalGuard_optGuard hg, hact])]
    trivial
  | some active =>
  obtain ⟨x, hxv, ha⟩ := Option.bind_eq_some_iff.1 hact
  have hx : guard.eval p ρ.env = some x := hge.trans hxv
  obtain ⟨rf, rk⟩ := reads_spec p true (optGuard g) active (out :: rest) s₁ s₂ rs ρ.env m₁ ρ.priv σ
    hreads hi₁ (fun m' hm => by rw [evalGuard_optGuard (resolve_stable hg hi₁.fresh hm), hact])
  rw [hσ]
  cases hra : readAllTyped p active ρ.env (out :: rest) ρ.priv with
  | none =>
    have e₁ : (Stmt.witnessTyped guard name args (out :: rest) shape).exec p ρ = none := by
      simp [Stmt.exec, hx, ha, hra]
    rw [e₁, rf hra]; trivial
  | some r =>
    obtain ⟨env', l'⟩ := r
    obtain ⟨m', he', -, hi', -⟩ := rk env' l' hra
    have e₁ : (Stmt.witnessTyped guard name args (out :: rest) shape).exec p ρ =
        some { ρ with env := env', priv := l' } := by
      simp [Stmt.exec, hx, ha, hra]
    rw [e₁, he']
    exact ⟨hi', rfl, hr.pub, hr.groups, hr.outputs⟩

/-- A ledger statement: the guard, one `public_input` per read with its
    `encode`, the operands of every instruction, then one `impact` per instruction. -/
theorem ledgerCall_spec {guard : Expr} {rds : List (Var × IrType × List Var)}
    {ops : List (Impact.Op Expr)} {s s' : State} {is : List Instr} {ρ : RunState} {σ : Zkir.State}
    (h : ledgerCall typed guard rds ops s = .ok ((), is, s')) (hr : Rel p s ρ σ)
    (hn : Env.NativesExcept ρ.env typed)
    (ht : ∀ v ty ev, (v, ty, ev) ∈ rds →
      (match ty with | .wire .native => none | _ => some v) = none ∨ v ∈ typed) :
    Sim p s' ((Stmt.ledgerTyped guard rds ops).exec p ρ) (exec p is σ) := by
  unfold ledgerCall at h
  split at h
  · cases h
  next g is₁ s₁ he =>
  split at h
  · cases h
  next rs s₂ hreads =>
  split at h
  · cases h
  next oss os s₃ hops =>
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  simp only [exec_append]
  by_cases hemp : rds = [] ∧ ops = []
  · obtain ⟨rfl, rfl⟩ := hemp
    simp only [List.isEmpty_nil, Bool.and_self, ite_true] at he
    simp only [ledgerReads, Except.ok.injEq, Prod.mk.injEq] at hreads
    obtain ⟨-, rfl, rfl⟩ := hreads
    simp only [List.map_nil, operands, Except.ok.injEq, Prod.mk.injEq] at hops
    obtain ⟨rfl, rfl, rfl⟩ := hops
    rcases coerced_cases he hr.inv hn with ⟨hx, hz⟩ | ⟨m₁, x, hx, he₁, -, hi₁, -⟩
    · have e₁ : (Stmt.ledgerTyped guard [] []).exec p ρ = none := by simp [Stmt.exec, hx]
      rw [e₁, hz]; trivial
    · have e₁ : (Stmt.ledgerTyped guard [] []).exec p ρ = some ρ := by simp [Stmt.exec, hx]
      rw [e₁, he₁]
      exact ⟨hi₁, hr.priv, hr.pub, hr.groups, hr.outputs⟩
  have hne : (rds.isEmpty && ops.isEmpty) = false := by
    cases rds <;> cases ops <;> simp_all
  simp only [hne, Bool.false_eq_true, ite_false] at he
  rcases expr_cases he hr.inv hn with ⟨hx, hz⟩ | ⟨m₁, gv, he₁, -, hi₁, hgv, hg, hge, -⟩
  · have e₁ : (Stmt.ledgerTyped guard rds ops).exec p ρ = none := by simp [Stmt.exec, hx]
    rw [e₁, hz]; trivial
  rw [he₁, Option.bind_some]
  have hσ : ({ σ with mem := m₁ } : Zkir.State) = putS false σ m₁ ρ.pub := by
    rw [← hr.pub]; rfl
  cases hact : gv.asNative.bind asBool with
  | none =>
    have e₁ : (Stmt.ledgerTyped guard rds ops).exec p ρ = none := by
      cases hxv : gv.asNative with
      | none => simp [Stmt.exec, hge, hxv]
      | some x => rw [hxv] at hact; simp [Stmt.exec, hge, hxv, hne, show asBool x = none from hact]
    rw [e₁]
    by_cases hrds : rds = []
    · -- No reads, so some instruction: its `impact` reads the guard and fails.
      subst hrds
      have hops' : ops ≠ [] := fun h' => hemp ⟨rfl, h'⟩
      simp only [ledgerReads, Except.ok.injEq, Prod.mk.injEq] at hreads
      obtain ⟨-, rfl, rfl⟩ := hreads
      simp only [Zkir.exec, Option.bind_some]
      obtain ⟨of, ok⟩ := operands_spec p typed _ s₁ s₃ oss os ρ.env { σ with mem := m₁ } hops hi₁ hn
      cases hv : evalLists p ρ.env (ops.map fun op => op.encode Expr.const) with
      | none => rw [of hv]; trivial
      | some vss =>
        obtain ⟨m₃, he₃, hm₃, -, hn₃, -⟩ := ok vss hv
        rw [he₃, Option.bind_some]
        cases ops with
        | nil => exact absurd rfl hops'
        | cons op ops =>
        cases oss with
        | nil =>
          simp only [nativesL, Option.some.injEq] at hn₃
          subst hn₃
          simp [evalLists] at hv
          cases hq : Expr.evalList p ρ.env (op.encode Expr.const) <;>
            cases hq' : evalLists p ρ.env (ops.map fun op => op.encode Expr.const) <;> simp_all
        | cons os₁ oss =>
          have hb : Zkir.bool m₃ g = none := by
            rw [bool_of_resolve (resolve_stable hg hi₁.fresh hm₃), hact]
          simp [Zkir.exec, Zkir.Instr.step, hb, Sim]
    · rw [ledgerReads_fail p (optGuard g) hreads hrds (by rw [evalGuard_optGuard hg, hact])]
      trivial
  | some active =>
  obtain ⟨x, hxv, ha⟩ := Option.bind_eq_some_iff.1 hact
  have hx : guard.eval p ρ.env = some x := hge.trans hxv
  obtain ⟨rf, rk⟩ := ledgerReads_spec p (optGuard g) active rds s₁ s₂ rs ρ.env m₁ ρ.pub σ hreads hi₁
    (fun m' hm => by rw [evalGuard_optGuard (resolve_stable hg hi₁.fresh hm), hact])
  rw [hσ]
  cases hra : readLedgerTyped p active ρ.env rds ρ.pub with
  | none =>
    have e₁ : (Stmt.ledgerTyped guard rds ops).exec p ρ = none := by
      simp [Stmt.exec, hx, ha, hne, hra]
    rw [e₁, rf hra]; trivial
  | some r =>
  obtain ⟨env', l'⟩ := r
  obtain ⟨m₂, he₂, hm₂, hi₂, hle₂⟩ := rk env' l' hra
  rw [he₂, Option.bind_some]
  have hn' : Env.NativesExcept env' typed := readLedgerTyped_nativesExcept rds ρ.env ρ.pub hn ht hra
  obtain ⟨of, ok⟩ := operands_spec p typed _ s₂ s₃ oss os env' (putS false σ m₂ l') hops
    (by simpa using hi₂) hn'
  cases hv : evalLists p env' (ops.map fun op => op.encode Expr.const) with
  | none =>
    have e₁ : (Stmt.ledgerTyped guard rds ops).exec p ρ = none := by
      simp [Stmt.exec, hx, ha, hne, hra, ledgerGroups_eq, hv]
    rw [e₁, of hv]; trivial
  | some vss =>
  obtain ⟨m₃, he₃, hm₃, hi₃, hn₃, -⟩ := ok vss hv
  rw [he₃, Option.bind_some]
  have hb : Zkir.bool m₃ g = some active := by
    rw [bool_of_resolve (resolve_stable hg hi₁.fresh (hm₂.trans (by simpa using hm₃) hle₂)), hact]
  rw [exec_impacts p g active oss vss _ (by simpa using hb) (by simpa using hn₃)]
  have e₁ : (Stmt.ledgerTyped guard rds ops).exec p ρ =
      some { ρ with env := env', pub := l', groups := ρ.groups ++ vss.map (group active) } := by
    simp [Stmt.exec, hx, ha, hne, hra, ledgerGroups_eq, hv]
  rw [e₁]
  exact ⟨by simpa using hi₃, by simp [putS, hr.priv], by simp [putS],
    by simp [putS, hr.groups], by simp [putS, hr.outputs]⟩

/-- `bindVal`: the expression's register becomes the variable's. -/
theorem stmt_bindVal {v : Var} {hint : String} {e : Expr} {s s' : State} {is : List Instr}
    {ρ : RunState} {σ : Zkir.State} (h : stmt typed (.bindVal v hint e) s = .ok ((), is, s'))
    (hr : Rel p s ρ σ) (hn : Env.NativesExcept ρ.env typed) :
    Sim p s' ((Stmt.bindVal v hint e).exec p ρ) (exec p is σ) := by
  simp only [stmt] at h
  split at h
  · cases h
  next o is₁ s₁ he =>
  split at h
  · cases h
  next s₂ hb =>
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  obtain ⟨hfree, rfl⟩ := bindVar_ok hb
  obtain ⟨f, k⟩ := expr_spec p typed e hint s o is₁ s₁ he ρ.env σ hr.inv hn
  cases hv : e.evalVal p ρ.env with
  | none =>
    have e₁ : (Stmt.bindVal v hint e).exec p ρ = none := by simp [Stmt.exec, hv]
    rw [e₁, f hv]; trivial
  | some x =>
    obtain ⟨m', he', -, hi, ho, -⟩ := k x hv
    have e₁ : (Stmt.bindVal v hint e).exec p ρ = some { ρ with env := ρ.env.setVal v x } := by
      simp [Stmt.exec, hv]
    rw [e₁, he']
    exact ⟨hi.bind hfree ho, hr.priv, hr.pub, hr.groups, hr.outputs⟩

/-- `constrainEq`: one `constrain_eq` on the two registers. -/
theorem stmt_constrainEq {a b : Expr} {s s' : State} {is : List Instr}
    {ρ : RunState} {σ : Zkir.State} (h : stmt typed (.constrainEq a b) s = .ok ((), is, s'))
    (hr : Rel p s ρ σ) (hn : Env.NativesExcept ρ.env typed) :
    Sim p s' ((Stmt.constrainEq a b).exec p ρ) (exec p is σ) := by
  simp only [stmt] at h
  split at h
  · cases h
  next oa is₁ s₁ ha =>
  split at h
  · cases h
  next ob is₂ s₂ hb =>
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  obtain ⟨fa, ka⟩ := expr_spec p typed a "t" s oa is₁ s₁ ha ρ.env σ hr.inv hn
  rw [exec_append, exec_append]
  cases hva : a.evalVal p ρ.env with
  | none =>
    have e₁ : (Stmt.constrainEq a b).exec p ρ = none := by simp [Stmt.exec, hva]
    rw [e₁, fa hva]; simp [Sim]
  | some va =>
    obtain ⟨m₁, he₁, -, hi₁, ho₁, -⟩ := ka va hva
    obtain ⟨fb, kb⟩ := expr_spec p typed b "t" s₁ ob is₂ s₂ hb ρ.env { σ with mem := m₁ } hi₁ hn
    rw [he₁, Option.bind_some]
    cases hvb : b.evalVal p ρ.env with
    | none =>
      have e₁ : (Stmt.constrainEq a b).exec p ρ = none := by simp [Stmt.exec, hva, hvb]
      rw [e₁, fb hvb]; simp [Sim]
    | some vb =>
      obtain ⟨m₂, he₂, hm₂, hi₂, ho₂, -⟩ := kb vb hvb
      rw [he₂, Option.bind_some]
      have hres₁ : resolve m₂ oa = some va := resolve_stable ho₁ hi₁.fresh hm₂
      by_cases heq : va = vb
      · have e₁ : (Stmt.constrainEq a b).exec p ρ = some ρ := by simp [Stmt.exec, hva, hvb, heq]
        have e₂ : exec p [.constrainEq oa ob] { σ with mem := m₂ } = some { σ with mem := m₂ } := by
          simp [exec_single, Zkir.Instr.step, hres₁, ho₂, heq]
        rw [e₁, e₂]
        exact ⟨hi₂, hr.priv, hr.pub, hr.groups, hr.outputs⟩
      · have e₁ : (Stmt.constrainEq a b).exec p ρ = none := by simp [Stmt.exec, hva, hvb, heq]
        have e₂ : exec p [.constrainEq oa ob] { σ with mem := m₂ } = none := by
          simp [exec_single, Zkir.Instr.step, hres₁, ho₂, heq]
        rw [e₁, e₂]; trivial

/-- `unpack`: the value's register, unpacked into one fresh register per output. -/
theorem stmt_unpack {op : UnpackOp} {input : Expr} {outs : List Var} {s s' : State}
    {is : List Instr} {ρ : RunState} {σ : Zkir.State}
    (h : stmt typed (.unpack op input outs) s = .ok ((), is, s'))
    (hr : Rel p s ρ σ) (hn : Env.NativesExcept ρ.env typed) :
    Sim p s' ((Stmt.unpack op input outs).exec p ρ) (exec p is σ) := by
  simp only [stmt] at h
  split at h
  · cases h
  next o is₁ s₁ he =>
  split at h
  · cases h
  next us s₂ hu =>
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  obtain ⟨f, k⟩ := expr_spec p typed input "t" s o is₁ s₁ he ρ.env σ hr.inv hn
  rw [exec_append]
  cases hv : input.evalVal p ρ.env with
  | none =>
    have e₁ : (Stmt.unpack op input outs).exec p ρ = none := by simp [Stmt.exec, hv]
    rw [e₁, f hv]; trivial
  | some v =>
    obtain ⟨m₁, he₁, -, hi₁, ho, -⟩ := k v hv
    rw [he₁, Option.bind_some]
    obtain ⟨uf, uk⟩ := unpack_spec (σ := { σ with mem := m₁ }) hu hi₁ ho
    cases hvs : op.eval p v with
    | none =>
      have e₁ : (Stmt.unpack op input outs).exec p ρ = none := by simp [Stmt.exec, hv, hvs]
      rw [e₁, uf hvs]; trivial
    | some vs =>
      obtain ⟨une, ueq⟩ := uk vs hvs
      by_cases hlen : outs.length = vs.length
      · obtain ⟨m₂, he₂, -, hi₂, -⟩ := ueq hlen
        have e₁ : (Stmt.unpack op input outs).exec p ρ = some { ρ with
            env := (outs.zip vs).foldl (fun e q => e.setVal q.1 q.2) ρ.env } := by
          simp only [Stmt.exec, hv, hvs, hlen, Option.bind_eq_bind, Option.bind_some, ite_true,
            Option.pure_def, Option.some.injEq]
        rw [e₁, he₂]
        exact ⟨hi₂, hr.priv, hr.pub, hr.groups, hr.outputs⟩
      · have e₁ : (Stmt.unpack op input outs).exec p ρ = none := by
          simp [Stmt.exec, hv, hvs, hlen]
        rw [e₁, une hlen]; trivial

/-- Every statement form. `typed` covers the variables the statement may bind
    to a typed value. -/
theorem stmt_spec {st : Stmt} {s s' : State} {is : List Instr} {ρ : RunState}
    {σ : Zkir.State} (h : stmt typed st s = .ok ((), is, s')) (hr : Rel p s ρ σ)
    (hn : Env.NativesExcept ρ.env typed) (ht : ∀ v ∈ st.typedDefs, v ∈ typed) :
    Sim p s' (st.exec p ρ) (exec p is σ) := by
  cases st with
  | bind v hint e => exact stmt_bind h hr hn
  | assert cond msg => exact stmt_assert h hr hn
  | constrain e r => exact stmt_constrain h hr hn
  | witness guard name args outs shape => rw [exec_witness]; exact witnessCall_spec h hr hn
  | ledger guard rds ops =>
    rw [exec_ledger]
    refine ledgerCall_spec h hr hn fun v ty ev hm => ?_
    obtain ⟨w, -, hw⟩ := List.mem_map.1 hm
    cases hw
    exact Or.inl rfl
  | bindVal v hint e => exact stmt_bindVal h hr hn
  | constrainEq a b => exact stmt_constrainEq h hr hn
  | unpack op input outs => exact stmt_unpack h hr hn
  | witnessTyped guard name args outs shape => exact witnessCall_spec h hr hn
  | ledgerTyped guard rds ops =>
    refine ledgerCall_spec h hr hn fun v ty ev hm => ?_
    cases ty with
    | wire wt => cases wt with
      | native => exact Or.inl rfl
      | _ => exact Or.inr (ht v (List.mem_filterMap.mpr ⟨_, hm, rfl⟩))
    | bytes _ => exact Or.inr (ht v (List.mem_filterMap.mpr ⟨_, hm, rfl⟩))

/-- A circuit body: statement by statement. -/
theorem stmts_spec (p : Prims) (typed : List Var) : ∀ (sts : List Stmt) (s s' : State)
    (is : List Instr) (ρ : RunState) (σ : Zkir.State), stmts typed sts s = .ok ((), is, s') →
    Rel p s ρ σ → Env.NativesExcept ρ.env typed → (∀ st ∈ sts, ∀ v ∈ st.typedDefs, v ∈ typed) →
    Sim p s' (execAll p sts ρ) (exec p is σ)
  | [], s, s', is, ρ, σ, h, hr, _, _ => by
      simp only [stmts, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact hr
  | st :: rest, s, s', is, ρ, σ, h, hr, hn, ht => by
      simp only [stmts] at h
      split at h
      · cases h
      next is₁ s₁ hst =>
      split at h
      · cases h
      next is₂ s₂ hrest =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      have h₁ := stmt_spec hst hr hn (ht st (by simp))
      simp only [execAll, exec_append]
      cases he : st.exec p ρ <;> cases hz : exec p is₁ σ <;> rw [he, hz] at h₁
      · trivial
      · exact h₁.elim
      · exact h₁.elim
      · exact stmts_spec p typed rest s₁ s₂ is₂ _ _ hrest h₁
          (Stmt.exec_nativesExcept hn (ht st (by simp)) he)
          (fun st' hm => ht st' (List.mem_cons_of_mem _ hm))

/-! ## Circuit inputs -/

/-- Binding the circuit inputs: both sides fail together (too few or too many
    field elements, or an input that does not decode), or the invariant holds
    of what they bind. -/
theorem inputs_spec (p : Prims) : ∀ (ins : List Input) (s s' : State)
    (zins : List (Ident × IrType)) (env : Env) (m : Memory) (xs : List Fr),
    inputs ins s = .ok (zins, s') → Inv p s env m →
    (IR.bindInputs p env ins xs = none ↔ Zkir.bindInputsTyped p m zins xs = none) ∧
    ∀ env' m', IR.bindInputs p env ins xs = some env' →
      Zkir.bindInputsTyped p m zins xs = some m' → Inv p s' env' m'
  | [], s, s', zins, env, m, xs, h, hinv => by
      simp only [inputs, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases xs with
      | nil =>
        refine ⟨by simp [IR.bindInputs, Zkir.bindInputsTyped], fun env' m' h₁ h₂ => ?_⟩
        simp only [IR.bindInputs, Zkir.bindInputsTyped, Option.some.injEq] at h₁ h₂
        subst h₁ h₂
        exact hinv
      | cons x xs => exact ⟨by simp [IR.bindInputs, Zkir.bindInputsTyped], by simp [IR.bindInputs]⟩
  | i :: rest, s, s', zins, env, m, xs, h, hinv => by
      simp only [inputs] at h
      split at h
      · cases h
      next s₁ hb =>
      split at h
      · cases h
      next zins' s₂ hrest =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hfree, rfl⟩ := bindVar_ok hb
      have step := fun (x : Value) (xs' : List Fr) =>
        inputs_spec p rest _ s₂ zins' _ _ xs' hrest
          ((hinv.set (r := ⟨i.name, s.next⟩) (v := x) (Nat.le_refl _) (Nat.lt_succ_self _)).bind
            (v := i.var) hfree (resolve_set _ _ _))
      generalize hty : i.ty = ty
      rcases ty with (_ | _ | _ | _ | _ | _) | n
      · cases xs with
        | nil => exact ⟨by simp [IR.bindInputs, hty]; rfl, by simp [IR.bindInputs, hty]⟩
        | cons x xs =>
          simp only [IR.bindInputs, Zkir.bindInputsTyped, hty]
          exact step (.native x) xs
      all_goals
        simp only [IR.bindInputs, Zkir.bindInputsTyped, hty]
        split
        · exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, by simp⟩
        split
        · exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, by simp⟩
        simp only [Option.bind_eq_bind]
        cases Zkir.decodeVal p _ _ with
        | none => exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, by simp⟩
        | some v => exact step v _

/-! ## Only the final instruction is an `output`

`IrSource.run` rejects a circuit whose `output` instructions do not match its
declared outputs, so we check that the emitter emits no `output` except the
final one. -/

/-- No instruction in the list is an `output`. -/
def NoOut (is : List Instr) : Prop := ∀ vals, Instr.output vals ∉ is

/-- The empty list has no `output`. -/
theorem NoOut.nil : NoOut [] := fun _ h => by cases h

/-- Neither part has an `output`, so neither has the whole. -/
theorem NoOut.append {is₁ is₂ : List Instr} (h₁ : NoOut is₁) (h₂ : NoOut is₂) : NoOut (is₁ ++ is₂) :=
  fun vals h => (List.mem_append.1 h).elim (h₁ vals) (h₂ vals)

/-- No element is an `output`. -/
theorem NoOut.of_forall {is : List Instr} (h : ∀ i ∈ is, ∀ vals, i ≠ .output vals) : NoOut is :=
  fun vals hm => h _ hm vals rfl

/-- A non-`output` instruction before a list without one. -/
theorem NoOut.cons {i : Instr} {is : List Instr} (hi : ∀ vals, i ≠ .output vals) (h : NoOut is) :
    NoOut (i :: is) := by
  intro vals hm
  rcases List.mem_cons.1 hm with he | he
  · exact hi vals he.symm
  · exact h vals he

/-- The instruction of a typed operation is not an `output`. -/
theorem zopInstr_noOut {op : ZOp} {os : List Operand} {mk : Ident → Instr}
    (h : zopInstr op os = some mk) (out : Ident) : ∀ vals, mk out ≠ .output vals := by
  unfold zopInstr at h
  split at h <;> cases h <;> intro vals hc <;> cases hc

/-- Coercing the operand of code without an `output` adds none. -/
theorem coerced_noOut {es : List Expr} {hint : String} {e : Expr} {r : Res Operand} {o : Operand}
    {is : List Instr} {s' : State} (hr : ∀ o₀ is₀ s₀, r = .ok (o₀, is₀, s₀) → NoOut is₀)
    (h : coerced typed es hint e r = .ok (o, is, s')) : NoOut is := by
  obtain ⟨o₀, is₀, s₀, he, hco⟩ := coerced_ok h
  have h₀ := hr o₀ is₀ s₀ he
  unfold coerce at hco
  split at hco
  · cases hco; exact h₀
  · simp only [finish, Prod.mk.injEq] at hco
    obtain ⟨-, rfl, -⟩ := hco
    exact h₀.append (NoOut.cons (by simp) NoOut.nil)

mutual
/-- The code for an expression has no `output`. -/
theorem expr_noOut : ∀ (e : Expr) (hint : String) (s : State) (o : Operand) (is : List Instr)
    (s' : State), expr typed hint e s = .ok (o, is, s') → NoOut is
  | .var _, _, s, o, is, s', h => by
      simp only [expr] at h; split at h
      · cases h; exact NoOut.nil
      · cases h
  | .const _, _, _, _, _, _, h => by simp only [expr] at h; cases h; exact NoOut.nil
  | .invalid _, _, _, _, _, _, h => by simp only [expr] at h; cases h
  | .disclose e, hint, s, o, is, s', h => by
      simp only [expr] at h; exact expr_noOut e hint s o is s' h
  | .add a b, hint, s, o, is, s', h | .mul a b, hint, s, o, is, s', h
  | .eq a b, hint, s, o, is, s', h | .lt _ a b, hint, s, o, is, s', h => by
      simp only [expr] at h
      split at h
      · cases h; exact NoOut.nil
      split at h
      · cases h
      next a' is1 s1 ha =>
      split at h
      · cases h
      next b' is2 s2 hb =>
      simp only [finish, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      have hna : NoOut is1 := by
        first
        | exact coerced_noOut (fun _ _ _ he => expr_noOut a _ _ _ _ _ he) ha
        | exact expr_noOut a _ _ _ _ _ ha
      exact (hna.append (expr_noOut b _ _ _ _ _ hb)).append (NoOut.cons (by simp) NoOut.nil)
  | .neg a, hint, s, o, is, s', h => by
      simp only [expr] at h
      split at h
      · cases h; exact NoOut.nil
      split at h
      · cases h
      next a' is1 s1 ha =>
      simp only [finish, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact (coerced_noOut (fun _ _ _ he => expr_noOut a _ _ _ _ _ he) ha).append
        (NoOut.cons (by simp) NoOut.nil)
  | .select c a b, hint, s, o, is, s', h => by
      simp only [expr] at h
      split at h
      · cases h; exact NoOut.nil
      split at h
      · cases h
      next c' is0 s0 hc =>
      split at h
      · cases h
      next a' is1 s1 ha =>
      split at h
      · cases h
      next b' is2 s2 hb =>
      simp only [finish, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact (((expr_noOut c _ _ _ _ _ hc).append
        (coerced_noOut (fun _ _ _ he => expr_noOut a _ _ _ _ _ he) ha)).append
        (expr_noOut b _ _ _ _ _ hb)).append (NoOut.cons (by simp) NoOut.nil)
  | .hash xs, hint, s, o, is, s', h => by
      simp only [expr] at h
      split at h
      · cases h; exact NoOut.nil
      split at h
      · cases h
      next xs' is1 s1 hxs =>
      simp only [finish, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact (exprs_noOut xs _ _ _ _ hxs).append (NoOut.cons (by simp) NoOut.nil)
  | .phash _ _ xs, hint, s, o, is, s', h => by
      simp only [expr] at h
      split at h
      · cases h; exact NoOut.nil
      split at h
      · cases h
      next xs' is1 s1 hxs =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact (exprs_noOut xs _ _ _ _ hxs).append
        (NoOut.cons (by simp) (NoOut.cons (by simp) NoOut.nil))
  | .divmod _ _ a, hint, s, o, is, s', h => by
      simp only [expr] at h
      split at h
      · cases h; exact NoOut.nil
      split at h
      · cases h
      next a' is1 s1 ha =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact (expr_noOut a _ _ _ _ _ ha).append (NoOut.cons (by simp) NoOut.nil)
  | .zop op args, hint, s, o, is, s', h => by
      simp only [expr] at h
      split at h
      · cases h; exact NoOut.nil
      split at h
      · cases h
      next os is1 s1 hargs =>
      split at h
      · next mk hmk =>
        simp only [finish, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact (exprs_noOut args _ _ _ _ hargs).append (NoOut.cons (zopInstr_noOut hmk _) NoOut.nil)
      · cases h

/-- The code for a list of expressions has no `output`. -/
theorem exprs_noOut : ∀ (xs : List Expr) (s : State) (os : List Operand) (is : List Instr)
    (s' : State), exprs typed xs s = .ok (os, is, s') → NoOut is
  | [], s, os, is, s', h => by simp only [exprs] at h; cases h; exact NoOut.nil
  | x :: xs, s, os, is, s', h => by
      simp only [exprs] at h
      split at h
      · cases h
      next x' is1 s1 hx =>
      split at h
      · cases h
      next xs' is2 s2 hxs =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact (expr_noOut x _ _ _ _ _ hx).append (exprs_noOut xs _ _ _ _ hxs)
end

/-- A range check has no `output`. -/
theorem constrain_noOut (o : Operand) (r : Range) (s : State) : NoOut (constrain o r s).1 := by
  cases r <;> simp only [constrain] <;>
    exact NoOut.of_forall (by simp)

/-- Input reads have no `output`. -/
theorem reads_noOut (b : Bool) (g : Option Operand) :
    ∀ (outs : List (Var × IrType × Option Range)) (s s' : State) (is : List Instr),
    reads (fun ty o => inputInstr b ty o g) outs s = .ok ((), is, s') → NoOut is
  | [], s, s', is, h => by
      simp only [reads, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact NoOut.nil
  | (v, ty, range) :: rest, s, s', is, h => by
      rw [reads_cons] at h
      split at h
      · cases h
      next s₁ _ =>
      split at h
      · cases h
      next is' s₃ hrest =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      refine (NoOut.cons (by cases b <;> simp [inputInstr]) ?_).append (reads_noOut b g rest _ _ _ hrest)
      cases range with
      | none => exact NoOut.nil
      | some r => exact constrain_noOut _ r _

/-- Unpacking has no `output`. -/
theorem unpack_noOut {op : UnpackOp} {o : Operand} {outs : List Var} {s s' : State}
    {is : List Instr} (h : unpack op o outs s = .ok ((), is, s')) : NoOut is := by
  unfold unpack at h
  split at h
  · cases h
  split at h
  · next i hi =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    unfold unpackInstr at hi
    split at hi <;> cases hi <;> exact NoOut.cons (by simp) NoOut.nil
  · cases h

/-- Typed ledger reads have no `output`. -/
theorem ledgerReads_noOut (g : Option Operand) :
    ∀ (rds : List (Var × IrType × List Var)) (s s' : State) (is : List Instr),
    ledgerReads g rds s = .ok ((), is, s') → NoOut is
  | [], s, s', is, h => by
      simp only [ledgerReads, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact NoOut.nil
  | (v, ty, encVars) :: rest, s, s', is, h => by
      simp only [ledgerReads] at h
      split at h
      · cases h
      next s₁ _ =>
      split at h
      · cases h
      next es s₂ henc =>
      split at h
      · cases h
      next is' s₃ hrest =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      refine NoOut.cons (by simp) (NoOut.append ?_ (ledgerReads_noOut g rest _ _ _ hrest))
      split at henc
      · simp only [Except.ok.injEq, Prod.mk.injEq] at henc
        obtain ⟨-, rfl, -⟩ := henc
        exact NoOut.nil
      · exact unpack_noOut henc

/-- The code for expressions read as field elements has no `output`. -/
theorem nativeExprs_noOut : ∀ (xs : List Expr) (s : State) (os : List Operand) (is : List Instr)
    (s' : State), nativeExprs typed xs s = .ok (os, is, s') → NoOut is
  | [], s, os, is, s', h => by simp only [nativeExprs] at h; cases h; exact NoOut.nil
  | x :: xs, s, os, is, s', h => by
      simp only [nativeExprs] at h
      split at h
      · cases h
      next x' is1 s1 hx =>
      split at h
      · cases h
      next xs' is2 s2 hxs =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact (coerced_noOut (fun _ _ _ he => expr_noOut _ _ _ _ _ _ he) hx).append
        (nativeExprs_noOut xs _ _ _ _ hxs)

/-- Ledger operands have no `output`. -/
theorem operands_noOut : ∀ (xss : List (List Expr)) (s s' : State) (oss : List (List Operand))
    (is : List Instr), operands typed xss s = .ok (oss, is, s') → NoOut is
  | [], s, s', oss, is, h => by
      simp only [operands, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact NoOut.nil
  | xs :: rest, s, s', oss, is, h => by
      simp only [operands] at h
      split at h
      · cases h
      next os is₁ s₁ hxs =>
      split at h
      · cases h
      next oss' is₂ s₂ hrest =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact (nativeExprs_noOut xs _ _ _ _ hxs).append (operands_noOut rest _ _ _ _ hrest)

/-- A witness call's code has no `output`. -/
theorem witnessCall_noOut {guard : Expr} {outs : List (Var × IrType × Option Range)}
    {s s' : State} {is : List Instr} (h : witnessCall typed guard outs s = .ok ((), is, s')) :
    NoOut is := by
  unfold witnessCall at h
  split at h
  · cases h
  next g is₁ s₁ he =>
  split at h
  · cases h
  next rs s₂ hreads =>
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, -⟩ := h
  have hg : NoOut is₁ := by
    split at he
    · exact coerced_noOut (fun _ _ _ h' => expr_noOut _ _ _ _ _ _ h') he
    · exact expr_noOut _ _ _ _ _ _ he
  exact hg.append (reads_noOut true _ _ _ _ _ hreads)

/-- A ledger statement's code has no `output`. -/
theorem ledgerCall_noOut {guard : Expr} {rds : List (Var × IrType × List Var)}
    {ops : List (Impact.Op Expr)} {s s' : State} {is : List Instr}
    (h : ledgerCall typed guard rds ops s = .ok ((), is, s')) : NoOut is := by
  unfold ledgerCall at h
  split at h
  · cases h
  next g is₁ s₁ he =>
  split at h
  · cases h
  next rs s₂ hreads =>
  split at h
  · cases h
  next oss os s₃ hops =>
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, -⟩ := h
  have hg : NoOut is₁ := by
    split at he
    · exact coerced_noOut (fun _ _ _ h' => expr_noOut _ _ _ _ _ _ h') he
    · exact expr_noOut _ _ _ _ _ _ he
  refine ((hg.append (ledgerReads_noOut _ _ _ _ _ hreads)).append
    (operands_noOut _ _ _ _ _ hops)).append (NoOut.of_forall ?_)
  intro i hi vals
  obtain ⟨os', -, rfl⟩ := List.mem_map.1 hi
  simp

/-- A statement's code has no `output`. -/
theorem stmt_noOut {st : Stmt} {s s' : State} {is : List Instr}
    (h : stmt typed st s = .ok ((), is, s')) : NoOut is := by
  cases st with
  | bind v hint e | bindVal v hint e =>
    simp only [stmt] at h
    split at h
    · cases h
    next o is₁ s₁ he =>
    split at h
    · cases h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    first
    | exact coerced_noOut (fun _ _ _ h' => expr_noOut _ _ _ _ _ _ h') he
    | exact expr_noOut _ _ _ _ _ _ he
  | assert cond msg =>
    simp only [stmt] at h
    split at h
    · cases h
    next o is₁ s₁ he =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    exact (expr_noOut _ _ _ _ _ _ he).append
      (NoOut.cons (by unfold assertOne; split <;> simp) NoOut.nil)
  | constrain e r =>
    simp only [stmt] at h
    split at h
    · split at h
      · cases h
      next o is₁ s₁ he =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact (expr_noOut _ _ _ _ _ _ he).append (NoOut.cons (by simp) NoOut.nil)
    split at h
    · split at h
      · cases h
      next oa is₁ s₁ ha =>
      split at h
      · cases h
      next ob is₂ s₂ hb =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact ((coerced_noOut (fun _ _ _ h' => expr_noOut _ _ _ _ _ _ h') ha).append
        (expr_noOut _ _ _ _ _ _ hb)).append
        (NoOut.cons (by simp) NoOut.nil)
    split at h
    · cases h
    next o is₁ s₁ he =>
    have hc := constrain_noOut o r s₁
    generalize constrain o r s₁ = c at h hc
    obtain ⟨cs, s₂⟩ := c
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    exact (expr_noOut _ _ _ _ _ _ he).append hc
  | constrainEq a b =>
    simp only [stmt] at h
    split at h
    · cases h
    next oa is₁ s₁ ha =>
    split at h
    · cases h
    next ob is₂ s₂ hb =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    exact ((expr_noOut _ _ _ _ _ _ ha).append (expr_noOut _ _ _ _ _ _ hb)).append
      (NoOut.cons (by simp) NoOut.nil)
  | unpack op input outs =>
    simp only [stmt] at h
    split at h
    · cases h
    next o is₁ s₁ he =>
    split at h
    · cases h
    next us s₂ hu =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    exact (expr_noOut _ _ _ _ _ _ he).append (unpack_noOut hu)
  | witness guard name args outs shape | witnessTyped guard name args outs shape =>
    exact witnessCall_noOut h
  | ledger guard rds ops | ledgerTyped guard rds ops => exact ledgerCall_noOut h

/-- A body's code has no `output`. -/
theorem stmts_noOut : ∀ (sts : List Stmt) (s s' : State) (is : List Instr),
    stmts typed sts s = .ok ((), is, s') → NoOut is
  | [], s, s', is, h => by
      simp only [stmts, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact NoOut.nil
  | st :: rest, s, s', is, h => by
      simp only [stmts] at h
      split at h
      · cases h
      next is₁ s₁ hst =>
      split at h
      · cases h
      next is₂ s₂ hrest =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact (stmt_noOut hst).append (stmts_noOut rest _ _ _ hrest)

/-- `exprs` yields one operand per expression. -/
theorem exprs_length : ∀ (xs : List Expr) (s s' : State) (os : List Operand) (is : List Instr),
    exprs typed xs s = .ok (os, is, s') → os.length = xs.length
  | [], s, s', os, is, h => by simp only [exprs] at h; cases h; rfl
  | x :: xs, s, s', os, is, h => by
      simp only [exprs] at h
      split at h
      · cases h
      split at h
      · cases h
      next xs' is2 s2 hxs =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      simp [exprs_length xs _ _ _ _ hxs]

/-- The emitted circuit's only `output` lists exactly its declared outputs. -/
theorem outputsDeclared_emitted (ins : List (Ident × IrType)) (tys : List IrType) (cc : Bool)
    (body tail : List Instr) (outs : List Operand) (hb : NoOut body) (ht : NoOut tail)
    (hl : outs.length = tys.length) :
    Zkir.IrSource.outputsDeclared
      { inputs := ins, outputs := tys, commCommitment := cc,
        instructions := (body ++ tail ++ if outs.isEmpty then [] else [Instr.output outs]).toArray } =
      true := by
  simp only [Zkir.IrSource.outputsDeclared, List.all_toArray, List.all_eq_true]
  intro i hi
  rcases List.mem_append.1 hi with hi | hi
  · rcases List.mem_append.1 hi with hi | hi
    · cases i <;> first | rfl | exact absurd hi (hb _)
    · cases i <;> first | rfl | exact absurd hi (ht _)
  · split at hi
    · cases hi
    · simp only [List.mem_singleton] at hi
      subst hi
      simp [hl]

/-- Code without an `output` runs the same whatever the declared output types,
    and what follows it runs from where it stops. -/
theorem execTyped_append_noOut (p : Prims) (tys : List IrType) :
    ∀ (is₁ is₂ : List Instr) (σ : Zkir.State), NoOut is₁ →
      Zkir.execTyped p tys (is₁ ++ is₂) σ = (exec p is₁ σ).bind (Zkir.execTyped p tys is₂)
  | [], _, _, _ => rfl
  | i :: is, is₂, σ, h => by
      have hi : ∀ vals, i ≠ .output vals := fun vals he => h vals (he ▸ List.mem_cons_self)
      have ih := fun σ' => execTyped_append_noOut p tys is is₂ σ'
        (fun vals hm => h vals (List.mem_cons_of_mem _ hm))
      cases i <;> first
        | exact absurd rfl (hi _)
        | (simp only [List.cons_append, Zkir.execTyped, Zkir.exec, Option.bind_eq_bind]
           cases Zkir.Instr.step p σ _ <;> simp [ih])

/-! ## Circuit outputs -/

/-- The outputs have no encoding when one of their expressions has no value. -/
theorem evalOutputs_none (p : Prims) (env : Env) : ∀ outs : List (Expr × IrType),
    Expr.evalValList p env (outs.map Prod.fst) = none → evalOutputs p env outs = none
  | [], h => by simp [Expr.evalValList] at h
  | (e, .wire .native) :: rest, h => by
      simp only [List.map_cons, Expr.evalValList, Option.bind_eq_bind] at h
      simp only [evalOutputs, Expr.eval, Option.bind_eq_bind]
      cases hv : e.evalVal p env with
      | none => rfl
      | some v =>
        have hr : Expr.evalValList p env (rest.map Prod.fst) = none := by
          cases hr : Expr.evalValList p env (rest.map Prod.fst) <;> simp_all
        rw [evalOutputs_none p env rest hr]
        simp only [Option.bind_some]
        cases v.asNative <;> rfl
  | (e, .wire .bool) :: rest, h | (e, .wire .byte) :: rest, h | (e, .wire (.point _)) :: rest, h
  | (e, .wire .jubjubScalar) :: rest, h | (e, .wire (.foreignField _ _)) :: rest, h
  | (e, .bytes _) :: rest, h => by
      simp only [List.map_cons, Expr.evalValList, Option.bind_eq_bind] at h
      simp only [evalOutputs, Option.bind_eq_bind]
      cases hv : e.evalVal p env with
      | none => rfl
      | some v =>
        have hr : Expr.evalValList p env (rest.map Prod.fst) = none := by
          cases hr : Expr.evalValList p env (rest.map Prod.fst) <;> simp_all
        rw [evalOutputs_none p env rest hr]
        simp only [Option.bind_some]
        split
        · cases encodeVal p v <;> rfl
        · rfl

/-- The `output` instruction, on operands holding the values of the output
    expressions, yields the encoding the IR gives the outputs. -/
theorem outputVals_eq (p : Prims) (env : Env) (m : Memory) :
    ∀ (outs : List (Expr × IrType)) (os : List Operand) (vs : List Value),
      Expr.evalValList p env (outs.map Prod.fst) = some vs → resolves m os = some vs →
      Zkir.outputValsTyped p m (outs.map Prod.snd) os = evalOutputs p env outs
  | [], os, vs, h, hr => by
      cases h
      cases os with
      | nil => rfl
      | cons o os => obtain ⟨_, _, _, _, h'⟩ := resolves_cons_inv hr; cases h'
  | (e, t) :: rest, os, vs, h, hr => by
      simp only [List.map_cons, Expr.evalValList, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨v, hv, vs', hvs, rfl⟩ := h
      cases os with
      | nil => cases hr
      | cons o os =>
        obtain ⟨_, _, ho, hos, h'⟩ := resolves_cons_inv hr
        cases h'
        have ih := outputVals_eq p env m rest os vs' hvs hos
        rcases t with (_ | _ | _ | _ | _ | _) | n <;>
          simp only [List.map_cons, Zkir.outputValsTyped, evalOutputs, Expr.eval, ho, hv, ih,
            Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        · cases v <;> simp [Value.typeMatches, encodeVal] <;>
            (cases evalOutputs p env rest <;> rfl)

/-! ## The emitter preserves semantics -/

/-- The ZKIR emitted for a circuit, run by Midnight's evaluator, gives exactly
    what the IR semantics gives: the same outputs and public inputs, or failure
    on both sides. -/
theorem circuitCore_correct (p : Zkir.Prims) (c : IR.Circuit) (src : Zkir.IrSource)
    (h : Emit.circuitCore c = .ok src) (inputs priv pub : List Fr) :
    src.run p inputs priv pub = c.run p inputs priv pub := by
  simp only [circuitCore] at h
  split at h
  · cases h
  next ins s₀ hin =>
  split at h
  · cases h
  next body s₁ hbody =>
  split at h
  · cases h
  next outs tail s₂ houts =>
  simp only [Except.ok.injEq] at h
  subst h
  have hnb := stmts_noOut _ _ _ _ hbody
  have hnt := exprs_noOut _ _ _ _ _ houts
  have hlen : outs.length = c.outputs.length := by
    simpa using exprs_length _ _ _ _ _ houts
  have hdecl := outputsDeclared_emitted ins (c.outputs.map Prod.snd) c.commCommitment body tail outs
    hnb hnt (by simpa using hlen)
  obtain ⟨hI₁, hI₂⟩ := inputs_spec p c.inputs {} s₀ ins (fun _ => .native 0) (fun _ => none) inputs
    hin (Inv.empty p _)
  simp only [Zkir.IrSource.run, hdecl, Circuit.run, List.toList_toArray,
    execTyped_append_noOut p _ _ _ _ (hnb.append hnt), exec_append]
  cases hb : IR.bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => simp [hI₁.1 hb]
  | some env =>
  cases hz : Zkir.bindInputsTyped p (fun _ => none) ins inputs with
  | none => simp [hI₁.2 hz] at hb
  | some m =>
  have hn := c.bindInputs_typedVars hb
  have hS := stmts_spec p c.typedVars c.body.toList _ s₁ body { env, priv, pub }
    { mem := m, priv, pub } hbody
    ⟨(hI₂ env m hb hz).congr (Nat.le_refl _) rfl rfl, rfl, rfl, rfl, rfl⟩ hn c.typedDefs_typedVars
  simp only [Option.bind_some, Bind.bind, Bool.not_true, Bool.false_eq_true, ite_false]
  cases hA : execAll p c.body.toList { env, priv, pub } <;>
    cases hZ : exec p body { mem := m, priv, pub } <;> rw [hA, hZ] at hS
  · rfl
  · exact hS.elim
  · exact hS.elim
  rename_i ρ₁ σ₁
  simp only [Option.bind_some]
  have hn₁ := execAll_nativesExcept c.body.toList _ ρ₁ hn c.typedDefs_typedVars hA
  obtain ⟨f, k⟩ := exprs_spec p c.typedVars (c.outputs.map Prod.fst) s₁ outs tail s₂ houts ρ₁.env σ₁
    hS.inv hn₁
  cases hv : Expr.evalValList p ρ₁.env (c.outputs.map Prod.fst) with
  | none => simp [f hv, evalOutputs_none p _ _ hv]
  | some vs =>
  obtain ⟨m₂, he₂, -, -, hres, -⟩ := k vs hv
  rw [he₂, Option.bind_some]
  have hov := outputVals_eq p ρ₁.env m₂ c.outputs outs vs hv hres
  have hout : Zkir.execTyped p (c.outputs.map Prod.snd)
      (if outs.isEmpty then [] else [Instr.output outs]) { σ₁ with mem := m₂ } =
      (evalOutputs p ρ₁.env c.outputs).map fun xs => { σ₁ with mem := m₂, outputs := xs } := by
    have ho := hS.outputs
    cases outs with
    | nil =>
      have hnil : c.outputs = [] := List.eq_nil_of_length_eq_zero hlen.symm
      rw [hnil]
      cases σ₁
      simp_all [Zkir.execTyped, evalOutputs]
    | cons o os =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, Zkir.execTyped, hov,
        Option.bind_eq_bind, ho, List.nil_append]
      cases evalOutputs p ρ₁.env c.outputs <;> rfl
  rw [hout]
  cases evalOutputs p ρ₁.env c.outputs <;> simp [hS.priv, hS.pub, hS.groups]

end Damp.Emit
