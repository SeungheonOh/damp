/-
Dropping unused bindings preserves every accepted run.

The emitter does not compile a `bind` whose variable nothing later reads and
whose expression cannot fail (`Emit.pruneDeadBinds`). This file proves that a
run the original circuit accepts is accepted by the pruned circuit with the
same outcome (`pruned_run`). It holds whatever the flags say, since a dropped
binding only ever set a variable nothing reads.

The converse needs the flags: an unused binding whose expression fails fails
`Circuit.run`, which evaluates every statement, so it may be dropped only when
it cannot fail. That direction, and with it `(pruned c).run = c.run`, is
`pruned_run_eq` in `Damp/Proofs/Shipped.lean`, from the soundness of the
facts `Bounds.totalB` reasons with.
-/
import Damp.Compile.Emit
import Damp.IR.Semantics
import Damp.Proofs.Optimize.Simplify

set_option linter.unusedSimpArgs false

namespace Damp.Emit
open Damp.IR
open Damp.Zkir (Prims Group Outcome Value IrType)

/-- Two environments give the same value to every variable in `L`. -/
def Agree (L : List Var) (e₁ e₂ : Env) : Prop := ∀ v, v ∈ L → e₁ v = e₂ v

theorem Agree.mono {L L' : List Var} {e₁ e₂ : Env} (h : Agree L e₁ e₂) (sub : ∀ v, v ∈ L' → v ∈ L) :
    Agree L' e₁ e₂ := fun v hv => h v (sub v hv)

theorem Agree.left {A B : List Var} {e₁ e₂ : Env} (h : Agree (A ++ B) e₁ e₂) : Agree A e₁ e₂ :=
  h.mono fun _ hv => List.mem_append_left _ hv

theorem Agree.right {A B : List Var} {e₁ e₂ : Env} (h : Agree (A ++ B) e₁ e₂) : Agree B e₁ e₂ :=
  h.mono fun _ hv => List.mem_append_right _ hv

/-- Setting the same variable to the same value keeps environments in agreement. -/
theorem Agree.setVal {L : List Var} {e₁ e₂ : Env} (h : Agree L e₁ e₂) (v : Var) (x : Value) :
    Agree L (e₁.setVal v x) (e₂.setVal v x) := by
  intro w hw
  simp only [Env.setVal]
  split
  · rfl
  · exact h w hw

/-- Setting the same variable to the same field element keeps environments in agreement. -/
theorem Agree.set {L : List Var} {e₁ e₂ : Env} (h : Agree L e₁ e₂) (v : Var) (x : Fr) :
    Agree L (e₁.set v x) (e₂.set v x) := h.setVal v (.native x)

/-- Setting a variable outside `L` on one side keeps agreement on `L`. -/
theorem Agree.set_left {L : List Var} {e₁ e₂ : Env} (h : Agree L e₁ e₂) (v : Var) (x : Fr)
    (hv : v ∉ L) : Agree L (e₁.set v x) e₂ := by
  intro w hw
  simp only [Env.set, Env.setVal]
  split
  · next heq => exact absurd (heq ▸ hw) hv
  · exact h w hw

/-- Setting the same variables to the same values keeps environments in agreement. -/
theorem Agree.foldl_setVal {L : List Var} : ∀ (ps : List (Var × Value)) {e₁ e₂ : Env},
    Agree L e₁ e₂ → Agree L (ps.foldl (fun e (w, x) => e.setVal w x) e₁)
      (ps.foldl (fun e (w, x) => e.setVal w x) e₂)
  | [], _, _, h => h
  | (w, x) :: ps, _, _, h => Agree.foldl_setVal ps (h.setVal w x)

/-! ## An expression's value depends only on the variables in it -/

theorem evalVal_congr (p : Prims) {e₁ e₂ : Env} (e : Expr) (h : Agree e.vars e₁ e₂) :
    e.evalVal p e₁ = e.evalVal p e₂ := Expr.evalVal_congr_vars p e h

theorem eval_congr (p : Prims) {e₁ e₂ : Env} (e : Expr) (h : Agree e.vars e₁ e₂) :
    e.eval p e₁ = e.eval p e₂ := Expr.eval_congr_vars p e h

theorem evalList_congr (p : Prims) {e₁ e₂ : Env} (xs : List Expr)
    (h : Agree (Expr.varsList xs) e₁ e₂) : Expr.evalList p e₁ xs = Expr.evalList p e₂ xs :=
  Expr.evalList_congr_vars p xs h

theorem varsList_eq_flatMap : ∀ xs : List Expr, Expr.varsList xs = xs.flatMap Expr.vars
  | [] => rfl
  | x :: xs => by simp [Expr.varsList, varsList_eq_flatMap xs]

/-- The outputs depend only on the variables in them. -/
theorem evalOutputs_congr (p : Prims) {e₁ e₂ : Env} :
    ∀ outs : List (Expr × IrType), Agree (outs.flatMap (·.1.vars)) e₁ e₂ →
      evalOutputs p e₁ outs = evalOutputs p e₂ outs
  | [], _ => rfl
  | (e, .wire .native) :: rest, h => by
      have h' : Agree (e.vars ++ rest.flatMap (·.1.vars)) e₁ e₂ := by simpa using h
      simp only [evalOutputs, eval_congr p e h'.left, evalOutputs_congr p rest h'.right]
  | (e, .wire .bool) :: rest, h | (e, .wire .byte) :: rest, h | (e, .wire (.point _)) :: rest, h
  | (e, .wire .jubjubScalar) :: rest, h | (e, .wire (.foreignField _ _)) :: rest, h
  | (e, .bytes _) :: rest, h => by
      have h' : Agree (e.vars ++ rest.flatMap (·.1.vars)) e₁ e₂ := by simpa using h
      simp only [evalOutputs, evalVal_congr p e h'.left, evalOutputs_congr p rest h'.right]

/-! ## Native reads are typed reads

A `witness` or `ledger` statement runs as its typed twin with every value
native (`typedOut`, `typedRead`), so each is treated once, in typed form. -/

/-- A typed read of native values is a native read. -/
theorem readAllTyped_typedOut (p : Prims) (active : Bool) :
    ∀ (outs : List (Var × Option Range)) (env : Env) (l : List Fr),
      readAllTyped p active env (outs.map typedOut) l = readAll active env outs l
  | [], _, _ => rfl
  | (v, r) :: outs, env, l => by
      simp only [List.map_cons, typedOut, readAllTyped, readAll, Zkir.readVal, Option.bind_eq_bind,
        Option.pure_def]
      cases Zkir.readOne active l with
      | none => rfl
      | some xl =>
        simp only [Option.bind_some]
        cases r with
        | none => exact readAllTyped_typedOut p active outs _ _
        | some r => rw [readAllTyped_typedOut p active outs]; rfl

/-- A typed ledger read of native values that are their own encoding is a native read. -/
theorem readLedgerTyped_typedRead (p : Prims) (active : Bool) :
    ∀ (rds : List Var) (env : Env) (l : List Fr),
      readLedgerTyped p active env (rds.map typedRead) l =
        readAll active env (rds.map fun v => (v, none)) l
  | [], _, _ => rfl
  | v :: rds, env, l => by
      have hb : (IrType.native == IrType.native && [v] == [v]) = true := by
        rw [Bool.and_eq_true]; exact ⟨rfl, by simp⟩
      simp only [List.map_cons, typedRead, readLedgerTyped, readAll, Zkir.readVal,
        Option.bind_eq_bind, Option.pure_def, hb, ite_true]
      cases Zkir.readOne active l with
      | none => rfl
      | some xl => exact readLedgerTyped_typedRead p active rds _ _

/-- A witness call runs as the typed call with native results. -/
theorem exec_witness (p : Prims) (s : RunState) (guard : Expr) (name : String) (args : List Expr)
    (outs : List (Var × Option Range)) (shape : Shape) :
    (Stmt.witness guard name args outs shape).exec p s =
      (Stmt.witnessTyped guard name args (outs.map typedOut) shape).exec p s := by
  simp only [Stmt.exec, readAllTyped_typedOut, List.isEmpty_map]

/-- A ledger statement runs as the typed statement with native reads. -/
theorem exec_ledger (p : Prims) (s : RunState) (guard : Expr) (rds : List Var)
    (ops : List (Impact.Op Expr)) :
    (Stmt.ledger guard rds ops).exec p s =
      (Stmt.ledgerTyped guard (rds.map typedRead) ops).exec p s := by
  simp only [Stmt.exec, readLedgerTyped_typedRead, List.isEmpty_map]

/-! ## Statements -/

/-- Reads that set the same variables to the same values, and no others, keep
    environments in agreement and leave the same stream. -/
theorem agree_of_pair {L vs : List Var} {e₁ e₂ : Env} {r₁ r₂ : Option (Env × List Fr)}
    (h : Agree L e₁ e₂)
    (hp : OptRel (fun a b => a.2 = b.2 ∧ (∀ w ∈ vs, a.1 w = b.1 w) ∧
      (∀ w, w ∉ vs → a.1 w = e₁ w ∧ b.1 w = e₂ w)) r₁ r₂) {e₁' : Env} {rest : List Fr}
    (hr : r₁ = some (e₁', rest)) : ∃ e₂', r₂ = some (e₂', rest) ∧ Agree L e₁' e₂' := by
  subst hr
  cases r₂ with
  | none => exact hp.elim
  | some b =>
    obtain ⟨e₂', rest'⟩ := b
    obtain ⟨hs, hin, hout⟩ := hp
    refine ⟨e₂', by rw [show rest = rest' from hs], fun w hw => ?_⟩
    by_cases hm : w ∈ vs
    · exact hin w hm
    · exact (hout w hm).1.trans ((h w hw).trans (hout w hm).2.symm)

/-- Reading into agreeing environments gives agreeing environments and the same stream. -/
theorem readAll_congr {L : List Var} (active : Bool)
    (outs : List (Var × Option Range)) (e₁ e₂ : Env) (stream : List Fr) (e₁' : Env) (rest : List Fr)
    (h : Agree L e₁ e₂) (hr : readAll active e₁ outs stream = some (e₁', rest)) :
    ∃ e₂', readAll active e₂ outs stream = some (e₂', rest) ∧ Agree L e₁' e₂' :=
  agree_of_pair h (readAll_pair active outs e₁ e₂ stream) hr

/-- `readAll_congr` for typed reads. -/
theorem readAllTyped_congr {L : List Var} (p : Prims) (active : Bool)
    (outs : List (Var × IrType × Option Range)) (e₁ e₂ : Env) (stream : List Fr) (e₁' : Env)
    (rest : List Fr) (h : Agree L e₁ e₂)
    (hr : readAllTyped p active e₁ outs stream = some (e₁', rest)) :
    ∃ e₂', readAllTyped p active e₂ outs stream = some (e₂', rest) ∧ Agree L e₁' e₂' :=
  agree_of_pair h (readAllTyped_pair p active outs e₁ e₂ stream) hr

/-- `readAll_congr` for typed ledger reads. -/
theorem readLedgerTyped_congr {L : List Var} (p : Prims) (active : Bool)
    (reads : List (Var × IrType × List Var)) (e₁ e₂ : Env) (stream : List Fr) (e₁' : Env)
    (rest : List Fr) (h : Agree L e₁ e₂)
    (hr : readLedgerTyped p active e₁ reads stream = some (e₁', rest)) :
    ∃ e₂', readLedgerTyped p active e₂ reads stream = some (e₂', rest) ∧ Agree L e₁' e₂' :=
  agree_of_pair h (readLedgerTyped_pair p active reads e₁ e₂ stream) hr

/-- The public inputs of a ledger statement depend only on the variables in its operands. -/
theorem ledgerGroups_congr (p : Prims) {e₁ e₂ : Env} (active : Bool) :
    ∀ ops : List (Impact.Op Expr),
      Agree (ops.flatMap fun op => (op.encode Expr.const).flatMap Expr.vars) e₁ e₂ →
      ledgerGroups p e₁ active ops = ledgerGroups p e₂ active ops
  | [], _ => rfl
  | op :: ops, h => by
      have h' : Agree ((op.encode Expr.const).flatMap Expr.vars ++
          ops.flatMap fun op => (op.encode Expr.const).flatMap Expr.vars) e₁ e₂ := by
        simpa using h
      simp only [ledgerGroups]
      rw [evalList_congr p _ (by rw [varsList_eq_flatMap]; exact h'.left),
        ledgerGroups_congr p active ops h'.right]

/-- `stmt_congr` for a typed witness call. -/
theorem witnessTyped_congr (p : Prims) {L : List Var} {guard : Expr} {name : String}
    {args : List Expr} {outs : List (Var × IrType × Option Range)} {shape : Shape} {e₁ e₂ : Env}
    {priv pub : List Fr} {groups : List Group} {s₁ : RunState}
    (h : Agree (guard.vars ++ Expr.varsList args ++ L) e₁ e₂)
    (hrun : (Stmt.witnessTyped guard name args outs shape).exec p { env := e₁, priv, pub, groups }
      = some s₁) :
    ∃ e₂', (Stmt.witnessTyped guard name args outs shape).exec p { env := e₂, priv, pub, groups }
        = some { env := e₂', priv := s₁.priv, pub := s₁.pub, groups := s₁.groups } ∧
      Agree (guard.vars ++ Expr.varsList args ++ L) s₁.env e₂' := by
  simp only [Stmt.exec] at hrun ⊢
  rw [← eval_congr p guard h.left.left]
  cases hx : guard.eval p e₁ with
  | none => simp [hx] at hrun
  | some g =>
      simp only [hx, Option.bind_eq_bind, Option.bind_some] at hrun ⊢
      by_cases hempty : outs.isEmpty
      · simp only [hempty, ite_true, Option.pure_def, Option.some.injEq] at hrun ⊢
        subst hrun
        exact ⟨e₂, rfl, h⟩
      · simp only [hempty, Bool.false_eq_true, ite_false] at hrun ⊢
        cases hb : asBool g with
        | none => simp [hb] at hrun
        | some active =>
            simp only [hb, Option.bind_some] at hrun ⊢
            cases hr : readAllTyped p active e₁ outs priv with
            | none => simp [hr] at hrun
            | some res =>
                obtain ⟨e₁', priv'⟩ := res
                simp only [hr, Option.bind_some, Option.pure_def, Option.some.injEq] at hrun
                subst hrun
                obtain ⟨e₂', hr₂, hag⟩ := readAllTyped_congr p active outs e₁ e₂ priv e₁' priv' h hr
                exact ⟨e₂', by simp [hr₂], hag⟩

/-- `stmt_congr` for a typed ledger statement. -/
theorem ledgerTyped_congr (p : Prims) {L : List Var} {guard : Expr}
    {reads : List (Var × IrType × List Var)} {ops : List (Impact.Op Expr)} {e₁ e₂ : Env}
    {priv pub : List Fr} {groups : List Group} {s₁ : RunState}
    (h : Agree (guard.vars ++ (ops.flatMap fun op => (op.encode Expr.const).flatMap Expr.vars) ++ L)
      e₁ e₂)
    (hrun : (Stmt.ledgerTyped guard reads ops).exec p { env := e₁, priv, pub, groups } = some s₁) :
    ∃ e₂', (Stmt.ledgerTyped guard reads ops).exec p { env := e₂, priv, pub, groups }
        = some { env := e₂', priv := s₁.priv, pub := s₁.pub, groups := s₁.groups } ∧
      Agree (guard.vars ++ (ops.flatMap fun op => (op.encode Expr.const).flatMap Expr.vars) ++ L)
        s₁.env e₂' := by
  simp only [Stmt.exec] at hrun ⊢
  rw [← eval_congr p guard h.left.left]
  cases hx : guard.eval p e₁ with
  | none => simp [hx] at hrun
  | some g =>
      simp only [hx, Option.bind_eq_bind, Option.bind_some] at hrun ⊢
      by_cases hempty : (reads.isEmpty && ops.isEmpty) = true
      · simp only [hempty, ite_true, Option.pure_def, Option.some.injEq] at hrun ⊢
        subst hrun
        exact ⟨e₂, rfl, h⟩
      · simp only [hempty, Bool.false_eq_true, ite_false] at hrun ⊢
        cases hb : asBool g with
        | none => simp [hb] at hrun
        | some active =>
            simp only [hb, Option.bind_some] at hrun ⊢
            cases hr : readLedgerTyped p active e₁ reads pub with
            | none => simp [hr] at hrun
            | some res =>
                obtain ⟨e₁', pub'⟩ := res
                simp only [hr, Option.bind_some] at hrun
                obtain ⟨e₂', hr₂, hag⟩ :=
                  readLedgerTyped_congr p active reads e₁ e₂ pub e₁' pub' h hr
                have hgroups : ledgerGroups p e₁' active ops = ledgerGroups p e₂' active ops :=
                  ledgerGroups_congr p active ops hag.left.right
                cases hgr : ledgerGroups p e₁' active ops with
                | none => simp [hgr] at hrun
                | some gs =>
                    simp only [hgr, Option.bind_some, Option.pure_def, Option.some.injEq] at hrun
                    subst hrun
                    exact ⟨e₂', by simp [hr₂, ← hgroups, hgr], hag⟩

/-- A statement run in two environments that agree on what it reads and on `L`
    behaves the same and leaves environments that agree on `L`. -/
theorem stmt_congr (p : Prims) {L : List Var} (st : Stmt) (e₁ e₂ : Env) (priv pub : List Fr)
    (groups : List Group) (s₁ : RunState)
    (h : Agree (uses st ++ L) e₁ e₂)
    (hrun : st.exec p { env := e₁, priv, pub, groups } = some s₁) :
    ∃ e₂', st.exec p { env := e₂, priv, pub, groups }
        = some { env := e₂', priv := s₁.priv, pub := s₁.pub, groups := s₁.groups } ∧
      Agree (uses st ++ L) s₁.env e₂' := by
  cases st with
  | bind v hint e =>
      simp only [Stmt.exec] at hrun ⊢
      have he : e.eval p e₁ = e.eval p e₂ := eval_congr p e (by simpa [uses] using h.left)
      rw [← he]
      cases hx : e.eval p e₁ with
      | none => simp [hx] at hrun
      | some x =>
          simp only [hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at hrun ⊢
          subst hrun
          exact ⟨e₂.set v x, rfl, h.set v x⟩
  | assert cond msg =>
      simp only [Stmt.exec] at hrun ⊢
      have he : cond.eval p e₁ = cond.eval p e₂ := eval_congr p cond (by simpa [uses] using h.left)
      rw [← he]
      cases hx : cond.eval p e₁ with
      | none => simp [hx] at hrun
      | some x =>
          simp only [hx, Option.bind_eq_bind, Option.bind_some] at hrun ⊢
          cases hb : asBool x with
          | none => simp [hb] at hrun
          | some b =>
              simp only [hb, Option.bind_some] at hrun ⊢
              cases b with
              | false => simp at hrun
              | true =>
                  simp only [ite_true, Option.pure_def, Option.some.injEq] at hrun ⊢
                  subst hrun
                  exact ⟨e₂, rfl, h⟩
  | constrain e r =>
      simp only [Stmt.exec] at hrun ⊢
      have he : e.eval p e₁ = e.eval p e₂ := eval_congr p e (by simpa [uses] using h.left)
      rw [← he]
      cases hx : e.eval p e₁ with
      | none => simp [hx] at hrun
      | some x =>
          simp only [hx, Option.bind_eq_bind, Option.bind_some] at hrun ⊢
          by_cases hh : r.holds x
          · simp only [hh, ite_true, Option.pure_def, Option.some.injEq] at hrun ⊢
            subst hrun
            exact ⟨e₂, rfl, h⟩
          · simp [hh] at hrun
  | witness guard name args outs shape =>
      rw [exec_witness] at hrun ⊢
      exact witnessTyped_congr p h hrun
  | ledger guard reads ops =>
      rw [exec_ledger] at hrun ⊢
      exact ledgerTyped_congr p h hrun
  | bindVal v hint e =>
      simp only [Stmt.exec] at hrun ⊢
      rw [← evalVal_congr p e (by simpa [uses] using h.left)]
      cases hx : e.evalVal p e₁ with
      | none => simp [hx] at hrun
      | some x =>
          simp only [hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at hrun ⊢
          subst hrun
          exact ⟨e₂.setVal v x, rfl, h.setVal v x⟩
  | constrainEq a b =>
      simp only [Stmt.exec] at hrun ⊢
      have huses : Agree (a.vars ++ b.vars) e₁ e₂ := h.left
      rw [← evalVal_congr p a huses.left, ← evalVal_congr p b huses.right]
      cases hx : a.evalVal p e₁ <;> cases hy : b.evalVal p e₁ <;>
        simp only [hx, hy, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
          reduceCtorEq] at hrun ⊢
      split at hrun <;> simp only [Option.pure_def, Option.some.injEq, reduceCtorEq] at hrun
      subst hrun
      exact ⟨e₂, by simp_all, h⟩
  | unpack op input outs =>
      simp only [Stmt.exec] at hrun ⊢
      rw [← evalVal_congr p input (by simpa [uses] using h.left)]
      cases hx : input.evalVal p e₁ with
      | none => simp [hx] at hrun
      | some x =>
          simp only [hx, Option.bind_eq_bind, Option.bind_some] at hrun ⊢
          cases hvs : op.eval p x with
          | none => simp [hvs] at hrun
          | some vs =>
              simp only [hvs, Option.bind_some] at hrun ⊢
              split at hrun <;> simp only [Option.pure_def, Option.some.injEq, reduceCtorEq] at hrun
              subst hrun
              exact ⟨_, by simp_all, Agree.foldl_setVal _ h⟩
  | witnessTyped guard name args outs shape => exact witnessTyped_congr p h hrun
  | ledgerTyped guard reads ops => exact ledgerTyped_congr p h hrun

/-! ## Pruning -/

theorem pruneDeadBinds_eq (c : Circuit) :
    (pruneDeadBinds c).toList = (pruneList (annotate (Bounds.init c.inputs []) c.body.toList)
      (c.outputs.flatMap (·.1.vars))).kept := by
  simp [pruneDeadBinds]

/-- Either a step keeps the statement, or it drops a `bind` of a variable
    nothing later reads. -/
theorem pruneStep_cases (s : Stmt × Bounds.UB) (acc : Acc) :
    pruneStep s acc = acc.keep s.1 ∨
      ∃ v hint e, s.1 = .bind v hint e ∧ acc.live.contains v = false ∧
        Bounds.totalB (acc.bools.map (·, 1) ++ s.2) e = true ∧ pruneStep s acc = acc := by
  obtain ⟨st, f⟩ := s
  cases st with
  | bind v hint e =>
      simp only [pruneStep]
      split
      · left; rfl
      · next hc =>
        right
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
        exact ⟨v, hint, e, rfl, by simpa using hc.1, hc.2, rfl⟩
  | _ => left; rfl

/-- Running the kept statements from an environment that agrees on everything
    read from here on reaches a state that agrees on everything read afterwards. -/
theorem pruneList_run (p : Prims) (out : List Var) :
    ∀ (ss : List (Stmt × Bounds.UB)) (e₁ e₂ : Env) (priv pub : List Fr) (groups : List Group) (s₁ : RunState),
      Agree (pruneList ss out).live e₁ e₂ →
      execAll p (ss.map (·.1)) { env := e₁, priv, pub, groups } = some s₁ →
      ∃ e₂', execAll p (pruneList ss out).kept { env := e₂, priv, pub, groups }
          = some { env := e₂', priv := s₁.priv, pub := s₁.pub, groups := s₁.groups } ∧
        Agree out s₁.env e₂'
  | [], e₁, e₂, priv, pub, groups, s₁, h, hrun => by
      simp only [List.map_nil, execAll, Option.some.injEq] at hrun
      subst hrun
      exact ⟨e₂, rfl, h⟩
  | (st, f) :: rest, e₁, e₂, priv, pub, groups, s₁, h, hrun => by
      simp only [List.map_cons, execAll] at hrun
      cases hst : st.exec p { env := e₁, priv, pub, groups } with
      | none => simp [hst] at hrun
      | some mid =>
          simp only [hst, Option.bind_eq_bind, Option.bind_some] at hrun
          have hfold : pruneList ((st, f) :: rest) out = pruneStep (st, f) (pruneList rest out) := rfl
          rw [hfold] at h ⊢
          rcases pruneStep_cases (st, f) (pruneList rest out) with hkeep | ⟨v, hint, e, hst', hv, _, hdrop⟩
          · rw [hkeep] at h ⊢
            obtain ⟨e₂m, hst₂, hag⟩ := stmt_congr p st e₁ e₂ priv pub groups mid h hst
            simp only [Acc.keep, execAll, hst₂, Option.bind_eq_bind, Option.bind_some]
            exact pruneList_run p out rest mid.env e₂m mid.priv mid.pub mid.groups s₁ hag.right hrun
          · simp only at hst'
            subst hst'
            rw [hdrop] at h ⊢
            simp only [Stmt.exec] at hst
            cases hx : e.eval p e₁ with
            | none => simp [hx] at hst
            | some x =>
                simp only [hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                  Option.some.injEq] at hst
                subst hst
                have hnot : v ∉ (pruneList rest out).live := by
                  intro hmem
                  have : (pruneList rest out).live.contains v = true := by simpa using hmem
                  rw [hv] at this
                  exact absurd this (by simp)
                exact pruneList_run p out rest _ e₂ priv pub groups s₁ (h.set_left v x hnot) hrun

/-- The annotations only annotate: the statements are the circuit's. -/
theorem annotate_map : ∀ (f : Bounds.UB) (ss : List Stmt), (annotate f ss).map (·.1) = ss
  | _, [] => rfl
  | f, s :: rest => by simp only [annotate, List.map_cons, annotate_map _ rest]

/-- **Pruning preserves accepted runs.** If the circuit accepts a run, the
    circuit without its unused bindings accepts it with the same outcome. -/
theorem pruned_run (p : Prims) (c : Circuit) (inputs priv pub : List Fr) (o : Outcome)
    (h : c.run p inputs priv pub = some o) : (pruned c).run p inputs priv pub = some o := by
  simp only [Circuit.run] at h ⊢
  cases henv : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => simp [henv] at h
  | some env =>
      have hin : (pruned c).inputs = c.inputs := rfl
      have hout : (pruned c).outputs = c.outputs := rfl
      have hbody : (pruned c).body.toList = (pruneList (annotate (Bounds.init c.inputs [])
          c.body.toList) (c.outputs.flatMap (·.1.vars))).kept := pruneDeadBinds_eq c
      simp only [henv, Option.bind_eq_bind, Option.bind_some, hin, hout, hbody] at h ⊢
      cases hrun : execAll p c.body.toList { env, priv, pub } with
      | none => simp [hrun] at h
      | some s₁ =>
          simp only [hrun, Option.bind_some] at h
          obtain ⟨e₂', hrun₂, hag⟩ := pruneList_run p (c.outputs.flatMap (·.1.vars))
            (annotate (Bounds.init c.inputs []) c.body.toList) env env priv pub [] s₁ (fun _ _ => rfl)
            (by rw [annotate_map]; exact hrun)
          have hgroups : ({ env, priv, pub } : RunState) = { env, priv, pub, groups := [] } := rfl
          rw [hgroups, hrun₂]
          simp only [Option.bind_some]
          have houts : evalOutputs p s₁.env c.outputs = evalOutputs p e₂' c.outputs :=
            evalOutputs_congr p c.outputs hag
          rw [← houts]
          exact h

end Damp.Emit
