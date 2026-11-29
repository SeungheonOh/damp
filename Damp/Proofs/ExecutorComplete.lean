/-
The executor fails only when it must.

`Damp/Proofs/Executor.lean` shows that a call the executor completes is one
the circuit accepts. This file shows the other direction: if the executor
gives up, then either

* it could not get a usable answer from a witness or from the ledger
  (`Trouble`): the oracle refused, answered with the wrong number of values,
  or the question itself could not be formed; or
* no proof was possible anyway: the circuit rejects every pair of transcripts
  that begins with what the executor had recorded so far, followed by the
  answer it had just been given.

So the executor never abandons a call that could still have been proved from
the answers it was given.
-/
import Damp.Proofs.Executor

set_option linter.unusedSimpArgs false

namespace Damp.Exec
open Damp.IR
open Damp.Zkir (Prims Group Outcome)

variable {ω σ : Type}

/-- How many field elements the results of a typed witness call take. -/
def typedWidth (outs : List (Var × Zkir.IrType × Option Range)) : Nat :=
  (outs.map fun o => o.2.1.encodedWidth).sum

/-- How many field elements the reads of a typed ledger statement take. -/
def ledgerTypedWidth (reads : List (Var × Zkir.IrType × List Var)) : Nat :=
  (reads.map fun r => r.2.1.encodedWidth).sum

/-- Every value in a ledger answer for typed reads encodes back to the field
    elements it was decoded from. -/
def ReadsBack (p : Prims) : List (Var × Zkir.IrType × List Var) → List Fr → Prop
  | [], _ => True
  | (_, ty, _) :: rest, xs =>
      (∀ val fs, Zkir.decodeVal p ty (xs.take ty.encodedWidth) = some val → Zkir.encodeVal p val = some fs →
        fs = xs.take ty.encodedWidth) ∧
      ReadsBack p rest (xs.drop ty.encodedWidth)

/-- The executor could not get a usable answer for this statement: a question
    it had to ask could not be formed, was refused, or came back with the wrong
    number of values. -/
def Trouble (p : Prims) (O : Oracles ω σ) (s : State ω σ) : Stmt → Prop
  | .witness guard name args outs _ =>
      ∃ g, guard.eval p s.env = some g ∧
        ((outs.isEmpty = true ∧ g = 1) ∨ (outs.isEmpty = false ∧ asBool g = some true)) ∧
        (Expr.evalList p s.env args = none ∨
          ∃ argVals, Expr.evalList p s.env args = some argVals ∧
            (O.witness name argVals s.private_ s.ledger = none ∨
              ∃ vals ps ls, O.witness name argVals s.private_ s.ledger = some (vals, ps, ls) ∧
                vals.length ≠ outs.length))
  | .ledger guard reads ops =>
      ∃ g, guard.eval p s.env = some g ∧ (reads.isEmpty && ops.isEmpty) = false ∧
        asBool g = some true ∧
        (request p s.env ops = none ∨
          ∃ req, request p s.env ops = some req ∧
            (O.ledger req s.ledger = none ∨
              ∃ vals ls, O.ledger req s.ledger = some (vals, ls) ∧ vals.length ≠ reads.length))
  | .witnessTyped guard name args outs _ =>
      ∃ g, guard.eval p s.env = some g ∧
        ((outs.isEmpty = true ∧ g = 1) ∨ (outs.isEmpty = false ∧ asBool g = some true)) ∧
        (encodeArgList p s.env args = none ∨
          ∃ argVals, encodeArgList p s.env args = some argVals ∧
            (O.witness name argVals s.private_ s.ledger = none ∨
              ∃ vals ps ls, O.witness name argVals s.private_ s.ledger = some (vals, ps, ls) ∧
                vals.length ≠ typedWidth outs))
  | .ledgerTyped guard reads ops =>
      ∃ g, guard.eval p s.env = some g ∧ (reads.isEmpty && ops.isEmpty) = false ∧
        asBool g = some true ∧
        (request p s.env ops = none ∨
          ∃ req, request p s.env ops = some req ∧
            (O.ledger req s.ledger = none ∨
              ∃ vals ls, O.ledger req s.ledger = some (vals, ls) ∧
                (vals.length ≠ ledgerTypedWidth reads ∨ ¬ ReadsBack p reads vals)))
  | _ => False

/-- What the oracle answered at this statement, if the executor asked and got
    an answer: a witness's values for the private transcript, the ledger's
    reads for the public one. Empty otherwise. -/
def answer (p : Prims) (O : Oracles ω σ) (s : State ω σ) : Stmt → List Fr × List Fr
  | .witness guard name args outs _ =>
      match guard.eval p s.env with
      | some g =>
          if outs.isEmpty then ([], [])
          else
            match asBool g with
            | some true =>
                match Expr.evalList p s.env args with
                | some argVals =>
                    match O.witness name argVals s.private_ s.ledger with
                    | some (vals, _) => (vals, [])
                    | none => ([], [])
                | none => ([], [])
            | _ => ([], [])
      | none => ([], [])
  | .ledger guard reads ops =>
      match guard.eval p s.env with
      | some g =>
          if reads.isEmpty && ops.isEmpty then ([], [])
          else
            match asBool g with
            | some true =>
                match request p s.env ops with
                | some req =>
                    match O.ledger req s.ledger with
                    | some (vals, _) => ([], vals)
                    | none => ([], [])
                | none => ([], [])
            | _ => ([], [])
      | none => ([], [])
  | .witnessTyped guard name args outs _ =>
      match guard.eval p s.env with
      | some g =>
          if outs.isEmpty then ([], [])
          else
            match asBool g with
            | some true =>
                match encodeArgList p s.env args with
                | some argVals =>
                    match O.witness name argVals s.private_ s.ledger with
                    | some (vals, _) => (vals, [])
                    | none => ([], [])
                | none => ([], [])
            | _ => ([], [])
      | none => ([], [])
  | .ledgerTyped guard reads ops =>
      match guard.eval p s.env with
      | some g =>
          if reads.isEmpty && ops.isEmpty then ([], [])
          else
            match asBool g with
            | some true =>
                match request p s.env ops with
                | some req =>
                    match O.ledger req s.ledger with
                    | some (vals, _) => ([], vals)
                    | none => ([], [])
                | none => ([], [])
            | _ => ([], [])
      | none => ([], [])
  | _ => ([], [])

/-- The circuit rejects this statement on every pair of transcripts that begins
    with the oracle's answer. -/
def Rejects (p : Prims) (O : Oracles ω σ) (s : State ω σ) (st : Stmt) : Prop :=
  ∀ tp tq, st.exec p { env := s.env, priv := (answer p O s st).1 ++ tp,
                       pub := (answer p O s st).2 ++ tq, groups := s.groups } = none

/-! ## Answers the circuit rejects -/

/-- If values of the right number cannot be assigned, the circuit rejects any
    transcript that begins with them: one of them fails its range check. -/
theorem assign_none_readAll :
    ∀ (outs : List (Var × Option Range)) (env : Env) (vals : List Fr),
      assign env outs vals = none → vals.length = outs.length →
      ∀ tail, readAll true env outs (vals ++ tail) = none
  | [], env, [], h, _, _ => by simp [assign] at h
  | [], env, _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, env, [], _, hlen, _ => by simp at hlen
  | (v, range) :: rest, env, x :: xs, h, hlen, tail => by
      simp only [assign] at h
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [readAll, List.cons_append, Zkir.readOne, ite_true, Option.bind_eq_bind,
        Option.bind_some]
      cases range with
      | none =>
          simp only at h
          simp only [Option.pure_def, Option.bind_some]
          exact assign_none_readAll rest _ xs h hlen tail
      | some r =>
          simp only at h
          by_cases hh : r.holds x
          · simp only [hh, ite_true] at h
            simp only [hh, ite_true, Option.pure_def, Option.bind_some]
            exact assign_none_readAll rest _ xs h hlen tail
          · simp [hh]

/-- If the zeros of a skipped statement cannot be assigned, the circuit rejects
    whatever the transcripts are. -/
theorem assign_zeros_none :
    ∀ (outs : List (Var × Option Range)) (env : Env),
      assign env outs (outs.map fun _ => 0) = none →
      ∀ stream, readAll false env outs stream = none
  | [], env, h, _ => by simp [assign] at h
  | (v, range) :: rest, env, h, stream => by
      simp only [List.map_cons, assign] at h
      simp only [readAll, Zkir.readOne, Bool.false_eq_true, ite_false, Option.bind_eq_bind,
        Option.bind_some]
      cases range with
      | none =>
          simp only at h
          simp only [Option.pure_def, Option.bind_some]
          exact assign_zeros_none rest _ h stream
      | some r =>
          simp only at h
          by_cases hh : r.holds 0
          · simp only [hh, ite_true] at h
            simp only [hh, ite_true, Option.pure_def, Option.bind_some]
            exact assign_zeros_none rest _ h stream
          · simp [hh]

/-- If typed results of the right width cannot be assigned, the circuit rejects
    any transcript that begins with them: one fails to decode or its range check. -/
theorem assignTyped_none_readAllTyped (p : Prims) :
    ∀ (outs : List (Var × Zkir.IrType × Option Range)) (env : Env) (vals : List Fr),
      assignTyped p env outs vals = none → vals.length = typedWidth outs →
      ∀ tail, readAllTyped p true env outs (vals ++ tail) = none
  | [], env, [], h, _, _ => by simp [assignTyped] at h
  | [], env, _ :: _, _, hlen, _ => by simp [typedWidth] at hlen
  | (v, ty, range) :: rest, env, vals, h, hlen, tail => by
      simp only [typedWidth, List.map_cons, List.sum_cons] at hlen
      by_cases ht : ty = .wire .native
      · subst ht
        have hw : (Zkir.IrType.wire .native).encodedWidth = 1 := rfl
        cases vals with
        | nil => simp only [hw, List.length_nil] at hlen; omega
        | cons x xs =>
            simp only [hw, List.length_cons] at hlen
            simp only [assignTyped, Option.bind_eq_bind] at h
            simp only [readAllTyped, List.cons_append, Zkir.readVal, Zkir.readOne, ite_true,
              Option.bind_eq_bind, Option.bind_some, Option.pure_def]
            have hlen' : xs.length = typedWidth rest := by simp [typedWidth]; omega
            cases range with
            | none => exact assignTyped_none_readAllTyped p rest _ xs h hlen' tail
            | some r =>
                simp only at h ⊢
                by_cases hh : r.holds x
                · simp only [hh, ite_true, Option.pure_def, Option.bind_some] at h ⊢
                  exact assignTyped_none_readAllTyped p rest _ xs h hlen' tail
                · simp [hh]
      · rw [assignTyped_nonnative p env ht] at h
        simp only [readAllTyped, Option.bind_eq_bind]
        rw [readVal_active_nonnative p ht]
        have hle : ty.encodedWidth ≤ vals.length := by omega
        have hlen1 : ¬ vals.length < ty.encodedWidth := by omega
        have hlen' : ¬ (vals ++ tail).length < ty.encodedWidth := by simp; omega
        have htake : (vals ++ tail).take ty.encodedWidth = vals.take ty.encodedWidth :=
          List.take_append_of_le_length hle
        have hdrop : (vals ++ tail).drop ty.encodedWidth = vals.drop ty.encodedWidth ++ tail :=
          List.drop_append_of_le_length hle
        have hrest : (vals.drop ty.encodedWidth).length = typedWidth rest := by
          simp [typedWidth]; omega
        simp only [hlen1, ite_false] at h
        simp only [hlen', ite_false, htake, hdrop]
        cases hval : Zkir.decodeVal p ty (vals.take ty.encodedWidth) with
        | none => rfl
        | some val =>
            simp only [hval, Option.bind_eq_bind, Option.bind_some] at h
            simp only [Option.map_some, Option.bind_some]
            cases range with
            | none => exact assignTyped_none_readAllTyped p rest _ _ h hrest tail
            | some r =>
                cases val
                all_goals first | rfl | skip
                rename_i x
                by_cases hh : r.holds x
                · simp only [hh, ite_true, Option.pure_def, Option.bind_some] at h ⊢
                  exact assignTyped_none_readAllTyped p rest _ _ h hrest tail
                · simp [hh]

/-- If typed ledger reads of the right width that read back cannot be assigned,
    the circuit rejects any transcript that begins with them. -/
theorem assignLedgerTyped_none_readLedgerTyped (p : Prims) :
    ∀ (reads : List (Var × Zkir.IrType × List Var)) (env : Env) (vals : List Fr),
      assignLedgerTyped p env reads vals = none → vals.length = ledgerTypedWidth reads →
      ReadsBack p reads vals →
      ∀ tail, readLedgerTyped p true env reads (vals ++ tail) = none
  | [], env, [], h, _, _, _ => by simp [assignLedgerTyped] at h
  | [], env, _ :: _, _, hlen, _, _ => by simp [ledgerTypedWidth] at hlen
  | (v, ty, encVars) :: rest, env, vals, h, hlen, hrb, tail => by
      simp only [ledgerTypedWidth, List.map_cons, List.sum_cons] at hlen
      simp only [ReadsBack] at hrb
      by_cases ht : ty = .wire .native
      · subst ht
        have hw : (Zkir.IrType.wire .native).encodedWidth = 1 := rfl
        cases vals with
        | nil => simp only [hw, List.length_nil] at hlen; omega
        | cons x xs =>
            simp only [hw, List.length_cons] at hlen
            have hlen' : xs.length = ledgerTypedWidth rest := by simp [ledgerTypedWidth]; omega
            have hrb' : ReadsBack p rest xs := by simpa [hw] using hrb.2
            simp only [assignLedgerTyped] at h
            simp only [readLedgerTyped, List.cons_append, Zkir.readVal, Zkir.readOne, ite_true,
              Option.bind_eq_bind, Option.bind_some, Option.pure_def]
            have hb : (Zkir.IrType.wire .native == Zkir.IrType.native) = true := rfl
            by_cases hev : encVars = [v]
            · subst hev
              simp only [hb, beq_self_eq_true, Bool.and_self, ite_true] at h ⊢
              exact assignLedgerTyped_none_readLedgerTyped p rest _ xs h hlen' hrb' tail
            · have hne : (encVars == [v]) = false := by simpa using hev
              simp only [hne, Bool.false_eq_true, ite_false, hb, Bool.true_and] at h ⊢
              simp only [Zkir.encodeVal, Option.bind_some, List.length_singleton]
              split at h
              · next hl =>
                have hl' : encVars.length = 1 := by simpa using hl
                simp only [hl', ite_true]
                exact assignLedgerTyped_none_readLedgerTyped p rest _ xs h hlen' hrb' tail
              · next hl =>
                have hl' : ¬ encVars.length = 1 := by simpa using hl
                simp [hl']
      · have hb : (ty == Zkir.IrType.native) = false := by
          cases ty with
          | wire w => cases w <;> first | exact absurd rfl ht | rfl
          | bytes n => rfl
        have hasn : assignLedgerTyped p env ((v, ty, encVars) :: rest) vals =
            if vals.length < ty.encodedWidth then none
            else (do
              let slice := vals.take ty.encodedWidth
              let val ← Zkir.decodeVal p ty slice
              let fs ← Zkir.encodeVal p val
              if fs == slice && encVars.length == fs.length then
                assignLedgerTyped p ((encVars.zip fs).foldl (fun e (w, f) => e.set w f) (env.setVal v val))
                  rest (vals.drop ty.encodedWidth)
              else none) := by
          cases ty with
          | wire w => cases w <;> first | exact absurd rfl ht | (cases vals <;> simp only [assignLedgerTyped])
          | bytes n => cases vals <;> simp only [assignLedgerTyped]
        rw [hasn] at h
        simp only [readLedgerTyped, Option.bind_eq_bind]
        rw [readVal_active_nonnative p ht]
        have hle : ty.encodedWidth ≤ vals.length := by omega
        have hlen1 : ¬ vals.length < ty.encodedWidth := by omega
        have hlen' : ¬ (vals ++ tail).length < ty.encodedWidth := by simp; omega
        have htake : (vals ++ tail).take ty.encodedWidth = vals.take ty.encodedWidth :=
          List.take_append_of_le_length hle
        have hdrop : (vals ++ tail).drop ty.encodedWidth = vals.drop ty.encodedWidth ++ tail :=
          List.drop_append_of_le_length hle
        have hrest : (vals.drop ty.encodedWidth).length = ledgerTypedWidth rest := by
          simp [ledgerTypedWidth]; omega
        simp only [hlen1, ite_false] at h
        simp only [hlen', ite_false, htake, hdrop]
        cases hval : Zkir.decodeVal p ty (vals.take ty.encodedWidth) with
        | none => rfl
        | some val =>
            simp only [hval, Option.bind_eq_bind, Option.bind_some] at h
            simp only [Option.map_some, Option.bind_some, hb, Bool.false_and, Bool.false_eq_true, ite_false]
            cases hfs : Zkir.encodeVal p val with
            | none => rfl
            | some fs =>
                have hfs' : fs = vals.take ty.encodedWidth := hrb.1 val fs hval hfs
                simp only [hfs, Option.bind_eq_bind, Option.bind_some, hfs', beq_self_eq_true, Bool.true_and] at h ⊢
                split at h
                · next hl =>
                  have hl' : encVars.length = (vals.take ty.encodedWidth).length := by simpa using hl
                  simp only [hl', ite_true]
                  exact assignLedgerTyped_none_readLedgerTyped p rest _ _ h hrest hrb.2 tail
                · next hl =>
                  have hl' : ¬ encVars.length = (vals.take ty.encodedWidth).length := by simpa using hl
                  rw [ite_eq_right_iff.mpr fun h => absurd h hl']

/-! ## One statement -/

/-- If the executor fails at a statement, it had trouble with an oracle, or the
    circuit rejects every transcript that begins with what the oracle answered. -/
theorem step_none (p : Prims) (O : Oracles ω σ) (s : State ω σ) (st : Stmt)
    (h : step p O s st = none) : Trouble p O s st ∨ Rejects p O s st := by
  unfold Rejects
  cases st with
  | bind v hint e =>
      refine .inr (fun tp tq => ?_)
      simp only [step] at h
      cases hx : e.eval p s.env with
      | none => simp [Stmt.exec, hx]
      | some x => simp [hx] at h
  | assert cond msg =>
      refine .inr (fun tp tq => ?_)
      simp only [step] at h
      cases hx : cond.eval p s.env with
      | none => simp [Stmt.exec, hx]
      | some x =>
          simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
          cases hb : asBool x with
          | none => simp [Stmt.exec, hx, hb]
          | some b =>
              cases b with
              | false => simp [Stmt.exec, hx, hb]
              | true => simp [hb] at h
  | constrain e r =>
      refine .inr (fun tp tq => ?_)
      simp only [step] at h
      cases hx : e.eval p s.env with
      | none => simp [Stmt.exec, hx]
      | some x =>
          simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
          by_cases hh : r.holds x
          · simp [hh] at h
          · simp [Stmt.exec, hx, hh]
  | witness guard name args outs shape =>
      simp only [step] at h
      cases hx : guard.eval p s.env with
      | none => exact .inr (fun tp tq => by simp [Stmt.exec, hx])
      | some g =>
          simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
          by_cases hempty : outs.isEmpty
          · -- Nothing to read: only the oracle can make this fail.
            simp only [hempty, ite_true] at h
            by_cases hg : g = 1
            · simp only [hg, ite_true] at h
              left
              refine ⟨g, hx, .inl ⟨hempty, hg⟩, ?_⟩
              cases hargs : Expr.evalList p s.env args with
              | none => exact .inl rfl
              | some argVals =>
                  refine .inr ⟨argVals, rfl, ?_⟩
                  simp only [hargs, Option.bind_some] at h
                  cases hw : O.witness name argVals s.private_ s.ledger with
                  | none => exact .inl rfl
                  | some res =>
                      obtain ⟨vals, ps', ls'⟩ := res
                      simp only [hw, Option.bind_some] at h
                      refine .inr ⟨vals, ps', ls', rfl, ?_⟩
                      have hlen : outs.length = 0 := by
                        cases outs with
                        | nil => rfl
                        | cons _ _ => simp at hempty
                      by_cases hv : vals.isEmpty
                      · simp [hv] at h
                      · rw [hlen]
                        cases vals with
                        | nil => simp at hv
                        | cons _ _ => simp
            · simp [hg] at h
          · simp only [hempty, Bool.false_eq_true, ite_false] at h
            have hne : outs.isEmpty = false := by simpa using hempty
            cases hb : asBool g with
            | none => exact .inr (fun tp tq => by simp [Stmt.exec, hx, hempty, hb])
            | some active =>
                simp only [hb, Option.bind_some] at h
                cases active with
                | true =>
                    simp only [ite_true] at h
                    cases hargs : Expr.evalList p s.env args with
                    | none => exact .inl ⟨g, hx, .inr ⟨hne, hb⟩, .inl hargs⟩
                    | some argVals =>
                        simp only [hargs, Option.bind_some] at h
                        cases hw : O.witness name argVals s.private_ s.ledger with
                        | none => exact .inl ⟨g, hx, .inr ⟨hne, hb⟩, .inr ⟨argVals, hargs, .inl hw⟩⟩
                        | some res =>
                            obtain ⟨vals, ps', ls'⟩ := res
                            simp only [hw, Option.bind_some] at h
                            cases ha : assign s.env outs vals with
                            | some env' => simp [ha] at h
                            | none =>
                                by_cases hlen : vals.length = outs.length
                                · -- The witness answered, and its answer fails a range check.
                                  refine .inr (fun tp tq => ?_)
                                  have hans : answer p O s (.witness guard name args outs shape)
                                      = (vals, []) := by
                                    simp [answer, hx, hempty, hb, hargs, hw]
                                  rw [hans]
                                  simp [Stmt.exec, hx, hempty, hb,
                                    assign_none_readAll outs s.env vals ha hlen tp]
                                · exact .inl ⟨g, hx, .inr ⟨hne, hb⟩,
                                    .inr ⟨argVals, hargs, .inr ⟨vals, ps', ls', hw, hlen⟩⟩⟩
                | false =>
                    simp only [Bool.false_eq_true, ite_false] at h
                    cases ha : assign s.env outs (outs.map fun _ => 0) with
                    | some env' => simp [ha] at h
                    | none =>
                        refine .inr (fun tp tq => ?_)
                        have hans : answer p O s (.witness guard name args outs shape)
                            = ([], []) := by
                          simp [answer, hx, hempty, hb]
                        rw [hans]
                        simp [Stmt.exec, hx, hempty, hb, assign_zeros_none outs s.env ha tp]
  | ledger guard reads ops =>
      simp only [step] at h
      cases hx : guard.eval p s.env with
      | none => exact .inr (fun tp tq => by simp [Stmt.exec, hx])
      | some g =>
          simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
          by_cases hempty : (reads.isEmpty && ops.isEmpty) = true
          · simp [hempty] at h
          · simp only [hempty, Bool.false_eq_true, ite_false] at h
            have hne : (reads.isEmpty && ops.isEmpty) = false := by simpa using hempty
            cases hb : asBool g with
            | none => exact .inr (fun tp tq => by simp [Stmt.exec, hx, hempty, hb])
            | some active =>
                simp only [hb, Option.bind_some] at h
                cases active with
                | true =>
                    simp only [ite_true] at h
                    cases hreq : request p s.env ops with
                    | none => exact .inl ⟨g, hx, hne, hb, .inl hreq⟩
                    | some req =>
                        simp only [hreq, Option.bind_some] at h
                        cases hl : O.ledger req s.ledger with
                        | none => exact .inl ⟨g, hx, hne, hb, .inr ⟨req, hreq, .inl hl⟩⟩
                        | some res =>
                            obtain ⟨vals, ls'⟩ := res
                            simp only [hl, Option.bind_some] at h
                            cases ha : assign s.env (reads.map fun v => (v, none)) vals with
                            | none =>
                                by_cases hlen : vals.length = reads.length
                                · refine .inr (fun tp tq => ?_)
                                  have hans : answer p O s (.ledger guard reads ops) = ([], vals) := by
                                    simp [answer, hx, hempty, hb, hreq, hl]
                                  rw [hans]
                                  have := assign_none_readAll _ s.env vals ha (by simpa using hlen) tq
                                  simp [Stmt.exec, hx, hempty, hb, this]
                                · exact .inl ⟨g, hx, hne, hb,
                                    .inr ⟨req, hreq, .inr ⟨vals, ls', hl, hlen⟩⟩⟩
                            | some env' =>
                                simp only [ha, Option.bind_some] at h
                                cases hg : ledgerGroups p env' true ops with
                                | some gs => simp [hg] at h
                                | none =>
                                    -- The ledger answered, and an operand then fails to evaluate.
                                    refine .inr (fun tp tq => ?_)
                                    have hans : answer p O s (.ledger guard reads ops) = ([], vals) := by
                                      simp [answer, hx, hempty, hb, hreq, hl]
                                    rw [hans]
                                    simp [Stmt.exec, hx, hempty, hb, hg,
                                      assign_readAll _ s.env vals env' ha tq]
                | false =>
                    simp only [Bool.false_eq_true, ite_false] at h
                    cases ha : assign s.env (reads.map fun v => (v, none)) (reads.map fun _ => 0) with
                    | none =>
                        have ha' : assign s.env (reads.map fun v => (v, (none : Option Range)))
                            ((reads.map fun v => (v, (none : Option Range))).map fun _ => 0) = none := by
                          rw [List.map_map]; exact ha
                        refine .inr (fun tp tq => ?_)
                        have hans : answer p O s (.ledger guard reads ops) = ([], []) := by
                          simp [answer, hx, hempty, hb]
                        rw [hans]
                        simp [Stmt.exec, hx, hempty, hb, assign_zeros_none _ s.env ha' tq]
                    | some env' =>
                        simp only [ha, Option.bind_some] at h
                        have ha' : assign s.env (reads.map fun v => (v, (none : Option Range)))
                            ((reads.map fun v => (v, (none : Option Range))).map fun _ => 0)
                              = some env' := by
                          rw [List.map_map]; exact ha
                        cases hg : ledgerGroups p env' false ops with
                        | some gs => simp [hg] at h
                        | none =>
                            refine .inr (fun tp tq => ?_)
                            have hans : answer p O s (.ledger guard reads ops) = ([], []) := by
                              simp [answer, hx, hempty, hb]
                            rw [hans]
                            simp [Stmt.exec, hx, hempty, hb, hg,
                              assign_zeros_readAll _ s.env env' ha' tq]
  | bindVal v hint e =>
      refine .inr (fun tp tq => ?_)
      simp only [step] at h
      cases hx : e.evalVal p s.env with
      | none => simp [Stmt.exec, hx]
      | some x => simp [hx] at h
  | constrainEq a b =>
      refine .inr (fun tp tq => ?_)
      simp only [step] at h
      cases ha : a.evalVal p s.env with
      | none => simp [Stmt.exec, ha]
      | some va =>
          cases hb : b.evalVal p s.env with
          | none => simp [Stmt.exec, ha, hb]
          | some vb =>
              by_cases he : va = vb
              · simp [ha, hb, he] at h
              · simp [Stmt.exec, ha, hb, he]
  | unpack op inp outs =>
      refine .inr (fun tp tq => ?_)
      simp only [step] at h
      cases hx : inp.evalVal p s.env with
      | none => simp [Stmt.exec, hx]
      | some x =>
          cases hv : op.eval p x with
          | none => simp [Stmt.exec, hx, hv]
          | some vs =>
              by_cases hl : outs.length = vs.length
              · simp [hx, hv, hl] at h
              · simp [Stmt.exec, hx, hv, hl]
  | witnessTyped guard name args outs shape =>
      simp only [step] at h
      cases hx : guard.eval p s.env with
      | none => exact .inr (fun tp tq => by simp [Stmt.exec, hx])
      | some g =>
          simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
          by_cases hempty : outs.isEmpty
          · simp only [hempty, ite_true] at h
            by_cases hg : g = 1
            · simp only [hg, ite_true] at h
              left
              refine ⟨g, hx, .inl ⟨hempty, hg⟩, ?_⟩
              cases hargs : encodeArgList p s.env args with
              | none => exact .inl rfl
              | some argVals =>
                  refine .inr ⟨argVals, rfl, ?_⟩
                  simp only [hargs, Option.bind_some] at h
                  cases hw : O.witness name argVals s.private_ s.ledger with
                  | none => exact .inl rfl
                  | some res =>
                      obtain ⟨vals, ps', ls'⟩ := res
                      simp only [hw, Option.bind_some] at h
                      refine .inr ⟨vals, ps', ls', rfl, ?_⟩
                      have hlen : typedWidth outs = 0 := by
                        cases outs with
                        | nil => rfl
                        | cons _ _ => simp at hempty
                      by_cases hv : vals.isEmpty
                      · simp [hv] at h
                      · rw [hlen]
                        cases vals with
                        | nil => simp at hv
                        | cons _ _ => simp
            · simp [hg] at h
          · simp only [hempty, Bool.false_eq_true, ite_false] at h
            have hne : outs.isEmpty = false := by simpa using hempty
            cases hb : asBool g with
            | none => exact .inr (fun tp tq => by simp [Stmt.exec, hx, hempty, hb])
            | some active =>
                simp only [hb, Option.bind_some] at h
                cases active with
                | true =>
                    simp only [ite_true] at h
                    cases hargs : encodeArgList p s.env args with
                    | none => exact .inl ⟨g, hx, .inr ⟨hne, hb⟩, .inl hargs⟩
                    | some argVals =>
                        simp only [hargs, Option.bind_some] at h
                        cases hw : O.witness name argVals s.private_ s.ledger with
                        | none => exact .inl ⟨g, hx, .inr ⟨hne, hb⟩, .inr ⟨argVals, hargs, .inl hw⟩⟩
                        | some res =>
                            obtain ⟨vals, ps', ls'⟩ := res
                            simp only [hw, Option.bind_some] at h
                            cases ha : assignTyped p s.env outs vals with
                            | some env' => simp [ha] at h
                            | none =>
                                by_cases hlen : vals.length = typedWidth outs
                                · refine .inr (fun tp tq => ?_)
                                  have hans : answer p O s (.witnessTyped guard name args outs shape)
                                      = (vals, []) := by
                                    simp [answer, hx, hempty, hb, hargs, hw]
                                  rw [hans]
                                  simp [Stmt.exec, hx, hempty, hb,
                                    assignTyped_none_readAllTyped p outs s.env vals ha hlen tp]
                                · exact .inl ⟨g, hx, .inr ⟨hne, hb⟩,
                                    .inr ⟨argVals, hargs, .inr ⟨vals, ps', ls', hw, hlen⟩⟩⟩
                | false =>
                    simp only [Bool.false_eq_true, ite_false] at h
                    cases ha : readAllTyped p false s.env outs [] with
                    | some r => simp [ha] at h
                    | none =>
                        refine .inr (fun tp tq => ?_)
                        have hans : answer p O s (.witnessTyped guard name args outs shape)
                            = ([], []) := by
                          simp [answer, hx, hempty, hb]
                        rw [hans]
                        simp [Stmt.exec, hx, hempty, hb, readAllTyped_inactive p outs s.env tp, ha]
  | ledgerTyped guard reads ops =>
      simp only [step] at h
      cases hx : guard.eval p s.env with
      | none => exact .inr (fun tp tq => by simp [Stmt.exec, hx])
      | some g =>
          simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
          by_cases hempty : (reads.isEmpty && ops.isEmpty) = true
          · simp [hempty] at h
          · simp only [hempty, Bool.false_eq_true, ite_false] at h
            have hne : (reads.isEmpty && ops.isEmpty) = false := by simpa using hempty
            cases hb : asBool g with
            | none => exact .inr (fun tp tq => by simp [Stmt.exec, hx, hempty, hb])
            | some active =>
                simp only [hb, Option.bind_some] at h
                cases active with
                | true =>
                    simp only [ite_true] at h
                    cases hreq : request p s.env ops with
                    | none => exact .inl ⟨g, hx, hne, hb, .inl hreq⟩
                    | some req =>
                        simp only [hreq, Option.bind_some] at h
                        cases hl : O.ledger req s.ledger with
                        | none => exact .inl ⟨g, hx, hne, hb, .inr ⟨req, hreq, .inl hl⟩⟩
                        | some res =>
                            obtain ⟨vals, ls'⟩ := res
                            simp only [hl, Option.bind_some] at h
                            have hans : answer p O s (.ledgerTyped guard reads ops) = ([], vals) := by
                              simp [answer, hx, hempty, hb, hreq, hl]
                            cases ha : assignLedgerTyped p s.env reads vals with
                            | none =>
                                by_cases hok : vals.length = ledgerTypedWidth reads ∧ ReadsBack p reads vals
                                · refine .inr (fun tp tq => ?_)
                                  rw [hans]
                                  have := assignLedgerTyped_none_readLedgerTyped p reads s.env vals ha hok.1
                                    hok.2 tq
                                  simp [Stmt.exec, hx, hempty, hb, this]
                                · refine .inl ⟨g, hx, hne, hb, .inr ⟨req, hreq, .inr ⟨vals, ls', hl, ?_⟩⟩⟩
                                  by_cases h1 : vals.length = ledgerTypedWidth reads
                                  · exact .inr fun h2 => hok ⟨h1, h2⟩
                                  · exact .inl h1
                            | some env' =>
                                simp only [ha, Option.bind_some] at h
                                cases hg : ledgerGroups p env' true ops with
                                | some gs => simp [hg] at h
                                | none =>
                                    refine .inr (fun tp tq => ?_)
                                    rw [hans]
                                    simp [Stmt.exec, hx, hempty, hb, hg,
                                      assignLedgerTyped_readLedgerTyped p reads s.env vals env' ha tq]
                | false =>
                    simp only [Bool.false_eq_true, ite_false] at h
                    have hans : answer p O s (.ledgerTyped guard reads ops) = ([], []) := by
                      simp [answer, hx, hempty, hb]
                    cases ha : readLedgerTyped p false s.env reads [] with
                    | none =>
                        refine .inr (fun tp tq => ?_)
                        rw [hans]
                        simp [Stmt.exec, hx, hempty, hb, readLedgerTyped_inactive p reads s.env tq, ha]
                    | some r =>
                        obtain ⟨env', rest⟩ := r
                        simp only [ha, Option.bind_some] at h
                        cases hg : ledgerGroups p env' false ops with
                        | some gs => simp [hg] at h
                        | none =>
                            refine .inr (fun tp tq => ?_)
                            rw [hans]
                            simp [Stmt.exec, hx, hempty, hb, hg, readLedgerTyped_inactive p reads s.env tq, ha]

/-! ## A whole body -/

/-- The executor completed the statements before `st` and then stopped at it
    for a reason `Why`. -/
def StoppedAt (p : Prims) (O : Oracles ω σ) (stmts : List Stmt) (s : State ω σ)
    (Why : State ω σ → Stmt → Prop) : Prop :=
  ∃ pre st post mid, stmts = pre ++ st :: post ∧ steps p O pre s = some mid ∧ Why mid st

/-- If the executor fails in a list of statements, it stopped at one of them,
    either in trouble with an oracle or because the circuit rejects the answer. -/
theorem steps_none (p : Prims) (O : Oracles ω σ) :
    ∀ (stmts : List Stmt) (s : State ω σ), steps p O stmts s = none →
      StoppedAt p O stmts s (fun mid st => Trouble p O mid st ∨ Rejects p O mid st)
  | [], s, h => by simp [steps] at h
  | st :: rest, s, h => by
      simp only [steps] at h
      cases hst : step p O s st with
      | none => exact ⟨[], st, rest, s, rfl, rfl, step_none p O s st hst⟩
      | some mid =>
          simp only [hst, Option.bind_eq_bind, Option.bind_some] at h
          obtain ⟨pre, st', post, mid', heq, hpre, hwhy⟩ := steps_none p O rest mid h
          exact ⟨st :: pre, st', post, mid', by simp [heq], by simp [steps, hst, hpre], hwhy⟩

/-- Running two lists of statements in a row. -/
theorem execAll_append (p : Prims) :
    ∀ (a b : List Stmt) (s : RunState),
      execAll p (a ++ b) s = (execAll p a s).bind (execAll p b)
  | [], b, s => rfl
  | st :: a, b, s => by
      simp only [List.cons_append, execAll]
      cases st.exec p s with
      | none => rfl
      | some s' => simp [execAll_append p a b s']

/-! ## A whole call -/

/-- Why a call failed. -/
inductive Failure (p : Prims) (O : Oracles ω σ) (c : Circuit) (inputs : List Fr)
    (private_ : ω) (ledger : σ) : Prop where
  /-- The inputs are not the circuit's: it rejects them whatever the transcripts. -/
  | inputs (h : ∀ priv pub, c.run p inputs priv pub = none)
  /-- A witness or the ledger gave no usable answer at statement `st`, after
      the statements `pre` had completed. -/
  | trouble (env : Env) (pre : List Stmt) (st : Stmt) (post : List Stmt) (mid : State ω σ)
      (henv : bindInputs p (fun _ => .native 0) c.inputs inputs = some env)
      (hbody : c.body.toList = pre ++ st :: post)
      (hpre : steps p O pre { env, private_, ledger } = some mid)
      (h : Trouble p O mid st)
  /-- The circuit rejects every private transcript and every sequence of ledger
      reads that begin with what the executor had recorded (`mid.priv`,
      `mid.pub`) followed by what the oracle then answered at statement `st`. -/
  | rejected (env : Env) (pre : List Stmt) (st : Stmt) (post : List Stmt) (mid : State ω σ)
      (henv : bindInputs p (fun _ => .native 0) c.inputs inputs = some env)
      (hbody : c.body.toList = pre ++ st :: post)
      (hpre : steps p O pre { env, private_, ledger } = some mid)
      (h : ∀ tp tq, c.run p inputs (mid.priv ++ (answer p O mid st).1 ++ tp)
                                    (mid.pub ++ (answer p O mid st).2 ++ tq) = none)
  /-- Every statement completed, and the circuit rejects everything that begins
      with the complete record: an output could not be evaluated. -/
  | outputs (env : Env) (s' : State ω σ)
      (henv : bindInputs p (fun _ => .native 0) c.inputs inputs = some env)
      (hbody : steps p O c.body.toList { env, private_, ledger } = some s')
      (h : ∀ tp tq, c.run p inputs (s'.priv ++ tp) (s'.pub ++ tq) = none)

/-- **The executor fails only when it must.** If a call fails, then the
    executor had trouble getting a usable answer from a witness or the ledger,
    or the circuit rejects every transcript that begins with exactly what the
    executor had recorded and been answered: no proof was possible. -/
theorem run_none (p : Prims) (O : Oracles ω σ) (c : Circuit) (inputs : List Fr)
    (private_ : ω) (ledger : σ) (h : run p O c inputs private_ ledger = none) :
    Failure p O c inputs private_ ledger := by
  simp only [run] at h
  cases henv : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => exact .inputs (fun priv pub => by simp [Circuit.run, henv])
  | some env =>
      simp only [henv, Option.bind_eq_bind, Option.bind_some] at h
      cases hs : steps p O c.body.toList { env, private_, ledger } with
      | none =>
          obtain ⟨pre, st, post, mid, hbody, hpre, hwhy⟩ := steps_none p O c.body.toList _ hs
          rcases hwhy with ht | hrej
          · exact .trouble env pre st post mid henv hbody hpre ht
          · refine .rejected env pre st post mid henv hbody hpre (fun tp tq => ?_)
            obtain ⟨dp, dq, hp, hq, hsim⟩ := steps_sim p O pre _ mid hpre
            simp only [List.nil_append] at hp hq
            simp only [Circuit.run, henv, Option.bind_eq_bind, Option.bind_some, hbody,
              execAll_append, hp, hq, List.append_assoc]
            have := hsim ((answer p O mid st).1 ++ tp) ((answer p O mid st).2 ++ tq)
            rw [this]
            simp only [Option.bind_some, execAll]
            rw [hrej tp tq]
            rfl
      | some s' =>
          simp only [hs, Option.bind_some] at h
          cases hout : evalOutputs p s'.env c.outputs with
          | some outputs => simp [hout] at h
          | none =>
              refine .outputs env s' henv hs (fun tp tq => ?_)
              obtain ⟨dp, dq, hp, hq, hsim⟩ := steps_sim p O c.body.toList _ s' hs
              simp only [List.nil_append] at hp hq
              simp only [Circuit.run, henv, Option.bind_eq_bind, Option.bind_some, hp, hq]
              rw [hsim tp tq]
              simp [hout]

end Damp.Exec
