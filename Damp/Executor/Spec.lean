/-
The executor, as a definition.

When a user calls a circuit, something on their machine has to run it for
real: evaluate the expressions, ask the witnesses, run the ledger operations
against the current public state, and write down everything the prover needs.
That is the executor. The one that ships is JavaScript
(`executor/src/executor.mjs`); this file says what it must do, in Lean, so
that it can be reasoned about. `Damp/Proofs/Executor.lean` proves that every
call this executor completes is one the circuit accepts, with the transcripts
and public inputs the executor recorded. `test/executor.sh` checks that the
JavaScript executor does the same thing as this definition, step for step.

The two things the executor cannot compute for itself are parameters:

* the witnesses, which run the user's own code against their private state,
  and the runtime's built-in witnesses and cross-contract calls;
* the ledger, Midnight's on-chain virtual machine, which runs the public
  instructions against the contract's state and reports what they read.

A witness is given the ledger state as well as the private state, and returns
both: in the runtime a user's witness is handed the contract's current state
(`WitnessContext.ledger`), and the built-in `createZswapOutput` inserts its
coin's commitment into the call context. What each witness may actually see
and change is not part of this definition; it is stated as hypotheses on the
oracle where it matters (`Damp/Executor/Witnesses.lean`, docs/ledger-model.md,
"What a witness can touch"). The old interface, where a witness sees only the
private state, is the special case `liftWitness`
(`Damp/Executor/Isolated.lean`, `Exec.run_lift`).
-/
import Damp.IR.Semantics

namespace Damp.Exec
open Damp.IR
open Damp.Zkir (Prims Group IrType Value decodeVal encodeVal readVal)

/-- A witness oracle: run the named witness on the field elements of its
    arguments, from a private state and a ledger state; the field elements of
    its result, the private state afterwards and the ledger state afterwards,
    or a refusal (`none`). -/
abbrev WitnessOracle (ω σ : Type) := String → List Fr → ω → σ → Option (List Fr × ω × σ)

/-- A witness oracle that neither sees nor changes the ledger state, given by
    its answers on the private state alone. -/
def liftWitness {ω σ : Type} (w : String → List Fr → ω → Option (List Fr × ω)) : WitnessOracle ω σ :=
  fun n args x l => (w n args x).map fun (r, x') => (r, x', l)

/-- What the executor is given to work with. `ω` is everything off the
    contract's ledger the call carries (the user's private state, the call's
    Zswap local state, the other contracts a call may run), `σ` the public
    ledger state of the contract. Either may refuse (`none`). -/
structure Oracles (ω σ : Type) where
  /-- Run the named witness on its arguments, seeing the private state and the
      ledger state: the field elements of its result, and both states
      afterwards. -/
  witness : WitnessOracle ω σ
  /-- Run on-chain instructions: the field elements they read, in order, and
      the ledger state afterwards. Each `popeq` arrives with an empty result. -/
  ledger : List (Impact.Op Fr) → σ → Option (List Fr × σ)

structure State (ω σ : Type) where
  env : Env
  /-- The private transcript recorded so far: every witness result, in order. -/
  priv : List Fr := []
  /-- The values read from the ledger so far, in order. -/
  pub : List Fr := []
  /-- The public inputs declared so far. -/
  groups : List Group := []
  private_ : ω
  ledger : σ

/-- Bind variables to values, checking each against its range. The counts must match. -/
def assign (env : Env) : List (Var × Option Range) → List Fr → Option Env
  | [], [] => some env
  | (v, range) :: rest, x :: xs =>
      match range with
      | some r => if r.holds x then assign (env.set v x) rest xs else none
      | none => assign (env.set v x) rest xs
  | _, _ => none

/-- Bind typed ZKIR witness outputs from a flat list of field elements, decoding non-native values
    and checking any range checks. As in `readAllTyped`, a range is a check on
    a native value: one attached to a result of another type always fails. -/
def assignTyped (p : Prims) (env : Env) :
    List (Var × IrType × Option Range) → List Fr → Option Env
  | [], [] => some env
  | (v, .wire .native, range) :: rest, x :: tail => do
      match range with
      | some r => if r.holds x then pure () else none
      | none => pure ()
      assignTyped p (env.set v x) rest tail
  | (_v, .wire .native, _) :: _, [] => none
  | (v, ty, range) :: rest, xs => do
      let k := ty.encodedWidth
      if xs.length < k then none
      else do
        let val ← decodeVal p ty (xs.take k)
        match range with
        | some r =>
            match val with
            | .native x => if r.holds x then pure () else none
            | _ => none
        | none => pure ()
        assignTyped p (env.setVal v val) rest (xs.drop k)
  | _, _ => none

/-- Bind typed ledger read variables and their encoded `popeq` variables from a flat list
    of returned field elements, verifying round-trip encoding against the slice. -/
def assignLedgerTyped (p : Prims) (env : Env) :
    List (Var × IrType × List Var) → List Fr → Option Env
  | [], [] => some env
  | (v, ty, encVars) :: rest, xs =>
      match ty with
      | .wire .native =>
          match xs with
          | x :: tail =>
              let env1 := env.setVal v (.native x)
              if encVars == [v] then assignLedgerTyped p env1 rest tail
              else if encVars.length == 1 then
                let env2 := (encVars.zip [x]).foldl (fun e (w, f) => e.set w f) env1
                assignLedgerTyped p env2 rest tail
              else none
          | [] => none
      | _ =>
          let k := ty.encodedWidth
          if xs.length < k then none
          else do
            let slice := xs.take k
            let val ← decodeVal p ty slice
            let fs ← encodeVal p val
            if fs == slice && encVars.length == fs.length then
              let env1 := env.setVal v val
              let env2 := (encVars.zip fs).foldl (fun e (w, f) => e.set w f) env1
              assignLedgerTyped p env2 rest (xs.drop k)
            else none
  | _, _ => none

/-- Evaluate typed witness arguments and flatten them to encoded field elements. -/
def encodeArgList (p : Prims) (env : Env) : List Expr → Option (List Fr)
  | [] => some []
  | e :: es => do
      let v ← e.evalVal p env
      let fs ← encodeVal p v
      let rest ← encodeArgList p env es
      pure (fs ++ rest)

/-- An instruction as it is sent to the ledger: what it reads is not yet known. -/
def blank : Impact.Op Fr → Impact.Op Fr
  | .popeq cached align _ => .popeq cached align []
  | op => op

/-- The instructions of a ledger statement with their operands evaluated. -/
def request (p : Prims) (env : Env) : List (Impact.Op Expr) → Option (List (Impact.Op Fr))
  | [] => some []
  | op :: ops => do
      let op' ← op.mapM (Expr.eval p env)
      let rest ← request p env ops
      pure (blank op' :: rest)

/-- Run one statement. `none` means the call fails. -/
def step (p : Prims) (O : Oracles ω σ) (s : State ω σ) : Stmt → Option (State ω σ)
  | .bind v _ e => do
      let x ← e.eval p s.env
      pure { s with env := s.env.set v x }
  | .bindVal v _ e => do
      let x ← e.evalVal p s.env
      pure { s with env := s.env.setVal v x }
  | .assert cond _ => do
      let c ← cond.eval p s.env
      let c ← asBool c
      if c then pure s else none
  | .constrain e r => do
      let x ← e.eval p s.env
      if r.holds x then pure s else none
  | .constrainEq a b => do
      let va ← a.evalVal p s.env
      let vb ← b.evalVal p s.env
      if va = vb then pure s else none
  | .unpack op inp outs => do
      let v ← inp.evalVal p s.env
      let vs ← op.eval p v
      if outs.length = vs.length then
        pure { s with env := (outs.zip vs).foldl (fun e (w, x) => e.setVal w x) s.env }
      else none
  | .witness guard name args outs _ => do
      let g ← guard.eval p s.env
      if outs.isEmpty then
        -- Nothing for the circuit to read, so the circuit ignores it. It still
        -- runs when its guard holds: such a witness exists to update the
        -- private state.
        if g = 1 then
          let argVals ← Expr.evalList p s.env args
          let (vals, private_, ledger) ← O.witness name argVals s.private_ s.ledger
          if vals.isEmpty then pure { s with private_, ledger } else none
        else pure s
      else
        let active ← asBool g
        if active then
          let argVals ← Expr.evalList p s.env args
          let (vals, private_, ledger) ← O.witness name argVals s.private_ s.ledger
          let env ← assign s.env outs vals
          pure { s with env, private_, ledger, priv := s.priv ++ vals }
        else
          -- Not asked: its results are zero, and nothing is recorded.
          let env ← assign s.env outs (outs.map fun _ => 0)
          pure { s with env }
  | .witnessTyped guard name args outs _ => do
      let g ← guard.eval p s.env
      if outs.isEmpty then
        if g = 1 then
          let argVals ← encodeArgList p s.env args
          let (vals, private_, ledger) ← O.witness name argVals s.private_ s.ledger
          if vals.isEmpty then pure { s with private_, ledger } else none
        else pure s
      else
        let active ← asBool g
        if active then
          let argVals ← encodeArgList p s.env args
          let (vals, private_, ledger) ← O.witness name argVals s.private_ s.ledger
          let env ← assignTyped p s.env outs vals
          pure { s with env, private_, ledger, priv := s.priv ++ vals }
        else
          let (env, _) ← readAllTyped p false s.env outs []
          pure { s with env }
  | .ledger guard reads ops => do
      let g ← guard.eval p s.env
      if reads.isEmpty && ops.isEmpty then pure s
      else
        let active ← asBool g
        if active then
          let req ← request p s.env ops
          let (vals, ledger) ← O.ledger req s.ledger
          let env ← assign s.env (reads.map fun v => (v, none)) vals
          let groups ← ledgerGroups p env true ops
          pure { s with env, ledger, pub := s.pub ++ vals, groups := s.groups ++ groups }
        else
          -- Not run: its reads are zero, and it declares zeroed public inputs.
          let env ← assign s.env (reads.map fun v => (v, none)) (reads.map fun _ => 0)
          let groups ← ledgerGroups p env false ops
          pure { s with env, groups := s.groups ++ groups }
  | .ledgerTyped guard reads ops => do
      let g ← guard.eval p s.env
      if reads.isEmpty && ops.isEmpty then pure s
      else
        let active ← asBool g
        if active then
          let req ← request p s.env ops
          let (vals, ledger) ← O.ledger req s.ledger
          let env ← assignLedgerTyped p s.env reads vals
          let groups ← ledgerGroups p env true ops
          pure { s with env, ledger, pub := s.pub ++ vals, groups := s.groups ++ groups }
        else
          let (env, _) ← readLedgerTyped p false s.env reads []
          let groups ← ledgerGroups p env false ops
          pure { s with env, groups := s.groups ++ groups }

def steps (p : Prims) (O : Oracles ω σ) : List Stmt → State ω σ → Option (State ω σ)
  | [], s => some s
  | stmt :: rest, s => do
      let s' ← step p O s stmt
      steps p O rest s'

/-- What a completed call leaves behind. The first four fields are the proof
    data: with the inputs, they are what the prover is given. -/
structure Result (ω σ : Type) where
  outputs : List Fr
  /-- The private transcript. -/
  priv : List Fr
  /-- The values read from the ledger. -/
  pub : List Fr
  /-- The public inputs, one group per on-chain instruction. -/
  groups : List Group
  private_ : ω
  ledger : σ

/-- Run a circuit on inputs, from a private state and a ledger state. -/
def run (p : Prims) (O : Oracles ω σ) (c : Circuit) (inputs : List Fr) (private_ : ω) (ledger : σ) :
    Option (Result ω σ) := do
  let env ← bindInputs p (fun _ => .native 0) c.inputs inputs
  let s ← steps p O c.body.toList { env, private_, ledger }
  let outputs ← evalOutputs p s.env c.outputs
  pure { outputs, priv := s.priv, pub := s.pub, groups := s.groups,
         private_ := s.private_, ledger := s.ledger }

theorem assign_nativesExcept {typed : List Var} :
    ∀ (outs : List (Var × Option Range)) (env : Env) (vals : List Fr) {env' : Env},
      Env.NativesExcept env typed →
      assign env outs vals = some env' →
      Env.NativesExcept env' typed
  | [], _, [], env', h, ha => by simp [assign] at ha; subst ha; exact h
  | (v, r) :: rest, env, x :: vals, env', h, ha => by
      simp only [assign] at ha
      cases r with
      | none => exact assign_nativesExcept rest (env.set v x) vals (Env.nativesExcept_set h v x) ha
      | some rg =>
          simp only at ha
          split at ha
          · exact assign_nativesExcept rest (env.set v x) vals (Env.nativesExcept_set h v x) ha
          · cases ha
  | [], _, _ :: _, _, _, ha => by simp [assign] at ha
  | _ :: _, _, [], _, _, ha => by simp [assign] at ha

theorem assignTyped_nativesExcept {p : Prims} {typed : List Var} :
    ∀ (outs : List (Var × IrType × Option Range)) (env : Env) (vals : List Fr) {env' : Env},
      Env.NativesExcept env typed →
      (∀ v ty r, (v, ty, r) ∈ outs → (match ty with | .wire .native => none | _ => some v) = none ∨ v ∈ typed) →
      assignTyped p env outs vals = some env' →
      Env.NativesExcept env' typed
  | [], _, [], env', h, _, ha => by simp [assignTyped] at ha; subst ha; exact h
  | [], _, _ :: _, _, _, _, ha => by simp [assignTyped] at ha
  | (v, ty, r) :: rest, env, xs, env', h, hsub, ha => by
      have hsub1 := hsub v ty r (by simp)
      cases ty with
      | wire wt =>
          cases wt with
          | native =>
              cases xs with
              | nil => simp [assignTyped] at ha
              | cons x tail =>
                  simp only [assignTyped] at ha
                  cases r with
                  | none =>
                      exact assignTyped_nativesExcept rest (env.set v x) tail (Env.nativesExcept_set h v x)
                        (fun w t r' hw => hsub w t r' (List.mem_cons_of_mem _ hw)) ha
                  | some rg =>
                      simp only at ha
                      split at ha
                      · exact assignTyped_nativesExcept rest (env.set v x) tail (Env.nativesExcept_set h v x)
                          (fun w t r' hw => hsub w t r' (List.mem_cons_of_mem _ hw)) ha
                      · cases ha
          | _ =>
              simp only [assignTyped] at ha
              split at ha <;> try cases ha
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ha
              obtain ⟨val, _, ha'⟩ := ha
              have hm : v ∈ typed := by rcases hsub1 with h0 | hm; simp at h0; exact hm
              cases r with
              | none =>
                  exact assignTyped_nativesExcept rest (env.setVal v val) _ (Env.nativesExcept_setVal_mem h hm val)
                    (fun w t r' hw => hsub w t r' (List.mem_cons_of_mem _ hw)) ha'
              | some rg =>
                  simp only at ha'
                  cases val with
                  | native x =>
                      simp only at ha'
                      split at ha'
                      · exact assignTyped_nativesExcept rest (env.setVal v (.native x)) _ (Env.nativesExcept_setVal_mem h hm _)
                          (fun w t r' hw => hsub w t r' (List.mem_cons_of_mem _ hw)) ha'
                      · cases ha'
                  | bool _ | byte _ | bytes _ | point _ _ _ _ | ffield _ _ => simp at ha'
      | bytes n =>
          simp only [assignTyped] at ha
          split at ha <;> try cases ha
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ha
          obtain ⟨val, _, ha'⟩ := ha
          have hm : v ∈ typed := by rcases hsub1 with h0 | hm; simp at h0; exact hm
          cases r with
          | none =>
              exact assignTyped_nativesExcept rest (env.setVal v val) _ (Env.nativesExcept_setVal_mem h hm val)
                (fun w t r' hw => hsub w t r' (List.mem_cons_of_mem _ hw)) ha'
          | some rg =>
              simp only at ha'
              cases val with
              | native x =>
                  simp only at ha'
                  split at ha'
                  · exact assignTyped_nativesExcept rest (env.setVal v (.native x)) _ (Env.nativesExcept_setVal_mem h hm _)
                      (fun w t r' hw => hsub w t r' (List.mem_cons_of_mem _ hw)) ha'
                  · cases ha'
              | bool _ | byte _ | bytes _ | point _ _ _ _ | ffield _ _ => simp at ha'

theorem assignLedgerTyped_nativesExcept {p : Prims} {typed : List Var} :
    ∀ (reads : List (Var × IrType × List Var)) (env : Env) (vals : List Fr) {env' : Env},
      Env.NativesExcept env typed →
      (∀ v ty ev, (v, ty, ev) ∈ reads → (match ty with | .wire .native => none | _ => some v) = none ∨ v ∈ typed) →
      assignLedgerTyped p env reads vals = some env' →
      Env.NativesExcept env' typed
  | [], _, [], env', h, _, ha => by simp [assignLedgerTyped] at ha; subst ha; exact h
  | [], _, _ :: _, _, _, _, ha => by simp [assignLedgerTyped] at ha
  | (v, ty, ev) :: rest, env, xs, env', h, hsub, ha => by
      have hsub1 := hsub v ty ev (by simp)
      cases ty with
      | wire wt =>
          cases wt with
          | native =>
              cases xs with
              | nil => simp [assignLedgerTyped] at ha
              | cons x tail =>
                  simp only [assignLedgerTyped] at ha
                  have h1 : Env.NativesExcept (env.setVal v (.native x)) typed := Env.nativesExcept_set h v x
                  split at ha
                  · exact assignLedgerTyped_nativesExcept rest _ tail h1
                      (fun w t e hw => hsub w t e (List.mem_cons_of_mem _ hw)) ha
                  · split at ha <;> try cases ha
                    exact assignLedgerTyped_nativesExcept rest _ tail
                      (Env.nativesExcept_foldl_set (ev.zip [x]) _ h1)
                      (fun w t e hw => hsub w t e (List.mem_cons_of_mem _ hw)) ha
          | _ =>
              simp only [assignLedgerTyped] at ha
              split at ha <;> try cases ha
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ha
              obtain ⟨val, _, fs, _, ha'⟩ := ha
              split at ha' <;> try cases ha'
              have hm : v ∈ typed := by rcases hsub1 with h0 | hm; simp at h0; exact hm
              have h1 := Env.nativesExcept_setVal_mem h hm val
              exact assignLedgerTyped_nativesExcept rest _ _
                (Env.nativesExcept_foldl_set (ev.zip fs) _ h1)
                (fun w t e hw => hsub w t e (List.mem_cons_of_mem _ hw)) ha'
      | bytes n =>
          simp only [assignLedgerTyped] at ha
          split at ha <;> try cases ha
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ha
          obtain ⟨val, _, fs, _, ha'⟩ := ha
          split at ha' <;> try cases ha'
          have hm : v ∈ typed := by rcases hsub1 with h0 | hm; simp at h0; exact hm
          have h1 := Env.nativesExcept_setVal_mem h hm val
          exact assignLedgerTyped_nativesExcept rest _ _
            (Env.nativesExcept_foldl_set (ev.zip fs) _ h1)
            (fun w t e hw => hsub w t e (List.mem_cons_of_mem _ hw)) ha'

theorem step_nativesExcept {p : Prims} {typed : List Var} {O : Oracles ω σ}
    {s s' : State ω σ} {st : Stmt}
    (h : Env.NativesExcept s.env typed)
    (hsub : ∀ v ∈ st.typedDefs, v ∈ typed)
    (he : step p O s st = some s') :
    Env.NativesExcept s'.env typed := by
  cases st with
  | bind v hint e =>
      simp only [step, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨x, _, hres⟩ := he; cases hres; exact Env.nativesExcept_set h v x
  | bindVal v hint e =>
      simp only [step, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨val, _, hres⟩ := he; cases hres
      exact Env.nativesExcept_setVal_mem h (hsub v (by simp [Stmt.typedDefs])) val
  | assert cond msg =>
      simp only [step, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨_, _, _, _, hres⟩ := he; split at hres <;> cases hres; exact h
  | constrain e r =>
      simp only [step, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨_, _, hres⟩ := he; split at hres <;> cases hres; exact h
  | constrainEq a b =>
      simp only [step, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨va, _, vb, _, hres⟩ := he; split at hres <;> cases hres; exact h
  | unpack op inp outs =>
      simp only [step, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨v, _, vs, hvs, hres⟩ := he
      split at hres <;> try cases hres
      exact unpack_eval_nativesExcept h op v vs outs hvs fun w hw => by
        apply hsub w; cases op <;> simp_all [Stmt.typedDefs]
  | witness g name args outs shape =>
      simp only [step, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨_, _, hres⟩ := he
      split at hres
      · split at hres
        · simp only [Option.bind_eq_some_iff] at hres
          obtain ⟨_, _, ⟨_, _, _⟩, _, hres'⟩ := hres
          split at hres' <;> cases hres'; exact h
        · cases hres; exact h
      · simp only [Option.bind_eq_some_iff] at hres
        obtain ⟨act, _, hres'⟩ := hres
        split at hres'
        · simp only [Option.bind_eq_some_iff] at hres'
          obtain ⟨_, _, ⟨vals, _, _⟩, _, env1, ha, hres''⟩ := hres'
          cases hres''; exact assign_nativesExcept outs s.env vals h ha
        · simp only [Option.bind_eq_some_iff] at hres'
          obtain ⟨env1, ha, hres''⟩ := hres'
          cases hres''; exact assign_nativesExcept outs s.env _ h ha
  | witnessTyped g name args outs shape =>
      simp only [step, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨_, _, hres⟩ := he
      split at hres
      · split at hres
        · simp only [Option.bind_eq_some_iff] at hres
          obtain ⟨_, _, ⟨_, _, _⟩, _, hres'⟩ := hres
          split at hres' <;> cases hres'; exact h
        · cases hres; exact h
      · simp only [Option.bind_eq_some_iff] at hres
        obtain ⟨act, _, hres'⟩ := hres
        have hsub' : ∀ v ty r, (v, ty, r) ∈ outs → (match ty with | .wire .native => none | _ => some v) = none ∨ v ∈ typed := by
          intro v ty r hm
          cases ty with
          | wire wt => cases wt with
            | native => exact Or.inl rfl
            | _ => exact Or.inr (hsub v (List.mem_filterMap.mpr ⟨_, hm, rfl⟩))
          | bytes _ => exact Or.inr (hsub v (List.mem_filterMap.mpr ⟨_, hm, rfl⟩))
        split at hres'
        · simp only [Option.bind_eq_some_iff] at hres'
          obtain ⟨_, _, ⟨vals, _, _⟩, _, env1, ha, hres''⟩ := hres'
          cases hres''; exact assignTyped_nativesExcept outs s.env vals h hsub' ha
        · simp only [Option.bind_eq_some_iff] at hres'
          obtain ⟨⟨env1, _⟩, hr, hres''⟩ := hres'
          cases hres''; exact readAllTyped_nativesExcept outs s.env [] h hsub' hr
  | ledger g reads ops =>
      simp only [step, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨_, _, hres⟩ := he
      split at hres
      · cases hres; exact h
      · simp only [Option.bind_eq_some_iff] at hres
        obtain ⟨act, _, hres'⟩ := hres
        split at hres'
        · simp only [Option.bind_eq_some_iff] at hres'
          obtain ⟨_, _, ⟨vals, _⟩, _, env1, ha, _, _, hres''⟩ := hres'
          cases hres''; exact assign_nativesExcept _ s.env vals h ha
        · simp only [Option.bind_eq_some_iff] at hres'
          obtain ⟨env1, ha, _, _, hres''⟩ := hres'
          cases hres''; exact assign_nativesExcept _ s.env _ h ha
  | ledgerTyped g reads ops =>
      simp only [step, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at he
      obtain ⟨_, _, hres⟩ := he
      split at hres
      · cases hres; exact h
      · simp only [Option.bind_eq_some_iff] at hres
        obtain ⟨act, _, hres'⟩ := hres
        have hsub' : ∀ v ty ev, (v, ty, ev) ∈ reads → (match ty with | .wire .native => none | _ => some v) = none ∨ v ∈ typed := by
          intro v ty ev hm
          cases ty with
          | wire wt => cases wt with
            | native => exact Or.inl rfl
            | _ => exact Or.inr (hsub v (List.mem_filterMap.mpr ⟨_, hm, rfl⟩))
          | bytes _ => exact Or.inr (hsub v (List.mem_filterMap.mpr ⟨_, hm, rfl⟩))
        split at hres'
        · simp only [Option.bind_eq_some_iff] at hres'
          obtain ⟨_, _, ⟨vals, _⟩, _, env1, ha, _, _, hres''⟩ := hres'
          cases hres''; exact assignLedgerTyped_nativesExcept reads s.env vals h hsub' ha
        · simp only [Option.bind_eq_some_iff] at hres'
          obtain ⟨⟨env1, _⟩, hr, _, _, hres''⟩ := hres'
          cases hres''; exact readLedgerTyped_nativesExcept reads s.env [] h hsub' hr

theorem steps_nativesExcept {p : Prims} {typed : List Var} {O : Oracles ω σ} :
    ∀ (ss : List Stmt) (s s' : State ω σ),
      Env.NativesExcept s.env typed →
      (∀ st ∈ ss, ∀ v ∈ st.typedDefs, v ∈ typed) →
      steps p O ss s = some s' →
      Env.NativesExcept s'.env typed
  | [], _, s', h, _, he => by simp [steps] at he; subst he; exact h
  | st :: rest, s, s', h, hsub, he => by
      simp only [steps, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨s1, hs1, hrest⟩ := he
      have h1 := step_nativesExcept h (hsub st (by simp)) hs1
      exact steps_nativesExcept rest s1 s' h1 (fun st' hm => hsub st' (List.mem_cons_of_mem _ hm)) hrest

end Damp.Exec
