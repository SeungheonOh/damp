# Audit: do the proofs show that the optimizer preserves what a program means?

Adversarial audit of the semantics, the soundness notions and the verification paths, at git
`ccd590e` (2026-11-23). The question was: are the definition of the semantics and the verification
paths strong enough to prove that the optimization passes preserve what the program means?

**Short answer: no, at every level.** Two findings break shipped levels:

- **F1.** `--ledger-opt` changes the results of a call whose user witness reads the ledger.
- **F2.** The shipped ZKIR accepts inputs that the unoptimized ZKIR and the source semantics reject.
  This affects the default level, `--O2` and `--O3`. At `--O3` it is a practical forgery of an
  out-of-range witness value, accepted by Midnight's real checker.

Both are confirmed by tests that fail today (`test/audit/run.sh`). Neither is a bug in a proof. In
both, the theorem is about a semantics that differs from what runs: a witness oracle that cannot
see the ledger (F1), and `Circuit.run`, which evaluates bindings the emitter never emits (F2).

Everything was run on a scratch worktree of `ccd590e`. Nothing in the shared tree was edited except
the new files listed at the end.

---

## 1. Findings, ranked

### F2 (high). The shipped ZKIR can accept what the source program and the unoptimized ZKIR reject (default, `--O2`, `--O3`)

**What is proved, and what is missing.**

- Every pass theorem (`Pass.Sound`, `Pass.SoundFor`) compares `Circuit.run` before and after the
  pass. `Circuit.run` evaluates every `bind`, used or not (`Stmt.exec`, `Damp/IR/Semantics.lean`).
- The emitter drops unused bindings (`Emit.pruneDeadBinds`). So the shipped ZKIR means
  `Emit.pruned (f c)` (`compile_exact`).
- `pruned_run` / `compile_complete` give only one direction: every run that `c` accepts, the ZKIR
  accepts.
- No theorem bounds what the shipped ZKIR accepts in terms of the source. A ZK verifier sees only
  that ZKIR, so the security-relevant direction is the one that is missing.
- DESIGN.md calls the missing direction "the converse of `pruned_run`" and treats it as harmless:
  an unused binding constrains nothing. That holds only without an optimizer. The passes are free
  to rely on a binding being evaluated, and they do. Some use the evaluation of a dead binding
  directly. Others remove the last use of a binding that can fail, which makes it dead, and then the
  emitter drops its check.

**Evidence.** `test/audit/Prune.lean` (`lake env lean`; its `#guard`s fail today). Each circuit
below has input `a`, and `v := a <₈ 0` fails for `a = 1000`. In every case the `--no-opt` ZKIR
refuses `a = 1000` and the shipped ZKIR at the named level accepts it, according to
`IrSource.run`, which `test/semantics.sh` ties to the real checker.

| # | level | pass | circuit (body ⟶ outputs) | why |
|---|---|---|---|---|
| 1 | **default** | `simplify` | `v := a<₈0` ⟶ `v*0` | `x*0 ↦ 0` for `x` that cannot fail; a variable cannot fail; `v` is now dead |
| 2 | **default** | `simplify` | `v := a<₈0` ⟶ `v==v` | `e==e ↦ 1` |
| 3 | **default** | `algebra` | `v := a<₈0` ⟶ `(a−v)+v` | the linear combination drops `v` |
| 6 | **default** | `bounds2` | `v := a<₈0` ⟶ `v <₈ 5` | `v` has the bound 1 from its binding; the comparison folds to 1 |
| 4 | `--O2` | `asserts` | `t := a<₈0` (unused), `u := (a<₈0)*0` ⟶ `u` | `evald` includes the body of `t`, which the emitter drops |
| 7 | `--O2` | `forwardAllOpt` | `v := a<₈0`, `witness w [v]` | `v` moves into the witness argument, which is never emitted; the binding becomes dead |
| 8 | `--O2` | `mergeChecks` | `b := a<₈0`, `n := sel b 0 1`, `assert (sel b c 1)`, `assert (sel n c 1)` | becomes `assert c`; `b` is dead |
| 5 | `--O3` | `hashRanges` | `w : Uint<8>` witness, `h := phash [bytes 1] [w]` (unused) | the range check of `w` is dropped because of a hash that the emitter then prunes |

From surface syntax, at the **default level** (`Audit/PruneSurface.lean` in the audit scratch dir; the
same pattern as row 2):

```lean
witness w : Field
circuit f : Field := do
  const u := Field.unsafeToUint (← w) 255
  const v := u <. 10
  c.write 1
  return (if v then (0 : Field) else 0)
```

With `w = 1000`, `--no-opt` rejects; default, `--O2` and `--O3` accept.

End to end at `--O3`, with Midnight's real checker (`test/audit/HashRange.lean` and
`executor/test/audit-o3-range.mjs`):

```lean
witness w : Uint 255
circuit f : Unit := do
  const x ← w
  const _h := persistentHash #v[x]
  c.write (disclose x.toField)
```

The honest run (w = 200) is accepted at both levels. Replacing 200 by 1000 in the private
transcript and in the public transcript's encoding:

- `--O2`: rejected, "Bit bound failed: e803 is not 8-bit".
- `--O3`: **accepted**.

A prover can write a non-`Uint<8>` value into the ledger through a circuit whose source forbids it.

**Which passes rely on "this expression is evaluated, or would fail, elsewhere".**

- **Use the evaluation of another statement:**
  - `Asserts`, through `Known.evald`: bodies of bindings, and guards of witness calls with no
    results, which are not emitted either.
  - `hashRanges`, through `Stmt.hashSlots` on `.bind`.
  - `Bounds` / `Bounds2`: they learn the bound of `v` from its binding. That bound is only about
    `v`, so they need the removal of `v`'s last use to do harm (row 6).
- **Remove the last use of a binding:**
  - `Simplify`: `x*0`, `e==e`, `select 1 a b`, `select c a a`, constant and copy propagation.
  - `Algebra`, `Bounds` / `Bounds2` (folding), `mergeChecks`, `Forward` / `InlineAll` (into
    witness arguments).
- **Not exploitable:**
  - `AssertEq` (it removes nothing) and `AssertZero` (it keeps both operands).
  - `Commute`, `shareSelects` / `shareGuarded` (they keep every operand).
  - `foldHashes` / `foldDivmod` (constants only).
  - The ledger passes: they rewrite ledger statements, which are never pruned, but they run
    `optimizeFull` again, so they inherit everything above.

**The executor path.** `Exec.run` and `executor.mjs` evaluate every binding, dead or not
(`Exec.step .bind`; `case 'bind'`). On a dead binding that fails:

- the executor refuses the call (no proof is produced),
- while the ZKIR accepts any proof data for it, at every level, `--no-opt` included.

An honest user's executor is therefore stricter than the circuit; a malicious prover does not run
it.

**What is "right": compactc as a reference.** compactc 0.36.1 does two things
(`dead.compact` in the scratch dir):

- It **keeps** a dead checked cast: `const u = x as Uint<8>; const v = u < 10;` with neither used
  still emits `constrain_bits 8`.
- It drops the dead comparison, which cannot fail once the cast is checked.

Compact has no pure expressions that can fail. Its checks are statements and are kept. Damp's IR
has partial pure expressions: `lt` on unchecked values, `select` on a non-boolean,
`divmod` > 248, `phash` alignment, `invalid`.

**The missing theorem**, in Lean:

```lean
/-- The pass does not change what the emitted circuit accepts. -/
def Pass.SoundPruned (p : Prims) (f : Pass) : Prop :=
  ∀ (c : Circuit) (inputs priv pub : List Fr),
    ((Emit.pruned (f c)).run p inputs priv pub).map Outcome.observable =
      ((Emit.pruned c).run p inputs priv pub).map Outcome.observable

/-- What the user needs: whatever the shipped ZKIR accepts, the ZKIR of the circuit as written accepts.
    (A proposal: no theorem of this name exists; `build_correct` states what is proved.) -/
theorem compile_sound (lvl) (c : Circuit) (src src₀ : Zkir.IrSource)
    (h : Emit.circuit (buildPass lvl c) = .ok src) (h₀ : Emit.circuit c = .ok src₀)
    (inputs priv pub) (o) (hr : src.run p inputs priv pub = some o) :
    ∃ o₀, src₀.run p inputs priv pub = some o₀ ∧ o₀.observable = o.observable
```

How it composes:

- `Pass.SoundPruned` composes like `Pass.Sound`, by transitivity on the circuit `f c`.
- With `compile_exact` applied on both sides, it gives `compile_sound`.
- With `Pass.Sound` and `pruned_run` it gives today's `compile_complete`.

Two fixes:

1. Make `Circuit.run` itself lazy in bindings (a binding fails only if something emitted reads
   it). Then `Pass.Sound` is `Pass.SoundPruned`, and the rules above stop being provable.
2. Restrict the rules to "the dropped part cannot fail" (`total`), never "was evaluated
   elsewhere". Then also stop removing the last use of a binding that can fail. The simplest way
   is to require `total` of the binding's body before folding a variable away, or to turn such a
   binding into an `assert`-like statement the emitter keeps.

Option 2 matches compactc. A failing pure expression the user wrote should stay checked, as a
dead `as` cast does.

### F1 (high, `--ledger-opt`). A user witness sees the ledger mid-call; the model's witness cannot

`Exec.Oracles.witness : String → List Fr → ω → Option (List Fr × ω)` sees neither the ledger state
nor the call context. The shipped executor (`executor.mjs:661`) hands every user witness
`createWitnessContext(ledgerView(cc.currentQueryContext.state), …)`: the ledger as the ledger
statements before it left it. compactc's generated modules do the same. In real contracts this is
common: a witness looks up a Merkle path, a map entry or a counter.

The ledger passes move or drop writes across any witness except `createZswapOutput` and `call:…`:

- `ledgerDeadStore`: `overwrites`, `LedgerDeadStore.lean:63`.
- `ledgerMerge`: `lcommutes`, `LedgerMerge.lean:275`.

`Examples/OptLedgerDeadStore.lean` even `#guard`s the rewrite across a user witness (`"BAWL"`).
`Pass.SoundLedger` is true and says nothing here, because its quantified witnesses cannot observe
the difference.

**Evidence.** `test/audit/LedgerWitness.lean` and `executor/test/audit-ledger-witness.mjs`, through
the real runtime, with the same witness implementations (`peekC = ctx.ledger.c`) at `--O2` and at
`--O2 --ledger-opt`:

| call | `--O2` | `--O2 --ledger-opt` |
|---|---|---|
| `c.write 3; x ← peekC` | 3 | 3 |
| `c.write 1; x ← peekC; c.write 2` | **1** | **3** (the first write dropped) |
| `c.write v; x ← peekD; d.write (v+7)` (v = 10, then 20) | **0**, **17** | **17**, **27** (the write merged above the witness) |

The DESIGN.md text on the "witness gap" names only `createZswapOutput` and `call:`. The gap is
every witness, because every witness can read.

**Proposed fixes:**

- (a) Make `ctxWitness` true for every witness name. This is the cheapest, and is what the theorem
  can actually justify.
- (b) Or give the model's witness oracle the ledger state, (`String → List Fr → ω → σ → …`). Then
  re-prove the passes, which then must not move writes across a witness. `Calls.lean`'s
  `CallOracle` is already that shape.

Lesser consequences of the same oracle shape, at the `Pass.Sound` level:

- `Pass.SoundExec` would also accept a pass that swapped a witness call and a ledger statement:
  witness and ledger act on disjoint state, so the swap commutes in the model. No current pass
  does that, but the definition does not forbid it.
- The witness oracle is also blind to the call context and Zswap state (the `createZswapOutput`
  gap, patched syntactically), to the caller's address, and to time.

### F3 (medium). `--O3` constants are never checked end to end against the runtime

- `foldHashes Crypto.prims` changes exactly one benchmark circuit family, `adt_merkle`.
- Its benchmark calls are refused by construction ("both circuits are contradictory by
  construction; only the refusals are compared", `executor/test/bench.mjs:249`).
- So no test runs a call whose outcome depends on a folded constant.
- The only evidence for `Crypto.prims = runtime` is the crypto corpus of `test/semantics.sh`:
  18 Poseidon, 15 commitment, 74 persistent-hash and 18 SHA-256 cases, plus hashes inside the
  2,774 call vectors.

**Fix:** a test that folds the constants of a satisfiable circuit, for example a Merkle leaf of a
literal checked against a root the runtime computes, and runs it through the runtime.

### F4 (medium). `Pass.SoundLedger` is about the executor from one state; the chain replays the transcript on another

`Pass.SoundLedger` compares two executor runs from the same σ. On chain, the recorded public
transcript of the rewritten circuit is replayed against the chain's state at inclusion, which may
differ.

I found no counterexample. The facts `ledgerReuse` uses are derived from earlier instructions of
the same transcript, so they hold on any state. But no theorem states "replay of `T'` on σ′
succeeds iff replay of `T` on σ′ does".

F1 shows the danger: witness answers are fixed in the proof but were computed from σ.

Gas is not modelled. Every ledger pass removes or regroups instructions, so the rewritten call
needs at most as much gas, but that is measured, not proved. A per-request limit, if the runtime
has one, would make `ledgerMerge`'s 1024-instruction cap matter; not examined.

### F5 (low). Noninterference is proved of the circuit as written, not of what ships

`groups_noninterference` is about `c` (the disclosure check runs on the unoptimized circuit).

- `Pass.Sound` keeps the active public inputs of every `Circuit.run`, so the property transfers to
  `Circuit.run (f c)`.
- It does not transfer to the pruned ZKIR (F2) or to `--ledger-opt` (`Pass.SoundLedger` says
  nothing about the public inputs).

### F6 (low). The JS executor keeps state that nothing checks

`st.priv` in `executor.mjs` is written and never read: the proof data is built from
`ppd.privateTranscriptOutputs`. Mutation J4 below, which pushes zeros onto `st.priv` for a witness
that was not asked, passes `test/executor.sh`.

It is harmless today. But it is the variable the comments align with the Lean definition's `priv`,
so the clause-for-clause correspondence the file claims is not the one that is tested.

### Checked and found sound (positive results)

- **`IrSource.run` against Midnight's checker on operator edge cases.** 115 new vectors
  (`executor/test/audit-zkir-edges.mjs`): `cond_select` / `assert` / `not` / `constrain_to_boolean`
  on 0, 1, 2 and p−1; `less_than` at 0, 1, 248 and 253 bits on boundary values; `constrain_bits` at
  the same widths; `add` / `mul` / `neg` wrap-around; negative immediates; `div_mod_power_of_two`
  at 1 and 247 bits of p−1. All 115 agree (33 accepted, 82 rejected for the same reason).
- **`σ.WF` holds on real states.** All 27,350 starting effects and all 6,865 post-query effects
  recorded from the real runtime by `test/vm.sh` (`test/audit/WfStates.lean`).
- **Axioms.** `#print axioms` on `build_correct`, `build_contractJson`, `compile_exact`,
  `compile_complete_max`, `run_accepted_by_emitted`, `Exec.optimize_correct`,
  `optimizeFull_ledger_soundLedger`, `optimizeMax_ledger_soundLedgerFor`, `hashRanges_soundFor`,
  `ledgerMerge_soundLedger`, `groups_noninterference`, `run_none`, `circuitCore_correct` and
  `ofText_of_emitted`: only `propext`, `Classical.choice` and `Quot.sound`.
- **The CLI runs what the theorem is about.** `cli` → `Contract.build` → `Contract.buildCore`,
  which `build_correct` is about.
- **No `partial` / `unsafe` / `implemented_by` / `opaque` / `extern` in code the theorems mention.**
  The only ones are in `Damp/Lang/Syntax.lean` (macros and the declaration-time check), and
  Lean core's `Json.pretty` / `Json.parse` (documented).

## 2. The edge graph

Semantics, and what connects them:

- **T** = theorem.
- **D(n)** = differential test, n cases.
- **—** = nothing.

```
 surface Lean (CircuitM)  ──T (Interface: Uint.Means, Runs, mkCircuit_run; partial)──►  IR Circuit
        │
        └─ D (test/oracle.sh, golden.sh: verifier keys = compactc's, Examples/Bench) ─► compactc output

 IR Circuit.run (p)  ──T Pass.Sound/SoundFor──►  Circuit.run (f c)
      │                                              │
      │  !! F2: nothing relates Emit.pruned (f c) to Emit.pruned c
      │                                              │
      │                                         T pruned_run (one way) / compile_exact (Emit.pruned)
      ▼                                              ▼
 Exec.run (Spec) ──T run_accepted(_by_emitted), run_none──►  IrSource.run (Lean port of preprocess)
      │                                                         │
      │ D(307: 192 example calls + 115 synthetic;               │ D(2,774 vectors + 115 audit edge vectors;
      │   test/executor.sh)                                     │   crypto 125 cases; test/semantics.sh)
      ▼                                                         ▼
 executor.mjs (+ compact-runtime) ─── D(test/run.mjs, bench.mjs) ──► zkir-v3 `check` (off-circuit)
      │                                                         │
      │  F1: user witnesses see σ; the Spec's do not (—)        │ — (upstream Agda proof, ZKIR 3.0 only)
      ▼                                                         ▼
 Ledger model (Vm.lean, Query.lean) ── D(~27,000 vm.sh vectors) ──► onchain-runtime VM      zkir-v3 circuit + prover
      │
      └─ T Pass.SoundLedger (ledger passes, from WF σ, witnesses blind to σ)
         D(test/ledger-opt.sh: 99 calls, o2 vs lo) — no user witness in it reads the ledger
         D(test/calls-isolation.sh) for CallIsolated
```

Thin or missing edges:

- **pruned shipped ZKIR ↔ unpruned source (F2): nothing.**
- **The Spec's witness oracle ↔ real witnesses (F1): nothing.** `test/executor.sh` replays the
  recorded answers, so it cannot see that an answer depended on σ.
- **`--O3` folded constants ↔ runtime (F3): thin.**
- **`zkir-v3 check` (off-circuit `preprocess`) ↔ the constraint system the prover uses:
  they differ** (third audit, below). Now guarded by `IrSource.checkInCircuit` on every emitted
  circuit, and by a by-hand malicious-prover run (`test/forge/`).
- **`ledgerView` / JS value conversion ↔ field elements: tested only through calls.**

## 3. Hypotheses of the top theorems

| hypothesis | where | satisfiable / witness | checked at build? | a program that violates it |
|---|---|---|---|---|
| `Emit.circuit (f c) = .ok src` | `compile_*`, `build_correct` | every example | yes, the build fails otherwise | not shipped |
| `c.checkDisclosure = .ok ()` | `build_correct`, `groups_noninterference` | examples | yes | not shipped |
| `checkLedger` | `run_groups_fromLedger` | examples; kept by passes (`*_checkLedger`) | yes | not shipped |
| `σ.WF` (`decodeEffects σ.effects = some σ.effects`) | every `Pass.SoundLedger` | 27,350 + 6,865 real states, all WF | no (a runtime property) | the theorem says nothing; none found |
| `level.SoundAt p` (p = `Crypto.prims` at `--O3`) | `ShippedOK` / `ShippedLedgerOK` | `Crypto.prims` | n/a | if the runtime's hashes differ, `--O3` constants are wrong (F3) |
| `AlignChecked Crypto.prims` | `hashRanges_soundFor` | proved (`prims_alignChecked`) | n/a | (F2 breaks `hashRanges` anyway) |
| `CallIsolated C c` | `runC_eq_run`, `Pass.SoundLedger.runC` | tested (`calls-isolation.sh`); re-entrancy refused by the runtime | no | a runtime that allowed re-entry would void it (documented) |
| witness oracle independent of σ | built into the `Oracles` type, so into every executor theorem | **false for the shipped executor** | no | F1 |
| `Text.lex text = .ok (toks …)` | `ofText`, `build_contractJson` | tested (`jsontext.sh`) | no | Lean core's `Json.pretty` |
| `Uint.Means`, builder lengths | Interface theorems | per-theorem | no | documented in DESIGN.md §4 |

## 4. Mutation testing of the verification path

Run on a scratch worktree, one mutation at a time, each reverted before the next (`git status`
clean after each batch). Columns:

- (i) a Lean proof breaks;
- (ii) a test suite catches it (`#guard`s in `Examples`, or the named script);
- (iii) nothing notices.

| id | mutation | (i) proof | (ii) test | (iii) |
|---|---|---|---|---|
| M02 | `Bounds2`: keep relational facts when a variable is rebound | **breaks** (`Proofs/Optimize/Bounds2.lean:325`) | | |
| L04 | `AssertEq`: `e == k ↦ e` for any constant `k` | **breaks** (`AssertEq.lean:51`) | | |
| L05 | `hashRanges`: drop the slot-width condition | **breaks** (`HashRanges.lean:575`) | | |
| L11 | `ledgerDeadStore`: drop `droppableValue` | **breaks** (`LedgerDeadStore.lean:130`) | | |
| L15 | `Simplify`: `0*e ↦ 0` without `total` | **breaks** (`Simplify.lean:172`) | | |
| L13 | emitter: `zeroShift` with the wrong sign | **breaks** (`Proofs/Emit.lean:1246`) | | |
| L09 | disclosure: stop checking ledger guards | **breaks** (`Proofs/Disclosure.lean:194`) | | |
| L10 | `Ty.ranges`: `Uint` bound off by one | **breaks** (`Proofs/Interface.lean:645`) | | |
| L01 | barrier: `createZswapOutput` no longer a `ctxWitness` | no | **yes**: `Examples` `#guard`s (OptLedgerDeadStore/Reuse/Hoist); `lo_barrier` in `ledger-opt.sh` (claimed, not rerun) | |
| L02 | barrier: `keepsAcrossWitness` always true | no | **yes**: `Examples.OptLedgerReuse` `#guard`s | |
| L03 | barrier: `lcommutes` ignores `ctxWitness` | no | **yes**: `Examples` `#guard`s (OptLedgerHoist, OptLedgerMergeEffects) | |
| J1 | JS: run a zero-result witness when the guard ≠ 0 (not = 1) | n/a | **yes**: `executor.sh` (1 call) | |
| J2 | JS: inactive ledger statements declare unzeroed public inputs | n/a | **yes**: `executor.sh` (59 calls) | |
| J3 | JS: `assert` accepts any non-zero condition | n/a | **yes**: `executor.sh` (1 call) | |
| J5 | JS: range checks never fail | n/a | **yes**: `executor.sh` (13 calls) | |
| J4 | JS: push zeros onto `st.priv` for a witness not asked | n/a | no | **survives** (equivalent: `st.priv` is dead, F6) |
| L14 | emitter: pruning stops counting witness arguments as live | **breaks** (`Proofs/Prune.lean:198`) | | |
| L08 | VM model: `addi` adds one too many | **breaks** (`Proofs/Ledger/Counter.lean:61`) | (`vm.sh` would too; not rerun) | |
| L06 | `lt` means `≤` in **both** the IR and the ZKIR port (consistent, so the emitter proof holds) | **breaks** elsewhere: `Proofs/Optimize/Simplify.lean:201` (constant comparison folding), `Proofs/Interface.lean:307` | (`semantics.sh` would too) | |
| L17 | zero-result witnesses never run, in **both** the Lean spec and the JS | **breaks** (`Proofs/Executor.lean:138`, `Proofs/Optimize/LedgerReuseBase.lean:153`) | | |
| J6 | JS: user witnesses see a stale ledger (the state at the first witness call, not the current one) | n/a (the Spec has no notion of it) | no: `executor.sh` 307/307 agree; no test in the repository has a witness that reads `ledger` | **survives** (F1's blind spot) |
| J7 | JS: drop the check that a callee's recorded output is its declared result | n/a | no: `executor.sh` 307/307 agree (the call suites have only honest callees; not rerun) | **survives** (likely) |

What the table says:

- Every rewrite rule's side condition is pinned by a proof.
- The syntactic barrier is pinned only by `#guard` regressions and one runtime test. That is
  adequate for what it does, but it is the wrong barrier (F1).
- The JS executor is pinned by the conformance test, for the clauses it compares.

The holes found by this audit (F1, F2) would survive every mutation-style check: in both, the
theorem is true and the test corpus contains no program of the shape that breaks.

## 5. Trusted base

To believe that "the shipped circuit behaves as the source program", at each level, one must
believe the following.

**At every level:**

- the Lean kernel and core (`propext`, `Classical.choice`, `Quot.sound`);
- that the IR value is the program the user meant (the surface → IR step is covered by the
  Interface theorems only for what they state);
- `Damp/Zkir/Semantics.lean` = zkir-v3 `check` (tested: 2,774 + 115 vectors);
- zkir-v3 `check` (off-circuit `preprocess`, which `Damp/Zkir/Semantics.lean` models) is NOT the
  constraint system: the synthesized circuit enforces less for `assert`, guarded
  `private_input`/`public_input`, `impact` without inputs, `less_than` of odd or small widths and
  the bit-width bounds (third audit, below). That the circuit accepts only what the model accepts
  rests on `IrSource.checkInCircuit`, run on every emitted circuit, and on the table of
  `docs/zkir-semantics.md` (read from upstream's source: the in-circuit meaning of the other
  instructions is trusted to be `check`'s); `Damp/Proofs/InCircuit.lean` proves the step from an
  in-circuit run to a model run for `assert` and guarded native reads under side conditions the
  check is meant to give, not that the check gives them; the prover itself is upstream's;
- Lean core's `Json.pretty` writes text that lexes as `Text.toks` (tested, `jsontext.sh`);
- Midnight's Rust loader reads the `.zkir` as Damp's reader does (tested, `loader.sh`);
- the pinned versions: compactc 0.36.1, runtime 0.21.0, zkir 3.2.x.
- **Missing today (F2):** a theorem that the shipped ZKIR accepts no more than the source. Until
  it exists, every level depends on the passes not exploiting dead bindings, and they do.

**For the executor (any level):**

- `executor.mjs` = `Exec.run` (tested, 307 calls);
- JS ↔ field-element conversion, `ledgerView`;
- the runtime's built-ins (`createZswapOutput`, …) and `crossContractCall`;
- the user's witnesses. The Spec assumes they do not read the ledger, which is false (F1).

**`--O3` adds:**

- `Crypto.prims` = the runtime's Poseidon and SHA-256 persistent hash. This is tested on 125
  direct cases and never on a folded constant end to end (F3).

**`--ledger-opt` adds:**

- the VM model (`Vm.lean`, `Query.lean`) = the onchain runtime (tested, about 27,000 vectors);
- `σ.WF` of the starting state (holds on every recorded real state);
- `CallIsolated` (tested);
- the syntactic barrier `ctxWitness` for `createZswapOutput` and `call:` (tested by `lo_barrier`
  and `#guard`s), which is insufficient (F1);
- that the public transcript replayed on chain against a different state behaves as the executor
  run (F4, not stated anywhere);
- gas (not modelled).

**`#guard`-only checks** (no theorem):

- the barrier positions;
- `ledgerHoist` and `ledgerMerge` changing no rows (`ledger-opt.sh`);
- the `parseCli` refusal of `--no-opt --ledger-opt`;
- the depth-32 size bounds of the substituting passes.

## 6. Claims in DESIGN.md §2.6 and §4 stronger than what is proved

1. §2.6: "A circuit must not start accepting inputs it used to reject … Each rule carries that side
   condition." False for the shipped ZKIR at every level (F2).
2. §4 "Every pass … is proved sound … the pass changes neither what a run produces that anyone can
   observe". True of `Circuit.run`. "Anyone" includes the verifier, which runs the pruned ZKIR,
   where it is false (F2).
3. §4 "What the proofs do not give: the converse of `pruned_run` … constrains nothing in the
   emitted circuit". This understates it. With the optimizer, the dead binding is not only
   unconstrained; it also licenses dropping checks on live code (rows 4 and 5 of F2), and passes
   make live failing bindings dead (rows 1–3 and 6–8).
4. §2.6 `HashRanges`: "a range check on a value that a later persistent hash **certainly** reads".
   Not certainly: the hash can be in a binding the emitter prunes (F2, row 5).
5. §2.6, the witness barrier: "The model of the VM and the executor treat every witness as leaving
   the ledger state alone". True, but the issue is reading. The text names `createZswapOutput` and
   `call:` as the only gaps; every user witness is one (F1).
6. §2.6 "*Guaranteed* (`Pass.SoundLedger`) … the rewritten circuit completes exactly when the
   original does, with the same outputs, private transcript…". This holds only for witnesses
   independent of the ledger. The shipped executor's are not, and outputs differ in practice (F1).
7. §4, the table entry for `Exec.optimize_correct`, "for every oracle". This means every oracle of
   the `Oracles` type, which cannot express a ledger-reading witness. For the `Pass.Sound` passes
   this is harmless in practice: they keep the ledger statements and their order relative to
   witnesses. The definition does not require that order, though.
8. §4 "`--O3` … that they compute what Midnight's runtime and proof system compute is tested".
   It is tested on the crypto corpus, but no test exercises a folded constant through the runtime
   (F3).

## 7. Not examined

- Whether the actual constraint system or prover (`zkir-v3 prove`, not `check`) agrees with
  `preprocess` on the edge vectors.
- Gas limits per request (relevant to `ledgerMerge`'s cap).
- Re-entrancy beyond what `calls-isolation.sh` covers.
- The surface-language elaborator (`if` rewriting) beyond what the Interface theorems state.
- `Export` ↔ `executor.mjs`'s reading of `contract.json` field by field (covered only through
  `executor.sh`).
- The `nm`/`lo` gas claims in DESIGN.md.
- Running the full `test/full.sh` under each mutation; only targeted scripts were run (see §4).

## 8. Files

- `test/audit/run.sh`: runs everything below; one line per test.
- `test/audit/Prune.lean`: F2, 8 circuits. **Fails (gap).**
- `test/audit/HashRange.lean` + `executor/test/audit-o3-range.mjs`: F2 end to end at `--O3`, real
  checker. **Fails (gap).**
- `test/audit/LedgerWitness.lean` + `executor/test/audit-ledger-witness.mjs`: F1 through the real
  runtime. **Fails (gap).**
- `executor/test/audit-zkir-edges.mjs`: 115 operator edge vectors for `damp-semantics-test`.
  Passes.
- `test/audit/WfStates.lean`: `σ.WF` on `test/vm.sh`'s real states. Passes.

Run on 2026-11-23, on a scratch worktree of `ccd590e`, with `test/vm.sh`'s vectors from
`build/vm-ledger`, in 7 s once built:

```
FAIL  prune-widening             gap F2: 8 of 8 circuits widened (see build/audit/prune.log)
FAIL  o3-range-forgery           gap F2: FAIL o3: honest w=200 accept; forged w=1000 (not a Uint<0..256>) accept
FAIL  ledger-opt-witness         gap F1: audit-ledger-witness: 3 of 4 checks FAILED (expected: finding F1)
PASS  zkir-edge-vectors          vectors: 115 ok, 0 FAIL
PASS  wf-real-states             WF: starting effects 27350 of 27350 well formed; effects after a successful query 6865 of 6865
```

---

## Status after fixes

Added after the audit (the findings above are unchanged, as found at `ccd590e`). Each fixed finding
is guarded by a theorem where one exists and by tests that failed at `ccd590e` and must now pass;
`test/full.sh` runs them all, `test/audit/run.sh` included.

| finding | status | fix | guarded by |
|---|---|---|---|
| **F2** (pruning widens the shipped ZKIR) | **fixed** | The emitter drops an unused binding only when its expression cannot fail where it stands (`Emit.pruneDeadBinds`: `Bounds.totalB` with the facts the statements before establish, and with the variables later kept statements need to be 0 or 1 taken as such); a binding that might fail is kept and emitted, as compactc keeps a dead checked cast. The missing direction is now a theorem: `Emit.pruned_run_eq` (the pruned circuit runs exactly as the circuit), `Emit.circuit_exact` (the ZKIR means exactly the circuit it is emitted from, unused bindings included), `Pass.SoundRun.pruned`, `shipped_sameFor`, `shipped_preprocessFor` and `shipped_optimize_preprocess` / `shipped_optimizeFull_preprocess` / `shipped_optimizeMax_preprocess` (`Damp/Proofs/Shipped.lean`): at every level the shipped ZKIR accepts a preimage under Midnight's `preprocess` exactly when the `--no-opt` ZKIR does, with the same outputs and active public inputs (at `--O3` for `Crypto.prims`). `build_correct` carries it: `ShippedBase.exactSource`, `ShippedOK.complete` (now an equation), `ShippedOK.sameAsNoOpt` | `test/audit/run.sh` rows `prune-widening` (the 8 circuits of `test/audit/Prune.lean`, with guards that `--no-opt` still refuses each input) and `o3-range-forgery` (Midnight's checker); `test/prune-sound.sh` (`Examples/PruneSound.lean`, every level, the checker, the JS executor); `test/executor.sh` cases `dead_fail`, `dead_mul0`, `dead_eqself`, run as written and as the default level, `--O2` and `--O3` ship them, through `executor.mjs`, `Exec.run` and the ZKIR of each level |
| **F1** (`--ledger-opt` moves writes across a witness that reads the ledger) | **fixed** | The executor's definition gives every witness the ledger state and takes it back (`Exec.WitnessOracle ω σ`, `Damp/Executor/Spec.lean`). `Pass.SoundLedger` quantifies over every witness oracle meeting `Ledger.WitnessesOK` (`Damp/Executor/Witnesses.lean`: a user's witness reads and keeps the ledger, `createZswapOutput` writes call-context slot 1 only, `ownPublicKey` / `createZswapInput` / calls are isolated). The passes' barriers are now hypotheses their proofs use (`stateWitness` in `ledgerDeadStore`, `isolatedWitness` in `ledgerMerge`, `ctxWitness` in `ledgerReuse` / `ledgerHoist`); `Examples/WitnessBarrier.lean` shows for each that the pass without it changes what a circuit does under an oracle meeting `WitnessesOK` | `test/audit/run.sh` row `ledger-opt-witness` (the real runtime); `lo_witness` and `lo_barrier` in `test/ledger-opt.sh`; `test/witness-effects.sh` (the footprints, on the runtime); `Examples/WitnessBarrier.lean`. Mutation J6 (a JS witness sees a stale ledger) is now caught by `test/executor.sh` (case `peek`, a witness reading the ledger between two writes) |
| **F3** (`--O3` folded constants never run end to end) | **fixed (test)** | `test/o3-fold.sh`: a contract whose `check` requires hashes of literals, constants at `--O3` (its ZKIR has no hash instruction left), to equal hashes the runtime computed in an earlier call; both calls succeed through the executor and the runtime at `--O2` and `--O3`, the result equals the runtime's own `persistentHash` / `transientHash`, Midnight's checker accepts the proof data and refuses it with a ledger read changed | `test/o3-fold.sh`. Still a test, not a theorem: `Crypto.prims` = the runtime's hash functions is trusted |
| **F4** (on-chain replay from a different state; gas) | open | nothing stated; gas is measured (`test/ledger-opt.sh`), not modelled | — |
| **F5** (noninterference of what ships) | **fixed without `--ledger-opt`**, open with it | `shipped_noninterference` (`Damp/Proofs/Build.lean`), carried by `ShippedOK.noninterference`: two runs the shipped ZKIR accepts with the same ledger reads, whose disclosed values (as the original circuit computes them) agree, have the same active public inputs; from `groups_noninterference`, `Emit.circuit_exact` and `Pass.SoundFor.run`. With `--ledger-opt` the public inputs differ by design and nothing is transferred (`ShippedLedgerOK`'s docstring) | the theorem |
| **F6** (`st.priv` in `executor.mjs` written, never read) | open | unchanged | — |

Mutations of §4 revisited:

- **J6** (stale ledger for JS witnesses): caught by `test/executor.sh` (`synthetic … peek`: the
  definition fails at the second `assert`, the case expects success). Checked by applying the
  mutation to a scratch copy of `executor/`.
- **J7** (callee output check dropped): caught by `test/executor.sh` (call `caller.via(liar, 4)`: the
  private transcript the definition records differs from the preimage's) and by `test/all.sh`
  (`caller.via(liar, 4)` must fail in every chain whose caller is Damp's). `liar`
  (`executor/test/calls.mjs`) is the adder's module and keys returning a result one more than the
  output it records. compactc's generated caller does not make this check and accepts the call.
  Checked on a scratch copy of `executor/`.

---

# Second audit: do the definitions of correctness constrain what they should?

Adversarial audit of the specifications at git `0b96ccc`, after the typed IR: given the theorems
as stated, can a pass, the emitter or the executor do something a Midnight contract author can
observe while every theorem stays true? Each finding below says what was wrong, what was done,
what constrains it now and what is still trusted.

**Short answer.** Without `--ledger-opt` the notions of correctness (`Pass.Sound`,
`Pass.SoundFor`) are sound for what they cover: they are unconditional equalities over every
circuit, input, transcript and oracle, and 72 planted bugs in passes, emitter, pruning, executor
definition, IR semantics, exporter, disclosure check and ledger check all break the build (that
round's 72; of the mutants that first survived, S4 and H1 still do, by design, see "Mutation
testing"; the third audit's round is in "Residual findings" at the end). What
they do not look at: everything about a call that fails (M1), the circuit's interface (M2), which
circuits are provable (M4), assertion messages (M6). With `--ledger-opt`, `Pass.SoundLedger`
compares completed executor runs against the VM model, in which `Kernel.checkpoint` does nothing,
so where a checkpoint cuts the transaction is not part of "same behaviour" (C1).

**After the fixes.** The model records every checkpoint, so `Pass.SoundLedger` now pins the ledger
state and effects at each one (C1). Every pass keeps the circuit's interface and the commitment
flag, and the set of provable circuits is stated (M2–M4), all in `build_correct`. Failing calls are
compared by a new notion, proved for `hashRanges` and `ledgerSink` and tested for the rest (M1;
after the third audit, see below). Merged assertions keep
both messages (M6).

## Findings

### C1 (critical for `--O3 --ledger-opt`). Ledger passes may move operations across `Kernel.checkpoint`

Midnight cuts a call's public transcript into a guaranteed and a fallible part at a `ckpt`; a
failure of the fallible part does not undo the guaranteed one, and the claimed effects belong to
the part their instructions are in. The VM model treats `ckpt` as an instruction without effect
(`Damp/Ledger/Vm.lean`, `Kernel.checkpoint_spec`), and `Pass.SoundLedger` compares completed runs,
so the position of `ckpt` relative to anything is unobservable. `ledgerSink` (`--O3 --ledger-opt`)
moves an effects-only statement below a following `ckpt`: a coin claim moves from the guaranteed
part to the fallible part with every theorem true and every comparison the tests make unchanged.

*Status: fixed.* The model now sees the checkpoint. `VmState` and `LedgerState` carry a log
`ckpts`; `ckpt` appends the stack it sees (`VmState.snapshot`: every entry's value and strength),
and a query returns the log of the request after the log before it (`Damp/Ledger/Vm.lean`,
`Damp/Ledger/Query.lean`). `Pass.SoundLedger` is textually unchanged, but `ledgerObservable`
contains the ledger state and so the log: two runs are now "the same" only if the state, effects
and context are equal at every checkpoint. `ShippedLedgerOK` and `build_correct_ledgerOpt` inherit
it. `ledgerOracle_ckpt` (`Damp/Proofs/Ledger/Effects.lean`): on a well-formed state `[ckpt]`
returns nothing and appends `(state, strong), (effects, weak), (context, weak)`;
`Kernel.checkpoint_spec` is restated to this. `ledgerOracle_then_ckpt`
(`Damp/Proofs/Ledger/OptMerge.lean`): after merging, the entry is what the request of the
instructions before the `ckpt` leaves.

The passes:
- `ledgerSink` no longer sinks across a checkpoint (`effectsSlots` and `isNonEffects` require
  `noCkpt`); it still sinks within a part.
- `ledgerEffectsMerge` inherits `noCkpt`.
- `ledgerHoist` does not move a context read above a statement with a `ckpt`. This is by
  construction; the theorem does not force it, because a read changes neither state nor effects.
- `ledgerReuse` no longer keeps a fact across a statement with a `ckpt`, so a read after a
  checkpoint is not answered from one before it. Within one transaction another call's fallible
  part may run between this call's guaranteed and fallible parts.
- `ledgerQueryReuse` empties its cache at `[ckpt]`.
- `ledgerMerge` keeps the order inside one request, so the merged log is the concatenation.
- `ledgerDeadStore` already stopped at `[ckpt]`; it is now proved to keep the log.
- The passes that rewrite inside one statement rewrite on either side of a `ckpt`.

Every entry of `ledgerPasses` (5) and `ledgerMaxPasses` (33) is proved again. The levels without
`--ledger-opt` already kept checkpoints: `Pass.SoundExec` quantifies over every ledger oracle, so
the same requests go out in the same order.

Tested by `lo_ckpt` in `test/ledger-opt.sh` (`executor/test/ledger-opt.mjs`), 2,302 checks. It
checks statically that each part has the same checkpoints and writes as at `--no-opt`. At run time
it cuts each call's transcript at every `ckpt`, replays the prefix through the runtime's
`QueryContext.query`, and requires state and effects equal to `--no-opt`'s. Built with the
unfixed compiler, the same test fails at `--O3 --ledger-opt` (`ledgerSink`) and, for
`ledgerHoist`, at the three `--ledger-opt` levels. The audit's `partitionTranscripts` experiment now
gives a guaranteed part of 6 instructions holding the claim, and a fallible part without it, at
all seven configurations.

*Still trusted:*
- Which checkpoint Midnight cuts at: the log pins every possible cut, not the choice.
- That the effects of the part after a cut equal those counted from empty: the log holds
  accumulated effects; no shipped pass adds or drops a claim, but that is not a theorem.
- On which side of a checkpoint an operation that changes neither state nor effects stands: a
  read's check (`popeq`), and every such operation that can fail (a missing map key, an `idx` out
  of range, the checks inside a mint). `Pass.SoundLedger` compares completed calls, so
  `[write; ckpt; failing op]` and `[write; failing op; ckpt]` are the same to it, while on chain the
  first keeps its guaranteed part and the second is rejected whole. `Pass.CkptsSameLedger`
  (the log a call reaches, completed or not) is proved for `ledgerHoist` only; `lo_ckpt` tests
  failing calls (third audit, N4, at the end).

### M1 (medium). A call that fails is outside every soundness notion

`Circuit.run` and `Exec.run` return `Option`; the notions are equalities of `Option`s, so they say
"fails iff fails" and nothing about which statement fails, which witnesses were asked or which
ledger programs were sent before the failure. `--O3` changes what happens before a failure.

*Status: three passes fixed; a notion for failing calls, proved for one pass, tested for the
rest.* Three passes could make a user witness be asked, in a call that then fails, a question the
unoptimized circuit never asks:
- `hashRanges` dropped a range check that a later hash implies, with a witness call between. It now
  keeps the check when a user witness or `call:` statement lies between.
- `BackwardCheck` strengthened a witness's guard to 1 from a later check. It no longer strengthens
  witness guards, nor (since the third audit, F3-4) the guard of a ledger statement with a program,
  which the ledger could refuse in a branch not taken.
- `witnessIfMerge` moved the second of two complementary calls above statements that can fail. It
  now moves it only past statements that certainly succeed when the first guard is 0 (`midSafe`).

Built-in witnesses (`ownPublicKey`, `createZswapInput`, `createZswapOutput`) are not barriers: in a
failing call they act on the call's own copy of the context. Ledger statements are not questions,
but they can fail (the ledger refuses a decrement below zero, a mint past 2^64): the third audit
found ledger passes that moved one below a user witness or a cross-contract call (F3-1..F3-3,
below), now fixed.

The notion (`Damp/Proofs/Optimize/Asks.lean`): `Exec.runAsks` lists the questions put to user and
`call:` witnesses up to and including the failing statement. `Pass.AsksPrefix p f` says the
optimized run's list is an initial segment of the original's; `Pass.AsksSame` says they are equal.
Proved: `Circuit.hashRanges_asksSame`, and against the modelled ledger (`Pass.AsksSameLedger`,
`Damp/Proofs/Optimize/LedgerSound.lean`: witnesses meeting `WitnessesOK`, a well-formed state)
`Circuit.ledgerSink_asksSameLedger`. Not proved for the other passes; they are covered by
`executor/test/fail-calls.mjs` with `test/FailCalls.lean`, run from `test/opt.sh`: 1,815
comparisons at seven levels, cross-contract callers included (in a simulated chain, where every
run of a callee is a question), and programs aimed at each pass of `--O3 --ledger-opt` (the
generator checks that every pass but five clean-ups changes one of them). Each call must fail
alike, ask the questions in an initial segment of `--no-opt`'s, fail with the same kind of failure
(a ledger refusal only where `--no-opt` is refused; a failed assertion with `--no-opt`'s message or
a `|` merge naming it), as the README's `opt.sh` row says.
`Exec.optimize_asks_same` stays a statement about completed calls at the default level.

Cost: the `--O3` benchmark rows grow from 453,511 to 465,578 (+2.66%) and `--O3 --ledger-opt` from
352,054 to 352,714 (+0.19%); the other levels are unchanged. About 11.6k of those rows are
coracle's `concede`, `guess` and `withdraw`, whose two complementary witness calls no longer merge.
The statements between them succeed when the first guard is 0 only because an unasked witness's
results are 0, and 0 fits every alignment. Merging them again needs a theorem that the persistent
hash succeeds on every in-range input, which is open. The ledger passes other than `ledgerSink`
are covered by the same test at the `--ledger-opt` levels, not by a proof.

### M2 (medium). The soundness notions do not constrain a circuit's interface

Nothing in `Pass.Sound`, `Pass.SoundLedger`, `ShippedOK` or `ShippedLedgerOK` mentions a circuit's
name, argument shapes, result shape, a witness's shape, an assertion's message, input names and
ranges, or `errors`; the JS executor converts arguments, results and witness answers with exactly
those shapes. A pass that renames a circuit and forgets its argument shapes is proved sound
(mutant S8).

*Status: fixed, proved.* Every pass keeps the circuit's interface (`Pass.KeepsInterface`,
`Damp/Proofs/Optimize/Interface.lean`): the shipped circuit's name, argument and result shapes,
inputs, commitment flag, builder errors and output types are those of the original. Every witness
call of the shipped circuit has the name and shape of one the original makes, and
`witnessIfMerge` merges only calls of the same name and shape
(`WitnessIfMerge.tryMergeWitnesses_same`, `Circuit.witnessIfMerge_keepsCalls`). This is the
`interface` clause of `ShippedBase` (`Circuit.SameInterface`), so `build_correct` states it at
every level, with and without `--ledger-opt`. A circuit with builder errors is refused at every level
(`Emit.circuit_errors`, `buildCore_refuses_errors`). Assertion messages are not part of the
interface (M6).

### M3 (medium). With `--ledger-opt` nothing constrains the communications commitment flag

`ShippedLedgerOK` has no clause about `commCommitment`, and `shippedLedgerOK_of` does not need
`Pass.KeepsComm`: a ledger pass that clears the flag builds green (mutant S5).

*Status: fixed, proved.* The commitment flag is part of `Pass.KeepsInterface` (M2), which
`ShippedBase` carries, so the shipped IR circuit's flag is the original's under `--ledger-opt` too.
Mutant S5 now breaks a proof. That pinned the IR circuit, not the emitted ZKIR (third audit, F2-2):
`ShippedBase` now also states that the ZKIR is what `Emit.circuit` returns for the shipped circuit
(`emitted`) and that its flag is the original circuit's (`commCommitment`), so `build_correct` and
`build_correct_ledgerOpt` say both.

### M4 (medium). Which circuits are provable depends on the level; no theorem mentions `needsProof`

`zkirFiles` writes a `.zkir`, and the executor registers a verifier key slot, only for circuits
with `Circuit.needsProof`, computed on the shipped circuit. `simplify` deletes a ledger statement
whose guard is the constant 0, so a circuit `if false then total.write …` is provable at `--no-opt`
and not at the other levels. A mutant of `needsProof` that ignores typed ledger statements builds
green (S1).

*Status: stated, proved.* The `.zkir` files written are exactly those of the shipped circuits
that need a proof (`mem_zkirFiles`, an iff, which is the third conjunct of `build_correct` since the
third audit; that the command line writes `zkirFiles srcs` is the untrusted `IO` of `Contract.build`).
A shipped circuit needs a proof only if the original does (`ShippedBase.needsProof`, from
`Circuit.SameInterface.needsProof`: every pass keeps the mark of a ledger statement, F2-1). A shipped circuit that
needs none has no public inputs, neither in its ZKIR runs nor in the executor
(`Circuit.run_groups_of_needsProof`, `Exec.run_groups_of_needsProof`, `ShippedBase.noProof`). A
pass may still remove a circuit's last ledger statement when that statement can never run, as
compactc does, so the provable set may be smaller than at `--no-opt`, never larger. Mutant S1 now
breaks a proof.

### M5 (medium). The typed IR was outside the test suite

The typed IR was proved, ran and matched the real tools, but nothing in `test/full.sh` ran the
tests that showed it: `executor/test/typed-ops.mjs` and `typed-contract.mjs` and the Lean evaluator
on the typed vectors were run by hand only; `test/executor.sh` had no typed statement; the docs
said typed instructions were neither modelled nor emitted. One hole in a check: `Contract.check`
matched `.witness` only, so a `witnessTyped` named `call:…` was not checked against the declared
contract types.

*Status: fixed.* What each suite now covers of the typed layer:

| suite | typed coverage |
|---|---|
| `test/executor.sh` | `Exec.run` against the JS executor on the six typed examples (`crypto_hashes`, `jubjub`, `secp256k1`, `secp256r1`, `ed25519`, `zkir_full`) with the 159 calls of `executor/test/crypto-calls.mjs` (typed arguments, results, witnesses, ledger reads and writes), and 16 synthetic typed cases (`bindVal` of `ecMulGen`, `fromCoords` on and off the curve, point `add` with `constrainEq`, `inv` of 0, Keccak with `bytes32IntoLowHigh`, `condSelect` / `testEq` / `not`, `witnessTyped` asked, not asked, out of range, refused), four of them also as the default level, `--O2` and `--O3` ship them and through each level's ZKIR; then `typed-contract.mjs` (the hand-written typed fixtures against compactc's modules and the real checker) |
| `test/all.sh` | `executor/test/crypto-contracts.mjs`: the same calls through the executor on Damp's `contract.json` and through compactc's generated module, from the same state: results, proof data and ledger afterwards equal, both ZKIRs accept the executor's proof data. (`executor/test/run.mjs` does not call the typed contracts; this test does) |
| `test/semantics.sh` | the vectors from real calls now include every typed example circuit that has a ZKIR file, with their tampered forms; then `typed-ops.mjs` (every typed operation against independent computations and the real checker, 1,516 circuits) writes its circuits with the checker's verdicts as vectors, and `damp-semantics-test` must reach the same verdict on each |
| `test/loader.sh` | already loaded every typed `.zkir` the examples emit, at five levels |
| `test/keygen-types.sh` | new: `checkTyped` against key generation (see "Producer check and key generation" below) |
| `test/golden.sh` | the typed examples' ZKIR and `contract.json` at all seven flag sets |
| `test/opt.sh`, `test/ledger-opt.sh` | unchanged here; whether they run the typed examples is up to those suites |

`Contract.check` now checks every witness statement, native or typed, named `call:…` (guarded by
`#guard`s in `Damp/Compile/Export.lean`).

**Producer check and key generation.** Midnight's key generation (`zkir-v3 compile-many`,
`mock-compile`) refuses some typed instruction and operand combinations that the off-circuit
checker evaluates. `Zkir.IrSource.checkTyped`, which the emitter runs on every circuit, followed
the checker in one place: it allowed `cond_select` on byte strings, which key generation refuses
("Unsupported cond_select: Bytes(n) ? Bytes(n)"). It now refuses it. On every other instruction
and type of a 409-circuit probe set it already agreed (`to_bytes` / `into_bytes32` of `Bool`,
`Byte`, `Bytes` and of a Secp point, `neg` / `inv` / `add` / `mul` by type, `bytes32_from_low_high`
on non-natives, `and` / `or` / `xor` on non-`Bool`, `not` on `Bool`, `from_bytes` targets and
lengths). `test/keygen-types.sh` runs both on every probe (`test/keygen/`) and requires the same
verdict. `Damp/Zkir/Semantics.lean` still follows the checker; only the producer check follows
key generation.

### M6 (medium/low). Assertion messages are not preserved

`--O2` reports the message of a branch that did not run: `mergeChecks` merges two guarded asserts
and keeps the first message.

*Status: fixed for merging.* `MergeChecks.mergePair` was the only place that picks a message when
merging. It now uses `joinMsg`: equal messages stay, different ones become `"A | B"` in source
order, and an empty one gives no message. `Circuit.mergeChecks_msg`: every assert message of
`c.mergeChecks` is one of `c`'s, or `joinMsg` of two of them, and `joinMsg_eq` spells `joinMsg` out
(the common message, `""` if either is empty, `"A | B"` otherwise), so a `joinMsg` that drops a
message breaks a proof (third audit, N1). Asserts that `AssertEq` and
`AssertZero` turn into constraints report no user message (only "value … out of range"), as
before. No theorem relates messages across the other passes: a pass that erased every message
would still be proved sound (mutant S4). The failing-calls test of `test/opt.sh` compares messages
with `--no-opt`'s.

### Emitter completeness

The optimizer could turn a circuit the emitter accepted into one it refused, because the emitter
refused an operand it could not show to be native. *Status: fixed.* The emitter no longer refuses
on nativeness; it emits a `mul o 1` check instead (`Emit.coerce`, DESIGN.md §4). That no error of
the emitter depends on which variables may be typed is true by construction; it is not a stated
lemma.

### M7 (medium, by design). `--ledger-opt`'s witness hypothesis rests on one name table

`WitnessesOK` is defined from `witnessClass`, the same table of names the passes' barriers use. If
the table classified every user witness as isolated (mutant H1), `lake build Damp` would stay
green, the passes would again move and drop ledger statements across user witnesses, and the
hypothesis would silently become "user witnesses do not see the ledger". No theorem prevents
that; a hypothesis cannot. What protects it is tests: the `#guard`s at
`Examples/OptLedgerDeadStore.lean`, `Examples/WitnessBarrier.lean` and
`Examples/OptLedgerMergeEffects.lean` (part of the default `lake build`; they fail under H1),
`test/witness-effects.sh` (what the runtime's witnesses do, measured) and `lo_witness` in
`test/ledger-opt.sh`. A surface program cannot make a witness violate it: a user witness named
like a built-in is dispatched to the built-in, consistently with its class, and `call:` names must
be declared contract-type circuits (`Contract.check`, now for typed witnesses too).

*Status: documented; part of the trusted base.*

### L1–L5 (low)

- **L1.** DESIGN.md's table of `Pass.SoundLedger` passes listed four; `ledgerMaxPasses` has 33
  entries (22 distinct passes). *Status: documented:* DESIGN.md §4, "The `--ledger-opt` passes",
  lists every one with what it may move, merge or remove.
- **L2.** `Exec.FromLedger`, which `ShippedBase.groups` concludes, is existential: each active
  group is the encoding of *some* instruction of *some* ledger statement answered from *some*
  state. The precise statement is `Exec.step_ledger_agrees`, which is per step and not in
  `build_correct`. *Status: documented* (trusted base, below).
- **L3.** The JS executor hands a user witness its arguments as raw field elements: a `Point`
  argument arrives as two bigints, and no argument is checked against the declared type.
  *Status: documented* (trusted base below; [parity.md](parity.md)).
- **L4.** `Impact.Op.encode` has no bound on the operands it packs into an opcode: `dup 16` and
  `swap 0` both encode to `0x40`, `idx` of an empty path encodes as `idx` of a one-key path. The
  surface library never produces such operands. *Status: fixed by a check.*
  `Impact.Op.operandsInRange` (`dup`, `swap`, `ins`: `n < 16`; `idx`: 1 to 16 keys; `idxStack`: at
  most 15 literal keys) is checked by `Contract.check` on every ledger instruction of every circuit;
  `Contract.emitAll` runs it on the shipped contract, so on every circuit as optimized, at every
  level, and the build fails otherwise. `Impact.Op.packed_of_opcode` (`Damp/Compile/Export.lean`):
  for in-range operands, two of these instructions with the same first public-input element are the
  same instruction family with the same operand. That every pass keeps operands in range is not
  proved (it is checked on each build); it would be a conjunct of `ledgerProblem`, with a proof
  for every ledger pass.
- **L5.** `test/golden.sh` iterated over the reference files only, so an extra emitted `.zkir` or
  contract went unnoticed, and it covered the default level only. *Status: fixed:* it compares the
  emitted set with the reference set in both directions, at all seven flag sets (`test/golden/`
  for the default level, `test/golden-levels/<level>/` for `--no-opt`, `--O2`, `--O3`,
  `--ledger-opt`, `--O2 --ledger-opt`, `--O3 --ledger-opt`; 13 MB).

## Mutation testing

One mutant at a time, `lake build` of the affected targets. Mutant ids are unrelated to the
finding numbers.

- **72 single mutants killed** (M01–M82, numbers not all used): every side condition of 13
  non-ledger and 6 ledger passes, the emitter (range checks, comparison operand order, native
  checks, hash halves and alignment, guards), the pruning, the executor's definition, the IR
  semantics, the exporter, the disclosure check, the ledger check and the typed bookkeeping
  (`typedDefs`, `typedVars`). Each breaks a proof.
- **9 mutations survived every proof** at the audit, each belonging to a finding above. After the
  fixes all but S4 break a proof:

| mutation | finding | after the fixes |
|---|---|---|
| S1: `needsProof` ignores typed ledger statements | M4 | killed |
| S2: `simplify` clears the builder errors | M2 | killed |
| S3: `simplify` replaces every witness result shape | M2 | killed |
| S4: `simplify` erases assertion messages | M6 | survives, by design (messages are not part of any notion; the failing-calls test catches it) |
| S5: `ledgerMerge` clears the communications commitment flag | M3 | killed |
| S6b: `witnessIfMerge` merges witnesses of different shapes | M2 | killed |
| S7b: `Emit.circuit` emits a circuit with builder errors | M2 | killed |
| S8: `simplify` renames the circuit and forgets its argument shapes | M2 | killed |
| H1: every user witness classified isolated | M7 | survives, by design (a hypothesis; the examples' `#guard`s catch it) |

The checkpoint fix adds mutants that now break a proof:
- `ckpt` counted as non-effects in `ledgerSink` (`Damp/Proofs/Optimize/LedgerSink.lean`);
- `ledgerIntraDeadStore` scanning past a `ckpt`;
- `ledgerDeadStore`'s `overwrites` looking past `[ckpt]`;
- `effectsSlots` without `noCkpt`;
- the model's `ckpt` made a no-op again (`Damp/Proofs/Ledger/OptFrame.lean`,
  `Damp/Proofs/Ledger/Effects.lean`).

## Trusted base, link by link

```
surface Lean (CircuitM)  ── is ──►  IR Circuit
IR Circuit c ──T Pass.Sound / SoundFor Crypto.prims──► f c
           └──T Pass.SoundLedger (--ledger-opt)──► f c        (completed runs, VM model, checkpoint log)
f c ──T Emit.pruned_run_eq, circuitCore_correct, Emit.circuit_exact──► IrSource
IrSource ──T ofJson_toJson / ofText──► JSON tree / text   ──D jsontext.sh──► file ──D loader.sh──► zkir-v3 loader
IrSource.run / preprocess ──D semantics.sh (typed included)──► zkir-v3 check ── upstream ──► prover
IrSource ──D keygen-types.sh (checkTyped)──► zkir-v3 key generation
f c ──T Export.ofText──► contract.json ──D executor.sh (typed included)──► executor.mjs
Exec.run ──T run_accepted_by_emitted, run_none──► IrSource.run
ledgerOracle (VM model) ──D vm.sh──► onchain-runtime
per-statement queries ──D ledger-opt.sh (lo_ckpt: prefix at each ckpt)──► the chain's replay of each part (F4)
```

`T`: a theorem; `D`: a differential test in `test/full.sh`.

**Proved** (Lean, no `sorry`, the three standard axioms): each pass's soundness notion (`Pass.Sound`
without a hypothesis; `SoundFor Crypto.prims` at `--O3`; `SoundLedger` under `WitnessesOK` and a
well-formed state with `--ledger-opt`); that the emitted ZKIR means exactly the shipped circuit
(`Emit.circuit_exact`) and, without `--ledger-opt`, accepts exactly what the `--no-opt` ZKIR
accepts under `preprocess` (`shipped_preprocessFor`); the JSON and text round trips of the ZKIR and
of `contract.json`; what the executor's definition records is accepted by the emitted ZKIR
(`run_accepted_by_emitted`); the encoding of in-range packed Impact operands is injective
(`Impact.Op.packed_of_opcode`); under `--ledger-opt`, the state, effects and context at every
checkpoint (C1); every pass keeps the interface and the commitment flag (`Pass.KeepsInterface`),
and the emitted ZKIR is `Emit.circuit` of the shipped circuit with the original's commitment flag
(F2-2); the `.zkir` files written are exactly those of the shipped circuits that need a proof, a
shipped circuit needs a proof only if the original does, and the others have no public inputs
(M4, F2-1); `hashRanges` asks a failing call's witnesses the same questions
(`Circuit.hashRanges_asksSame`), and so does `ledgerSink` against the modelled ledger
(`Circuit.ledgerSink_asksSameLedger`); `ledgerHoist` reaches the same checkpoint log in a call
that completes or fails (`Circuit.ledgerHoist_ckptsSameLedger`); merged assertion messages are
among the original's or their `"A | B"` merge (`Circuit.mergeChecks_msg`, `joinMsg_eq`). `build_correct` collects these for every successful build.

**Only tested**, link by link:

1. *Surface → IR.* The IR value is the program; the interface theorems cover what they state. No
   run rules for the signature checks or for circuits with a typed variable ([parity.md](parity.md)).
2. *IR evaluator → Midnight's checker.* `Damp/Zkir/Semantics.lean` = `zkir-v3 check`:
   `test/semantics.sh` (real calls of every example, typed ones included, tampered and
   synthetic circuits, operator edge vectors, and the 1,516 typed-instruction circuits).
3. *Primitives.* `Crypto.prims` (Poseidon, the persistent hash, Keccak-256, SHA-512,
   hash-to-curve, the four curves and their fields) = Midnight's primitives:
   `executor/test/typed-ops.mjs`, `test/semantics.sh`, `test/o3-fold.sh`. At `--O3` a folded
   constant and a range check traded for a property of the persistent hash depend on it.
4. *Producer check → key generation.* Every circuit `checkTyped` admits can be synthesized:
   `test/keygen-types.sh`, one probe per instruction and type.
5. *Checker → prover.* Upstream (the Agda proof covers ZKIR 3.0, not 3.2).
6. *Files.* `Json.pretty` writes text that lexes as `Text.toks` (`test/jsontext.sh`); Midnight's
   loader reads each `.zkir` as Damp's reader does (`test/loader.sh`).
7. *JS executor → `Exec.run`.* `executor.mjs` is tested against the Lean definition
   (`test/executor.sh`, typed statements and examples included), not proved. Its value conversion
   is outside both: witness arguments reach user code as raw field elements, unchecked against
   the declared type (L3); `ledgerView`; the runtime's built-ins and `crossContractCall`.
8. *Public inputs.* `ShippedBase.groups` concludes `Exec.FromLedger`, which is existential (L2);
   the per-step statement is `Exec.step_ledger_agrees`, not part of `build_correct`.
9. *Witnesses (`--ledger-opt`).* `WitnessesOK` of the runtime's witnesses, including `CallIsolated`
   (`test/witness-effects.sh`, `test/calls-isolation.sh`), and the `witnessClass` name table it is
   defined from, protected by `#guard`s in `Examples/OptLedgerDeadStore.lean`,
   `Examples/WitnessBarrier.lean`, `Examples/OptLedgerMergeEffects.lean`, by
   `test/witness-effects.sh` and by `lo_witness` in `test/ledger-opt.sh`, not by a theorem (M7).
10. *VM model → runtime* (`--ledger-opt`): `test/vm.sh`; `σ.WF` of the starting state; one query per
    ledger statement = the chain's replay of each partition (F4); gas. *Checkpoints* (C1): which
    `ckpt` Midnight cuts at (every possible cut is pinned, not the choice); that the effects of the
    part after a cut equal those counted from empty (the log holds accumulated effects); on which
    side of a checkpoint an operation that changes neither state nor effects stands, a read's
    check or an operation that can fail (N4): proved for `ledgerHoist`
    (`Pass.CkptsSameLedger`), held by the passes' own rules otherwise. The runtime cut is tested by
    `lo_ckpt`: the content of each part at all seven configurations, and calls that fail after and
    before a checkpoint.
11. *Failing calls* (M1): `Pass.AsksPrefix` is proved for `hashRanges` (`AsksSame`) and, against
    the modelled ledger, `ledgerSink` (`Pass.AsksSameLedger`); for every other pass, the other
    ledger passes included, that a failing call asks an initial segment of `--no-opt`'s questions
    (user witnesses, cross-contract calls and the callees' runs) and fails with the same kind of
    failure is tested (`test/opt.sh`, 1,815 comparisons). What "certainly succeeds" means for
    `witnessIfMerge`'s `midSafe` and `ledgerInterleave`'s `blockSafe` (a persistent hash of
    operands known to fit, or of the zero results of a witness not asked and of values that are 0
    with them) is tested, not proved.
    The guarantee costs `--O3` 2.66% of the benchmark rows (second audit) and `--O3 --ledger-opt` 1.14% (352,714 to 356,723) at the
    third audit (356,785 with the masks the in-circuit fix keeps, I2); getting the second audit's
    cost back needs a theorem that the persistent hash succeeds on every in-range input (open).
12. *Impact operands.* That every pass keeps packed operands in range is checked on each build
    (`Contract.check`), not proved (L4).
13. *Assertion messages* (M6): only `mergeChecks` is constrained (`Circuit.mergeChecks_msg`); the
    other passes are covered by the failing-calls test.

# Third audit: does the circuit enforce what the model checks?

Every theorem is about `Zkir.IrSource.run`, the Lean model of Midnight's off-circuit checker
(`preprocess`). The verifier key is built from the constraint system that key generation
synthesizes from the same file, and that constrains less in five places
(`docs/zkir-semantics.md` §9). Two passes relied on exactly those places.

## Findings

**I1 [critical, `--O2`, `--O3`, every `--ledger-opt` level] `assert` of a non-boolean.**
Off-circuit `assert c` requires `c = 1`; the circuit only `c ≠ 0`. `Circuit.assertEq` rewrote
`assert (e == 1)` to `assert e` for any `e`, true only off-circuit. Demonstrated with the real
prover (upstream's `prove_unchecked` + `verify`): for `require (x * i ==. 1)` the `--O2`/`--O3`
verifier keys accepted `x = 2, i = 3`; `--no-opt` refused.

**I2 [critical, `--O3`] a guarded read unmasked.** A `private_input`/`public_input` whose guard
is 0 is 0 off-circuit and a free cell in the circuit. `GuardSelect.gzAfter` recorded "every
result of a guarded witness call or ledger read is 0 when the guard is 0", and `rwGuard` removed
the `select g v 0` that masked it. Demonstrated: at `--O3` a ledger write of a prover-chosen value
verified with `g = 0`, for a witness result and for a ledger read. Shipped instance:
`test/golden-levels/O3/step/step.zkir` (and `O3-ledger-opt`).

Same root, latent: `HashBounds` turned "0 when the guard is 0" facts about guarded reads into
bounds the circuit does not enforce (an `Examples/OptHashBounds.lean` check pinned one: `lt 64 v
v` folded to 0 for a guarded witness result `v`).

## Fixes

* **The emitter** (`Emit.stmt`, `.assert`): the IR's `assert c` means `c = 1`. It is emitted as
  `assert` when `c`'s register is 0 or 1 in the circuit (`Emit.inCircuitBool` over
  `Emit.boolVars`: comparisons, `not`, boolean operations, selects between such values, constants
  0/1, Boolean inputs and reads, variables range-checked to a bit), otherwise as `constrain_eq c 1`
  (`Emit.assertOne`; `Emit.step_assertOne`: the same meaning in `Instr.step`, so
  `circuitCore_correct` keeps its statement). The default level's goldens are unchanged; one
  benchmark circuit at the default level (`election_core.advance`, an asserted Boolean ledger read)
  now emits `constrain_eq`, one row fewer.
* **`assertEq`** is sound again with the emitter fixed but buys nothing (`assertZero` gives the
  same `constrain_eq`; benchmark totals identical with and without): removed from `fullPasses`.
* **`GuardSelect.gzAfter`** records nothing for the results of witness calls and ledger
  statements; only bindings of `select`s (whose `cond_select` the circuit enforces) add facts.
* **`HashBounds`** uses `GuardZero.afterSelects`, the same without witness/ledger facts.
  `ShareBranchPhash` keeps its facts: it uses them only to show the merged hash fails where the
  two did, and keeps the active arm hashed.
* Every other use of "an inactive read is 0" was checked (below); none drops a mask the circuit
  needs.

| Place | Verdict |
|---|---|
| `GuardSelect.gzAfter` (`readAll_false_zeros`, `assign_zeros_mem`) | not enforced: fixed (facts removed) |
| `HashBounds.hashFacts` via `GuardZero` | not enforced: fixed (`afterSelects`) |
| `ShareBranchPhash` (`GuardZero.after`, `checkGuardZeroVar`) | completeness only; the merged hash still range-checks the selected arm, the guarded read reaches the verifier only masked (checked by `checkInCircuit`): kept |
| `Simplify.witnessSkipped` / `ledgerSkipped` (`readAll_inactive`, `known := reads.map (·, const 0)`) | statement deleted, variables replaced by the constant 0: enforced |
| `Bounds.witnessBounds` | the range check is emitted unguarded on the cell: enforced (only a bound) |
| `WitnessIfMerge`, `LedgerIfMerge` | keep `select g fv 0`: enforced |
| `LedgerMerge`, `LedgerDupRead` (`assign_zeros`) | reads stay under the same guard, no mask removed |
| `LedgerReuse`, `LedgerQueryReuse` hits | bind `select g v₁ 0` (or the same guard's read): enforced |
| `ZeroLedger` | statically-0 guard; `impact` under 0 hands the verifier 0 |
| `BackwardCheck` | the later check it relies on is an `assert`/`constrain`, exact in the circuit after the emitter fix |
| `AssertSplit` | each conjunct becomes an `assert` meaning `= 1` exactly in the circuit: sound after the emitter fix |
| `Asserts.assumeConst` ("`c = 1` after `assert c`") | sound after the emitter fix |
| `Executor`, `ExecutorComplete`, `SimplifyExecutor` | about the executor's model, not the circuit |

## What constrains it now

`Zkir.IrSource.checkInCircuit` (`Damp/Zkir/Checks.lean`), in `checkProducer`, so every emitted
circuit at every level is refused unless (a) every `assert` operand is 0 or 1 in the circuit,
(b) every value depending on a guarded-off read reaches the verifier only masked by a guard that
implies the read's (a taint analysis with guard implication through `cond_select`, products,
negations and guarded equalities), (c) no `impact` without inputs has a non-constant guard, (d)
every `less_than` operand whose width differs from its circuit bound is bounded in the circuit (an
in-circuit bound analysis through arithmetic without wrapping, selects, casts and `Uint.sub`'s
asserted `a ≥ b`), or is computed from ledger reads, which the transcript pins to the on-chain
state (trusted: the state holds only values the contract's own checked writes produced; compactc
emits no range check there either). `Examples/InCircuitAccept.lean` keeps 46 ordinary circuits
that must be accepted at all seven flag sets; the first version of this rule refused 16 of them.
compactc's 191 circuits for `test/oracle/` pass it (`test/incircuit.sh`). The audit's scanner
finds no flagged site in the new outputs beyond those compactc has. The real-prover harness
(`test/forge/`, by hand): every forged witness is now refused at `--no-opt`, default, `--O2`,
`--O3`; the honest one verifies.

## Still trusted

That the table of `docs/zkir-semantics.md` §9 is complete (read from upstream's source): the
in-circuit meaning of the other instructions is taken to be `check`'s. `Damp/Proofs/InCircuit.lean`
proves only that an in-circuit run of `assert` and guarded native reads is a model run when the
asserted values are bits and the guarded-off reads are 0; that `checkInCircuit` guarantees this
(or that zeroing such reads gives a run with the same public inputs) is enforced by the decidable
check, not proved. `checkInCircuit` is a sufficient syntactic condition: a sound circuit it cannot
see through would be refused at build time, not shipped.

## Also in the third audit: failing calls under `--ledger-opt`, and what `build_correct` says about the build

Findings F3-1..F3-4 (failing calls), F2-1 and F2-2 (the statement of `build_correct`), and the
documentation mismatches D1–D5 of the third audit, with what was done.

### F3-1, F3-2, F3-3 (high, `--O3 --ledger-opt`). A failing call asked questions `--no-opt` never asks

M1 says a failing call asks an initial segment of `--no-opt`'s questions. Three ledger passes broke
it, shown through the executor and, for F3-1, against the VM model in Lean
(`AsksPrefix Crypto.prims (buildPassWith .max true)` false):

- F3-1: `ledgerSink` sank a ledger statement the ledger can refuse (a decrement of a counter at 0)
  below a cross-contract call, so the callee ran in a call that `--no-opt` refuses first.
- F3-3: `ledgerSink` sank an effects-only statement the ledger can refuse (a mint past 2^64) below a
  user witness.
- F3-2: `ledgerInterleave` placed statements of the first of two complementary blocks (a failing
  cast, a `require`) after the second block's witness; once with an argument that was not the value
  of the call (an earlier pass had replaced it by the constant the moved `require` implies).

*Status: fixed; `ledgerSink` proved, the others tested.* A ledger statement no longer sinks past a
statement that asks a user's witness or makes a cross-contract call (`LedgerSink.canSink`,
`Stmt.asksWitness`); the built-in witnesses are still passed. `Circuit.ledgerSink_asksSameLedger`:
against the modelled ledger, with witnesses meeting `WitnessesOK` and a well-formed state, the
sunk circuit asks the same questions in the same order, completed or not (`Pass.AsksSameLedger`, a
ledger form of `Pass.AsksSame`; against an arbitrary ledger oracle no pass that moves a ledger
statement can have it). Two blocks are interleaved only if the second asks nothing, or every
statement of the first certainly succeeds where the first guard is 0
(`LedgerInterleave.interleaveSafe`, `blockSafe`: `midSafe`'s cases, and a persistent hash of
operands known to fit their slots or that are the zero results of a witness of the block, which is
not asked there, or values the block computes that are 0 with them, `zeroE`). `ledgerDeadStore` no longer drops a write across a cross-contract call: had the
ledger refused the write, the call would never have been made.

The sweep of the other passes. `ledgerHoist` and `ledgerMerge` move ledger statements up (a refusal
then comes earlier, asking less); `ledgerIfMerge` and `witnessIfMergeLedger` move the second
statement up, the witness only past what `midSafe` admits; `ledgerCompMerge` and
`ledgerEffectsMerge` merge adjacent statements; `ledgerQueryReuse`, `ledgerReuse`, `ledgerDupRead`
and `deadZeroLedger` drop statements that cannot fail where they stood; the passes inside one
ledger statement move nothing past a witness. None needed a change.

Tested: `executor/test/fail-calls.mjs` now runs the contracts that call others (the examples'
`caller`, `top`, `relay`, `picker`, and `fail_via` of `test/FailCalls.lean`) in a simulated chain
per level, where every run of a callee (contract, circuit, inputs, its own questions) is a question;
`test/FailCalls.lean` holds the auditor's programs and programs aimed at each pass of `--O3
--ledger-opt` (a refused decrement, a mint overflow, a failing cast or `require` before a user
witness or a cross-contract call, with and without guards), and fails if a pass of
`ledgerMaxPasses` changes none of them (five clean-ups that no program, and no benchmark circuit,
makes change anything are listed with the reason). Run against the unfixed compiler's output, the
test reports F3-1 (`via`, `viaIf`, `viaReq`, `pick`), F3-2 (`h1`, `h2`, `h3`), F3-3 (`m`, `mints`)
and F3-4 (`bw`). Cost, on the benchmark: `--O3 --ledger-opt`
rows grow from 352,714 to 356,723 (+1.14%; instructions 3,553 to 3,618); the other levels are
unchanged. All of it is coracle: `guess` (+3,916 rows), whose first branch checks the requested
position (`pos - 1 < 9`), a check that fails on a bad argument and that interleaving placed after
the other branch's witness, exactly the F3-2 pattern; and `start` (+93). `blockSafe` was widened,
until the rest of coracle interleaved again, with what holds where the guard is 0: the results of
a witness not asked and the reads of a ledger statement not run are 0 (`Exec.step`), so are sums,
negations, products and copies of them, `g' * e = 0` and `select g' x y - y = 0` hold, and only
the statements of the first block placed after the second block's first question are
required to succeed. These cases are tested, not proved.

With the in-circuit fix (I2) a branch keeps the mask `select g v 0` around what it computes from
its guarded reads, and the figure is 356,785 rows (3,646 instructions): over 356,723, the 62 rows
that fix costs at this level by itself (352,714 to 352,776), the cost of the guarantee unchanged.
One more case of "0 where the guard is 0" was needed for that (`LedgerInterleave.zeroE`): a
conditional on a bit that certainly evaluates, both of whose branches are 0 there, is 0 there,
since `select` evaluates its condition and both branches and gives one of the branches
(`Expr.evalVal`). The shape is `Uint.sub`'s
`select g (a - b) 0` with `a` and `b` reads of the branch: the change of `sendShielded`, which the
branch then hashes in a 16-byte slot. Without the case `coracle.concede` and `coracle.withdraw`
were not interleaved (38,410 and 61,178 rows for 23,037 and 34,479; 398,857 in all). A conditional
with a branch that is not 0 there is not recognised, whatever its condition. Tested by `fail_il3`
of `test/FailCalls.lean`: `sub`, `subTwo` and `either` have the shape and must be interleaved
(the generator checks the list of circuits `ledgerInterleave` changes); `mix` and `alt` put an
unchecked argument in one branch, so that the hash fails on 1000 where the guard is 0, and must
not ask the second branch's witness first (with "one branch is 0" as the rule, the test reports
both). `Examples/OptLedgerInterleave.lean` holds the same shapes as IR.

### F3-4 (low, `--O3`). A ledger refusal replaced an assertion's message

`BackwardCheck` set to 1 the guard of a ledger statement that a later check requires, so where the
guard was 0 the ledger ran the statement of a branch not taken and its refusal was reported
instead of the failed assertion. It now strengthens only the guard of a ledger statement with no
program. `fail-calls.mjs` compares the kind of failure: where `--no-opt` fails at an assertion, the
optimized call fails at an assertion naming its message or at a check without a message, never at
a ledger refusal; where `--no-opt` is refused by the ledger, at a refusal or at a check (a check
moved up).

### F2-1 (medium). Nothing tied the shipped circuit's `needsProof` to the original's

A pass that prepends an empty ledger statement made every circuit provable and satisfied every
clause. *Status: fixed, proved.* The interface marks ledger statements (`WSig.ledger` in
`Stmt.wsig`), so every pass that keeps the interface keeps "has a ledger statement" one way:
`Circuit.SameInterface.needsProof`, and the clause `ShippedBase.needsProof : s.needsProof = true →
circ.needsProof = true`, in `build_correct` and `build_correct_ledgerOpt`. The converse is not
stated: a pass may remove the last ledger statement of a circuit when it can never run. The
auditor's `evilProvable_keepsInterface` no longer goes through.

### F2-2 (medium). Under `--ledger-opt` no clause tied the emitted ZKIR's commitment flag to the circuit's

*Status: fixed, proved.* `ShippedBase.emitted : Emit.circuit s = .ok src` (every theorem about
`Emit.circuit` applies to the shipped ZKIR) and `ShippedBase.commCommitment : src.commCommitment =
circ.commCommitment`. The auditor's `flipComm_shippedLedgerOK` no longer goes through. The third
conjunct of `build_correct` is now the iff of `mem_zkirFiles` (D3).

### Documentation (D1–D5)

`DESIGN.md` says that `mkCircuit_run` and `select_is` are about native values (`mkCircuit_runTyped`,
`select_wire_is` for typed ones); the `compile_sound` of the first audit is marked as a proposal;
`docs/ledger-model.md` says that the `XRuns` rules need native values; M1, M3, M4 and the trusted
base above say what is now proved and tested. `Circuit.mergeChecks_msg` states the merged message
explicitly (`"A | B"` when the two differ and neither is empty) instead of through `joinMsg`.

## Residual findings of the third audit's specification round (N1–N5) and its mutation table

The third audit also red-teamed the specifications again (findings N1–N5) and planted 30 new
mutants (m04–m35; m22 unused, m25 a no-op). F4-1 of that round is I1 above; F2-1, F2-2 and
F3-1..F3-4 are the sections above.

### N1 (low). `Circuit.mergeChecks_msg` held only through `joinMsg`'s definition

The theorem concluded `m = joinMsg m1 m2`, so a `joinMsg` that dropped the second message (m09) or
glued an empty one to the other (m34) built green. *Fixed, proved:* `joinMsg_eq` spells the three
cases out. *Holds it now:* both mutants, applied one at a time, fail `lake build
Damp.Proofs.Optimize.MergeChecks` (`joinMsg_eq`). *Trusted:* messages through the other passes
(S4, item 13).

### N2 (medium). `witnessIfMerge`'s `midSafe` is held by no theorem

Unchanged: m10 (the ledger case of `midSafe` without `guardImplies`) builds the proofs green and
is killed by the `#guard` at `Examples/OptWitnessIfMerge.lean` and by `fail-calls.mjs`. What
"certainly succeeds" means is tested, not proved (item 11).

### N3 (low). The executor's range check on a typed witness result was held by no test (m23)

`assignTyped` and `zeroTyped` in `executor/src/executor.mjs` refuse a range on a result that is
not native, as `Exec.assignTyped` does (only a native value can pass a range). No test had such a
result. *Fixed, tested:* four synthetic cases of `Test/Executor.lean` (a `witnessTyped` with a
`Bytes<1>` result and a range, asked and not asked; the same without a range), so `Exec.run` and
the JS are compared on them. *Holds it now:* deleting the check in `assignTyped` (m23) or in
`zeroTyped` each makes `./test/executor.sh` report one disagreement. A typed ledger read has no
range in the IR (`Stmt.ledgerTyped`'s reads carry none), so there is no ledger counterpart.
*Trusted:* the executor is tested against `Exec.run`, not proved (item 7).

### N4 (medium, scope). A failing operation may change sides of a checkpoint unnoticed

`Pass.SoundLedger` compares completed calls: `[write; ckpt; failing op]` and `[write; failing op;
ckpt]` both fail, while on chain the first keeps its guaranteed part and the second is rejected
whole. The documents said this only of reads; it holds for every operation that changes neither
state nor effects and can fail.

*Done.* `Exec.runCkpts` (`Damp/Proofs/Optimize/LedgerSound.lean`) is the checkpoint log a run
reaches on the modelled ledger up to and including the statement that fails, the checkpoints the
failing statement's own program executed before failing included (`ckptsR`).
`Pass.CkptsSameLedger f`: for every well-formed state and witnesses meeting `WitnessesOK`, `f c`
reaches the same log as `c`, whether or not the call completes; it composes
(`runPasses_ckptsSameLedger`). `Damp/Proofs/Optimize/Ckpts.lean`: a statement that records no
checkpoint leaves the log as it is, completed or failed, so a block of them reaches the log it
starts with wherever it fails (`ckptsTo_append`). Proved for `ledgerHoist`
(`Circuit.ledgerHoist_ckptsSameLedger`): a context read and every statement it moves above
record no checkpoint (`findCtxRead_noCkpt`). Not proved for `ledgerSink`, and false for it:
`canFloatStmt` lets a ledger statement holding a `ckpt` sink below a binding, a requirement or an
isolated witness, so a requirement that fails after the checkpoint fails before it once optimized
(`Examples/OptLedgerSink.lean`, `reqAfter`). That move is not seen on chain: a requirement or a
cast is checked in the circuit, and a call that fails one sends no transaction. What a proof for
the other ledger passes needs is the same block argument with the passes' own barriers
(`ledgerMerge` merges across a gap of statements that may fail).

*Tested, all passes, at all seven configurations* (`lo_ckpt` of `test/ledger-opt.sh`,
`executor/test/ledger-opt.mjs`): calls that fail after a checkpoint (a refused decrement, a failing
`require` on an argument, a failing cast, a mint past 2^64) and before one (a refused decrement).
The requests the runtime ran are recorded, the checkpoints passed counted (in the refused request
too, by running it again up to each `ckpt`), and the transcript up to each replayed from the state
the call started in. A call refused by the ledger must be refused after the same checkpoints, with
`--no-opt`'s state and effects at each; a call that fails in the circuit may fail before a
checkpoint `--no-opt` passes (the `ledgerSink` move above: `reqAfter` and `castAfter` at `--O3
--ledger-opt`), and must agree at those it passes.

*Still trusted:* on which side of a checkpoint a non-mutating operation stands, for every pass but
`ledgerHoist` (their own rules, `test/ledger-opt.sh`).

### N5 (medium). `test/audit/Ckpt.lean` compared counts, not content

*Fixed, tested.* Per part (the instructions between two `ckpt`s), the instructions that push,
insert, remove or claim, with every operand that is not a constant abstracted (registers are
renamed between levels) and the `cached` flags dropped, must be the same set as at `--no-opt`, and
the paths read must be among `--no-opt`'s in that part; the test checks that the comparison tells
`claim` from `late` and `twice` from its parts reversed. `test/ledger-opt.sh`'s static check of
`lo_ckpt` does the same.

### m30. `ledgerHoist`'s checkpoint barrier and typed ledger statements

`Stmt.hasCkpt` covers typed ledger statements; removing that case (m30) built every proof. It is
an equivalent mutant in behaviour (`lcommutes` refuses every typed statement, so a context read
never moves above one anyway). The other barriers already stop at any typed ledger statement:
`ledgerSink`'s `canFloatStmt` (no case for one), `ledgerReuse` and `ledgerQueryReuse` (forget every
fact there), `ledgerDupRead` (keeps a typed statement as it is). None needed a change. *Holds it
now:* `findCtxRead_noCkpt` states the barrier on the programs of plain and typed ledger statements,
and `#guard`s in `Examples/OptLedgerHoist.lean`; with m30 both fail.

### The mutation table, after the fixes

| | mutants | now |
|---|---|---|
| killed by a proof | 21 (m04–m08, m11–m20, m26–m29, m31–m33, m35) | unchanged |
| killed by a test only | 4: m09 (`opt.sh`), m10 (`#guard`), m21 (`keygen-types.sh`), m24 (`executor.sh`) | m09 now by a proof (`joinMsg_eq`); m10, m21, m24 unchanged |
| survived | 3: m23, m30, m34 | m23 killed by `executor.sh`; m30 by a proof (`findCtxRead_noCkpt`) and a `#guard`; m34 by a proof (`joinMsg_eq`) |

Not attempted by the auditor (all in the trusted base, killable by tests at best): the curves'
subgroup and compression checks, the surface crypto (ECDSA, Schnorr, `ecMul` order,
`Bytes.toField`), `Value.encode`, `Ty.slots`, the emitter's order of ledger reads.

### What is proved, tested and trusted, as it now stands

**Proved** (no `sorry`, no `axiom` beyond the standard three): every pass's soundness notion
(`Pass.Sound`, `SoundFor`, and under `--ledger-opt` `SoundLedger`: completed runs from any
well-formed state, with the checkpoint log); the interface, the commitment flag of the IR circuit
and of the emitted ZKIR, and `needsProof` one way (`build_correct`); emission exact, the round
trips; `shipped_preprocessFor` without `--ledger-opt`; failing calls: `hashRanges_asksSame`,
`ledgerSink_asksSameLedger`, `ledgerHoist_ckptsSameLedger`; merged messages (`joinMsg_eq`).

**Tested, not proved:** the JS executor against `Exec.run` (`test/executor.sh`); the evaluator
against Midnight's checker; `checkTyped` against key generation; the VM model against the
runtime; checkpoint parts (content per part, and failing calls) at every configuration; failing
calls' questions and kinds of failure for every pass but `hashRanges` and `ledgerSink` (`opt.sh`);
`midSafe` and `blockSafe`; that `checkInCircuit` implies the in-circuit run is a model run.

**Trusted:** the in-circuit meaning table (`docs/zkir-semantics.md` §9); the primitives and curves;
the `witnessClass` table; gas and which checkpoint Midnight cuts at; on which side of a checkpoint
a non-mutating operation stands, for the passes other than `ledgerHoist`.
