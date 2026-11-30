# Blaster Verification for Damp / Compact Contracts

`damp` integrates [Lean-blaster](https://github.com/input-output-hk/Lean-blaster)
(vendored at `vendor/Lean-blaster/` with the `blaster-evm` bitwise/bit-field fixes
ported to `leanprover/lean4:v4.36.0`) directly in the root Lean package.

You can write a Damp `ledger` and `circuit` and place plain Lean `theorem ... := by blaster`
proofs or `#blaster` checks **right below the circuit in the same file** — with live editor
diagnostics (`✅ Valid` or `❌ Falsified` + counterexample) whenever you edit the circuit.
Damp's compiler proofs remain isolated from `Blaster.Tactic.blasterProven` because `Blaster`,
`DampBlaster` and `BlasterExamples` are outside `defaultTargets` in `lakefile.toml` and nothing
under `Damp/`, `Examples/`, `Test/` or `Bench/` imports them (`lake build` does not build them).

**Read [What a `✅ Valid` means](#what-a--valid-means) before relying on a result.** In
short: a claim about DampBlaster's own model of the circuit Damp emits at one optimization
level, checked by Z3 through Lean-blaster's unverified translation, and admitted into Lean by
an axiom that can prove anything.

## Live In-File UX

```lean
import Damp
import DampBlaster

namespace MyContract
open Damp DampBlaster

ledger
  count : Counter

circuit inc (delta : Uint16) : Uint64 := do
  require (delta >. 0) "delta must be positive"
  count.increment (disclose delta)
  count.read

theorem inc_strictly_increases (delta : Nat) :
    (call% inc [delta]).ensures fun w l outs =>
      count.before w < count.after l w ∧
      count.after l w = count.before w + delta ∧
      outs = [count.after l w] := by
  blaster

#blaster [∀ delta, (call% inc [delta]).ensures fun w l _ => count.before w < count.after l w]
```

Comment out `require (delta >. 0)` above and Lean immediately reports `❌ Falsified`
with `Counterexample: delta: 0`.

### Compilation Elaborators (`DampBlaster/Live.lean`)

- **`call% [(opt)] circuit [arg₀, ...]`**: compiles `circuit` in memory at elaboration
  time via Damp's optimizer + ZKIR emitter (`Damp.buildPassWith`, `Damp.Emit.circuit`),
  translates the emitted `Damp.Zkir.IrSource` into the model (`Parser.ofIrSource`, which
  refuses what the model does not interpret: see [Scope](#scope-of-the-model)), infers the
  ledger `schema` from `ledgerFields` (refusing ledger ADTs it does not represent), and builds
  a `DampBlaster.CircuitCall` (`schema`, `zkir`, `inputs`).
- **`run% [(opt)] circuit [arg₀, ...] world`**: executes `(call% circuit [arg₀, ...]).run world`
  directly in the verify-mode Impact VM (`DampBlaster.execute`).
- **`zkir% [(opt)] circuit`**: compiles `circuit` to a `ZkirCircuit` for use in
  multi-call trace theorems (`runCalls`).
- **`schema%`** / **`schema_of% ledgerFields`**: builds the `List FieldKind` schema.
- **Optimization level options**: `(noOpt)`, `(O2)`, `(O3)`, `(ledgerOpt)`,
  `(O2 ledgerOpt)`, `(O3 ledgerOpt)` (defaults to Damp's `.default` level).
- **External `.zkir` files**: `#zkir_file Name "path/to/file.zkir"` reads the file with
  Damp's own reader (`Damp.Zkir.IrSource.parse`) and the same translation, so it refuses
  the same things.

### Plain-Lean Combinators & Accessors (`DampBlaster/Live.lean`)

All helpers are `@[reducible]` Lean definitions:

- **`CircuitCall` methods**:
  - `.ensures P` / `.ensuresWhen pre P` — safety / partial correctness on every `.success`
  - `.alwaysFails` / `.alwaysFailsWhen pre` — guaranteed failure/abort
  - `.succeedsWith pre P` — liveness / reachability
  - `.neverDiscloses [call₂]` / `.neverDisclosesWhen cond [call₂]` — termination-insensitive noninterference on public transcript + outputs (`World.samePublic`)
  - `.neverDisclosesOnChain [call₂]` — termination-insensitive noninterference on public transcript only (`World.samePublic`)
  - `.stronglyHides [call₂]` / `.stronglyHidesWhen cond [call₂]` — termination-sensitive noninterference including abort behavior (`World.sameExceptPriv`)
  - `.relates P [call₂]` / `.bothSucceedWith cond P [call₂]` — custom relational properties comparing two runs
- **Named ledger accessors**: `field.before w`, `field.after l w`,
  `field.unchanged l w`, `field.inState st`, `map.hasBefore w k`, `map.hasAfter l w k`,
  `map.beforeOrZero w k`, `map.unchangedAt l w k`, `map.sizeBefore w`, `map.sizeAfter l w`.
- **Prover inputs & hashes**: `priv w i`, `pub w i`, `thash w xs`,
  `witnessHash32 w [i]`, `witnessHash32Hi w [i]`, `witnessHash32Lo w [i]`,
  `same f w₁ w₂`, `both P w₁ w₂`.

## Architecture

- **`DampBlaster/Field.lean`, `Env.lean`**: BLS12-381 `FR` arithmetic as raw `Nat`
  and `world : Query → Nat` for initial ledger state, hashes, prover transcripts and the
  unconstrained cells of inactive reads (`Query.free`).
- **`DampBlaster/Zkir.lean`, `Compile.lean`**: translation of Damp's `Damp.Zkir.IrSource`
  (in memory, or read from JSON) into the model, with register types, refusals, an Impact
  opcode decoder (coalescing adjacent same-guard `impact` instructions) and a static stack
  check; in-memory `Damp.IR.Circuit` compilation.
- **`DampBlaster/Ledger.lean`, `Machine.lean`**: verify-mode Impact VM (`popeq` asserts
  equality against claimed `public_input`s) over a per-call write log (`LedgerOverlay`),
  and the ZKIR interpreter, in `Mode.circuit` (default) or `Mode.preprocess`.
- **`DampBlaster/Spec.lean`, `Trace.lean`, `Privacy.lean`, `Live.lean`**:
  `onSuccess` / `succeedsWith` / `isFailure`, multi-call `runCalls` for Lean induction
  over sequences of transactions, relational non-disclosure combinators (`World.samePublic`,
  `World.sameExceptPriv`, `Result.nonDisclosing*`, `Result.strongNonDisclosing`,
  `Result.relates`, `Result.bothSucceedWith`), and `CircuitCall` / `call%`.

## Verified Examples (`BlasterExamples/`)

| File | Highlights |
|---|---|
| `BlasterExamples/Increment.lean` | Strict increase on `inc`/`incByOne`, zero rejection, liveness, `#blaster`, trace monotonicity & strict increase |
| `BlasterExamples/Counter.lean` | Live verification of `Examples.Counter.bump` + external `#zkir_file` example |
| `BlasterExamples/Vault.lean` | Live verification of `Examples.Vault.spend` (default & `(O3)`), owner hash auth, limit invariant, key non-disclosure, liveness, trace invariant |
| `BlasterExamples/Bank.lean` | Admin access control, pause freeze, `mint` strict increase, `transfer` conservation (including self-transfer), multi-circuit trace invariance |
| `BlasterExamples/BankBuggy.lean` | Proves `self_transfer_inflates` and refutes conservation live with `#blaster (solve-result: 1)` |
| `BlasterExamples/Privacy.lean` | Semantic non-disclosure (`proveEligible`, `castVote`, `maskedDeposit` cancelling `secret` despite `disclose`) and live leak detection (`leakyEligible`) |
| `BlasterExamples/Guarded.lean` | Regression test of the circuit semantics: a guarded witness read (`addBonus`) and a non-boolean equality (`inverse`, `require (x * i ==. 1)`, emitted at `(O3)` as `constrain_eq (x * i) 1`) are Valid at all six levels, with liveness companions; the pre-fix `--O3` emissions of three such circuits (`BlasterExamples/zkir/{inverse,guarded,guardedRead}O3.zkir`, from the in-circuit audit) are Falsified in `Mode.circuit` and Valid in `Mode.preprocess`; refusal of a `keccak256` circuit (`#guard_msgs`) |

`Bank.lean` and `Counter.lean` also check that each call can succeed (`alwaysFails` is
falsified), so their `ensures` are not about calls that never succeed.

Results of `./test/blaster.sh` (each file must give exactly these counts):

| File | `✅ Valid` | `✅ Expected Falsified` |
|---|---|---|
| Increment | 5 | 0 |
| Counter | 7 | 1 |
| Vault | 7 | 0 |
| Bank | 5 | 3 |
| BankBuggy | 1 | 1 |
| Privacy | 6 | 2 |
| Guarded | 20 | 3 |

These are the results the files had at `23bed2b` (plus the non-vacuity checks and
`Guarded.lean`, which are new): porting to the typed IR changed no result. The circuits
changed (typed emitter, `mul o 1` checks are not emitted for these native circuits, new
passes), but every property is stated over the circuit's inputs, ledger and transcripts, not
over its instructions, so each still means the same. One circuit changed: `maskedDeposit`
(Privacy) computes `(amt + secret) - secret` in the field and converts back with a checked
`toUint`, because Damp's in-circuit check (`Zkir.IrSource.checkInCircuit`) now refuses the
`Uint` form `(amt + secret).sub secret` (its 17-bit `less_than` needs `amt + secret`
bounded, which the check does not derive from the two 16-bit operands).

## Running

```bash
./test/blaster.sh
```

Builds `DampBlaster` and `Blaster:shared`, then checks every file in `BlasterExamples/`
under memory/CPU limits (`scripts/blaster/limits.sh`: 8 GB, 4 CPUs, one check at a time).
A file fails if Lean exits with an error, if any error, warning, `❌` or `⚠️` is reported,
or if its counts of `✅ Valid` / `✅ Expected Falsified` differ from the table above (so a
file whose checks vanish fails). About 1.5 minutes once `Blaster` is built; building
`Blaster` from scratch takes much longer. Not part of `test/full.sh`: it needs the vendored
library built and runs Z3 (deterministic in practice, but under a timeout).

```bash
./test/blaster-model.sh [N]     # differential test of the model, N calls per circuit and level (default 40)
```

`test/blaster-model.sh` is part of `test/full.sh`: it needs only Lean (building `DampBlaster`
pulls in the vendored `Blaster` library, about 1.5 minutes from scratch; the test itself
takes about 10 s).

To check a single file:

```bash
TIMEOUT=120 scripts/blaster/run-file.sh BlasterExamples/Bank.lean
```

## Scope of the model

DampBlaster interprets circuits over **native field elements** and the 32-byte digests of
`persistent_hash` (as a pair of limbs), against a ledger of top-level `Cell`s, `Counter`s,
`Map`s and `Set`s with single-atom keys. Everything else is **refused** with an elaboration
error from `call%`, `zkir%`, `run%` or `#zkir_file` (`... is outside DampBlaster's model ...;
refusing the circuit rather than ignoring it`). A refused circuit is never verified against a
partial model: modelling an unknown instruction as a failure would make every `ensures` about
it vacuously true.

Of ZKIR v3.2's 47 instructions:

| Interpreted (22) | Notes / differences from `Damp/Zkir/Semantics.lean` |
|---|---|
| `assert` | `Mode.circuit`: passes iff the operand is nonzero (`assert_non_zero`); `Mode.preprocess`: iff it is 1, as Damp |
| `cond_select` | bit 0 or 1, two natives or two digests |
| `constrain_bits`, `constrain_to_boolean`, `copy`, `add`, `mul`, `neg`, `not`, `less_than`, `div_mod_power_of_two`, `reconstitute_field` | as Damp on natives (arithmetic reduced mod `FR`) |
| `constrain_eq`, `test_eq` | natives only (on digests: refused) |
| `transient_hash` | `world (.thash xs)`, any value below `FR` |
| `persistent_hash` | `world (.phashHi/.phashLo code xs)`, limbs below `2^8` / `2^248`; inputs packed and range-checked as Damp's `binaryRepr` (failure where Damp fails) |
| `bytes_into_natives` | on a digest only: its two limbs |
| `encode` | of a native (a copy) or of a digest (its two limbs) |
| `private_input`, `public_input` | type `Scalar<BLS12-381>` only. Active: the next value of the transcript (`priv w i`, `pub w i`). Inactive: `Mode.circuit` an unconstrained cell (`Query.free`), `Mode.preprocess` 0 as Damp. A guard other than 0/1: free (circuit), failure (preprocess) |
| `impact` | decoded into Impact instructions (below); runs in verify mode when the guard is 1 |
| `output` | natives only; every `output` must list the declared outputs |

Refused (25): `ec_mul`, `ec_mul_generator`, `hash_to_curve`, `into_coordinates`,
`from_coordinates`, `keccak256`, `sha512`, `inv`, `jubjub_scalar_from_native`,
`bytes_from_natives`, `to_bytes`, `from_bytes`, `into_bytes32`, `from_bytes32`,
`reverse_bytes`, `bytes32_into_low_high`, `bytes32_from_low_high`, `slice`, `nth`, `concat`,
`load_constant`, `and`, `or`, `xor`, `reverse`; and any circuit input, output or transcript
read of a type other than `Scalar<BLS12-381>`.

Impact instructions interpreted: `dup`, `swap`, `pop`, `push` of a cell or null, `popeq`
(cached or not; checks the popped value against the claimed public inputs), `addi`, `subi`,
`add`, `sub`, `lt`, `eq`, `and`, `or`, `neg`, `member`, `size`, `rem`, `idx` (including
`pushPath` and cached forms, and the stack-key form), `ins`. Refused: `type`, `log`, `root`,
`branch`, `jmp`, `concat`, `ckpt` (a transaction may be cut there, keeping the part before it
when the part after fails, which the model does not represent), `push` of a map, array or tree
literal, any other opcode, and any program that reaches below the contract state on the stack
(the call context and the effects, i.e. kernel operations) or does not leave exactly it.
Ledger fields refused (when the contract declares one): `Map` of ledger ADTs, `List`, Merkle
trees, maps and sets whose keys are not a single atom.

Known differences of the interpreted Impact instructions from `Damp/Ledger/Vm.lean`:
`eq` compares atoms, not alignments, and ignores the 64-byte operand rule; a multi-limb
`bytes n` operand with a limb of `2^248` or more fails in the model (the executor ORs it into
the next limb); the read cache is per coalesced block of same-guard `impact` instructions (the
VM's is per request); initial ledger values, map membership and map sizes come from `world`
independently (a map's size is not tied to its entries, values are not bounded by their
types): the model admits more initial states than exist, which can only make `ensures` harder
to prove and `succeedsWith` need stronger premises.

The persistent-hash oracle key `AlignAtom.listCode` is not injective (trailing `field` atoms
and `bytes n` with `n ≥ 255` alias other alignments): the model then forces two different
hashes to agree. No example circuit has such a pair.

## Two semantics: `Mode.circuit` and `Mode.preprocess`

`execute` (and so every `CircuitCall` combinator) uses `Mode.circuit` by default: what the
circuit's constraints enforce, which is what a malicious prover has to satisfy. It differs from
Midnight's `preprocess` (what Damp's `IrSource.run` and its proofs describe, and what an honest
prover's run satisfies) in exactly two ways: `assert e` holds when `e ≠ 0`, and the cell of a
`private_input`/`public_input` whose guard is off is unconstrained. `Mode.preprocess` is
available (`execute schema c inputs w .preprocess`).

This mattered at `--O2`/`--O3`, where two optimizations were sound only for `preprocess`: an
`assert` on a non-boolean operand (`AssertEq`), and guarded reads used without their mask.
Both are fixed in the compiler (see `docs/audit.md`, third audit); under `preprocess`
semantics DampBlaster reported `✅ Valid` for properties of those forgeable circuits, and
`BlasterExamples/Guarded.lean` keeps their pre-fix emissions as external ZKIR to show that the
circuit semantics falsifies them. Other instructions are modelled by their `preprocess`
behaviour; that this is also what their gadgets constrain (e.g. that
`div_mod_power_of_two`'s quotient is fully constrained) is not checked here. **Verify at the level whose circuit you ship.**

## What a `✅ Valid` means

A `blaster`-proved theorem is admitted with the axiom `Blaster.Tactic.blasterProven :
∀ {α : Sort u}, α` (`vendor/Lean-blaster/Blaster/Command/Tactic.lean`); `#print axioms` of
every such theorem lists it. That axiom proves anything (`theorem t : False :=
Blaster.Tactic.blasterProven` checks in any file importing `Blaster`), so a theorem in a file
that imports `DampBlaster` is only as good as the discipline of using the axiom through the
tactic. No theorem of `Damp.*` or `Examples.*` depends on it (`build_correct`,
`circuitCore_correct`, `buildPassWith_keepsInterface` use only `propext`, `Classical.choice`,
`Quot.sound`), and no module under `Damp/`, `Examples/`, `Test/` or `Bench/` imports `Blaster`
or `DampBlaster`.

The trusted base of a `✅ Valid`:

1. Z3 (`/usr/bin/z3`, 4.13.3) and Lean-blaster's translation of the goal to SMT, including
   its optimizer (simplifications run in Lean before the solver; a goal simplified to `True`
   never reaches Z3).
2. The local patch to Lean-blaster (`vendor/Lean-blaster.patch`, `vendor/UPSTREAMS.md`):
   unverified rewrite rules for `&&&`/`|||`/`^^^`, `%`/`/` by powers of two, merging bit
   fields and `x % n` under a bound hypothesis. Each was spot-checked on false near misses
   (they are reported Falsified).
3. DampBlaster's model (this document's Scope and Two semantics): a re-implementation over
   `Nat` of Damp's ZKIR semantics and ledger VM, connected to them by a differential test
   only, not by a proof.
4. The level: the property is about the circuit compiled at the `call%`'s level (`.default`
   unless annotated), not about the source program or other levels.

And what the combinators state (`w` ranges over every `world` satisfying `World.WF`, i.e.
every initial ledger state, every pair of transcripts, every value of the unconstrained
cells, every hash function with outputs in range, collisions allowed; the same query always
has the same answer):

| Combinator | Statement |
|---|---|
| `c.ensures P` | `∀ w, WF w → ` if the call succeeds with overlay `l` and outputs `o`, then `P w l o` (true of a call that always fails: pair it with a liveness check) |
| `c.ensuresWhen pre P` | the same for the `w` with `pre w` |
| `c.alwaysFails` / `alwaysFailsWhen pre` | every (such) run fails |
| `c.succeedsWith pre P` | every `w` with `pre w` succeeds, with `P` |
| `c.neverDiscloses c₂` | `∀ w₁ w₂` equal except on the transcripts and free cells, if both succeed they have the same active Impact transcript (every operand sent to the chain, so every value written, keys, `popeq` values) and the same outputs |
| `c.neverDisclosesOnChain c₂` | the same without the outputs |
| `c.stronglyHides c₂` | `∀ w₁ w₂` equal except on the private transcript and free cells (public transcript equal): both fail, or both succeed with the same transcript and outputs |
| `c.relates P c₂` / `bothSucceedWith cond P c₂` | `P` on two runs from `w₁ w₂` equal except on the transcripts and free cells, when both succeed / with both required to succeed |
| `runCalls schema st txs` | the ledger after the calls that succeed, each in its own `world` (hashes may differ between calls); the per-call write log has no capacity bound, so trace theorems hold for unbounded sequences |

The communications commitment is not modelled (it binds the inputs and outputs and is
hiding); outputs count as public in `neverDiscloses`, which is conservative.

## Differential test of the model

`test/BlasterModel.lean` (`./test/blaster-model.sh [N]`) runs, for every circuit of the
native example contracts (Step, Counter, Shapes, Loops, Bytes, Extras, Vault, Notes, Tuned,
the accepted circuits of CryptoHashes; Structures, StructuresNested and Tokens are refused by
the schema) at the six levels `noOpt`, default, `O2`, `O3`, `ledgerOpt`, `O3 ledgerOpt`, `N`
random calls (inputs, witness answers and initial ledger states biased towards range
boundaries, out-of-range values included) through Damp's executor specification `Exec.run`
with the ledger VM model and the real hashes, and through `execute` with a `world` built from
the same state, transcripts and hashes. `Mode.preprocess` must agree exactly (success,
outputs, every ledger slot, map membership and sizes); `Mode.circuit` must accept every call
Damp accepts, with the same outputs; every ledger read of a successful call is also replayed
with a wrong value, which the model must reject. With `N = 60`: 6840 calls (3047 succeed in
both, 3793 fail in both), 2001 wrong-read replays, no disagreement; about 10 s after the build
(the same on the tree with the third audit's compiler fixes).
It found two gaps in the model that are now fixed: a `Bytes<n>` VM operand of more than 62
bytes (the model failed every such call, making any `ensures` about `Bytes.store` vacuous)
and the input packing of `persistent_hash` (the VM's truncation was used where the hash fails).
It does not cover the circuits the model refuses, nor ledger states the examples do not reach
(the state generator writes values within their types).
