# Damp: Midnight contracts written in Lean

Research notes, architecture and status, 2026-11-16.

Goal: write a Midnight contract as ordinary Lean definitions, compile it to the
circuits Midnight executes, and lay the foundation for a toolchain whose
semantics are stated and eventually proved in Lean. This is the Moist idea
(Lean to UPLC for Cardano) retargeted at Midnight.

Confidence labels used below: **[checked]** means I ran it or read the source
myself; **[read]** means a research agent read it in the source and cited the
location; **[inferred]** means a conclusion nobody verified directly.

---

## 1. Findings that shape the design

### 1.1 What is written in what

| Layer | Language | Where |
|---|---|---|
| Compact compiler (source to ZKIR, JS, metadata) | Chez Scheme, nanopass | `LFDT-Minokawa/compact`, `compiler/` |
| ZKIR consumer: interpreter, key generation, proving | Rust | `midnightntwrk/midnight-zkir` (v3), `midnight-ledger/zkir` (v2) |
| Proof system | Rust | `midnightntwrk/midnight-zk` (PLONK, KZG over BLS12-381, Jubjub embedded) |
| On-chain VM (Impact) and ledger | Rust | `midnightntwrk/midnight-ledger` |
| ZKIR v3 formal spec | Agda, about 21k lines | `midnight-zkir/zkir-spec/` |

So the Lisp part is the Compact compiler, not ZKIR. ZKIR is a JSON data format
produced by Scheme and consumed by Rust. "Rewriting it in Lean" therefore means
two different things with very different costs; see section 6.

### 1.2 The target has moved to ZKIR v3

- The local checkout of `LFDT-Minokawa/compact` used for this research is compiler 0.33.111, where v2 is
  the default and v3 is behind `--feature-zkir-v3`. [read]
- The toolchain installed on this machine is compactc 0.36.1 (2026-11-11),
  language 0.28.0, runtime 0.21.0, bundled `zkir-v3` 3.2.0. It emits v3 only.
  [checked]
- Target v3 only. Update the local Compact checkout before using it as a
  reference for the back end.

### 1.3 A compiled contract is two programs that must agree

For each exported circuit that touches the ledger, the compiler emits:

1. **A ZKIR circuit**: the constraint system. The external `zkir` tool turns it
   into `.bzkir`, a prover key and a verifier key. The verifier key goes on
   chain at deploy.
2. **An executor**: today a generated JS module. It reruns the same logic on
   concrete values in the DApp, calls the user's witness functions, runs each
   ledger operation through the wasm build of the Impact VM, and records the
   proof data: inputs, outputs, the public transcript (Impact ops plus the
   values read), and the private transcript (witness results). The proof server
   proves the circuit against that data. [read]

The two must agree on the order, count and encoding of every witness read and
every Impact op, or no proof exists. Exported circuits that never touch the
ledger get no circuit at all and run only in the executor. [read]

This is the Kachina model: a contract is a program with a public-state oracle
and a private-state oracle; the proof shows some private responses exist that
yield the claimed public transcript; the chain replays the public transcript.

### 1.4 The last Compact IR before ZKIR is tiny

`Lflattened` has no control flow. A circuit is a list of guarded single
assignments and asserts over field-sized values: [read]

- every statement carries a boolean guard (the path condition)
- about a dozen pure operations: `+ - * < == select`, byte/field conversions,
  checked downcasts
- three effect forms: witness call, ledger op (carrying its Impact code), event
- all user circuits inlined, all loops unrolled, all indices constant,
  recursion rejected

Getting there takes roughly 40 nanopass passes, most of which exist to handle
Compact's surface syntax, modules, generics and type inference. Lean already
does all of that. A Lean front end can aim at an IR of this shape directly.
[inferred]

### 1.5 ZKIR v3 in one paragraph

A circuit is typed inputs, typed outputs, and a list of instructions over named
single-assignment registers (`%name.n`) and inline field immediates
(little-endian hex). 47 instructions in 3.2.1; Compact uses about 35. The
effectful ones are `private_input` (next witness value), `public_input` (next
value read from the ledger), `impact` (declare these field elements as public
inputs, zeroed if the guard is false) and `output`. Each Impact VM op is
encoded as field elements using a fixed opcode table, and the verifier rebuilds
the same vector from the transaction's public transcript. [read, sample output
checked]

### 1.6 Upstream has already formalized ZKIR, and left the compiler gap open

`midnight-zkir/zkir-spec` contains an 82 KB language spec and an Agda
mechanization. I read the spec's properties and trust-base sections; the
mechanization claims come from the spec and its README. [read]

- It defines two semantics for a ZKIR source: **preprocess** (the reference
  interpreter that consumes the transcripts) and the **constraint system**.
- It proves they coincide (`circuit-faithful`) and that any satisfying witness
  can be extracted back to a run (`statement-sound`), given decidable
  **producer obligations** on the source: single assignment, value typing, bit
  bounds.
- Its trust base is the chip contracts, the crypto primitives and the typed
  encodings.
- It is pinned to ZKIR 3.0 (34 instructions) and does not cover the 3.2
  additions.
- It states explicitly that the correctness of the compiler producing ZKIR is
  out of scope.

That last point is exactly where a verified Lean compiler fits: prove
"Lean meaning of the contract = ZKIR preprocess semantics of the output" and
discharge the producer obligations; the upstream result then carries the claim
down to the constraint system.

### 1.7 What Moist teaches

Reusable as-is [read]:

- the user surface: a tag attribute on a plain `def`, a `compile!` elaborator
  that walks the kernel `Expr` in `MetaM` and reflects the result as a Lean
  constant, `#show_*` debug commands
- erasure of types, proofs and instances; `casesOn` interception; matcher
  unfolding; a name-to-builtin map; executable Lean twins of target primitives
- inline-everything translation of non-builtin constants
- the golden-test framework and the Ptah-style embedded builder DSL

Not reusable: the IR core (closures, `Fix`, `Force`/`Delay`) and most of the
step-indexed proof machinery, which exists because UPLC has closures and
non-termination. [inferred]

Gaps in Moist to close by design here [read]:

- The Lean-to-IR step is trusted; nothing relates the compiled term to the Lean
  function.
- The pipeline that `compile!` ships is the unverified one; the proofs cover a
  separate optimizer and a separate total lowering.

### 1.8 Verifier keys as a test oracle [checked]

Midnight's `zkir-v3` tool produces byte-identical prover and verifier keys from
a Lean-emitted circuit and from compactc's circuit for the equivalent Compact
source. "Same verifier key as compactc" is therefore a usable differential
test, and `test/oracle.sh` runs it.

---

## 2. Architecture

Decisions taken (2026-11-16):

- Contracts are ordinary Lean values built through a monadic interface. There
  is no elaborator and no traversal of Lean `Expr`. `MetaM` and macros are
  reserved for syntactic convenience.
- The ZKIR-to-circuit step stays in Rust. Lean describes and emits ZKIR; key
  generation and proving call Midnight's `zkir` tool.
- One generic executor interprets exported contract data.
- Numeric rules mirror Compact, with explicit escape hatches.
- The compiler uses core Lean only. Mathlib may be used later for proofs.

```
  Lean definitions in CircuitM over Field / Boolean / Uint
        │  ordinary Lean evaluation (no MetaM)
        ▼
  Circuit IR   pure expressions + guarded statements   Damp/IR/Basic.lean
        ├──► ZKIR v3 JSON ──► zkir tool (Rust) ──► bzkir, keys   Damp/Compile/Emit.lean
        ├──► contract.json ──► generic JS executor + runtime     Damp/Compile/Export.lean
        └──► reference semantics in Lean                         Damp/IR/Semantics.lean
```

### 2.1 Why a deep embedding

`Field`, `Boolean`, `Uint max` and `Bytes n` are thin wrappers around IR
expressions, with the usual operators. A circuit such as

```lean
ledger
  total : Cell Field

witness hint : Uint 9

circuit step (a : Field) (b : Boolean) (n : Uint16) : Field := do
  const h ← if% b then hint else pure 0
  const r := a * a + h.toField - transientHash a
  total.write r
  require (n <. 1000) "n too big"
  return r

contract step
```

evaluates, as plain Lean, to a `Circuit` value. That value is what the emitter
turns into ZKIR, what the executor interprets, and what `Circuit.run` gives
meaning to. A theorem about `Circuit.run step.circuit` is a theorem about the
compiled object, with no translation step in between to trust.
`Examples/Semantics.lean` has a first one, proved by `rfl`.

Lean is the compile-time language: recursion, lists, `for` loops, `let mut`,
higher-order functions, type classes and dependent types are all usable and
all vanish on evaluation.

### 2.1a The syntax layer

`Damp/Lang/Syntax.lean` is notation only. Every form is a macro onto plain
functions, and a contract can be written without it.

| Form | Expands to |
|---|---|
| `circuit f (a : A) … : R := body` | `def f : A → … → CircuitM R`, plus `f.circuit` built with the argument names |
| `witness w (a : A) … : R` | `def w` calling `askWitness "w"` |
| `ledger` + `name : Type` lines | one definition per field, numbered in order, and `ledgerFields` |
| `struct S where` + fields | a `structure` with its `Value` and equality instances |
| `enum E where` + `\| variant` lines | a wrapper type, `E.variant` constants, equality |
| `const x := e`, `const x ← m` | `let x ← val e "x"`: computed once, here, named after the binder |
| `contract Name` | `def contract : Contract` from the ledger and circuits declared in the namespace |
| `<.` `<=.` `>.` `>=.` `==.` `!=.` `&&.` `\|\|.` `!.` | comparison and boolean functions |
| `if% c then t else e` | `cond c t e` |
| `#zkir f`, `#circuit_info f` | prints the ZKIR for `f`, or a summary of it |

No name is written twice or as a string: argument names, witness names, ledger
field names, value names and the contract's circuits all come from the
declarations.

Three places use an elaborator, all narrowly:

- **Plain `if`.** With `open Damp`, `if c then t else e` means `cond` when `c`
  is a circuit `Boolean` and Lean's `ite` otherwise. The elaborator looks only
  at the type of the condition. This is what lets `let mut` variables be
  assigned under a circuit condition, including inside `for`.
- **Checking at the declaration.** `circuit` evaluates and emits the circuit it
  just defined and reports any problem on its name, so mistakes show in the
  editor. It runs the ordinary compiler; it reads nothing from the syntax.
- **Collecting circuits.** `circuit` records its name against the namespace in
  an environment extension, and `contract` reads that list.

One trap, and how it is handled. `do` notation moves the statements after an
`if` into both branches. With a circuit condition both branches are built, so
everything after the `if` would be built twice. Lean 4.36 hands the branches to
the elaborator already elaborated, so this cannot be seen in the syntax.
Instead a plain `if` checks, when the circuit is built, whether both branches
end with the same effect, and reports an error telling the author to use
`if%`. `if%` is an ordinary term, so nothing is moved into it. A plain `if`
whose continuation has no effects is still built twice, but that only repeats
pure expressions, which the emitter shares.

Remaining costs of avoiding `MetaM` in the core:

- Sharing is explicit: `const` computes a value at that point, where a plain
  `let` is computed at its first use. The emitter also shares syntactically
  equal expressions and drops unused bindings.
- A numeral is accepted wherever a `Uint` is expected, but Lean's instance
  search cannot decide whether it fits the bound. One that does not becomes an
  `invalid` expression in the IR, which the emitter rejects, so the error
  appears at the circuit's declaration, not at the literal.

### 2.2 The circuit IR

- `Expr`: variables, constants, `add`, `mul`, `neg`, `lt`, `eq`, `select`,
  `hash`. Pure, so sharing and reordering are safe.
- `Stmt`: `bind`, `assert`, `constrain` (range), `witness` (guarded, private
  oracle), `ledger` (guarded, Impact instructions and the variables bound by
  its reads).
- No control flow. Effects under a branch carry the branch condition as their
  guard; asserts under a branch become "guard implies condition".

`Damp/IR/Impact.lean` holds the Impact instructions and their field-element
encoding, generic in the operand type so the emitter, the semantics and the
exporter share one definition. Only instructions whose encoding was checked
against compactc are included.

### 2.3 ZKIR emission

One instruction per operation, operands first and left to right, which is the
order compactc uses. Each ledger statement becomes its reads as `public_input`s
and one `impact` per VM instruction. Every emitted circuit is checked for
single assignment and scoping, the first of the three producer obligations the
upstream soundness result assumes.

### 2.4 Executor

When a user calls a circuit, something on their machine runs it for real:
evaluates the expressions, asks the witnesses, runs the ledger operations
against the current public state, and records what the prover needs.

- **The definition** is `Exec.run` in `Damp/Executor/Spec.lean`, with the witnesses
  and the on-chain VM as parameters.
- **The code that ships** is `executor/src/executor.mjs`, a generic
  interpreter of `contract.json`: per contract there is only data. It is
  written clause for clause after the definition.
- **The link** is `test/executor.sh`: every example call and 115 synthetic
  edge cases are run in JavaScript with a trace, then replayed through
  `Exec.run` with the recorded oracle answers. They must agree on whether and
  at which statement the call fails, on every oracle question, and on the
  outputs, transcripts and public inputs. Putting any of sixteen old
  behaviours back into the JavaScript makes the test fail.

Writing the definition showed the old executor was laxer than the circuit in
several places (a non-boolean guard treated as "skip", only the chosen branch
of a conditional evaluated, comparison widths ignored), so it could have
produced proof data the prover would reject. Those are fixed.

A witness that returns nothing places no constraint in the circuit but is
still run when its guard holds, as in Compact: it exists to update the user's
private state.

### 2.5 What a circuit means

There are two evaluators, and the second is the one that matters.

- **`Zkir.IrSource.run`** (`Damp/Zkir/Semantics.lean`) is a Lean port of
  Midnight's reference evaluator, `IrSource::preprocess` in midnight-zkir
  3.2.1: the function the proof server runs to decide whether a call
  satisfies a circuit and to compute its public inputs. It is partial where
  the Rust is. Its hashes are real: Poseidon with the constants of the pinned
  circuits release, SHA-256, and the persistent hash's byte layout, all in
  `Damp/Crypto/`.
- **`IR.Circuit.run`** (`Damp/IR/Semantics.lean`) gives the IR the same shape of
  meaning: inputs, private transcript and public reads in; outputs and one
  group of public inputs per on-chain instruction out, or `none`.

The first is tested against the real thing (`test/semantics.sh`): 2,725
proof-data vectors from the example contracts and synthetic circuits, honest
and tampered, run through Midnight's checker and through the Lean evaluator,
which must accept and reject the same ones for the same kind of reason and
give the same outputs. The public transcript's field encoding is parsed from
the runtime's own serialized preimage, not produced by Damp. That test found
and fixed three errors in the port, none reachable from a circuit Damp emits.

The second is tied to the first by proof (section 4), so it is no longer an
independent claim about what circuits mean.

### 2.6 Optimizer

`Damp/Optimize/`, one pass per file, put in order by `Pipeline.lean`. The
passes rewrite the IR before both the emitter and the exporter read it, so the
circuit and the executor still agree by construction.

A circuit must not start accepting inputs it used to reject, so a rewrite may
only drop a subexpression that cannot fail (or is known to have been evaluated
already), and may only drop a condition that is certainly 0 or 1. Each rule
carries that side condition. "Evaluated already" is about `Circuit.run`, which
evaluates every binding, used or not; it holds of the shipped ZKIR because the
emitter keeps every binding that can fail (the emitter row below;
`Emit.circuit_exact`). Before that rule (audit finding F2, docs/audit.md) the
emitter dropped every unused binding, and passes that relied on a binding's
evaluation, or made a failing binding unused, made the shipped ZKIR accept
inputs the source rejects, at the default level, `--O2` and `--O3`.

| Pass | What it does |
|---|---|
| `Simplify` | constant folding; `x+0`, `x·1`, `−−x`; `x·0` and `x == x` for an `x` that cannot fail; a comparison of constants that fit its width; a conditional with a constant condition whose dropped branch cannot fail; constant and copy propagation; drops asserts and range checks known to hold or implied by an earlier check on the same expression; drops a witness call or ledger operation whose guard is exactly 0 when nothing dropped could fail |
| `Bounds` | carries an upper bound for each variable (from range checks, bindings, witness ranges, asserted comparisons) through sums, products, conditionals and `divmod`; drops a range check the bound implies; replaces a `divmod` of a value already below the divisor; folds a comparison the bounds decide |
| `Bounds2` | `Bounds` plus relational facts: an asserted `¬(a < b)` under a guard (Compact's `a - b` on `Uint`s) records `b ≤ a`, so `a − b` is bounded by the bound of `a` and the range check of a later cast of the difference is dropped (`Examples/OptBounds2.lean`). The facts are forgotten when a variable they mention is rebound |
| `Forward` | substitutes earlier bindings `v := e` into later statements, so that `Algebra` and `Simplify` see whole computations (`(a − b) + b` across two statements). Every statement stays in place; ledger operands are rewritten only with bindings that mention no ledger-read variable. Used as `forwardOpt`: `Forward`, `Algebra`, `Simplify`, kept only when the emitted circuit is strictly smaller (`Pass.choose`), since inlining can also lose sharing |
| `Algebra` | reads a tree of additions, negations and constant multiples as a linear combination and rebuilds it when that is strictly smaller (`(x+3)+4`, `x+x+x`, `(x−y)+y`); moves constants across an equality; collapses a conditional nested under its own condition. Never used when it would break sharing and grow the circuit |
| `Asserts` | uses what an `assert` established: the condition is 1, a conjunction's parts are 1, a negation's operand is 0, an asserted `e == k` makes `e` the constant; duplicate and implied asserts are dropped; an expression already evaluated counts as unable to fail |
| `FoldHashes` | `foldDivmod`: a `divmod` of a constant with `bits ≤ 248` becomes the constant it evaluates to (above 248 bits it fails, and stays). `foldHashes p`: also `hash`/`phash` of constants, computed with the hash functions `p` (a `phash` becomes the half, top byte or low 31 bytes, that `Expr.eval` takes; one whose inputs do not fit the alignment fails, and stays) |
| `AssertEq` | `assert (e == 1)` becomes `assert e`, for any `e`: an `assert` passes exactly when its condition is 1, and `e == 1` is 1 exactly when `e` is. No boolean knowledge needed (the usual `e` is a `Boolean` read from the ledger, which is not range checked). Only `assert`: in a `select` or a guard the rewrite is not exact for an `e` that is not 0 or 1 |
| `Commute` | puts the operands of `add`, `mul`, `eq` in a canonical order (by a structural hash invariant under the swap) so the emitter shares `x != y` and `y != x`; kept only when the emitted circuit is strictly smaller (`commuteOpt`) |
| `InlineAll` | `forwardAllOpt`: `Forward` with every binding eligible, `Algebra`, `Simplify`, kept only when strictly smaller. Its point is dead code: a witness call's arguments are evaluated by the executor, not by the circuit, but the emitter's pruning counts them as uses, so a value computed only for a witness argument (a hash, typically) was emitted. Once it is substituted into the argument, nothing the emitter compiles reads its binding |
| `AssertZero` | `assertZero` (`--O2`, `--O3`): `assert (a == b)` becomes `constrain (a − b) zero`, emitted as one `constrain_eq`, a copy constraint with no row of its own, where `test_eq` and `assert` cost 3 rows. `a == k` with `k` constant becomes `constrain (a + (−k)) zero`, the constant computed (nothing when `k` is 0). Exact for any hash functions: `a − b = 0` exactly when `a = b` in a field |
| `MergeChecks` | `mergeChecks` (`--O2`, `--O3`): a check repeated under complementary guards (`assert (select b c 1)` and `assert (select !b c 1)`, or `constrain (select b x 0) r` and its `!b` twin when 0 passes `r`), which Compact's `if (b) { assert(x != y) } else { assert(y != x) }` produces, becomes one `assert (select b c c)` (`constrain (select b x x) r`) at the first's place, which `Simplify` reduces to `assert c` when `b` is known to be 0 or 1; the second is dropped. Only when nothing between them rebinds a variable of the second; `!b` is recognised from a binding `n := select b 0 1` whose variables are not rebound |
| `ShareHashes` | `shareSelects` and `shareGuarded` (`--O3` only): one hash for the two arms of a conditional. `select c (H as) (H bs)` becomes `H (select c as bs)` componentwise; and in two ledger statements guarded by `c` and `!c` whose operands are the hashes `phash as` and `phash bs`, both operands become `phash (select c as bs)`, which the emitter computes once (a ledger statement evaluates its operands whatever its guard and uses them only when the guard is 1). Exact for the transient hash and any hash functions; for the persistent hash only when the inputs differ in constants that fit their byte slots and the hash refuses exactly the inputs that do not fit their alignment, as `Crypto.prims` does, hence `Pass.SoundFor Crypto.prims` |
| `HashRanges` | `hashRanges` (`--O3` only): drops a range check that a later persistent hash of the same value implies (see `--O3` below) |
| `LedgerReuse` | `ledgerReuse` (`--ledger-opt` only): drops a ledger read whose answer is already known, binding its variables to the earlier read's (a repeated plain read of the same path under the same guard) or to the operands of a cell write of the same key just before (single-limb values). Also reads through two `idx` steps (a `Map.lookup`, a field of a structure: `ledgerOracle_read2`), and learns the value of a map insert at the same key (`ledgerOracle_mapInsert_read`, `Damp/Proofs/Ledger/OptRead.lean`). A fact about the contract state survives a ledger statement that may write when `frameKeeps` (`Damp/Optimize/LedgerFrame.lean`), a syntactic frame check that interprets the statement's program on an abstract stack, shows it leaves the fact's storage alone (every write uses a constant key that differs from the fact's path; `frame_ledgerOracle`, `Damp/Proofs/Ledger/OptFrame.lean`); otherwise it is forgotten. Facts about the call context survive, except at `createZswapOutput` (`ctxWitness`, `Damp/Optimize/LedgerFrame.lean`: it writes context slot 1), where it forgets those about context slot 1 (`com_indices`) or about a path whose first key is not constant (`keepsAcrossWitness`; `inv_witness`); a fact is forgotten when a variable it mentions is rebound. Rewrites the ledger statements themselves: not `Pass.Sound`, see below |
| `LedgerDeadStore` | `ledgerDeadStore` (`--ledger-opt` only): drops a cell write under the constant guard 1, with a constant key and a value that cannot fail (or constants that fit their alignment), when the next ledger statement (within a bounded window of bindings, checks and witness calls) is a write of the same key under guard 1; it does not look past a user's witness (`stateWitness`: it may read the contract state the dropped write leaves; `steps_ctxmap`) |
| `LedgerHoist` | `ledgerHoist` (`--ledger-opt` only, just before `ledgerMerge`; `Damp/Optimize/LedgerHoist.lean`): moves a read of the call context (`dup 2; idx _ false path; popeq`) up to right after the nearest earlier ledger statement with the same guard that it can merge with (`mergeInto`), above at most 64 statements that commute with it. Only context reads move, so two statements that write the ledger are never reordered; it never moves above `createZswapOutput` (`ctxWitness`, which writes the call context), and moves above a user's witness (which keeps the ledger: `step_commute_keep`). A context read answers on the call context and leaves the ledger alone, so it commutes with any ledger statement that neither reads nor binds its variables (`step_ctx_patch`, `step_commute_ctx`; `Circuit.ledgerHoist_soundLedger`, `Circuit.ledgerHoist_checkLedger`, `Damp/Proofs/Optimize/LedgerHoist.lean`). Changes no row and no instruction; it only lets `ledgerMerge` merge more |
| `LedgerMerge` | `ledgerMerge` (`--ledger-opt` only, the last ledger pass): appends the instructions of a ledger statement to an earlier one, so that two requests become one (`.ledger g (rs₁ ++ rs₂) (ops₁ ++ ops₂)`). Every request writes the contract state back and re-encodes the effects, so `n` small requests cost far more than one running the same instructions. Allowed by a syntactic check (`mergeInto`, with the abstract interpretation `mcheck` in `Damp/Optimize/LedgerMerge.lean`): the same guard; the operands of each statement do not mention the other's reads; the first program ends with the stack in its starting shape and the effects unchanged; every cached instruction of the second hits. Also across up to 64 non-ledger statements (binds, assertions, range checks, witness calls) that commute with the second statement, the witnesses among them isolated ones only (`isolatedWitness`: `ownPublicKey`, `createZswapInput`, calls; a user's witness may read the contract state the second statement writes and `createZswapOutput` writes the call context it may read, see the `--ledger-opt` paragraph below). Also merges after a program that writes the effects (claims in slots 0 to 2, mints in slots 4 and 5) when the writes keep the effects in the form the runtime re-encodes them to (`effKeyOk`, `effValOk`, `idxv_ok`, `insv_ok` in `Damp/Proofs/Ledger/OptMerge.lean`). Merged programs are capped at 1024 instructions and 8 branches. Changes no row and no ZKIR instruction, only gas (`ledgerOracle_merge`, `Damp/Proofs/Ledger/OptMerge.lean`; `step_merge`, `step_commute`, `Damp/Proofs/Optimize/LedgerMerge.lean`) |
| emitter | writes `constrain (a + k) zero` (what `assertZero` produces for `assert (a == k)`) as one `constrain_eq a (−k)` with no `add`, one row less (`Emit.zeroShift`; covered by `circuitCore_correct`); shares equal expressions; drops an unused binding only when its expression cannot fail where it stands (`Emit.pruneDeadBinds`: one backward liveness pass, which is already a fixpoint, since a dropped binding adds nothing to the live set; it counts the variables of witness arguments as live, though they are not emitted). "Cannot fail" is `Bounds.totalB`, with the facts the statements before establish and with the variables the kept statements after it need to be 0 or 1 taken as 0 or 1 (if one is not, the pruned circuit fails at that later statement anyway); a binding that might fail (a comparison of unchecked values, a `select` on a non-boolean, a `divmod` over 248 bits, a persistent hash whose inputs may not fit their alignment, `invalid`) is kept and emitted, as compactc keeps a checked cast nothing uses. So the pruned circuit runs exactly as the circuit (`Emit.pruned_run_eq`) and the ZKIR means exactly the circuit it is emitted from (`Emit.circuit_exact`, `Damp/Proofs/Shipped.lean`) |

Three levels (`Damp/Optimize/Pipeline.lean`), and what each guarantees:

- default, `Circuit.optimize`: `Simplify`, `foldDivmod`, `Bounds2`,
  `Simplify`, `Algebra`, `commuteOpt`. Sound (`Pass.Sound`: for every
  circuit, whatever the hash functions). It leaves every example circuit
  written to mirror a Compact program exactly as compactc produces it, so
  verifier keys stay comparable (`test/golden.sh`, `test/oracle.sh`).
  `commuteOpt` changes a circuit only when it shares a commutative duplicate,
  which compactc does not (in the benchmark: `assert_misc.myswitch`, already
  different from compactc's).
- `--O2`, `Circuit.optimizeFull`: `Simplify`, `foldDivmod`, `assertEq`,
  `Asserts`, `mergeChecks`, `Simplify`, `Bounds2`, `Simplify`, `Algebra`,
  `forwardOpt`, `forwardAllOpt`, `commuteOpt`, `assertZero`. Sound, as the
  default. `assertEq`, `Asserts`, `mergeChecks`, `forwardOpt`,
  `forwardAllOpt` and `assertZero` do what compactc does not, so a circuit may
  come out smaller and then has a different verifier key: `counter.arith` is
  32 instructions and 146 rows with `--no-opt`, the same at the default level
  (compactc's verifier key), and 27 instructions and 133 rows at `--O2`; it is
  the only example circuit that `--O2` changes (`test/opt.sh`).
- `--O3`, `Circuit.optimizeMax`: `Simplify`, `foldHashes Crypto.prims`, then
  `--O2`, then `shareSelects`, `shareGuarded`, `hashRanges`. `hashRanges` (`Damp/Optimize/HashRanges.lean`)
  drops a range check on a value that a later persistent hash certainly reads in
  a slot at most that wide, since the hash rejects a value that does not fit; a
  bad input then fails at the hash instead of at the check
  (`Circuit.hashRanges_soundFor`, from `Crypto.prims_alignChecked`). Hashes of constants are computed at compile time with
  `Damp.Crypto.prims`, the Lean implementations of Midnight's Poseidon and
  SHA-256 persistent hash. Sound only *relative to those implementations*
  (`Pass.SoundFor Crypto.prims`, `Damp/Proofs/Optimize/SoundFor.lean`): the
  theorems say what a run with `Crypto.prims` does. That `Crypto.prims` is
  what Midnight's runtime and proof system compute is tested
  (`test/semantics.sh`, on samples, against the real runtime and `zkir-v3`),
  not proved; if they differed on a folded input, the `--O3` circuit would
  carry a wrong constant. In the benchmark it changes only `adt_merkle`
  (Merkle leaves of literals: 30 instructions, 30 322 rows).

`--no-opt` turns everything off.

`--ledger-opt` (opt-in, with the default level, `--O2` or `--O3`; refused
with `--no-opt`) runs `ledgerPasses` (`ledgerReuse`, `optimizeFull` (the `--O2`
passes again, which fold what `ledgerReuse` forwarded, so the default level with
`--ledger-opt` also gets them), `ledgerDeadStore`, `ledgerHoist`, then `ledgerMerge`)
after the level's passes: the shipped circuit is
`runPasses ledgerPasses (level.pass c)` (`buildPassWith level true`). These
passes change what the circuit sends to the ledger: fewer reads, fewer writes,
and (`ledgerMerge`) fewer requests: two ledger statements become one query when
a syntactic check allows it, which changes no instruction and no row, only gas.
Size over the benchmark (`test/bench.sh`): `--O2 --ledger-opt` 4835 instructions and 491 669 rows
(`--O2`: 6778 / 504 543), `--O3 --ledger-opt` 4646 / 452 552 (`--O3`: 6589 / 465 427). Since the
pruning fix this is 24 instructions and 34 798 rows more than before (4811 / 456 871, 4622 / 417 754):
in `coracle.withdraw` and `coracle.concede` the ledger passes leave persistent hashes unused whose
inputs are not known to fit their byte alignment, and the emitter now keeps them (docs/benchmarks.md,
"Totals"). Gas does not depend on that fix: pruning removes bindings, never ledger statements.
Over the 99 successful calls of `test/ledger-opt.sh` (`LO_ALL=1`; docs/benchmarks.md,
"Merging ledger statements"), computeTime goes from 1 116.07 (`--O2`) to 597.74
(`--O2 --ledger-opt` without `ledgerMerge`) to 304.17 x10^9 with the merge as first
implemented (-49 % from the merge), and bytesWritten from 365 235 to 187 205 to 44 121
(-76 %); read time does not change. 44 circuits were merged then, ledger programs 502 -> 214.
Merging after effects writes, the larger cap and `ledgerHoist` brought the figures to
283.23 x10^9 computeTime, 40 321 bytesWritten and 172 requests (867 at `--O2`); with the witness
barriers the proofs justify (below) they are 287.53 x10^9, 40 321 and 176 (docs/benchmarks.md,
"Effects writes, the size cap, hoisting context reads, the witness barrier", "Witnesses that see the
ledger").

*Witnesses and the ledger.* The executor's definition gives a witness the ledger state as well
as the private state, and takes both back (`Exec.WitnessOracle`, `Damp/Executor/Spec.lean`): in
the runtime a user's witness is handed the contract's current state (`WitnessContext.ledger`), the
built-in `createZswapOutput` inserts the coin's commitment into the call context (`com_indices`,
which a coin-storing write such as `writeCoin` reads back), `createZswapInput` and `ownPublicKey`
work on the Zswap local state only, and a cross-contract call runs another contract against its
own state and leaves the caller's query context as it was. That table is established on the
runtime (docs/ledger-model.md, "What a witness can touch"; `test/witness-effects.sh`,
`test/calls-isolation.sh`) and stated, by witness name, as the hypothesis `WitnessesOK`
(`Damp/Executor/Witnesses.lean`: `Isolated`, `CtxSlotWriter 1`, `ReadsLedger`, `CallIsolated`).
`Pass.SoundLedger` quantifies over every witness oracle meeting it, and each ledger pass stops
exactly where a footprint can interfere (`Damp/Optimize/LedgerFrame.lean`): `ledgerReuse` forgets
facts about context slot 1 at `createZswapOutput` (`ctxWitness`), `ledgerDeadStore` does not look
past a user's witness (`stateWitness`), `ledgerHoist` does not move a context read above
`createZswapOutput`, `ledgerMerge` moves a statement only above isolated witnesses
(`isolatedWitness`). The proofs use these barriers: without each, the step that needs it fails,
and `Examples/WitnessBarrier.lean` gives an oracle meeting `WitnessesOK` for which the pass
without its barrier changes what a circuit does. Before this the witness oracle could not see the
ledger, the barrier (then `createZswapOutput` and calls) was a syntactic check outside the proof,
and it missed user witnesses: `ledgerDeadStore` dropped a write a user's witness read and
`ledgerMerge` moved a write above one (`lo_witness` in `test/ledger-opt.sh`, audit finding F1);
`lo_barrier` covers `createZswapOutput`.
What that guarantees, and what it does not:

- *Guaranteed* (`Pass.SoundLedger`, `Damp/Proofs/Optimize/LedgerSound.lean`):
  run by the executor against the Lean model of Midnight's VM
  (`Damp.Ledger.oracles`, differentially tested by `test/vm.sh`), with
  witnesses that do what the runtime's do (`WitnessesOK`), from any
  well-formed ledger state, the rewritten circuit completes exactly when the
  original does, with the same outputs, private transcript (witness answers),
  private state and final ledger state (contract state, call context,
  effects). At `--O3`, for runs with `Crypto.prims`.
- *Guaranteed for every build*, as without the flag: the shipped ZKIR means
  exactly the shipped circuit, unused bindings included (`Emit.circuit_exact`),
  accepts what the executor records on it, passes the ledger check
  (`ledgerPasses_keepsLedger`), meets the producer obligations and reads back.
  Combined with `Pass.SoundLedger` (`ShippedLedgerOK.complete_exec`,
  `ShippedLedgerOK.sound_exec`): a call the executor completes on the shipped
  circuit against the modelled ledger is one it completes on the original with
  the same outputs, private transcript, private state and ledger state, and
  conversely, and the ZKIR accepts what was recorded.
- *Not guaranteed*: anything for witnesses that do more than `WitnessesOK` allows (the
  table it encodes is tested on the runtime, not proved of it); the public transcript and the public inputs are different
  (that is the point), so the verifier key is different and a run of the
  original's transcript is not one the new ZKIR accepts; nothing is proved
  against a ledger other than the model (a ledger that answered two identical
  reads differently would break `ledgerReuse`), or from a state that is not
  well formed; nothing relates what the shipped ZKIR accepts on a preimage the
  executor did not produce (a prover's choice of inputs, private transcript and
  ledger reads) to the original circuit or to the `--no-opt` ZKIR: it accepts
  exactly what the shipped circuit accepts, and that is all; the on-chain
  replay of the public transcript against a state other than the one the
  executor ran from is not modelled (audit finding F4); gas is not modelled
  (measured instead: `test/ledger-opt.sh`, docs/benchmarks.md).

Every pass but `foldHashes`, `shareSelects`, `shareGuarded`, `hashRanges`
and the four ledger passes is proved sound (`Pass.Sound`,
`Damp/Proofs/Optimize/Sound.lean`): for every circuit, with no hypothesis on
it, and for every choice of hash functions `p : Prims` (the IR semantics is
parameterized by them), the pass changes neither what a run produces that
anyone can observe nor what the executor does, whatever its oracles answer.
Soundness composes, so the default and `--O2` pipelines are sound
(`Circuit.optimize_sound`, `Circuit.optimizeFull_sound`); a choice between two
sound passes is sound whatever decides it (`Pass.Sound.choose`).
`foldHashes p` bakes in the values of `p`, so it is proved
`Pass.SoundFor p (Circuit.foldHashes p)` for every `p`: the same two
equalities at that one `p`. A sound pass is sound for every `p`
(`Pass.Sound.soundFor`), and passes sound for `p` compose
(`runPasses_soundFor`), so `--O3` is `Pass.SoundFor Crypto.prims`
(`Circuit.optimizeMax_soundFor`). The ledger passes are `Pass.SoundLedger`
(`Circuit.ledgerReuse_soundLedger`, `Circuit.ledgerDeadStore_soundLedger`,
`Circuit.ledgerHoist_soundLedger`, `Circuit.ledgerMerge_soundLedger`), a
third and weaker notion: the executor only, against the modelled ledger, from
a well-formed state, up to the public transcript. A sound pass is sound
against the ledger (`Pass.Sound.soundLedger`) and these compose, so the
default level or `--O2` followed by them is `Pass.SoundLedger`
(`Circuit.optimize_ledger_soundLedger`, `Circuit.optimizeFull_ledger_soundLedger`),
and `--O3` followed by them is `Pass.SoundLedgerFor Crypto.prims`
(`Circuit.optimizeMax_ledger_soundLedgerFor`,
`Damp/Proofs/Optimize/LedgerPipeline.lean`). Each pass also keeps the ledger-statement
check passing (`Circuit.optimize_checkLedger`,
`Circuit.optimizeFull_checkLedger`, `Circuit.optimizeMax_checkLedger`,
`ledgerPasses_keepsLedger`). An earlier version of the optimizer was
"proved" against a semantics that was total and wrong; under the real one
several of its rules were unsound and have been restricted as above.

Measured with `test/opt.sh`: circuits written to mirror Compact are unchanged
at the default level, because they were already what compactc's own optimizer
produces. The `tuned` example goes from 33 to 22 instructions and from 170 to
145 rows of the proof system's table. `Bounds` and `Algebra` change none of
the example contracts; they pay off on code the static types and Compact-style
writing miss (`Examples/OptBounds.lean`: `require (x <. 10); x.castTo 9` from
6 to 4 instructions; `Examples/OptAlgebra.lean`: 20 to 15). Instruction count
is a weak proxy for cost: hashes and range checks dominate. `Bounds2` pays
off on the Compact idiom `(a - b) as Field as Uint<16>` (16 to 15
instructions); `forwardOpt` on `const d = a - b; const e = d + b`
(`Examples/OptForward.lean`: 12 to 9).

### 2.7 Disclosure check

`Damp/IR/Disclosure.lean` is Compact's rule that private data must be marked
before it becomes public. Circuit arguments and witness results are tracked
through the IR; reaching a ledger operand, a ledger operation's guard, or (for
witness results) the circuit's result without passing through `disclose` is an
error naming where the data came from. Hashing keeps the mark; a commitment
clears it. `disclose` is a marker node in the IR with the value of its
argument, so the circuit is unchanged by it.

It runs when a circuit is declared and again when a contract is built. It is a
lint for the author: no proof depends on it.

---

## 3. Status

Working and tested:

- **Verifier keys identical to compactc 0.36.1** for 25 circuits in ten
  contracts (`test/oracle.sh`). Together they cover:
  - witnesses, including under a condition and returning structures
  - nested conditionals, guarded asserts, conditional assignment in a loop
  - `Uint` add, multiply, checked subtract, all six comparisons, boolean
    connectives
  - structures, vectors, tuples, enumerations and `Maybe` as arguments,
    results and ledger contents; equality on all of them
  - `Bytes n` for 8, 32 and 64 bytes: inputs, equality, constants, ledger
  - the transient and persistent hashes and commitments
  - `Cell`, `Counter`, `Map`, `Set`, `LedgerList`, `MerkleTree`,
    `HistoricMerkleTree`, and maps whose values are themselves ledger types
  - kernel operations: `self`, `checkpoint`, the block-time checks
  - a constructor
- **The generic executor** produces proof data, results, initial ledger state
  and a decoded ledger view identical to compactc's generated module, across
  chained calls (`test/all.sh`, 344 checks), and agrees with its Lean
  definition on 200 calls (`test/executor.sh`). Midnight's ZKIR checker accepts
  that proof data against the Lean-emitted circuit and rejects it when a value
  is altered. One real proof was generated from a Lean-emitted circuit's
  prover key.
- **Deployed and called on a local Midnight network** (`deploy/`): node,
  indexer and proof server in Docker, driven through midnight-js 5.0.0 with
  real proofs. Damp-compiled `counter`, `vault` (constructor arguments),
  `extras` and `shapes` were deployed and called, with the resulting ledger
  read back from the indexer. A contract deployed from compactc's output
  accepted calls from the Damp build and the reverse. Two negative controls
  with a wrong verifier key were rejected, one by the proof server and one by
  the node. Contracts are packaged for midnight-js by
  `executor/bin/damp-package.mjs`; no adapter code is needed.
- **The Lean ZKIR evaluator agrees with Midnight's** on 3,018 checks
  (`test/semantics.sh`), and the compiler is proved correct against it
  (section 4).
- **The optimizer** leaves every Compact-mirroring circuit's key unchanged and
  shrinks the `tuned` example; optimized and unoptimized builds give the same
  results and are both accepted by the checker (`test/opt.sh`).
- **Mistakes caught at the declaration** (`Examples/Diagnostics.lean`,
  `Examples/Interface.lean`): undisclosed data reaching the ledger, a guard or
  the result; `break` under a circuit condition; an `if` whose continuation
  would be built twice; a literal too large for its `Uint`; a `Uint` bound
  above 248 bits; a ledger statement whose public inputs would not be what is
  sent to the ledger.
- **Golden files** (`test/golden.sh`): the emitted ZKIR and contract data for
  every example, checked without needing anything from Midnight.
- **Tooling**: `Damp.cli` with key generation, `#zkir`, `#circuit_info`, a
  packager for midnight-js that also writes TypeScript declarations
  (`executor/bin/damp-package.mjs`).

Not done, and what it would take to call this production-ready:

- **No independent review.** Everything here was written and tested in one
  effort. A contract compiler that guards value needs an audit.
- **Local network only.** Nothing has been deployed to a public test network.
  Browser key providers, pure-circuit calls through midnight-js and
  maintenance transactions are untested.
- **Proofs.** The optimizer, the emitter, the executor's definition and the
  typed interface are proved against a tested port of Midnight's evaluator;
  section 4 lists what that does not cover, chiefly the JavaScript and
  everything below the evaluator.
- **Coins and tokens.** Compact's token library is ported (`Damp/Lang/Tokens.lean`,
  [docs/tokens.md](docs/tokens.md)): shielded and unshielded minting, sending,
  receiving, merging and balances, with the built-in witnesses run by the
  executor. Two circuits that send a shielded coin to a run-time recipient
  differ from compactc's keys by a repeated hash and a select on a copied
  constant (accounted for exactly by `test/oracle.sh`), and the coin-storing
  operations (`writeCoin`, `insertCoin`, `pushFrontCoin`) by an unfolded select
  on a constant. On the local network a contract stored a received coin and
  once spent it; `sendShielded` of a stored coin was rejected for running out of
  gas budget, for compactc's build as for Damp's.
- **Language gaps.** No general sum types, no events; the items not yet at
  parity with Compact 0.36.1 (`Opaque`, `sealed ledger`, non-exported fields,
  `new type`, parts of the JS API, oracle and proof coverage) are listed in
  [docs/parity.md](docs/parity.md).
- **Known differences from compactc.** Six kinds, each undone exactly by
  `test/zkir-normalize.py` for the circuits of `test/oracle/known-differences`
  ([docs/parity.md](docs/parity.md)): Damp shares equal hash computations where
  compactc repeats them, folds a select on a constant or a copied constant,
  encodes a typed membership key before declaring the query's result, reads the
  top byte of a range-checked limb with one division, and folds the negation of
  a constant. Matching keys otherwise depends on evaluation order, which `const`
  controls.
- **Version pinning.** Built and tested against compactc 0.36.1, runtime
  0.21.0 and ZKIR 3.2.x only.

---

## 4. What is proved

`Contract.build` ships, for a circuit `c`, the ZKIR `Emit.circuit (buildPassWith level ledgerOpt c)`
(at the default level without `--ledger-opt`, `buildPass .default c = c.optimize`), and the executor interprets the same
circuit, read from `contract.json`. All statements are in Lean, with no
`sorry` and only Lean's three standard axioms. (The optional SMT checks of `DampBlaster`,
[docs/blaster.md](docs/blaster.md), are outside these statements: they rest on Z3 and on the
axiom `Blaster.Tactic.blasterProven`, and nothing in `Damp/` imports them.)

**Off-circuit model, in-circuit check.** The theorems are about `Zkir.IrSource.run`, the model
of Midnight's off-circuit checker. The synthesized circuit enforces less for `assert` (only
non-zero), guarded reads (the guard is ignored), `impact` without inputs and some `less_than`
widths (`docs/zkir-semantics.md` §9). The emitter writes `assert` only on values that are bits in
the circuit (otherwise `constrain_eq c 1`), no pass may use "a guarded-off read is 0" to drop a
mask, and `IrSource.checkInCircuit` refuses, at every level, a circuit whose meaning would depend
on one of the gaps; `Damp/Proofs/InCircuit.lean` proves the in-circuit-to-model step for `assert`
and guarded reads under side conditions the check is meant to give (that it gives them is not
proved).

**The compiler** (`Damp/Proofs/Compiler.lean` chains these):

| Theorem | Statement |
|---|---|
| `Circuit.optimize_correct` | optimizing changes neither the outputs nor the public inputs of the on-chain instructions that ran, and rejects exactly the same runs |
| `Emit.pruned_run_eq` | dropping the unused bindings the emitter drops (those that cannot fail) changes nothing: the pruned circuit gives exactly what the circuit gives, same outcome or both reject (`Damp/Proofs/Shipped.lean`; `pruned_run` is the direction "accepted stays accepted", `pruned_run_rev` the other) |
| `circuitCore_correct` | the emitted ZKIR, under the ZKIR evaluator, gives exactly what the IR semantics gives, for every input and transcript: same outcome or both reject |
| `compile_exact`, `Emit.circuit_exact` | the shipped ZKIR means exactly the shipped circuit with its unused bindings dropped (`compile_exact`), and so exactly the shipped circuit itself (`Emit.circuit_exact`) |
| `shipped_sameFor`, `shipped_preprocessFor` | for a pass sound at `p`: the ZKIR shipped for `f c` and the one `--no-opt` ships for `c` accept the same inputs and transcripts, and under Midnight's `preprocess` the same preimages (inputs, private transcript, ledger reads, claimed public inputs, commitment), with the same outputs and active public inputs. Per level: `shipped_optimize_preprocess` (default), `shipped_optimizeFull_preprocess` (`--O2`), for every hash functions; `shipped_optimizeMax_preprocess` (`--O3`), for `Crypto.prims` |
| `compile_complete` | every run the contract's circuit accepts is accepted by the shipped ZKIR with the same observable outcome; `compile_complete_full` the same at `--O2`, `compile_complete_max` at `--O3` for runs with `Damp.Crypto.prims` |
| `IrSource.ofJson_toJson` | the JSON tree printed for a ZKIR value reads back, with Damp's reader (which follows the rules of Midnight's Rust loader), as that value, provided every immediate is below the field modulus in absolute value (`Damp/Proofs/ZkirJson.lean`); `IrSource.ofJson_toJson_of_emitted`: so does everything `Emit.circuit` returns, since it checks that condition |
| `Text.parse_of_lex`, `Text.lex_render` | the JSON text layer, for Damp's total reference lexer and parser (`Damp/Zkir/JsonText.lean`, `Damp/Proofs/JsonText.lean`): for every value in the fragment Damp writes (`Text.frag`: natural numbers, distinct keys, any strings), any text that lexes as the value's tokens `Text.toks j` (in `Json.pretty`'s order) parses as `Text.reorder j`, the same value with each object rebuilt in text order as `Json.parse` builds it (same members: `getObjVal?_reorder_mkObj`); the compact rendering `Text.render j` lexes so |
| `IrSource.ofText`, `IrSource.ofText_of_emitted` | the text of a ZKIR value reads back as the value: any text that lexes as the tokens of `src.toJson` gives, through `Text.parse` and `IrSource.ofJson`, exactly `src` (`Damp/Proofs/ZkirText.lean`) |
| `Export.ofText`, `Export.ofJson_reorder` | `contract.json` reads back: `Export.parse` (`Damp/Compile/Export.lean`) returns, from any text that lexes as the tokens of `Export.contract c`, `c.exported`: `c` without what the file does not carry (`disclose` wrappers, input names and ranges, circuit errors) (`Damp/Proofs/ExportJson.lean`) |

**The build** (`Damp/Proofs/Build.lean`). `Contract.build` does nothing but
run the pure function `Contract.buildCore` and write the files it returns
(`zkir/<name>.zkir` from each emitted `IrSource`, `contract.json` from the
shipped contract), then optionally run the key generator. `build_correct`:
if `c.buildCore level ledgerOpt = .ok (shipped, srcs)`, then `shipped` is `c`
under the selected optimization (`level : OptLevel`: `--no-opt`, default,
`--O2` or `--O3`; `ledgerOpt`: `--ledger-opt`), `shipped = c.optimize level ledgerOpt`,
it passes `Contract.check`, `srcs` has one entry per
circuit of `c` in order, and for each circuit `circ` the entry is `(s, src)`
with `s = buildPassWith level ledgerOpt circ` and
`ShippedAs level.SoundAt ledgerOpt circ s src`: `ShippedOK level.SoundAt circ s src`
without the flag, `ShippedLedgerOK level.SoundAt circ s src` with it. Both
extend `ShippedBase circ s src`, which holds for every build:

- `circ` passed the disclosure check;
- `src` means exactly `s` with unused bindings dropped (`exact`, `compile_exact`),
  and so exactly `s` (`exactSource`, `Emit.circuit_exact`):
  `src.run p inputs priv pub = s.run p inputs priv pub` for every `p`;
- what the executor records on `s`, `src` accepts (`run_accepted_by_emitted`);
- `s` passes the ledger check, so every active public input the executor
  records encodes an instruction the ledger ran (`run_groups_fromLedger`);
- `src` meets the producer obligations and every immediate is one the loader
  accepts (`checkProducer`);
- `IrSource.ofJson src.toJson = .ok src`;
- every text that lexes as the tokens of `src.toJson` reads back, through
  `Text.parse` and `IrSource.ofJson`, as `src` (`readsBackText`);
- `s` has `circ`'s interface (`interface`, `Circuit.SameInterface`, from
  `Pass.KeepsInterface`): name, argument and result shapes, inputs,
  communications commitment flag, builder errors and output types, and every
  witness call of `s` has the name and shape of one `circ` makes;
- if `s` needs no proof, it has no public inputs, in its ZKIR runs or in the
  executor (`noProof`, from `Circuit.run_groups_of_needsProof` and
  `Exec.run_groups_of_needsProof`).

`build_correct` also states that the `.zkir` files written are exactly those of
the shipped circuits that need a proof (`mem_zkirFiles`), and a circuit with
builder errors is refused at every level (`buildCore_refuses_errors`).

What relates runs of `s` to runs of `circ` depends on the flag, and holds for
the hash functions `level.SoundAt` admits (all of them at every level but
`--O3`, `Damp.Crypto.prims` at `--O3`):

- without `--ledger-opt` (`ShippedOK`, `Pass.Sound` strength):
  - `src` accepts exactly the runs `circ` accepts, with the same outputs and
    active public inputs: `(src.run p i priv pub).map observable =
    (circ.run p i priv pub).map observable` (`complete`; `ShippedOK.complete_run`
    and `ShippedOK.sound_run` are its two directions);
  - `src` accepts exactly the proof data the `--no-opt` ZKIR `src₀` of `circ`
    accepts under Midnight's `preprocess`, with the same outputs and active
    public inputs (`sameAsNoOpt`, `shipped_preprocessFor`). This is the
    statement a verifier needs: optimizing never widens what a proof can
    claim;
  - the disclosure check's noninterference holds of `src`: two runs it
    accepts with the same ledger reads, whose disclosed values (as `circ`
    computes them) agree, have the same active public inputs
    (`noninterference`, `shipped_noninterference`, from
    `groups_noninterference`);
  - the executor on `s` does what it does on `circ` for every oracle (witnesses
    that see and change the ledger state included), public transcript and
    public inputs included (`exec_same`, `Exec.optimize_correct`);
- with `--ledger-opt` (`ShippedLedgerOK`, `Pass.SoundLedger` strength):
  against the modelled ledger (`Ledger.oracles H w`), with witnesses meeting
  `Ledger.WitnessesOK w`, from a well-formed state, the executor completes on
  `s` exactly when on `circ`, with the same outputs, private transcript,
  private state and ledger state (`exec_ledger`); every call of `circ` it
  completes there completes on `s` with those equal and with a record `src`
  accepts, which is a run of `s` (`complete_exec`); and every call it
  completes on `s` is one it completes on `circ` (`sound_exec`). What is not
  stated (the structure's docstring): the public transcript and public inputs
  differ by design, so nothing relates `src` to the `--no-opt` ZKIR and
  noninterference is not transferred; nothing relates acceptance of `src` on a
  preimage the executor did not produce to anything about `circ` (`src`
  accepts exactly what `s` accepts); other ledger oracles, the on-chain replay
  from another state (audit F4) and gas are not covered.

`build_correct_sound` restates the theorem without the flag in its earlier
form (`ShippedOK`), `build_correct_ledgerOpt` with it (`ShippedLedgerOK`).

`build_contractJson`: the contract written to `contract.json` is `shipped`,
and every text that lexes as the tokens of `Export.contract shipped` is read
by `Export.parse` as `shipped.exported`.

The ledger check the build makes on the shipped circuits never fails on a
circuit that passes it before optimization, at any level
(`buildPass_checkLedger`, from `Circuit.optimize_checkLedger`,
`Circuit.optimizeFull_checkLedger` and `Circuit.optimizeMax_checkLedger`),
with or without `--ledger-opt` (`buildPassWith_checkLedger`, from
`ledgerPasses_keepsLedger`).

**Three notions of soundness** for a pass `f`:

| Notion | Statement | Passes |
|---|---|---|
| `Pass.Sound f` | for every hash functions `p`: `Circuit.run` and `Exec.run` (`Pass.SoundExec`: every oracle, whose witnesses see the private and the ledger state and may change both, `Exec.WitnessOracle ω σ`) on `f c` give what they give on `c`, up to `observable` (outputs, transcripts, active public inputs, private and ledger state) | every pass of the default level and `--O2` |
| `Pass.SoundFor p f` | the same at one `p` | `foldHashes p`; `shareSelects`, `shareGuarded`, `hashRanges` at `Crypto.prims`; so `--O3` |
| `Pass.SoundLedger f` (`Pass.SoundLedgerFor p f` at one `p`) | for every `p`, hooks, witness oracle `w` with `WitnessesOK w`, inputs, private state and well-formed ledger state: `Exec.run` against the modelled ledger on `f c` completes exactly when on `c`, with the same `ledgerObservable` (outputs, private transcript, private state, ledger state; the ledger state includes the log of every checkpoint's state, effects and context, `ckpts`); not the public transcript or public inputs | the passes of `ledgerPasses` and `ledgerMaxPasses` (listed below); so the default level or `--O2` with `--ledger-opt` (`buildPass_soundLedger`); `--O3` with it at `Crypto.prims` (`buildPass_soundLedgerFor`) |

**The `--ledger-opt` passes** (`Damp/Optimize/Pipeline.lean`). With `--ledger-opt` the level's
pass runs first, then `ledgerPasses` (default level and `--O2`, five entries) or `ledgerMaxPasses`
(`--O3`, 33 entries, 22 distinct passes, several run more than once). Each is `Pass.SoundLedger`
(or `SoundLedgerFor Crypto.prims`) and `Pass.KeepsLedger`; each may change the public transcript
and the public inputs (that is what they are for), so what they may reorder or remove is bounded
only by the model: two executor runs from the same state must give the same outputs, private
transcript, private state and final ledger state, and the final ledger state includes the log of
the state, effects and call context at every `Kernel.checkpoint` (`ledgerOracle_ckpt`), so no pass
may move a write or an effect across a checkpoint.

| pass | in | what it may move, merge or remove |
|---|---|---|
| `ledgerReuse` | both lists | drops a ledger read whose answer a fact from an earlier statement already gives; forgets context facts at `createZswapOutput`, and every fact at a statement with a `ckpt` |
| `ledgerReuseMax` | `--O3` | `ledgerReuse` with more facts |
| `optimizeFull` / `optimizeMax`, `simplify`, `simpGuardedEq` | both / `--O3` | the level's passes again (`Pass.Sound`), on what the ledger passes exposed |
| `ledgerDeadStore` | both | drops a cell write the next ledger statement overwrites; stops at a user witness |
| `ledgerHoist` | both | moves a read of the call context up into an earlier ledger statement; not above `createZswapOutput` nor above a statement with a `ckpt` |
| `ledgerMerge` | both | merges ledger statements into one request, moving a statement above isolated witnesses only |
| `ledgerNormPushCell` | `--O3` | rewrites `pushState s (cell v)` as `push s v` (same instructions' meaning) |
| `ledgerQueryReuse` | `--O3` | drops a read-only query identical to an earlier one |
| `witnessIfMergeLedger` | `--O3` | merges two witness calls under complementary guards, moving isolated witnesses (`ownPublicKey`, `createZswapInput`, `call:…`) past ledger statements |
| `ledgerInterleave` | `--O3` | interleaves adjacent persistent-hash blocks under complementary guards |
| `deadZeroLedger` | `--O3` | removes a ledger statement with guard 0, no reads and total operands |
| `ledgerSink` | `--O3` | moves an effects-only ledger statement below following statements that do not touch the effects, within one checkpoint part (`noCkpt`) |
| `ledgerEffectsMerge` | `--O3` | merges adjacent effects-only statements with the same guard writing disjoint effect slots |
| `ledgerCompMerge` | `--O3` | merges two identical read-free statements under complementary guards into one |
| `ledgerIfMerge` | `--O3` | merges complementary-guard ledger blocks into one statement with selected operands |
| `ledgerPeephole` | `--O3` | rewrites instruction sequences inside one statement |
| `ledgerEffectsBatch` | `--O3` | groups effect-set inserts and batches writes to one effect slot inside a statement |
| `ledgerIntraDeadStore` | `--O3` | drops a write that a later write in the same statement overwrites |
| `ledgerBatchPath` | `--O3` | batches updates to one top-level container key inside a statement |
| `ledgerDupRead` | `--O3` | drops a repeated identical read-only block inside a statement |
| `ledgerIdxFuse` | `--O3` | fuses consecutive literal-path `idx` instructions |

Each implies the next (`Pass.Sound.soundFor`, `Pass.Sound.soundLedger`,
`Pass.SoundFor.soundLedgerFor`), and each composes. `Pass.SoundRun.pruned` and
`Pass.SoundRunFor.pruned` carry the first two to the pruned circuits the
emitter compiles.

`WitnessesOK w` (`Damp/Executor/Witnesses.lean`) is the only hypothesis
`Pass.SoundLedger` makes about witnesses: each witness stays within the
footprint of its class, decided by its name as the executor dispatches on it
(`witnessClass`). The footprints are what the runtime's witnesses do, measured
by `test/witness-effects.sh` and `test/calls-isolation.sh` (docs/ledger-model.md,
"What a witness can touch"), not proved of the runtime:

| class | witnesses | footprint |
|---|---|---|
| `isolated` | `ownPublicKey`, `createZswapInput`, cross-contract calls `call:…` | `Isolated`: neither sees nor changes the ledger state (for calls: `CallIsolated`) |
| `zswapOutput` | `createZswapOutput` | `CtxSlotWriter 1`: sees only the call context; changes call-context slot 1 only |
| `user` | every other name | `ReadsLedger`: sees the contract state and the call context, hands the ledger state back unchanged |

Each ledger pass stops where a footprint can interfere, and the proofs use
these barriers as hypotheses: `ledgerReuse` forgets facts about context slot 1
at `createZswapOutput` (`ctxWitness`), `ledgerDeadStore` does not look past a
user's witness (`stateWitness`), `ledgerHoist` does not move a context read
above `createZswapOutput`, `ledgerMerge` moves a statement only above isolated
witnesses (`isolatedWitness`). `Examples/WitnessBarrier.lean` gives, for each,
an oracle meeting `WitnessesOK` under which the pass without its barrier
changes what a circuit does.

**Disclosure** (`Damp/Proofs/Disclosure.lean`). `groups_noninterference`: for
a circuit that passes the disclosure check, two runs that both succeed, read
the same values from the ledger (the same `pub` transcript), and agree on the
value of every `disclose`d expression that could reach the public inputs,
produce the same public inputs, whatever their arguments and private
transcripts. It is termination-insensitive: it compares two successful runs
only, so a private value can still decide *whether* a run succeeds (an
`assert` on private data is outside it). `groups_noninterference_noDisclose`
is the case with no `disclose` on the way to the public inputs. It holds of
the ZKIR shipped without `--ledger-opt` too (`shipped_noninterference`,
`ShippedOK.noninterference`: two runs the shipped ZKIR accepts with the same
ledger reads, whose disclosed values as the original circuit computes them
agree, have the same active public inputs), through `Emit.circuit_exact` and
the level's `Pass.SoundFor.run`. With `--ledger-opt` it is not transferred: the
public inputs are not kept.

**The executor** (the Lean definition `Exec.run`):

| Theorem | Statement |
|---|---|
| `Exec.run_accepted` | a call the executor completes is a run the circuit accepts: the private transcript and ledger reads it recorded, the outputs and public inputs it recorded |
| `Exec.run_accepted_by_zkir` | and therefore one the ZKIR shipped at the default level accepts (`run_accepted_by_emitted`: the ZKIR emitted for whatever circuit the executor runs, so at every level) |
| `Exec.run_none` | a call fails only if the inputs are not the circuit's, an oracle gave no usable answer, or the circuit rejects every transcript beginning with exactly what the executor recorded and was answered |
| `Exec.optimize_correct` | on the optimized circuit the executor completes exactly when it would on the original and leaves the same outputs, transcripts, active public inputs, private state and ledger state |
| `Circuit.bounds_sound`, `Circuit.algebra_sound`, `Circuit.asserts_sound`, `Circuit.simplify_sound`, `Circuit.foldDivmod_sound`, `Circuit.assertEq_sound`, `Circuit.commuteOpt_sound`, `Circuit.forwardAllOpt_sound`, ... | each pass is sound by itself, for every circuit; `Circuit.optimize_sound` and `Circuit.optimizeFull_sound` follow by composition, and `compile_complete_full` is the end-to-end statement at `--O2` |
| `Circuit.ledgerReuse_soundLedger`, `Circuit.ledgerDeadStore_soundLedger`, `Circuit.ledgerHoist_soundLedger` (`Circuit.ledgerHoist_checkLedger`: the statements stay well formed; a context read commutes with a ledger statement that does not read or bind its variables), `Circuit.ledgerMerge_soundLedger` (with `Damp.Ledger.ledgerOracle_merge`: one request running two statements' instructions behaves as the two, under the `mergeInto` check; `Circuit.ledgerMerge_checkLedger`: the merged statements stay well formed), `ledgerPasses_soundLedger`, `Circuit.optimizeFull_ledger_soundLedger` | `--ledger-opt`: against the modelled ledger, from a well-formed state, the executor on the rewritten circuit completes exactly when on the original, with the same outputs, private transcript, private state and ledger state (`Pass.SoundLedger`) |
| `Circuit.foldHashes_soundFor`, `Circuit.optimizeMax_soundFor`, `Exec.optimizeMax_correct` | folding hashes with `p` is sound for runs with `p`; so `--O3` changes nothing observable, in `Circuit.run` or in the executor, for runs with `Damp.Crypto.prims` |
| `Exec.optimize_asks_same` | and, for a call that completes, at the default level, asks the witnesses and the ledger the same questions in the same order |
| `Pass.AsksPrefix`, `Circuit.hashRanges_asksSame` | for a call that fails: the questions the rewritten circuit asks user and `call:` witnesses up to the failing statement (`Exec.runAsks`) are an initial segment of the original's (`AsksPrefix`); proved equal for `hashRanges` (`AsksSame`) and, against the modelled ledger, for `ledgerSink` (`Pass.AsksSameLedger`, `Circuit.ledgerSink_asksSameLedger`), tested for the other passes (`test/opt.sh`, failing calls at seven levels, cross-contract callers included) |
| `Exec.step_ledger_agrees`, `Exec.run_groups_fromLedger` | the public inputs a call records are the field encoding of the instructions it sent to the ledger, with the ledger's answers filled in |

**The interface** (`Damp/Proofs/Interface.lean`, `Damp/Proofs/Interface/`): a
`Uint m` holds a number at most `m` and a `Boolean` holds 0 or 1; `+` and `*`
give the exact result with no wrap-around; all comparison forms compare the
numbers, and under `Uint.Means` cannot fail; `sub` fails exactly when it
would go negative; `castTo` and `toUint` succeed exactly when the value fits;
`require` succeeds exactly when its condition holds or its guard does not;
range checks make inputs and witness results inhabit their types.
`mkCircuit_run` gives the meaning of a circuit's arguments at every position
for circuits whose arguments and result are native values
(`CircuitFnSpec.Native`); `mkCircuit_runTyped` is the statement for every
shape, typed values included. A small program logic, `Runs` (`Runs.require`,
`Runs.cond`, `Runs.sub`, `Runs.castTo`), states what a block of surface code
does when run; `Bytes.eq_bytes` makes `Bytes` equality compare the byte
strings, and `select_is` gives the meaning of a conditional on any native
value type (`Value.Native`); for typed values, `select_wire_is` covers a
single non-native wire, and composite typed values (a struct holding a point)
are not covered. `charge_run` and `settle_run` in `Examples/InterfaceMore.lean` use these
to state what two whole contract circuits do.

**The ledger** (`Damp/Ledger/`, `Damp/Proofs/Ledger/`): a Lean model of
Midnight's on-chain VM on the fragment Damp emits, differentially tested
against the real runtime (`test/vm.sh`). The ledger operations of `Cell`,
`Counter`, `Map` and `Set`, nested paths, lists, Merkle trees, the kernel's reads
and every kernel operation that writes the effects (`Ledger/Effects.lean`: Zswap
claims, the contract-call claim, mint and unshielded additions, with their failure
cases) are proved against it, and the token library's operations are composed from
them (`Ledger/Tokens.lean`: `receiveUnshielded_runs`, `Kernel.balance_spec`), and
run end to end through the executor with new `XRuns` rules (`Interface/TokenLogic.lean`:
`XRuns.askWitness0`, `XRuns.ledgerOpG`, `XRuns.when_ledgerOp`, `XRuns.condOp`;
`Interface/CallLogic.lean`: `XRuns.contractCall`): `receiveShielded_runs`,
`sendUnshielded_runs`, `mintUnshieldedToken_runs`, the balance theorems
(`unshieldedBalance_runs`, `unshieldedBalanceLt_runs`, ...), `mintShieldedToken_runs`,
`mergeCoin_runs`, `sendShielded_runs` (`Ledger/TokensRuns.lean`, values in
`Ledger/TokensValues.lean`), and for whole contracts `deposit_shipped` and
`bump_shipped` (`Examples/TokenProofs.lean`: for any successful build, the shipped
ZKIR accepts the proof data); the
cross-contract call assumption `--ledger-opt` relies on is stated and shown to compose
with `Pass.SoundLedger` in `Ledger/Calls.lean` (`CallIsolated`, `runC_eq_run`), and
tested by `test/calls-isolation.sh`; the shielded mint, merge and send theorems hold
under a guard of either value (`Ledger/TokensRunsG.lean`: `mintShieldedToken_runsG`,
`mergeCoin_runsG`, `mergeCoinImmediate_runsG`, `sendShielded_runsG`,
`sendImmediateShielded_runsG`, with the `_off` cases); the coin-storing operations
(`Cell.writeCoin`, `Map.insertCoin`, `Set.insertCoin`, `LedgerList.pushFrontCoin`) have VM-level
specifications (`Ledger/Coins.lean`: `qualifyAV`, `qualifyAV_index`, `Cell.writeCoin_spec`, ...;
a qualified coin over the 91 byte bound is refused, as the runtime refuses it) and run end to
end through the executor (`Ledger/CoinsRuns.lean`: `Cell.writeCoin_runs`, `Map.insertCoin_runs`,
`Set.insertCoin_runs`, `LedgerList.pushFrontCoin_runs`); the whole-contract `spend_shipped`
(`Examples/CoinProofs.lean`, `tokens.spend`: sends a coin, stores it and the change coin) is
stated like `deposit_shipped`. These are stated for witnesses that see only the private state
(`oracles H (liftWitness w)`), so the coin-storing theorems take the index map from the starting
state rather than from `createZswapOutput`'s insertion (which `CtxSlotWriter 1` now lets the
oracle make; restating them that way is not done). `Ledger/NestedDeep.lean` adds a `Set` inside a `Map` (`Map.set_insert_spec`,
`Map.set_remove_spec`, `Map.set_member_spec`, `Map.set_size_spec`), the Merkle tree's
`MerkleTree.insertHashIndex_spec`/`_full` and a depth-3 counter
(`Map.map_counter_increment_spec`). Not yet proved: a general nested-path theorem,
`HistoricMerkleTree.insertHashIndex`, and containers other than `Map`, `Set` and `Counter`
inside a `Map`; the theorem list, and what
the model abstracts, are in [docs/ledger-model.md](docs/ledger-model.md):
gas is not modelled; nested
the `Counter` theorems assume the amount fits 32 bits; write-then-read is
proved for single-limb alignments only.

**The typed IR.** ZKIR v3.2 has 47 instructions over 16 types: the native
field, `Bool`, `Byte`, `Bytes<n>`, and for Jubjub, Secp256k1, Secp256r1 and
Curve25519 a point type and their scalar and base fields (`Damp/Zkir/Basic.lean`
`Instr`, `WireTy`, `IrType`; every one is modelled by `Damp/Zkir/Semantics.lean`,
with the curve arithmetic of `Damp/Crypto/Curves.lean`). The circuit IR reaches
them through `Expr.zop` (one typed operation over evaluated arguments) and four
statements, `bindVal`, `constrainEq`, `unpack`, `witnessTyped` and `ledgerTyped`,
and through typed inputs and outputs (`Input.ty`, `Circuit.outputs`). A variable
holds a `Zkir.Value`; a native expression on a typed value has no value, so the
circuit fails. The surface language produces them: `Point`, `Scalar`, `Base`,
`Bool`, `Byte`, `Bytes` values with the operations of
[docs/language.md](docs/language.md), the hashes of `Damp/Lang/Crypto.lean` and
the signature checks; the six typed examples (`Examples/CryptoHashes.lean`,
`Jubjub`, `Secp256k1`, `Secp256r1`, `Ed25519`, `ZkirFull`) have compactc
counterparts in `test/oracle/`. Every theorem above is stated over this IR
(`Circuit.run`, `Exec.run`, `circuitCore_correct`, the passes), with typed
variables tracked by `Circuit.typedVars`.

Where the IR asks for a field element and the ZKIR instruction it is emitted
for also takes typed operands (`add`, `mul`, `neg`, `test_eq`, `cond_select`,
`constrain_eq`, and places where no instruction looks at the value), the
emitter must make the instruction fail on a typed value as the IR does.
`Emit.isNative` says, from the syntax and the variables that may be typed,
whether an operand's value is certainly a field element; where no operand
certainly is, the emitter computes `mul o 1` into a fresh register and uses
that (`Emit.coerce`): it has no value on a typed operand and is `o` otherwise.
No error of the emitter depends on which variables may be typed, so a pass that
makes a variable look typed (a `bindVal` holding a field element) cannot turn
a circuit that compiles into one that does not (`Examples/EmitNative.lean`).

**Checked on every emitted circuit**, not proved of the emitter: the three
producer obligations of the ZKIR specification (single assignment, value
typing, bit bounds; `Damp/Zkir/Checks.lean`; value typing follows Midnight's
key generation, which refuses some typed combinations the off-circuit checker
evaluates, such as `cond_select` on byte strings, so that every emitted circuit
can be proved: `test/keygen-types.sh` compares the two on one probe circuit per
instruction and type), that every immediate is below
the field modulus in absolute value (Midnight's loader refuses others; the
surface language reduces `Field` literals modulo the field size, so only a
circuit written directly in the IR can fail it), and that each ledger
statement is well formed in the sense the ledger theorems need.

Proving these found five mistakes that testing had not:

- several optimizer rewrites could make a circuit accept inputs it used to
  reject (they dropped a subexpression that could fail, or a requirement that
  a condition be 0 or 1);
- the optimizer dropped witnesses that return nothing, changing the user's
  private state without changing the circuit;
- the optimizer could change what was sent to the ledger when a read variable
  already had a known value;
- a checked cast or subtraction inside a branch not taken could fail the whole
  circuit;
- a `Uint` bound above 248 bits could be introduced by a literal, making
  equality compare field elements, not numbers.

**Found by the audit, fixed** (docs/audit.md, "Status after fixes"):

- **F2**, the shipped ZKIR accepted what the source rejects (default, `--O2`,
  `--O3`; at `--O3` a forged out-of-range witness value passed Midnight's
  checker). The pass theorems were about `Circuit.run`, which evaluates every
  binding, and the emitter dropped every unused one. Fixed in the emitter (it
  keeps a binding that can fail) and closed by `Emit.pruned_run_eq`,
  `Emit.circuit_exact` and `shipped_preprocessFor`, now in `build_correct`.
  Guarded by `test/audit/run.sh`, `test/prune-sound.sh` and the dead-binding
  cases of `test/executor.sh` at every level.
- **F1**, `--ledger-opt` changed the results of a call whose user witness reads
  the ledger. The model's witnesses could not see the ledger. Fixed by giving
  witnesses the ledger state (`Exec.WitnessOracle`), stating `WitnessesOK`, and
  making the barriers hypotheses of the ledger passes' proofs. Guarded by
  `lo_witness` in `test/ledger-opt.sh`, `test/audit/run.sh`,
  `Examples/WitnessBarrier.lean`, and a witness reading the ledger in
  `test/executor.sh`.

**Second audit** (docs/audit.md, "Second audit"): findings C1, M1–M7 and
L1–L5 about what the definitions of correctness leave unconstrained, with
their status there; the trusted base below is restated there link by link.

Fixed after it:

- **C1**, checkpoints: the VM model logs the ledger state, effects and context
  at each `ckpt` (`ckpts`, `ledgerOracle_ckpt`), so `Pass.SoundLedger` pins
  them; `ledgerSink`, `ledgerHoist`, `ledgerReuse` and `ledgerQueryReuse`
  stop at a checkpoint. Tested on the runtime by `lo_ckpt` in
  `test/ledger-opt.sh`. Still trusted: which checkpoint Midnight cuts at, the
  effects of the part after a cut counted from empty, and on which side of a
  cut a read is checked.
- **M1**, failing calls: `hashRanges`, `BackwardCheck` and `witnessIfMerge` no
  longer let a failing call ask a user witness something the original does
  not. `Pass.AsksPrefix` is proved for `hashRanges` (and, after the third
  audit, for `ledgerSink` against the modelled ledger); the other passes are
  tested (`test/opt.sh`). The third audit (F3-1..F3-4) found `ledgerSink`,
  `ledgerInterleave`, `ledgerDeadStore` and `BackwardCheck` moving or running a
  statement the ledger could refuse past a question; fixed (docs/audit.md). Cost at `--O3`: 2.66% more benchmark rows (0.19% with
  `--ledger-opt`), pending a theorem that the persistent hash succeeds on every
  in-range input.
- **M2–M4**, interface, commitment flag, provable circuits: proved, clauses
  of `build_correct` (above).
- **M6**, assertion messages: `mergeChecks` joins two different messages as
  `"A | B"` (`Circuit.mergeChecks_msg`); no theorem covers the other passes.

**Open findings of the first audit:**

- **F3**, `--O3` folded constants are trusted, not proved: `Crypto.prims` =
  the runtime's hash functions is tested on the crypto corpus of
  `test/semantics.sh` and, since the audit, end to end by `test/o3-fold.sh`
  (a call that succeeds only if the folded constants equal the runtime's
  hashes, accepted by Midnight's checker).
- **F4**, `Pass.SoundLedger` compares two executor runs from the same state;
  on chain the recorded public transcript is replayed against the state at
  inclusion, which may differ. No theorem relates replays of the two
  transcripts on another state. Gas is not modelled.
- **F6**, `executor.mjs` keeps a private-transcript array (`st.priv`) that is
  written and never read; the proof data comes from the runtime's own record.
  Harmless, but the clause-for-clause correspondence with `Exec.run` that the
  conformance test checks is not through that variable.

**Trusted base** (docs/audit.md, second audit, "Trusted base", which goes
through it link by link). At every
level: the Lean kernel and core (`propext`, `Classical.choice`, `Quot.sound`);
that the IR value is the program the user meant (the surface-to-IR step is
covered by the interface theorems only for what they state);
`Damp/Zkir/Semantics.lean` = `zkir-v3 check` (tested on the vectors of
`test/semantics.sh`: the real calls of every example, typed ones included, their
tampered forms, the synthetic and edge circuits, and 1,516 circuits of typed
instructions); `Crypto.prims` (curves, foreign fields, hashes) = the runtime's
primitives where the evaluator uses them (tested); key generation synthesizes
every instruction `checkTyped` admits (`test/keygen-types.sh`);
`zkir-v3 check` = the constraint system and prover (upstream; the Agda proof
covers ZKIR 3.0, not 3.2); Lean core's `Json.pretty` writes text that lexes as
`Text.toks` (`test/jsontext.sh`); Midnight's Rust loader reads a `.zkir` file as
Damp's reader does (`test/loader.sh`); the pinned versions (compactc 0.36.1,
runtime 0.21.0, zkir 3.2.x). For the executor: `executor.mjs` = `Exec.run`
(`test/executor.sh`, typed statements and the typed examples included),
JS ↔ field-element conversion and `ledgerView`, the
runtime's built-ins and `crossContractCall`, and the user's witnesses (which
`Exec.run` now lets read and change the ledger). `--O3` adds `Crypto.prims` =
the runtime's Poseidon and SHA-256 persistent hash. `--ledger-opt` adds the
VM model = the on-chain runtime (`test/vm.sh`, about 27,000 vectors); `σ.WF`
of the starting state (holds on every recorded real state); `WitnessesOK` of
the runtime's witnesses, `CallIsolated` included (`test/witness-effects.sh`,
`test/calls-isolation.sh`), and with it the `witnessClass` name table it is
defined from (M7 of the second audit); where `Kernel.checkpoint` cuts the
transaction (C1); the on-chain replay against another state (F4);
gas. Checked by `#guard` only, with no theorem: the depth-32 size bounds of the
substituting passes, `ledgerHoist` and `ledgerMerge` changing no rows, and the
refusal of `--no-opt --ledger-opt`.

What the proofs do not give:

- **`--ledger-opt` beyond the ledger model.** The ledger passes are proved
  only against the Lean model of Midnight's VM from a well-formed state, and
  keep neither the public transcript nor the verifier key; the model is
  tested against the runtime (`test/vm.sh`, about 27,000 vectors, the kernel's
  effect-writing sequences included), and the rewritten builds are run
  through the real runtime against `--O2` (`test/ledger-opt.sh`), not proved
  equal to it. Gas is measured, not modelled. *Witnesses:* `Pass.SoundLedger` holds
  for every witness oracle meeting `WitnessesOK` (`Damp/Executor/Witnesses.lean`): a
  user's witness may read the contract state and the call context and changes nothing
  in the ledger, `createZswapOutput` changes call-context slot 1 only, and
  `ownPublicKey`, `createZswapInput` and cross-contract calls are isolated from the
  ledger state (`CallIsolated` for the calls: a call's answer does not depend on the
  caller's ledger state, which it hands back unchanged: contract state, effects and
  context). That the runtime's witnesses stay within these footprints is tested, not
  proved (`test/witness-effects.sh`: each witness between two queries, the VM stack
  compared slot by slot). The coin-storing theorems are stated for witnesses that see
  only the private state and take the commitment index map from the starting state.
  That the runtime meets the call assumption is tested, not proved
  (`test/calls-isolation.sh`: every contract's queries thread across calls,
  repeated and nested calls and a Damp contract called between two others;
  re-entrant calls, A calls B calls A and A calls A, are refused by the
  runtime's re-entrancy guard before the inner call runs). A runtime that
  allowed re-entry would void it.
- **`--O3` beyond Damp's hash functions.** `--O3` is proved sound for runs
  with `Damp.Crypto.prims`, the Lean implementations of Poseidon and of the
  SHA-256 persistent hash. That they compute what Midnight's runtime and
  proof system compute is tested (`test/semantics.sh`; a folded constant end
  to end: `test/o3-fold.sh`), not proved; the other levels do not depend on
  it.
- **Anything below the ZKIR evaluator.** That the evaluator agrees with the
  constraint system is upstream's theorem (in Agda, for ZKIR 3.0); the chips,
  the proof system and the cryptography are trusted. The Lean evaluator's
  agreement with the Rust one is tested, not proved.
- **The JavaScript.** The executor theorems are about the Lean definition; the
  JavaScript is tied to it by a conformance test. The conversion between JS
  values and field elements, the runtime and the witnesses are outside both.
- **Values read from the ledger.** They are not range-checked in the circuit,
  as in Compact: a `Uint 255` read from a cell is only as good as what was
  written. `Field.unsafeToUint` is unchecked by design.
- **Lean core's JSON printer and parser, and Midnight's loader.** The text
  theorems are about Damp's total reference lexer and parser. `Json.pretty`
  (what writes the files) and `Json.parse` are `partial` in Lean core, so
  nothing can be proved about them; `test/jsontext.sh` checks, on every
  `.zkir` and `contract.json` of Examples and Bench at every level and on
  random values of the fragment and mutations of their text, that the
  `Json.pretty` text lexes as `Text.toks` of its value (the theorems'
  hypothesis) and that `Text.parse` and `Json.parse` agree. That Midnight's
  Rust loader reads each `.zkir` file as Damp's reader does is tested, not
  proved: `test/loader.sh` loads every one with `zkir-v3 mock-compile` and
  compares the circuit it re-serializes (`.bzkir`) byte for byte with Damp's
  reading encoded in that format; the encoding was read off the tool's output
  and covers the instructions Damp emits.
- **What `contract.json` does not carry.** `Contract.exported` erases
  `disclose` wrappers, input names and ranges, and circuit errors; that the
  executor's behaviour does not depend on them is not proved here.
- **Parts of the interface:** no `Runs` rules for witness calls and ledger
  operations; no lemmas for enums or for projecting a vector element; the
  length of a builder result's `toExprs` is taken as a hypothesis.
- **The ledger model's gaps**, listed above and in
  [docs/ledger-model.md](docs/ledger-model.md).
- **The typed layer below the evaluator.** `Crypto.Curves` (the curves and
  foreign fields of `Crypto.prims`) and `Crypto.prims`' other primitives
  (Keccak-256, SHA-512, hash-to-curve) equal the runtime's: tested
  (`executor/test/typed-ops.mjs` against the runtime and independent
  computations, `test/semantics.sh`'s typed vectors), not proved.

One known difference from compactc that the interface fix introduced: a
checked cast inside a branch uses different instructions from compactc's (same
meaning, different verifier key). No example covers that case.

Known weaknesses of the surface language, found while proving it and not yet
fixed:

- a `Uint m` obtained from `Field.unsafeToUint` or from a ledger read with a
  bound `m ≥ 2^248` makes `lt` fail on valid values;
- `==.` on `Maybe` compares the payload of absent values too;
- a raw `Bytes n` built with too few limbs compares only a prefix.

## 5. Next steps

1. Find why spending a stored coin runs out of gas budget on chain (it does
   for compactc's build too), so that a held coin can be sent with change.
2. Mirror compactc's instructions for checked casts inside a branch, with an
   oracle contract to compare against.
3. Interface lemmas for `Bytes`, `Maybe` and the ledger operations; that the
   optimizer preserves ledger well-formedness.
4. General sum types and events; the open items of [docs/parity.md](docs/parity.md).

---

## 6. Risks

- Upstream moves fast: three ZKIR minor versions and a compiler that dropped v2
  within months. Versions are pinned (compactc 0.36.1, runtime 0.21.0, zkir
  3.2.x) and the differential tests will show drift.
- The Agda mechanization is pinned to ZKIR 3.0; compactc already emits a 3.2
  instruction it does not cover.
- Poseidon parameters were read from midnight-zk head, not from the pinned
  circuits release. Only matters once Lean needs an executable hash.
- The Moist study flagged two axioms there as likely inconsistent
  (`budget_exhaustion`, `pError`). Unverified, and outside this project.

---

## 7. Sources

Local:

- `LFDT-Minokawa/compact` (local checkout): `compiler/passes.ss` (driver), `compiler/langs.ss`
  (all IR grammars; `Lflattened` at 1143, `Lzkir` at 1265), `compiler.md`,
  `compiler/midnight-ledger.ss` (ledger ops as Impact code),
  `compiler/zkir-v3-passes/` (emitter), `runtime/src/` (executor runtime)
- `seungheonoh/moist` (local checkout): `Moist/Onchain/Translate.lean`, `Moist/Onchain/Compile.lean`,
  `Moist/MIR/`, `Moist/Verified/`, `docs/`
- `~/.compact/versions/0.36.1/x86_64-unknown-linux-musl/`: `compactc.bin`,
  `zkir-v3`

Upstream:

- https://github.com/midnightntwrk/midnight-zkir (`zkir/src/ir.rs`,
  `zkir/src/ir_vm.rs`, `zkir-spec/docs/zkir-v3-spec.md`, `zkir-spec/src/zkir-v3/`)
- https://github.com/midnightntwrk/midnight-ledger (`spec/zkir.md`,
  `spec/impact-opcodes.md`, `spec/onchain-runtime.md`, `onchain-vm/`,
  `proof-server/`)
- https://github.com/midnightntwrk/midnight-zk
- https://github.com/midnightntwrk/midnight-js
- Kachina: IACR ePrint 2020/543

Prior art for circuits in Lean:

- https://github.com/Verified-zkEVM/clean: monadic circuit DSL with per-gadget
  soundness and completeness theorems; BN254 gadgets, not BLS12-381. The
  theorem shapes are the ones to borrow for gadgets.
- https://github.com/Verified-zkEVM/ArkLib: proof-system level.
- https://github.com/lfglabs-dev/verity: Lean to Yul with proofs.

Run the tests:

```bash
./test/all.sh
```
