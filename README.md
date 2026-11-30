# Damp

Midnight smart contracts written as ordinary Lean definitions, compiled to the
ZKIR circuits Midnight executes.

- [docs/language.md](docs/language.md): how to write a contract.
- [DESIGN.md](DESIGN.md): the research, the architecture, and what is and is
  not done.
- [docs/ledger-types.md](docs/ledger-types.md): every ledger operation and the
  on-chain instructions it becomes.
- [docs/tokens.md](docs/tokens.md): coins and tokens: the library, the kernel
  operations, the built-in witnesses, and how they match compactc.
- [docs/calls.md](docs/calls.md): cross-contract calls: contract types, the
  call's circuit, the executor's part, casting an address, the network trial.
- [docs/parity.md](docs/parity.md): the known differences from compactc's
  output (six kinds, each undone exactly by `test/zkir-normalize.py` for the
  circuits of `test/oracle/known-differences`), and what is not yet at parity
  with Compact 0.36.1.
- [docs/audit.md](docs/audit.md): two audits of what the proofs prove, their
  findings and status, and the trusted base link by link.

## Layout

| Path | What |
|---|---|
| `Damp/Field.lean` | BLS12-381 scalar field |
| `Damp/Zkir/` | Midnight's circuit format: the data type and JSON (`Basic`, `Json`), the producer's obligations (`Checks`), and Midnight's evaluator ported to Lean (`Semantics`) |
| `Damp/Crypto/` | Poseidon, SHA-256 and the persistent hash, as Midnight computes them |
| `Damp/IR/` | the circuit IR (`Basic`), what it means (`Semantics`), Impact VM instructions and their encoding (`Impact`), the disclosure check (`Disclosure`), the ledger-statement check (`LedgerCheck`) |
| `Damp/Optimize/` | optimization passes, one per file (`Simplify`, `Bounds`, `Bounds2`, `Algebra`, `Asserts`, `Forward`, `InlineAll`, `AssertEq`, `Commute`, `FoldHashes`, `HashRanges`, `AssertZero`, `MergeChecks`, `ShareHashes`; `Choose` keeps the better of two results), put in order by `Pipeline` at three levels: default, `--O2`, `--O3`; and the opt-in ledger passes (`LedgerReuse`, `LedgerFrame`, `LedgerDeadStore`, `LedgerHoist`, `LedgerMerge`), which `--ledger-opt` runs after any level but `--no-opt` (with the `--O2` passes again in between): proved only against the Lean ledger model, and they change the public transcript and so the verifier key (DESIGN.md §2.6) |
| `Damp/Compile/` | IR to ZKIR (`Emit`), contract data for the executor (`Export`), the build as a pure function (`Contract.buildCore`), output, key generation and the command line (`Build`) |
| `Damp/Executor/` | what the executor must do (`Spec`: witnesses see and may change the ledger state, `Exec.WitnessOracle`), isolated oracles (`Isolated`), and what each kind of witness may touch (`Witnesses`: `WitnessesOK`) |
| `Damp/Ledger/` | a Lean model of Midnight's on-chain (Impact) VM, differentially tested against the real runtime (`Vm`, `Query`, `Merkle`) |
| `Damp/Lang/` | what contracts are written in: values, operators and statements (`Contract`), ledger types and kernel operations (`Ledger`), cross-contract calls (`Calls`), the token library (`Tokens`), notation (`Syntax`) |
| `Damp/Proofs/` | every theorem: the emitter (`Emit`, `Prune`), the optimizer (`Optimize/`: one file per pass, `Sound` for what a sound pass is, `SoundFor` for one sound for given hash functions, `LedgerSound` for one sound only against the ledger model, `Pipeline` and `LedgerPipeline` for the whole), the compiler end to end (`Compiler`), the executor (`Executor`, `ExecutorComplete`, `LedgerAgreement`), the typed interface (`Interface`, `Interface/`), what a successful build guarantees (`Build`), the shipped ZKIR meaning exactly the circuit it is emitted from and accepting exactly what the `--no-opt` ZKIR accepts (`Shipped`: `Emit.pruned_run_eq`, `Emit.circuit_exact`, `shipped_preprocessFor`), the optimizer keeping ledger statements well formed (`Optimize/LedgerCheck`), the ZKIR JSON reading back (`ZkirJson`), noninterference of the disclosure check (`Disclosure`), the ledger operations against the VM model (`Ledger/`: `Cell`, `Counter`, `Map`, `Nested`, `List`, `MerkleSpec`, `Kernel`, `Effects` for the kernel operations that write effects, `Tokens` for the token library, `TokensValues` and `TokensRuns` for the token operations run end to end through the executor, `Calls` for the cross-contract call assumption, `Witnesses` for the witness footprints `WitnessesOK` meets, `OptRead` and `OptFrame` for what `ledgerReuse` relies on, `OptMerge` for `ledgerMerge`, `Coins` and `CoinsRuns` for the coin-storing operations, `TokensRunsG` for the shielded token theorems under either guard, `NestedDeep` for a `Set` inside a `Map`, Merkle `insertHashIndex` and a depth-3 counter), the program logic for ledger operations, token operations and cross-contract calls (`Interface/LedgerLogic`, `Interface/TokenLogic`, `Interface/CallLogic`), field lemmas (`Field`) |
| `Examples/` | example contracts, diagnostics, evaluator checks, contract-level theorems (`LedgerProofs`, `TokenProofs`, `CoinProofs`), the pruning cases of audit finding F2 (`PruneSound`), and for each ledger pass a witness oracle meeting `WitnessesOK` for which the pass without its barrier changes what a circuit does (`WitnessBarrier`) |
| `docs/bytes-lowering.md` | how Compact represents byte strings, with evidence |
| `executor/src/executor.mjs` | generic JS executor |
| `executor/bin/damp-package.mjs` | packages a built contract for midnight-js, with TypeScript declarations |
| `deploy/` | local Midnight network and scripts that deploy and call contracts on it |
| `executor/harness/` | ZKIR checker harness and runtime API notes |
| `test/oracle/*.compact` | Compact counterparts of the examples |

## A contract

```lean
import Damp
open Damp

struct Point where
  x : Field
  y : Uint8

ledger
  balances : Map Uint16 Field
  origin : Cell Point

witness pick : Point

circuit pay (k : Uint16) (amt : Field) : Field := do
  let has ← balances.member k
  const cur ← if% has then balances.lookup k else pure 0
  balances.insert k (cur + amt)
  return (← balances.size).toField

contract Example
```

`const x := e` computes a value once at that point, as Compact's `const` does.
`contract Example` gathers the ledger and every circuit declared in the
namespace.

To build, give the contracts a `main`:

```lean
def main (args : List String) : IO UInt32 := Damp.cli [contract] args
```

Running it writes `zkir/<circuit>.zkir` and `contract.json` per contract; with
`--keys` it also runs Midnight's `zkir-v3` for the prover and verifier keys.
Load `contract.json` with `makeContract` from the executor.

In the editor, `#zkir pay` prints a circuit's ZKIR and `#circuit_info pay`
summarises it. A circuit that cannot be compiled is reported on its name.

## From source to a deployed contract

```bash
lake exe damp-examples --keys build/out
```

```bash
node executor/bin/damp-package.mjs build/out/counter build/pkg/counter
```

The first command needs Midnight's `zkir-v3` on `PATH`. The second produces a
directory with `contract/index.js`, keys, ZKIR and a manifest, which
midnight-js loads like a contract compiled by compactc. `deploy/README.md`
shows the whole path against a local network.

## Build and test

```bash
lake build
```

| Script | Checks | Needs |
|---|---|---|
| `./test/golden.sh` | emitted ZKIR and contract data of every example equal the checked-in copies, at all seven flag sets (`test/golden/`, `test/golden-levels/`); an emitted file without a reference, or a reference no longer emitted, fails too | Lean only |
| `./test/all.sh` | verifier keys equal compactc's, up to the known differences ([docs/parity.md](docs/parity.md)); executor equals compactc's module, typed contracts included (`executor/test/crypto-contracts.mjs`); ZKIR checker accepts; well- and ill-typed arguments and witness results accepted or refused as compactc's module does (`executor/test/arg-types.mjs`) | compactc, Node |
| `./test/semantics.sh` | the Lean ZKIR evaluator agrees with Midnight's real checker, on real calls of every example and on every typed instruction (`executor/test/typed-ops.mjs`) | compactc, Node |
| `./test/executor.sh` | the JavaScript executor does what its Lean definition says, typed statements and the typed examples included; the typed fixtures against compactc's modules (`executor/test/typed-contract.mjs`) | compactc, Node |
| `./test/vm.sh` | the Lean model of the ledger VM agrees with Midnight's runtime | Node |
| `./test/opt.sh` | optimized and unoptimized circuits agree; calls that fail fail alike at every level, asking an initial segment of `--no-opt`'s questions (user witnesses and cross-contract calls, the callees' runs in the simulated chain included), and failing as `--no-opt` does: where `--no-opt` fails at an assertion, at an assertion with the same message or a merge naming it, or at a check without a message, never at a ledger refusal; where `--no-opt` is refused by the ledger, at a refusal or a check (`executor/test/fail-calls.mjs`, programs aimed at every `--O3 --ledger-opt` pass in `test/FailCalls.lean`); the six typed contracts' call table and adversarial sequences at all seven levels: same results or refusals, proof data and ledger state as `--no-opt`, each level's ZKIR accepting (`executor/test/crypto-levels.mjs`); prints sizes | compactc's `zkir-v3`, Node |
| `./test/bench.sh` | Damp against compactc on the benchmark programs at every level and with `--ledger-opt`: instructions, rows, size classes; executor equals compactc's module | compactc, Node |
| `./test/blaster.sh` | the `BlasterExamples/` SMT checks give their documented results ([docs/blaster.md](docs/blaster.md); outside `lake build` and `test/full.sh`) | the vendored Lean-blaster built, Z3 |
| `./test/blaster-model.sh` | DampBlaster's model agrees with `Exec.run` and the ledger VM model on random calls of the native examples at six levels (part of `test/full.sh`; builds the vendored Lean-blaster library, about 1.5 minutes from scratch) | Lean only |
| `./test/jsontext.sh` | the JSON text written reads back with Damp's reference parser as Lean's parser reads it | Lean only |
| `./test/loader.sh` | Midnight's ZKIR loader reads every emitted file as Damp's reader does | compactc's `zkir-v3` |
| `./test/keygen-types.sh` | Damp's producer type check (`checkTyped`) refuses exactly the typed instruction and operand combinations Midnight's key generation refuses, on one probe circuit each (`test/keygen/`) | compactc's `zkir-v3` |
| `./test/ledger-opt.sh` | `--O2 --ledger-opt` against `--O2` through the real runtime: same results, ledger and private state; gas; the checkpoint contract `lo_ckpt`: at all seven configurations, each part between checkpoints writes and claims what `--no-opt`'s does, at every `ckpt` the transcript prefix replayed on the runtime gives `--no-opt`'s state and effects, and a call the ledger refuses is refused after the same checkpoints (a call failing in the circuit may fail before a checkpoint `--no-opt` passes; it sends nothing) | compactc's `zkir-v3`, Node |
| `./test/calls-isolation.sh` | a cross-contract call leaves the caller's ledger state unchanged, and re-entrant calls are refused (the assumption `--ledger-opt` relies on) | compactc, Node |
| `./test/prune-sound.sh` | the shipped ZKIR refuses, at every level, what the `--no-opt` ZKIR refuses, on the pruning cases of audit finding F2 (Midnight's checker), and the JS executor agrees | compactc's `zkir-v3`, Node |
| `./test/witness-effects.sh` | what each kind of witness does to the ledger state on the runtime (the footprints `WitnessesOK` states) | Node |
| `./test/o3-fold.sh` | a call whose success depends on hashes of constants `--O3` folds runs through the executor and the runtime, and Midnight's checker accepts its proof data (audit finding F3) | compactc's `zkir-v3`, Node |
| `./test/audit/run.sh` | the first audit's regressions (docs/audit.md: findings F1 and F2 must stay fixed), operator edge vectors against the checker, well-formedness of recorded real ledger states | Node; `test/vm.sh` first |
| `./test/full.sh` | every suite above but the deploy, in order, one line each | all of the above |
| `deploy/scripts/all.sh` | deploys and calls contracts on a fresh local network | Docker, Node |

compactc 0.36.1 with its bundled `zkir-v3` is looked up under
`~/.compact/versions/0.36.1/` (set `COMPACT_HOME` otherwise). Run `npm install`
once in `executor/`. After an intended change to the compiler's output, run
`./test/golden.sh --update`.

Core Lean only; no Mathlib.
