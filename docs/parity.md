# Damp and Compact: differences and open items

Two lists: the circuits where Damp's ZKIR differs from compactc 0.36.1's for a documented reason
(the circuits accept the same calls; the verifier keys differ), and the parts of Compact 0.36.1
and of its generated JavaScript that Damp does not yet match.

## Known differences from compactc

`test/oracle.sh` compiles every example twice, from Lean and from `test/oracle/<name>.compact`,
and requires equal verifier keys. For the circuits listed in `test/oracle/known-differences` it
first rewrites compactc's ZKIR with `test/zkir-normalize.py`, which undoes exactly the
differences below and nothing else, and requires the key of the result to equal Damp's; those
circuits print `ok~`. Every other circuit matches byte for byte. The evidence for 1 to 3 is in
[tokens.md](tokens.md) ("Differences from compactc"), for 4 to 6 in the same section ("Outside
the token library").

| # | difference | where | why the circuits are equivalent |
|---|---|---|---|
| 1 | **Repeated persistent hash.** compactc computes `coinCommitment(output, recipient)` twice in `sendShielded` (two identical `persistent_hash` + `bytes_into_natives`); Damp's emitter shares equal expressions and computes it once. The same happens for a value inserted twice into Merkle trees in one circuit ([ledger-types.md](ledger-types.md); the examples avoid that case) | `tokens.pay`, `payImm`, `spend`, `mergeKept`, `mergeHeld` | the second hash recomputes a value compactc already has |
| 2 | **A select on a copied constant.** compactc emits `cond_select(change == 0, 0, t)` with `t` a `copy` of `0x00`; Damp has the constant and folds `select c 0 0` to `0` | `tokens.pay`, `payImm`, `spend`, `mergeKept`, `mergeHeld` | both branches are 0 |
| 3 | **A select on a constant bit.** compactc computes a stored coin's commitment with `rt-coin-commit` and keeps `cond_select(0x00, 0x00, %self)` for a constant recipient; Damp folds the constant condition | `tokens.keep`, `keepMap`, `keepSet`, `keepList`, `spend`, `mergeKept`, `mergeHeld` | the condition is a constant |
| 4 | **A typed key of a membership query.** For `Map.member` / `Set.member` with a typed key compactc declares the query's result (`public_input`) before it `encode`s the key; Damp encodes the key first | `secp256k1.keyKnown` | the same instructions in another order (for a Jubjub point both orders give the same key) |
| 5 | **The top byte of a limb.** compactc reads byte `k` of a limb with two `div_mod_power_of_two`; for the top byte the first quotient is already below `2 ^ 8` (the limb was range-checked on input), and Damp's default level uses it (rule 2 of `Damp/Optimize/Bounds.lean`, proved in `Circuit.bounds_sound`) | `zkir_full.reverse4`, `sliceAcross`, `sliceTail` | the dropped instruction can only return its input |
| 6 | **The negation of a constant.** compactc computes `-128`, `-64`, ... with `neg` instructions in `ed25519Verify`; Damp's default level folds them (`mkNeg`, `Damp/Optimize/Simplify.lean`) | `ed25519.verifyArg`, `verifyLedger` | a constant folded |

With `--no-opt` Damp emits compactc's instructions for the circuits of 5 and 6, and their keys are
compactc's.

Differences that no oracle file pins (each is described where it is implemented, not checked
against compactc by `test/oracle.sh`):

- **Casts** (`Examples/Casts.lean`): `Field as Bytes<4>`, `Bytes<4> as Uint<16>`, `Field as E`,
  `Bytes as Vector`: compactc emits a `copy` that Damp does not; `Vector<n, Uint<8>> as Bytes<n>` is
  `mul` + `add` in Damp and `reconstitute_field` in compactc. A checked cast inside a branch also
  uses different instructions from compactc's (same meaning). `Examples/Casts.lean` lists the
  differences found with `bench/zdiff.py`; they are not in `test/oracle/known-differences`.
- **`Bytes[...a, ...b]`**: compactc copies the top byte of each operand before rebuilding it; Damp
  emits no `copy`, so the key likely differs.
- **An assertion on a value the circuit does not constrain to a bit** (third audit, I1). In the
  circuit `assert c` only requires `c ≠ 0`; off the circuit, and in Damp's IR, it means `c = 1`.
  Damp's emitter writes `assert c` only when `c` is 0 or 1 in the circuit (`Emit.inCircuitBool`)
  and `constrain_eq c 1` otherwise, at every level. compactc 0.36.1 writes `assert` on such values
  too: in `bench/compact/election_core.compact`, `advance` asserts `topic.read().is_some`, and
  compactc's ZKIR has `assert %t.10` on the raw `public_input` of the read, with no bit check;
  Damp's default level has `constrain_eq` there (one row fewer). The two accept the same calls
  whose transcript reads a Boolean the ledger holds (0 or 1); Damp's circuit is exact also for a
  prover who chooses the public input. A deliberate difference, at the default level too. No
  `test/oracle/*.compact` circuit asserts such a value (`./test/oracle.sh` passes unchanged after
  the emitter change), so `test/oracle/known-differences` lists none and `test/zkir-normalize.py`
  has no rule for it.

## Not yet at parity with Compact 0.36.1

Found by an inventory of the language, the standard library, ZKIR v3.2 and the generated
JavaScript against Damp. All 47 ZKIR v3.2 instructions and all 16 IR types exist in Damp, with the
same operands and names; the items below are open.

**Language**

- `Opaque<"string">` and `Opaque<"Uint8Array">`: no counterpart (as arguments, witness values,
  ledger cells, in a `List`, or compared with `==`).
- `sealed ledger`: no modifier, and no check that only the constructor writes such a field.
- Non-exported ledger fields: every field is in `contract.json` and in the executor's ledger view;
  compactc keeps non-exported fields out of the JS `Ledger` type.
- `new type U = Uint<8>`: no nominal type declaration (a Lean `structure` wrapper changes the JS
  shape).
- Generic `struct P<T>` / `struct S<#n>`: the `struct` command takes no parameters; whether a
  hand-written generic Lean structure works as a value type is unconfirmed.

**JavaScript API** (`executor/src/executor.mjs`, `dts.mjs`, `package.mjs`)

- No `pureCircuits` (and no `PureCircuits` type).
- `ledger(state)` has no views for `List`, `MerkleTree`, `HistoricMerkleTree` or maps of ledger ADTs
  (it returns the raw `StateValue` for them).
- The `.d.ts` has no `Ledger` type and no `export enum` (enums are typed `number`, and there is no
  runtime enum object).
- Witnesses receive their arguments as flattened field elements (bigints), not as typed JS values
  as compactc's witnesses do; nothing checks them against the declared type (see
  [audit.md](audit.md), second audit, L3).
- `impureCircuits` omits circuits that call a witness but touch no ledger (compactc lists them).
- A failed assertion's message carries a prefix (`"<circuit>: statement <i> (assert): failed
  assert: msg"`; compactc: `"failed assert: msg"`).

**Oracle coverage** (present in Damp, not compared with compactc by `test/oracle.sh`)

- `Bytes[...a, ...b]` spread, indexing `b[i]` and `slice` on native `Bytes`.
- The casts of `Examples/Casts.lean`.
- `merkleTreePathRoot` and `merkleTreePathRootNoLeafHash`.
- A `MerkleTree` of a contract type.
- Maps nested three deep.

**Proof coverage**

- No run-level lemmas (`Runs` / `XRuns`) for the five signature checks of `Damp/Lang/`
  (`jubjubSchnorrVerify`, `ecdsaVerify` and its two instances `secp256k1EcdsaVerify` /
  `secp256r1EcdsaVerify`, `ed25519Verify`); they are tested (`test/oracle.sh`,
  `executor/test/crypto-contracts.mjs`), not stated.
- No executor-level run rules (`XRuns`) for circuits with a typed variable.

## Other differences

The JS API boundary. The executor checks every circuit and constructor argument and every
witness result against its declared type before the circuit runs, as compactc's generated module
does (`executor/test/arg-types.mjs`: well- and ill-typed values through both, the same
accept/refuse on every case). One difference remains on Jubjub points: compactc's generated JS
accepts a point that is not on the curve, or not in the prime-order subgroup, as an argument;
both ZKIRs (compactc's and Damp's) then reject the call's proof data, while Damp's executor
refuses the call at the boundary (third audit, F5 (a)). Neither can produce a proof for such a
call.

The ZKIR reader checks only `major == 3` of the version; Midnight's accepts minor 0 to 2 only.
Damp writes `{"major": 3, "minor": 1}`, as compactc does.
