# Malicious-prover check (by hand, not part of the suite)

`forge.rs` is a test for the `midnight-zkir` 3.2.0 workspace
(`zkir/tests/forge.rs`). For each circuit it builds a witness by evaluating
every instruction with its in-circuit meaning (no `preprocess`: a guarded-off
read takes the value given, an `assert` is not checked), proves it with
`IrSource::prove_unchecked` (upstream's hook for testing malicious provers),
and verifies the proof with the real verifier key.

It expects, in `FORGE_IR`, `<level>-<circuit>.zkir` for the levels `no-opt`,
`default`, `O2`, `O3` and the circuits `inverse`, `guarded`, `guardedRead` of
`Examples/InCircuit.lean`, and `claim-<circuit>.zkir`: the circuit whose
in-circuit public inputs for the forged witness are claimed (the `--O3` output
from before the fix, which wrote the forged value to the ledger).

To run: copy the zkir 3.2.0 workspace, replace the dev-dependencies
`proptest`/`actix-rt` by `futures-executor`, drop `zkir-wasm` from the members,
copy `forge.rs` (and upstream's `tests/common/`) to `zkir/tests/`, then

    MIDNIGHT_PP=~/.cache/midnight/zk-params FORGE_IR=<dir> \
      cargo test --release -p midnight-zkir --test forge -- --nocapture

Expected after the fix: every forged witness is refused at every level
(`VERIFY-REJECTED Invalid proof`, or `PROVE-ERROR` where the prover's own
public-input check already refuses the claim), and the honest `inverse`
witness `x = 1, i = 1` verifies (the harness prints it as "forgery accepted").
