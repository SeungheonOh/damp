#!/usr/bin/env bash
# Full test run: verifier keys against compactc, then the executor (test/run.mjs for the
# contracts of executor/test/calls.mjs, test/crypto-contracts.mjs for the typed ones).
set -euo pipefail
cd "$(dirname "$0")/.."
out="${DAMP_OUT:-build/oracle}"
./test/oracle.sh
ln -sfn ../executor/node_modules build/node_modules   # lets compactc's generated modules resolve the runtime
(cd executor && node test/run.mjs "../$out")
(cd executor && node test/bytes-limbs.mjs "../$out" && node test/either-both.mjs "../$out")
# The typed example contracts: the executor against compactc's generated modules, both ZKIRs.
(cd executor && node test/crypto-contracts.mjs "../$out")
# The JS API boundary: well- and ill-typed arguments and witness results, accepted or refused alike.
(cd executor && node test/arg-types.mjs "../$out")
