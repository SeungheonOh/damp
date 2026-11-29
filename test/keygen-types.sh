#!/usr/bin/env bash
# Damp's producer-side type check refuses exactly what Midnight's key generation refuses.
#
# test/keygen/ holds one small circuit per typed instruction and operand type (and, for
# from_bytes / from_bytes32, per target type and byte length). For each, `zkir-v3
# mock-compile` (which synthesizes the circuit as key generation does; it gives the same
# verdict as `compile-many` on every probe) must accept it exactly when
# `Zkir.IrSource.checkTyped` (Damp/Zkir/Checks.lean, run by the emitter on every circuit
# through `checkProducer`) does. The off-circuit checker accepts more than key generation
# (`cond_select` on byte strings, for one); Damp's evaluator (Damp/Zkir/Semantics.lean)
# follows the checker, its producer check follows key generation, so every circuit Damp
# emits can be proved.
#
#   COMPACT_HOME   directory holding zkir-v3
set -euo pipefail
cd "$(dirname "$0")/.."

COMPACT_HOME="${COMPACT_HOME:-$HOME/.compact/versions/0.36.1/x86_64-unknown-linux-musl}"
export PATH="$COMPACT_HOME:$PATH"

lake build Damp.Zkir.Json Damp.Zkir.Checks >/dev/null
damp=$(lake env lean --run test/CheckTyped.lean test/keygen/*.zkir)

fail=0; n=0; acc=0
while IFS=$'\t' read -r f verdict reason; do
  n=$((n + 1))
  if r=$(zkir-v3 mock-compile "$f" 2>&1) && grep -q 'rows=' <<<"$r"; then mv=accepted; else mv=rejected; fi
  [[ $mv == accepted ]] && acc=$((acc + 1))
  name=$(basename "$f" .zkir)
  if [[ $mv == "$verdict" ]]; then
    echo "ok    $name  ($mv)"
  else
    echo "FAIL  $name  key generation: $mv; checkTyped: $verdict ${reason:-}"
    [[ $mv == rejected ]] && echo "      zkir-v3: $(tr '\n' ' ' <<<"$r" | cut -c1-200)"
    fail=1
  fi
done <<<"$damp"
echo "$n probes ($acc accepted by key generation): $([[ $fail == 0 ]] && echo 'checkTyped agrees on every one' || echo 'checkTyped DISAGREES')"
exit $fail
