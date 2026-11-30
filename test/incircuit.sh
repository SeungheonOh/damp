#!/usr/bin/env bash
# compactc's own circuits pass Damp's in-circuit check (`Zkir.IrSource.checkInCircuit`,
# docs/zkir-semantics.md): every test/oracle/*.compact is compiled with compactc
# (--skip-zk) and each emitted .zkir is read with Damp's reader and checked.
# (Damp's own circuits are checked by `Emit.circuit` at every level, so the other suites cover them.)
# The three forgeable circuits of the third audit (BlasterExamples/zkir/, the pre-fix --O3 output)
# must be refused.
#
#   IC_OUT         output directory (default build/incircuit)
#   COMPACT_HOME   directory holding compactc.bin
set -euo pipefail
cd "$(dirname "$0")/.."

COMPACT_HOME="${COMPACT_HOME:-$HOME/.compact/versions/0.36.1/x86_64-unknown-linux-musl}"
export PATH="$COMPACT_HOME:$PATH"
out="${IC_OUT:-build/incircuit}"
rm -rf "$out"; mkdir -p "$out"

lake build Damp.Zkir.Json Damp.Zkir.Checks >/dev/null
for src in test/oracle/*.compact; do
  name=$(basename "$src" .compact)
  compactc.bin --skip-zk "$src" "$out/$name" >/dev/null 2>"$out/$name.log" \
    || { echo "compactc failed on $src:"; cat "$out/$name.log"; exit 1; }
done
if r=$(lake env lean --run test/InCircuit.lean "$out"); then
  echo "$r" | grep -c '^ok' | xargs -I{} echo "incircuit: {} compactc circuits pass checkInCircuit"
else
  echo "$r" | grep '^FAIL'; echo "incircuit: FAIL"; exit 1
fi
if r=$(lake env lean --run test/InCircuit.lean BlasterExamples/zkir); then
  echo "incircuit: FAIL, a forgeable circuit passes the check"; exit 1
elif [[ $(grep -c '^FAIL' <<<"$r") != $(ls BlasterExamples/zkir/*.zkir | wc -l) ]]; then
  echo "$r"; echo "incircuit: FAIL, a forgeable circuit passes the check"; exit 1
else
  echo "incircuit: the $(grep -c '^FAIL' <<<"$r") forgeable circuits are refused"
fi
