#!/usr/bin/env bash
# Build DampBlaster + Blaster:shared and check every live BlasterExamples file.
# Each file must give exactly the documented number of `✅ Valid` and
# `✅ Expected Falsified` results, with no error, warning (other than
# Blaster's own "declaration uses 'blasterProven'", which run-file.sh drops),
# `❌` or `⚠️`, and Lean must exit successfully on it. A file whose checks
# disappear (elaboration error, a theorem deleted, zero checks) fails.
set -uo pipefail
cd "$(dirname "$0")/.."
source scripts/blaster/limits.sh
export TIMEOUT="${TIMEOUT:-120}"

# file  expected-Valid  expected-Falsified
expected=(
  "BlasterExamples/Increment.lean 5 0"
  "BlasterExamples/Counter.lean 7 1"
  "BlasterExamples/Vault.lean 7 0"
  "BlasterExamples/Bank.lean 5 3"
  "BlasterExamples/BankBuggy.lean 1 1"
  "BlasterExamples/Privacy.lean 6 2"
  "BlasterExamples/Guarded.lean 20 3"
)

if [ $# -gt 0 ]; then
  sel=()
  for f in "$@"; do
    for e in "${expected[@]}"; do
      [ "${e%% *}" = "$f" ] && sel+=("$e")
    done
  done
  expected=("${sel[@]}")
fi

echo "building Damp, Examples, DampBlaster and Blaster:shared..."
acquire_check_lock
limited lake build Damp Examples DampBlaster Blaster:shared >/dev/null ||
  { echo "dependency build failed"; exit 1; }
flock -u 9

mkdir -p .lake/check-logs
failed=0
for e in "${expected[@]}"; do
  read -r f wantValid wantFals <<<"$e"
  log=".lake/check-logs/$(echo "$f" | tr '/' '_').log"
  start=$(date +%s)
  scripts/blaster/run-file.sh "$f" > "$log" 2>&1
  status=$?
  secs=$(( $(date +%s) - start ))
  valid=$(grep -c "✅ Valid" "$log" || true)
  fals=$(grep -c "✅ Expected Falsified" "$log" || true)
  bad=$(grep -cE $'\terror\t|\twarning\t|⚠️|❌' "$log" || true)
  if [ $status -ne 0 ] || [ "$bad" -ne 0 ] || [ "$valid" -ne "$wantValid" ] || [ "$fals" -ne "$wantFals" ]; then
    failed=1; mark="FAIL"
  else
    mark="ok"
  fi
  printf '%-4s %-36s %2d/%-2d valid %d/%d falsified %2d bad %5ds\n' \
    "$mark" "$f" "$valid" "$wantValid" "$fals" "$wantFals" "$bad" "$secs"
  if [ "$mark" = "FAIL" ]; then
    cat "$log"
  fi
done
exit $failed
