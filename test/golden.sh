#!/usr/bin/env bash
# Regression test that needs nothing from Midnight: the ZKIR and contract.json emitted for every
# example, at every optimization level, must equal the checked-in copies: the default level under
# test/golden/, the other six flag sets under test/golden-levels/<level>/. A file that is emitted
# but has no reference, or a reference that is no longer emitted, is a failure too.
#   ./test/golden.sh            compare
#   ./test/golden.sh --update   accept the current output as the new reference
set -euo pipefail
cd "$(dirname "$0")/.."

# level directory name, then the flags passed to damp-examples
levels=(
  "default|"
  "no-opt|--no-opt"
  "O2|--O2"
  "O3|--O3"
  "ledger-opt|--ledger-opt"
  "O2-ledger-opt|--O2 --ledger-opt"
  "O3-ledger-opt|--O3 --ledger-opt"
)
refdir() { if [[ $1 == default ]]; then echo test/golden; else echo "test/golden-levels/$1"; fi; }

lake build damp-examples >/dev/null
out=build/golden
rm -rf "$out"; mkdir -p "$out"

# The emitted files of one level, as paths relative to the reference layout
# (<contract>/contract.json, <contract>/<circuit>.zkir).
emitted() {
  (cd "$1" && find . -mindepth 2 -type f \( -name contract.json -o -path '*/zkir/*' \) \
    | sed 's|^\./||; s|/zkir/|/|' | sort)
}

fail=0
for entry in "${levels[@]}"; do
  lvl=${entry%%|*}; flags=${entry#*|}
  got="$out/$lvl"; mkdir -p "$got"
  # shellcheck disable=SC2086
  .lake/build/bin/damp-examples $flags "$got" >/dev/null
  ref=$(refdir "$lvl")
  if [[ "${1:-}" == "--update" ]]; then
    rm -rf "$ref"; mkdir -p "$ref"
    while read -r f; do
      name=${f%%/*}; file=${f#*/}
      src="$got/$name/zkir/$file"; [[ $file == contract.json ]] && src="$got/$name/$file"
      mkdir -p "$ref/$name"; cp "$src" "$ref/$name/$file"
    done < <(emitted "$got")
    echo "updated $ref"
    continue
  fi
  while read -r f; do
    name=${f%%/*}; file=${f#*/}
    g="$got/$name/zkir/$file"; [[ $file == contract.json ]] && g="$got/$name/$file"
    if [[ ! -f "$ref/$f" ]]; then
      echo "FAIL  $lvl $f   (emitted, no reference)"; fail=1
    elif cmp -s "$ref/$f" "$g"; then
      echo "ok    $lvl $f"
    else
      echo "FAIL  $lvl $f   (diff $ref/$f $g)"; fail=1
    fi
  done < <(emitted "$got")
  while read -r f; do
    name=${f%%/*}; file=${f#*/}
    g="$got/$name/zkir/$file"; [[ $file == contract.json ]] && g="$got/$name/$file"
    [[ -f "$g" ]] || { echo "FAIL  $lvl $f   (reference, not emitted)"; fail=1; }
  done < <(cd "$ref" && find . -type f | sed 's|^\./||' | sort)
done
if [[ $fail == 0 ]]; then echo "golden: all levels match"; else echo "golden: FAIL"; fi
exit $fail
