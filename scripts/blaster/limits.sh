# Resource limits for proof checks (sourced by the other scripts).

CHECK_MEM="${CHECK_MEM:-8G}"
CHECK_CPU="${CHECK_CPU:-400%}"
CHECK_RUNTIME="${CHECK_RUNTIME:-3600}"

CHECK_UNIT=""
CHECK_TMP=""
_check_cleanup() {
  [ -n "$CHECK_UNIT" ] && systemctl --user stop "$CHECK_UNIT" 2>/dev/null || true
  [ -n "$CHECK_TMP" ] && rm -f "$CHECK_TMP"
  return 0
}
trap _check_cleanup EXIT
trap '_check_cleanup; exit 130' INT TERM

limited() {
  if command -v systemd-run >/dev/null 2>&1 && systemd-run --user --scope -q true 2>/dev/null; then
    CHECK_UNIT="damp-blaster-check-$$-$RANDOM"
    local envs=()
    for v in PATH HOME LEAN_PATH ELAN_HOME ELAN_TOOLCHAIN; do
      [ -n "${!v:-}" ] && envs+=(-E "$v=${!v}")
    done
    systemd-run --user --wait --pipe --quiet --same-dir --unit="$CHECK_UNIT" \
      -p MemoryMax="$CHECK_MEM" -p MemorySwapMax=0 -p CPUQuota="$CHECK_CPU" \
      -p RuntimeMaxSec="$CHECK_RUNTIME" --nice=10 \
      "${envs[@]}" "$@"
  else
    ( ulimit -v $((8 * 1024 * 1024)); exec timeout "$CHECK_RUNTIME" nice -n 10 "$@" )
  fi
}

acquire_check_lock() {
  local lock="${XDG_RUNTIME_DIR:-/tmp}/damp-blaster-check.lock"
  exec 9>"$lock"
  if ! flock -n 9; then
    echo "another check is running; waiting for it to finish..." >&2
    flock 9
  fi
}
