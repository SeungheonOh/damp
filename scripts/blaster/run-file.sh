#!/usr/bin/env bash
# Check one Lean file with Blaster under resource limits and summarize diagnostics.
# Usage: [TIMEOUT=secs] scripts/blaster/run-file.sh FILE [extra lean args]
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/blaster/limits.sh
f="$1"; shift
if [ -n "${TIMEOUT:-}" ]; then
  tmp="$(mktemp --suffix=.lean)"
  CHECK_TMP="$tmp"
  sed -E "s/(by|<;>) blaster$/\1 blaster (timeout: $TIMEOUT)/; s/^  blaster$/  blaster (timeout: $TIMEOUT)/; s/^#blaster /#blaster (timeout: $TIMEOUT) /" "$f" > "$tmp"
  f="$tmp"
fi
acquire_check_lock
limited lake env lean --json "$@" "$f" |
  python3 -I scripts/blaster/lean_messages.py
