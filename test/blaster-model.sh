#!/usr/bin/env bash
# Differential test of DampBlaster's model against Damp's executor specification
# (test/BlasterModel.lean). Usage: test/blaster-model.sh [calls per circuit and level]
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/blaster/limits.sh
acquire_check_lock
limited lake build DampBlaster Examples >/dev/null
limited lake env lean --run test/BlasterModel.lean "$@"
