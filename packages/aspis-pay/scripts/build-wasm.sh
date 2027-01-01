#!/usr/bin/env bash
# Reproducible WebAssembly build wrapper for packages/aspis-pay.
# Delegates to the single canonical recipe build/programs/build-v2-wasm.sh used by both
# packages/aspis-pay and proofs/v2/publicdemo.
#
#   W=/path/to/work bash scripts/build-wasm.sh [devnet|edgenet] [--verify-reproducible]
set -euo pipefail
VARIANT=${1:-devnet}
shift || true
W=${W:?set W to the build directory containing src/}
SRC="$W/src"
OUT="$W/pkg-$VARIANT"
exec bash "$SRC/build/programs/build-v2-wasm.sh" \
  --src "$SRC" \
  --work "$W/wasm-work-$VARIANT" \
  --out "$OUT" \
  --variant "$VARIANT" \
  ${WASM_BINDGEN:+--wasm-bindgen "$WASM_BINDGEN"} \
  "$@"
