#!/usr/bin/env bash
# Step 4: focused single-module Lean compiles in a fresh object directory (lean/lib), capped.
# LEAN_PATH: own lib, then the PIN-6/7/9-identical pin5_base objects (P6.Parameters,
# funds.BoundedCollision and their deps only; no module that imports AspisV2Pool), then Aeneas.
# usage: lean.sh stage | lean.sh MODULE...
set -uo pipefail
W=$(cd "$(dirname "$0")" && pwd); source "$W/common.sh"
L=$W/lean; mkdir -p "$L/src" "$L/lib" "$L/logs"
J=$W/../pin7.1UutDGxL/joint/src/AspisV2Pool
BASE=$W/../maincand/lean/pin5_base/lib
lp=$L/lib:$BASE:$AENEAS_LEAN/.lake/build/lib/lean
for d in "$AENEAS_LEAN"/.lake/packages/*; do lp=$lp:$d/.lake/build/lib/lean; done
if [ "${1:-}" = stage ]; then
  mkdir -p "$L/src/AspisV2Pool" "$L/src/SolmathFields" "$L/src/poolswap"
  cp "$J/TypesExternal.lean" "$J/FunsExternal.lean" "$L/src/AspisV2Pool/"
  cp "$W/emit-swap/raw/AspisV2Pool/Types.lean" "$W/emit-swap/raw/AspisV2Pool/Funs.lean" "$L/src/AspisV2Pool/"
  cp "$W/solmath-fields/proofs/lean/SolmathFields/"*.lean "$L/src/SolmathFields/"
  cp "$W/solmath-fields/proofs/lean/Poseidon.lean" "$L/src/"
  cp "$W"/kit/*.lean "$L/src/poolswap/"
  (cd "$L/src" && sha256sum AspisV2Pool/*.lean SolmathFields/*.lean Poseidon.lean poolswap/*.lean) | tee "$L/src.sha256"
  exit 0
fi
for m in "$@"; do
  f=${m//.//}
  mkdir -p "$(dirname "$L/lib/$f")"
  (cd "$L" && LEAN_PATH=$lp scope lean_${m//\//_} "$(dirname "$LEAN_BIN")/lean" -j1 -M7000 -DElab.async=false \
     -R src -o "lib/$f.olean" "src/$f.lean") || { grep -m20 "error" "$W/logs/lean_${m//\//_}.log"; exit 1; }
  grep -E "depends on axioms|sorry" "$W/logs/lean_${m//\//_}.log"
done
