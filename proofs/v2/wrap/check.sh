#!/usr/bin/env bash
# Single-file Lean 4.36.0-rc2 check for wired AspisV2Wrap and WrapRefine against read-only V2-PIN-5 base.
#
# Required environment variables:
#   WORK_DIR     Fresh empty output directory
#   PIN5_BASE    Read-only V2-PIN-5 workspace holding src/ and lib/ (AspisV2 323ccaad, AspisV2Prover 6dd16b61)
#   BCHLINK_LIB  Read-only BCHLink lib/ directory
#   AENEAS_LEAN  Native Aeneas backends/lean tree with compiled objects
#   LEAN_BIN     Lean 4.36.0-rc2 executable
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)

: "${WORK_DIR:?set WORK_DIR to a fresh directory}"
: "${PIN5_BASE:?set PIN5_BASE}"
: "${BCHLINK_LIB:?set BCHLINK_LIB}"
: "${AENEAS_LEAN:?set AENEAS_LEAN}"
: "${LEAN_BIN:?set LEAN_BIN}"

# Verify pinned V2-PIN-5 translations read-only before trusting PIN5_BASE/lib.
printf '%s  %s\n' \
  "6449e344f37fa40dd838a59e187f14f8378429d3a1eeeb17e64a2ec362a7eaa4" "$PIN5_BASE/src/AspisV2/Funs.lean" \
  "16506334836f688a1e3bd99a3ca924f08222833447f536cc5aeefe4c4549b267" "$PIN5_BASE/src/AspisV2Prover/Funs.lean" \
  | sha256sum -c - >/dev/null

mkdir -p "$WORK_DIR/src/AspisV2Wrap" "$WORK_DIR/lib/AspisV2Wrap" "$WORK_DIR/logs"
cp "$here/raw/AspisV2Wrap/Types.lean" "$WORK_DIR/src/AspisV2Wrap/Types.lean"
cp "$here/raw/AspisV2Wrap/Funs.lean" "$WORK_DIR/src/AspisV2Wrap/Funs.lean"
cp "$here/AspisV2Wrap/TypesExternal.lean" "$WORK_DIR/src/AspisV2Wrap/TypesExternal.lean"
cp "$here/AspisV2Wrap/FunsExternal.lean" "$WORK_DIR/src/AspisV2Wrap/FunsExternal.lean"
cp "$here/WrapRefine.lean" "$WORK_DIR/src/WrapRefine.lean"

lp="$WORK_DIR/lib:$PIN5_BASE/lib:$BCHLINK_LIB:$AENEAS_LEAN/.lake/build/lib/lean"
for p in "$AENEAS_LEAN"/.lake/packages/*/.lake/build/lib/lean; do
  [[ -d $p ]] && lp="$lp:$p"
done

"$LEAN_BIN" --version | grep -F 'version 4.36.0-rc2,'
for m in AspisV2Wrap/TypesExternal AspisV2Wrap/Types AspisV2Wrap/FunsExternal AspisV2Wrap/Funs WrapRefine; do
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f "$m\t%x\t%e\t%M\t%W" -o "$WORK_DIR/logs/$(basename "$m").time" \
    env LEAN_PATH="$lp" "$LEAN_BIN" -j1 -M7000 -DElab.async=false -DmaxErrors=100 \
      -R "$WORK_DIR/src" -o "$WORK_DIR/lib/$m.olean" "$WORK_DIR/src/$m.lean" \
    >"$WORK_DIR/logs/$(basename "$m").log" 2>&1 || { tail -n 40 "$WORK_DIR/logs/$(basename "$m").log"; exit 1; }
  cat "$WORK_DIR/logs/$(basename "$m").time"
  if grep -E 'sorryAx|uses .sorry.|: error:' "$WORK_DIR/logs/$(basename "$m").log"; then
    exit 1
  fi
done
echo "=== AspisV2Wrap + WrapRefine OK ==="
