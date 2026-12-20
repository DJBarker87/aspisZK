#!/usr/bin/env bash
# Compile the seven Aspis V2-PIN-2 funds Lean 4.36.0-rc2 modules sequentially inside
# capped systemd scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`) against
# the pinned `AspisV2Pool` (`19acebaa`), `funds`, `BCHLink`, `Cost2`, `lean436`, and
# `Aeneas` libraries.
#
# Required env:
#   AENEAS_LEAN   path to precompiled Aeneas `backends/lean` directory
#   LEAN_BIN      path to Lean 4.36.0-rc2 executable
#   PIN2_POOL_LIB path to compiled pinned `AspisV2Pool` (`19acebaa`) object directory (`lib/`)
#   FUNDS_LIB     path to compiled `docs/v2-128/funds` object directory (`lib/`)
#   BCHLINK_LIB   path to compiled `docs/v2-128/bchlink` object directory (`lib/`)
#   FWD8_LIB      path to compiled `Geom` / `fwd8` object directory (`lib/`)
#   PORT436_LIB   path to compiled `docs/v2-128/lean436` object directory (`lib/`)
#   XCOST_LIB     path to compiled `Cost` object directory (`lib/`)
#   XCOST2_LIB    path to compiled `Cost2` object directory (`lib/`)
# Usage: bash docs/v2-128/funds2/check_funds2.sh WORK_DIR
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
work=${1:?output work directory}
rm -rf "$work/src/funds2" "$work/lib/funds2" "$work/logs"
mkdir -p "$work/src/funds2" "$work/lib/funds2" "$work/logs"
cp "$here"/*.lean "$work/src/funds2/"

: "${AENEAS_LEAN:?}" "${LEAN_BIN:?}" "${PIN2_POOL_LIB:?}" "${FUNDS_LIB:?}" \
  "${BCHLINK_LIB:?}" "${FWD8_LIB:?}" "${PORT436_LIB:?}" "${XCOST_LIB:?}" "${XCOST2_LIB:?}"
lp="$work/lib:$PIN2_POOL_LIB:$FUNDS_LIB:$BCHLINK_LIB:$FWD8_LIB:$PORT436_LIB:$XCOST_LIB:$XCOST2_LIB:$AENEAS_LEAN/.lake/build/lib/lean"
for pkg in "$AENEAS_LEAN"/.lake/packages/*; do
  lp="$lp:$pkg/.lake/build/lib/lean"
done

cd "$work"
printf 'file\texit\tseconds\tpeak_RSS_KiB\tswaps\tsha256\n' > runs.tsv
: > axioms.txt
for m in \
  RuntimeRows24 \
  MarkerUniqueness24 \
  VaultCustody24 \
  CheckpointProvenance24 \
  SoundnessReduction24 \
  TheoremA5V2Pin2 \
  NonVacuity24
do
  sha=$(sha256sum "src/funds2/$m.lean" | cut -d' ' -f1)
  status=0
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -o "logs/$m.time" -f "funds2/$m.lean\t%x\t%e\t%M\t%W\t$sha" \
    env LEAN_PATH="$lp" "$LEAN_BIN" -j1 -M7000 -DElab.async=false -R src \
    -o "lib/funds2/$m.olean" "src/funds2/$m.lean" \
    >"logs/$m.log" 2>&1 || status=$?
  cat "logs/$m.time" | tee -a runs.tsv
  if ((status)); then
    echo "FAIL funds2/$m.lean (status=$status)"
    cat "logs/$m.log"
    exit "$status"
  fi
  if grep -Eq "sorryAx|uses .sorry.|^.*: error:|warning:|Lean\.ofReduceBool|Lean\.trustCompiler" "logs/$m.log"; then
    echo "FAIL funds2/$m.lean (sorry, warning, native_decide, or error)"
    cat "logs/$m.log"
    exit 1
  fi
  printf '=== %s ===\n' "$m" >> axioms.txt
  cat "logs/$m.log" >> axioms.txt
done
echo "ALL 7 FUNDS2 MODULES PASSED"
