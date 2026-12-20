#!/usr/bin/env bash
# Compile the six Aspis V2 funds Lean 4.36.0-rc2 modules sequentially inside capped
# systemd scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`) against the
# precompiled `lean436` and `Aeneas` libraries.
#
# Required env:
#   AENEAS_LEAN  path to precompiled Aeneas `backends/lean` directory
#   LEAN_BIN     path to Lean 4.36.0-rc2 executable
#   PORT436_LIB  path to compiled `docs/v2-128/lean436` object directory (`lib/`)
# Usage: bash docs/v2-128/funds/check_funds.sh WORK_DIR
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
work=${1:?output work directory}
mkdir -p "$work/src/funds" "$work/lib/funds" "$work/logs"
cp "$here"/*.lean "$work/src/funds/"

: "${AENEAS_LEAN:?}" "${LEAN_BIN:?}" "${PORT436_LIB:?}"
lp="$work/lib:$PORT436_LIB:$AENEAS_LEAN/.lake/build/lib/lean"
for pkg in "$AENEAS_LEAN"/.lake/packages/*; do
  lp="$lp:$pkg/.lake/build/lib/lean"
done

cd "$work"
: > runs.tsv
: > axioms.txt
for m in DoubleSpend BoundedCollision MerkleForest24 UtxoConservation24 TheoremA5V2 NonVacuityV2; do
  sha=$(sha256sum "src/funds/$m.lean" | cut -d' ' -f1)
  status=0
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -o "logs/$m.time" -f "funds/$m.lean\t%x\t%e\t%M\t%W\t$sha" \
    env LEAN_PATH="$lp" "$LEAN_BIN" -j1 -M7000 -DElab.async=false -R src \
    -o "lib/funds/$m.olean" "src/funds/$m.lean" \
    >"logs/$m.log" 2>&1 || status=$?
  cat "logs/$m.time" | tee -a runs.tsv
  if ((status)); then
    echo "FAIL funds/$m.lean (status=$status)"
    cat "logs/$m.log"
    exit "$status"
  fi
  if grep -Eq "sorryAx|uses .sorry.|^.*: error:" "logs/$m.log"; then
    echo "FAIL funds/$m.lean (sorry or error)"
    cat "logs/$m.log"
    exit 1
  fi
  printf '=== %s ===\n' "$m" >> axioms.txt
  cat "logs/$m.log" >> axioms.txt
done
echo "ALL 6 FUNDS MODULES PASSED"
