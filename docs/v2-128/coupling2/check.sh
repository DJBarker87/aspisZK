#!/usr/bin/env bash
# Run in a fresh PIN-5 stage after building the coupling dependencies.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "${PROVER_CACHE:?}")
base=$(realpath "${PIN5_BASE:?}")
backend=$(realpath "${AENEAS_LEAN:?}")
export PATH="${LEAN_BIN_DIR:?}:$PATH"
for p in AspisV2 AspisV2Prover; do
  for root in "$cache" "$base"; do
    cmp "src/$p/Funs.lean" "$root/src/$p/Funs.lean"
  done
done
export LEAN_PATH="$PWD/lib:$base/lib:$cache/lib:${BCHLINK_LIB:?}:$backend/.lake/build/lib/lean"
for pkg in "$backend"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$pkg"
done
[[ ! -L lib && -d lib && -d logs ]]
python3 -B "$here/lift.py" "$cache/src" src
for name in "$@"; do
  [[ "$name" =~ ^[A-Za-z][A-Za-z0-9]*$ ]]
  [[ ! -e "$base/lib/$name.olean" && ! -e "$cache/lib/$name.olean" && ! -L "lib/$name.olean" ]]
  src="src/$name.lean"
  sha=$(sha256sum "$src" | cut -d' ' -f1)
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -o "logs/$name.time" -f "$name\t%x\t%e\t%M\t%W\t$sha" \
    lake env lean -j1 -M7000 -DElab.async=false --root=src -o "lib/$name.olean" "$src" \
    >"logs/$name.log" 2>&1 || { head -90 "logs/$name.log"; exit 1; }
  cat "logs/$name.time"
  if grep -E 'sorryAx|uses .sorry.|: error:|ofReduceBool|trustCompiler' "logs/$name.log"; then exit 1; fi
done
