#!/usr/bin/env bash
# Run from the private build directory with the cached dependency roots from pass four.
set -euo pipefail
: "${AENEAS_LEAN:?Set AENEAS_LEAN}" "${LEAN_BIN:?Set LEAN_BIN}" "${FUNDS_DEPS:?Set FUNDS_DEPS to the pass-four cache search path}"
W=$PWD
mkdir -p lib logs
LP="${W}/lib:${FUNDS_DEPS}:${AENEAS_LEAN}/.lake/build/lib/lean"
for pkg in "${AENEAS_LEAN}"/.lake/packages/*; do
  LP="${LP}:${pkg}/.lake/build/lib/lean"
done
for mod in "$@"; do
  file=${mod//.//}
  mkdir -p "lib/${file%/*}"
  src="src/$file.lean"
  sha=$(sha256sum "$src" | cut -d' ' -f1)
  echo "Checking $mod"
  systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    env LEAN_PATH="$LP" /usr/bin/time -f "STATS\t$mod\t%x\t%e\t%M\t%W\t$sha" \
    "$LEAN_BIN" -j1 -M7000 -DElab.async=false -R src -o "lib/$file.olean" "$src" \
    >"logs/$mod.log" 2>&1 || { head -80 "logs/$mod.log"; exit 1; }
  tail -1 "logs/$mod.log"
  if grep -E 'sorryAx|warning:|error:' "logs/$mod.log"; then exit 1; fi
done
