#!/usr/bin/env bash
# Run from a fresh Lake workspace with sources in src/unlink and cached imports on LEAN_PATH.
set -euo pipefail
export LEAN_PATH="$PWD/lib:${LEAN_PATH:?set the PIN-3 model and FGRED search path}"
mkdir -p lib/unlink logs
for module in "$@"; do
  target=unlink/$module
  log=logs/$module.log
  hash=$(sha256sum src/"$target".lean | cut -c1-64)
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f "STATS\t$target\t%x\t%e\t%M\t%W\t$hash" \
    lake env lean -j1 -M7000 -DElab.async=false -R src -o "lib/$target.olean" \
    "src/$target.lean" >"$log" 2>&1 || { head -60 "$log"; exit 1; }
  cat "$log"
  grep -q 'depends on axioms\|does not depend on any axioms' "$log"
  if grep -Eq 'sorryAx|warning:|error:' "$log"; then exit 1; fi
done
