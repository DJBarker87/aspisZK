#!/usr/bin/env bash
# Run in a fresh Lake workspace with the PIN-3, FGRED and UNLINK imports cached.
set -euo pipefail
export LEAN_PATH="$PWD/lib:${LEAN_PATH:?set the pinned dependency search path}"
mkdir -p lib/redirect3 final/model4 logs
cd src
sha256sum -c redirect3/sources.sha256
cd ..
while read -r hash source; do
  target=${source%.lean}
  output=lib/$target.olean
  # Keep the terminal output outside the search path to avoid shadowing MODEL4.
  if [[ $target == model4/* ]]; then output=final/$target.olean; fi
  log=logs/${target##*/}.log
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f "STATS\t$target\t%x\t%e\t%M\t%W\t$hash" \
    lake env lean -j1 -M7000 -DElab.async=false -R src -o "$output" \
    "src/$source" >"$log" 2>&1 || { head -60 "$log"; exit 1; }
  grep '^STATS' "$log"
  grep -q 'depends on axioms\|does not depend on any axioms' "$log"
  if grep -Eq 'sorryAx|warning:|error:' "$log"; then exit 1; fi
done <src/redirect3/sources.sha256
