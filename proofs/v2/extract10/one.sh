#!/bin/bash
# Run with a private lib directory and verified PIN-5 dependencies.
set -euo pipefail
m="${1:?expected module}"
[[ "$m" =~ ^extract10\.[A-Za-z0-9]+$ ]] || exit 2
rel="${m//./\/}"
src="$rel.lean"
out="lib/$rel.olean"
[[ ! -L lib && ! -L lib/extract10 ]] || exit 1
mkdir -p lib/extract10 logs
[[ ! -L lib && ! -L lib/extract10 && ! -e "$out" && ! -L "$out" ]] || exit 1
export LEAN_PATH="$PWD/lib:${LEAN_PATH:?set PIN-5 dependencies}"
sha=$(sha256sum "$src" | cut -c1-64)
/usr/bin/time -f "STATS\t$m\t%x\t%e\t%M\t%W\t$sha" -o "logs/$m.time" \
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    lake env lean -j1 -M7000 -DElab.async=false -o "$out" "$src" > "logs/$m.log" 2>&1
cat "logs/$m.time"
if grep -Eq "sorryAx|error:|warning:" "logs/$m.log"; then exit 1; fi
