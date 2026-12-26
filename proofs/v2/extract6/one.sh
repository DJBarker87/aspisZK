#!/bin/bash
# Run from the fresh Lake workspace with only verified PIN-5 dependencies on LEAN_PATH.
set -euo pipefail
m="${1:?expected a module name}"
rel="${m//./\/}"
src="$rel.lean"
case "$m" in
  extract6.*) out="lib/$rel.olean" ;;
  extract5.Campaign|extract5.Checks|b3replay.Joint3Wired) out="compat/$rel.olean" ;;
  *) exit 2 ;;
esac
mkdir -p "$(dirname "$out")" logs
test ! -L lib && test ! -L compat && test ! -L "$(dirname "$out")" || exit 1
test ! -e "$out" && test ! -L "$out" || exit 1
export LEAN_PATH="$PWD/lib:${LEAN_PATH:?set the PIN-5 dependency path}"
sha=$(sha256sum "$src" | cut -c1-64)
/usr/bin/time -f "STATS\t$m\t%x\t%e\t%M\t%W\t$sha" -o "logs/$m.time" \
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    lake env lean -j1 -M7000 -DElab.async=false -o "$out" "$src" > "logs/$m.log" 2>&1
cat "logs/$m.time"
if grep -Eq "sorryAx|error:|warning:" "logs/$m.log"; then exit 1; fi
