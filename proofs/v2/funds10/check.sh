#!/usr/bin/env bash
set -euo pipefail
: "${AENEAS_LEAN:?}"
mkdir -p lib logs
export LEAN_PATH="$PWD/lib:$AENEAS_LEAN/.lake/build/lib/lean"
for pkg in "$AENEAS_LEAN"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
done
for mod in "$@"; do
  rel=${mod//.//}
  src="src/$rel.lean"
  mkdir -p "$(dirname "lib/$rel.olean")"
  sha=$(sha256sum "$src" | cut -c1-64)
  echo "Checking $mod"
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f "$mod\t%x\t%e\t%M\t%W\t$sha" -o "logs/$mod.time" \
    lake env lean -j1 -M7000 -DElab.async=false -R src -o "lib/$rel.olean" "$src" \
    >"logs/$mod.log" 2>&1 || { head -60 "logs/$mod.log"; exit 1; }
  cat "logs/$mod.time"
  if grep -E 'sorryAx|error:|warning:' "logs/$mod.log"; then exit 1; fi
done
