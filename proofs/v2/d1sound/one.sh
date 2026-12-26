#!/bin/bash
set -euo pipefail
target=$1
test ! -L "lib/$target.olean"
mkdir -p "lib/$(dirname "$target")" logs
name=${target//\//.}
sha=$(sha256sum "src/$target.lean" | cut -c1-64)
log=logs/$name.log
systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  /usr/bin/time -f "STATS\t$name\t%x\t%e\t%M\t%W\t$sha" \
  lake env lean -j1 -M7000 -DElab.async=false -R src -o "lib/$target.olean" \
  "src/$target.lean" >"$log" 2>&1 || { head -50 "$log"; exit 1; }
grep '^STATS' "$log"
if grep -Eq 'sorryAx|error:' "$log"; then exit 1; fi
