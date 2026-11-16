#!/bin/bash
# Status: target not yet established. Tool record, nothing proved.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=${1:-$W/x19/dump}
B=$W/x3/aeneas-src/backends/lean
TCD=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2
for P in verifier pool; do
 NS=AspisX1; [ "$P" = verifier ] || NS=AspisX2
 R=$W/x7/runs/d634ff96a62/$P
 for M in TypesExternal Types FunsExternal Funs; do
  RAW=$R/aeneas/raw/$NS/$M.lean
  case "$M" in *External) RAW=$R/aeneas/raw/$NS/${M}_Template.lean;; esac
  cmp "$RAW" "$R/native/src/$NS/$M.lean"
  sha256sum "$RAW" "$R/native/src/$NS/$M.lean" "$R/native/out/$NS/$M.olean" >> "$D/input-cache.sha256"
 done
 LP=$W/x7/runs/d634ff96a62/$P/native/out:$B/.lake/build/lib/lean
 for p in "$B"/.lake/packages/*; do LP=$LP:$p/.lake/build/lib/lean; done
 env PATH=/usr/bin:/bin LEAN_PATH="$LP" "$TCD/bin/lean" -j1 -M7000 -DElab.async=false -DmaxErrors=100000 "$D/$P.lean" > "$D/$P.log" 2>&1
done
sha256sum -c "$D/input-cache.sha256" > "$D/cache-check.txt"
