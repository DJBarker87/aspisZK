#!/bin/bash
# Status: target not yet established. Tool record, nothing proved.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=${1:-$W/x19/rule2}
B=$W/x3/aeneas-src/backends/lean
TCD=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2
LP=$D/out:$B/.lake/build/lib/lean
for p in "$B"/.lake/packages/*; do LP=$LP:$p/.lake/build/lib/lean; done
for M in AspisX1Probe AspisX2Probe JointProbe AspisX1/TypesExternal AspisX1/Types AspisX1/FunsExternal AspisX1/Funs AspisX2/TypesExternal AspisX2/Types AspisX2/FunsExternal AspisX2/Funs; do
  /usr/bin/time -v -o "$D/${M//\//-}.time" env PATH=/usr/bin:/bin LEAN_PATH="$LP" timeout 2400 "$TCD/bin/lean" -j1 -M7000 -DElab.async=false -DmaxErrors=100000 -R "$D/src" -o "$D/out/$M.olean" "$D/src/$M.lean" > "$D/${M//\//-}.log" 2>&1 && rc=0 || rc=$?
  echo "$M $rc" >> "$D/exits.tsv"
  if [ "$rc" != 0 ]; then exit "$rc"; fi
done
