#!/bin/bash
# Status: target not yet established. Tool record, nothing proved.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$1
B=$W/x3/aeneas-src/backends/lean
TCD=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2
mkdir -p "$D/out/AspisShared" "$D/out/AspisX1" "$D/out/AspisX2" "$D/native"
LP=$D/out:$B/.lake/build/lib/lean
for p in "$B"/.lake/packages/*; do LP=$LP:$p/.lake/build/lib/lean; done
"$TCD/bin/lean" --version > "$D/native/lean-version.txt"
printf '%s\n' "$LP" > "$D/native/LEAN_PATH.txt"
for M in AspisShared/TypesExternal AspisShared/FunsExternal AspisX1/TypesExternal AspisX1/Types AspisX1/FunsExternal AspisX1/Funs AspisX2/TypesExternal AspisX2/Types AspisX2/FunsExternal AspisX2/Funs; do
 /usr/bin/time -v -o "$D/native/${M//\//-}.time" env PATH=/usr/bin:/bin LEAN_PATH="$LP" timeout 2400 "$TCD/bin/lean" -j1 -M7000 -DElab.async=false -DmaxErrors=100000 -R "$D/src" -o "$D/out/$M.olean" "$D/src/$M.lean" > "$D/native/${M//\//-}.log" 2>&1 && rc=0 || rc=$?
 echo "$M $rc" >> "$D/native/exits.tsv"
 [ "$rc" = 0 ] || exit "$rc"
done
for M in NativePlant JointSmoke; do
 /usr/bin/time -v -o "$D/native/$M.time" env PATH=/usr/bin:/bin LEAN_PATH="$LP" timeout 2400 "$TCD/bin/lean" -j1 -M7000 -DElab.async=false -DmaxErrors=100000 -R "$D/src" "$D/src/$M.lean" > "$D/native/$M.log" 2>&1 && rc=0 || rc=$?
 echo "$M $rc" >> "$D/native/exits.tsv"
 if [ "$M" = NativePlant ]; then
  [ "$rc" = 1 ] && grep -q X19_planted_missing_constant "$D/native/$M.log" || exit 1
 else
  [ "$rc" = 0 ] || exit "$rc"
 fi
done
python3 "$(dirname "$0")/axioms_gate.py" "$D"
