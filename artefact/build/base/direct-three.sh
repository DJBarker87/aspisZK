#!/bin/bash
# The Aeneas library objects in the form the existing environments use: the lake-built objects, with three
# modules compiled directly. usage: direct-three.sh <BASE_ROOT> <new output directory>   (run inside a capped scope)
# Lean resolves a module prefix in the first search-path entry that has it, so the output is a COMPLETE Aeneas
# object directory: a copy of BASE_ROOT/.lake/build/lib/lean in which Aeneas/Data/Discriminant, Aeneas/Data and
# Aeneas are recompiled, in that order, with the Lean binary directly and the recorded options. A project build
# puts this directory on its search path in place of BASE_ROOT/.lake/build/lib/lean.
set -euo pipefail
B="$(cd "$1" && pwd)"; O="$2"; [ ! -e "$O" ] || { echo "output directory must not exist"; exit 2; }
cp -a "$B/.lake/build/lib/lean" "$O"; O="$(cd "$O" && pwd)"
LEAN="${TOOLCHAIN_ROOT:?set TOOLCHAIN_ROOT to the directory holding bin/lean of the pinned release}/bin/lean"; [ -x "$LEAN" ]
PK=""; for p in "$B"/.lake/packages/*/.lake/build/lib/lean; do PK="$PK:$p"; done
cd "$B"
for m in Aeneas/Data/Discriminant Aeneas/Data Aeneas; do
  rm -f "$O/$m".olean "$O/$m".olean.* "$O/$m".ilean "$O/$m".ir "$O/$m".ir.*
  LEAN_PATH="$O$PK" "$LEAN" -j1 -M7000 -DElab.async=false -DmaxErrors=100000 -R "$B" -o "$O/$m.olean" "$m.lean"
done
( cd "$O" && find . -type f -name '*.olean' | LC_ALL=C sort | xargs sha256sum ) > "$O/../AENEAS-DIRECT-OBJECTS.sha256"
( cd "$O" && sha256sum Aeneas/Data/Discriminant.olean Aeneas/Data.olean Aeneas.olean )
grep -q '^61dd8f7799526554efca0b5cbce04f343da6a2a7be34241ff6fb64fe3cce35bb  \./Aeneas/Data/Discriminant.olean$' "$O/../AENEAS-DIRECT-OBJECTS.sha256"
grep -q '^5a3c4a7d5c39[0-9a-f]*  \./Aeneas/Data.olean$' "$O/../AENEAS-DIRECT-OBJECTS.sha256"
grep -q '^f53aed24b6dc[0-9a-f]*  \./Aeneas.olean$' "$O/../AENEAS-DIRECT-OBJECTS.sha256"
echo "direct-three-exit=0"
