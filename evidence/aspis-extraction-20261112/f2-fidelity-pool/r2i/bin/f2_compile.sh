#!/bin/bash
# F2 (tool record, not a proof): compile the fidelity package with the translator's own Lean library (X3's build
# under W/x3, Lean 4.36.0-rc2, read only, by reference). Runs INSIDE one fv_slot.sh scope.
# The two emitted modules are BYTE COPIES of the raw emission (Types.lean, Funs.lean; hashes checked and
# recorded); the two external modules and the F2 modules are this package's own files.
# Usage: f2_compile.sh <pkg source dir> <raw emission dir .../raw/AspisX2> <out dir> [first module]
# Output: <out>/src (the compiled tree), <out>/olean (oleans), <out>/c (C files), <out>/<Module>.log/.time,
#         <out>/exit.txt one line per module, <out>/inputs.sha256.
set -u
W=/home/dombarker/project-offloads/future-version-20261111
PKG=$1; RAW=$2; D=$3; FIRST=${4:-}
B=$W/x3/aeneas-src/backends/lean
TCD=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2
mkdir -p $D/src/AspisX2 $D/src/F2 $D/olean $D/c
cp $RAW/Types.lean $RAW/Funs.lean $D/src/AspisX2/
cp $PKG/AspisX2/TypesExternal.lean $PKG/AspisX2/FunsExternal.lean $D/src/AspisX2/
cp $PKG/F2/*.lean $D/src/F2/
cp $PKG/F2Main.lean $D/src/
sha256sum $RAW/*.lean $D/src/AspisX2/*.lean $D/src/F2/*.lean $D/src/F2Main.lean > $D/inputs.sha256
for f in Types Funs; do
  a=$(sha256sum $RAW/$f.lean | cut -d' ' -f1); b=$(sha256sum $D/src/AspisX2/$f.lean | cut -d' ' -f1)
  [ "$a" = "$b" ] || { echo "EDITED: $f" >> $D/exit.txt; exit 3; }
done
LP=$D/olean:$B/.lake/build/lib/lean
for p in $B/.lake/packages/*; do LP=$LP:$p/.lake/build/lib/lean; done
$TCD/bin/lean --version > $D/lean-version.txt 2>&1
started=0; [ -z "$FIRST" ] && started=1
for M in F2/Base AspisX2/TypesExternal AspisX2/Types F2/Runtime AspisX2/FunsExternal AspisX2/Funs F2Main; do
  [ "$M" = "$FIRST" ] && started=1
  [ $started = 1 ] || continue
  n=$(echo $M | tr / .)
  mkdir -p $(dirname $D/olean/$M) $(dirname $D/c/$M)
  /usr/bin/time -v -o $D/$n.time env PATH=/usr/bin:/bin LEAN_PATH=$LP timeout 3000 $TCD/bin/lean -j1 -M7000 \
    -DElab.async=false -DmaxErrors=200 -R $D/src -o $D/olean/$M.olean -i $D/olean/$M.ilean -c $D/c/$M.c \
    $D/src/$M.lean > $D/$n.log 2>&1
  rc=$?
  echo "$M $rc errors $(grep -c ': error' $D/$n.log) peak_kb $(grep 'Maximum resident' $D/$n.time | awk '{print $NF}') wall $(grep 'Elapsed' $D/$n.time | awk '{print $NF}') c_bytes $(stat -c %s $D/c/$M.c 2>/dev/null)" >> $D/exit.txt
  [ $rc = 0 ] || exit $rc
done
exit 0
