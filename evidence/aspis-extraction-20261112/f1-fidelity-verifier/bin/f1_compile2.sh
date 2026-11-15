#!/bin/bash
# F1 (fidelity run, verifier program): compile the F1 Lean package module by module with the pinned toolchain
# (Lean 4.36.0-rc2) against the Aeneas library build of X3 (W/x3, objects by reference, never written), the way
# fv_emit_native.sh compiles the raw emission, adding `-c` so that each module also gives its C file.
# The emitted Types.lean and Funs.lean are byte copies of W/x7/runs/<label>/verifier/aeneas/raw/AspisX1 (sha256
# checked against the run's raw files before and after); the F1 sources are this lane's package.
# Runs INSIDE an fv_slot.sh scope. A Lake build is not used: it would write objects into the shared library
# tree under W/x3.
# f1_compile2.sh (round 2h rerun): the emission's raw directory is an argument, and F1.ScanTest is built.
# Usage: f1_compile2.sh <build dir> <raw dir .../aeneas/raw/AspisX1> <module>...   (`all` = every module)
# Output: <build>/out (oleans), <build>/c (C files), <build>/compile.tsv (module exit wall peak_kb), logs.
set -u
W=/home/dombarker/project-offloads/future-version-20261111
D=$1; RAW=$2; shift 2
B=$W/x3/aeneas-src/backends/lean
TCD=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2
SRC=$D/src
mkdir -p $D/out $D/c $D/logs
# the emitted modules, byte copies, hashes recorded
mkdir -p $SRC/AspisX1
for f in Types.lean Funs.lean; do
  if [ ! -f $SRC/AspisX1/$f ]; then cp $RAW/$f $SRC/AspisX1/$f; fi
  a=$(sha256sum < $RAW/$f | cut -d' ' -f1); b=$(sha256sum < $SRC/AspisX1/$f | cut -d' ' -f1)
  [ "$a" = "$b" ] || { echo "EMITTED COPY DIFFERS: $f $a $b"; exit 3; }
  echo "emitted $f $a" >> $D/logs/emitted.sha256
done
LP=$D/out:$B/.lake/build/lib/lean
for p in $B/.lake/packages/*; do LP=$LP:$p/.lake/build/lib/lean; done
ALL="F1.Sha256 F1.Ed25519 F1.Env F1.Bytes AspisX1.TypesExternal AspisX1.Types AspisX1.FunsExternal F1.Fixture F1.Print F1.SelfTest AspisX1.Funs F1.Trace F1.ScanTest F1.Main"
[ "$1" = all ] && set -- $ALL
for M in "$@"; do
  P=${M//.//}
  mkdir -p $D/out/$(dirname $P) $D/c/$(dirname $P)
  /usr/bin/time -v -o $D/logs/$M.time env PATH=/usr/bin:/bin LEAN_PATH=$LP timeout 3600 $TCD/bin/lean -j1 -M7000 \
    -DElab.async=false -DmaxErrors=100000 -R $SRC -o $D/out/$P.olean -i $D/out/$P.ilean -c $D/c/$P.c $SRC/$P.lean \
    > $D/logs/$M.log 2>&1
  rc=$?
  printf '%s\t%s\terrors %s\tpeak_kb %s\twall %s\n' $M $rc "$(grep -c ': error' $D/logs/$M.log)" \
    "$(grep 'Maximum resident' $D/logs/$M.time | awk '{print $NF}')" "$(grep 'Elapsed' $D/logs/$M.time | awk '{print $NF}')" >> $D/compile.tsv
  [ $rc = 0 ] || { echo "module $M failed rc $rc"; head -50 $D/logs/$M.log; exit $rc; }
done
for f in Types.lean Funs.lean; do
  a=$(sha256sum < $RAW/$f | cut -d' ' -f1); b=$(sha256sum < $SRC/AspisX1/$f | cut -d' ' -f1)
  [ "$a" = "$b" ] || { echo "EMITTED COPY CHANGED DURING BUILD: $f"; exit 3; }
done
echo done
