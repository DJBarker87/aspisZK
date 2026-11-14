#!/bin/bash
# Y1: run y1_meta.lean (elaborated-term companion of gate ix) under Lean 4.36.0-rc2 against X3's build of the pinned
# Aeneas library (objects by reference, never written). Runs INSIDE one fv_slot.sh scope.
# Usage: y1_meta.sh <out dir> <prefix> [<native out dir holding <NS>/Funs.olean> <module, e.g. AspisX1.Funs>] [dump]
#   prefix `Aeneas.Std` with no module: the library alone (add `dump` for the T lines).
# Output: <out dir>/meta.lean (the instantiated file), meta.tsv, lean.log, lean.time, inputs.sha256.
set -u
W=/home/dombarker/project-offloads/future-version-20261111
B=$W/x3/aeneas-src/backends/lean
TCD=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2
HERE=$(cd $(dirname $0) && pwd)
O=$1; PFX=$2; NOUT=${3:-}; MOD=${4:-}; DUMP=${5:-}
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O
LP=$B/.lake/build/lib/lean
for p in $B/.lake/packages/*; do LP=$LP:$p/.lake/build/lib/lean; done
IMP=""
if [ -n "$MOD" ]; then LP=$NOUT:$LP; IMP="import $MOD"; fi
sed -e "s|^-- @@IMPORT@@|$IMP|" -e "s|@@PREFIX@@|$PFX|" $HERE/y1_meta.lean > $O/meta.lean
{ sha256sum $HERE/y1_meta.lean $O/meta.lean; [ -n "$MOD" ] && sha256sum $NOUT/$(echo $MOD | tr . /).olean; } > $O/inputs.sha256
$TCD/bin/lean --version > $O/lean-version.txt 2>&1
[ "$DUMP" = dump ] && export Y1_DUMP=1
/usr/bin/time -v -o $O/lean.time env PATH=/usr/bin:/bin LEAN_PATH=$LP Y1_OUT=$O/meta.tsv Y1_DUMP=${Y1_DUMP:-0} \
  timeout 3000 $TCD/bin/lean -j1 -M7000 -DmaxRecDepth=100000 -DmaxHeartbeats=0 $O/meta.lean > $O/lean.log 2>&1
rc=$?
echo "lean exit $rc; peak_kb $(grep 'Maximum resident' $O/lean.time | awk '{print $NF}'); wall $(grep Elapsed $O/lean.time | awk '{print $NF}')" | tee $O/exit.txt
grep '^N' $O/meta.tsv 2>/dev/null
exit $rc
