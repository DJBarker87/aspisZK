#!/bin/bash
# F1 (fidelity run, verifier program): build the native executable `f1run` from the C files of a compiled F1
# package (f1_compile.sh) and of its runtime import closure in the X3 Aeneas library build (read only).
# Library objects (Aeneas, Mathlib and the other packages) are compiled once into W/f1/objlib (this lane's
# cache, reused by later builds); the package's own C files into <build>/obj. Then one static link with the
# toolchain's `leanc`. Runs INSIDE an fv_slot.sh scope (4 cores: make -j4).
# Usage: f1_link.sh <build dir> [opt-level for library objects, default 1]
# Output: <build>/f1run, <build>/link.tsv (step exit wall), <build>/closure.tsv, logs.
set -u
W=/home/dombarker/project-offloads/future-version-20261111
D=$1; LOPT=${2:-1}
TCD=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2
LEANC=$TCD/bin/leanc
OBJLIB=$W/f1/objlib
mkdir -p $D/obj $D/logs
t0=$(date +%s)
python3 $W/f1/r2ib/bin/closure.py $D F1.Main > $D/closure.tsv 2> $D/logs/closure.err || { cat $D/logs/closure.err; exit 4; }
cat $D/logs/closure.err
echo "closure $(date +%s) $(( $(date +%s) - t0 )) s" >> $D/link.tsv
# Makefile: one rule per object
MK=$D/obj/objects.mk
: > $MK
OBJS=""
while IFS=$'\t' read -r mod c; do
  case "$c" in
    $D/c/*) o=$D/obj/${mod//.//}.o; opt=-O3 ;;
    *) o=$OBJLIB/${mod//.//}.o; opt=-O$LOPT; [ -f "$o" ] || { echo "Missing cached object: $o"; exit 5; }; OBJS="$OBJS $o"; continue ;;
  esac
  OBJS="$OBJS $o"
  printf '%s: %s\n\tmkdir -p $(dir $@) && %s -c %s -DNDEBUG -o $@.tmp %s && mv $@.tmp $@\n' "$o" "$c" "$LEANC" "$opt" "$c" >> $MK
done < $D/closure.tsv
printf 'all:%s\n' "$OBJS" >> $MK
t1=$(date +%s)
make -f $MK -j4 -k all > $D/logs/objects.log 2>&1
rc=$?
echo "objects exit $rc wall $(( $(date +%s) - t1 )) s count $(echo $OBJS | wc -w)" >> $D/link.tsv
[ $rc = 0 ] || { tail -30 $D/logs/objects.log; exit $rc; }
t2=$(date +%s)
$LEANC -o $D/f1run $OBJS > $D/logs/link.log 2>&1
rc=$?
echo "link exit $rc wall $(( $(date +%s) - t2 )) s" >> $D/link.tsv
[ $rc = 0 ] || { tail -40 $D/logs/link.log; exit $rc; }
ls -la $D/f1run
sha256sum $D/f1run > $D/f1run.sha256
du -sh $OBJLIB $D/obj >> $D/link.tsv
