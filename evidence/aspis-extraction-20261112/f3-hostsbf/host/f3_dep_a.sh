#!/bin/bash
# Lane F3, deposit analysis, job A (runs INSIDE fv_slot.sh): the SBF Pool builds.
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; L=$1
R=$F/runs/d$L; mkdir -p $R/steps-a; ST=$R/steps-a.txt
POOLF=r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit
INV=pair-forest-deposit-invariant-audit
step() { local n=$1; shift; local t0=$(date +%s); /usr/bin/time -v -o $R/steps-a/$n.time "$@" > $R/steps-a/$n.out 2> $R/steps-a/$n.err; local rc=$?
  echo "$n exit $rc; wall $(( $(date +%s) - t0 )) s; peak rss kB $(grep 'Maximum resident' $R/steps-a/$n.time | awk '{print $NF}')" >> $ST; return $rc; }
b() { step $1 bash $F/bin/f3_build_pool_sbf.sh F3-d$L-$1 $2 $3; echo "  $1: $(cut -d' ' -f1 $F/out/F3-d$L-$1/so.sha256 2>/dev/null)" >> $ST; }
b hd-dep src-hd $POOLF
b hd-f3 src-hd $POOLF,f3-tree-log
b hd-inv src-hd $POOLF,$INV
b p1-dep src-p1 $POOLF
b p1-f3 src-p1 $POOLF,f3-tree-log
b p2-dep src-p2 $POOLF
b p2-f3 src-p2 $POOLF,f3-tree-log
b fz-dep src-fz $POOLF
b fz-inv src-fz $POOLF,$INV
echo "expected: hd-dep 6302e3550929733736a07d035084438eb5dbf3397d856bb3a20613a938f7a83a, hd-f3 19f5104a6df8e961379c64028b6688aed7d43d8acda9d00d11ec0e2605af34d8, fz-dep 0553a8bd5ef5c5ff93023b1923f96f9651a23f5aa4e50855baebe29109799cec" >> $ST
echo done >> $ST
