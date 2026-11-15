#!/bin/bash
# Lane F3, deposit analysis, job D (runs INSIDE fv_slot.sh): the sequence harness with the depositor-account fix
# (tree src-hd2 = src-hd + f3-analysis-fix1.patch), its run over the same ELFs as job C, and the summaries.
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; L=$1
R=$F/runs/d$L; mkdir -p $R/steps-d; ST=$R/steps-d.txt
O=$F/out/F3-d$L
step() { local n=$1; shift; local t0=$(date +%s); /usr/bin/time -v -o $R/steps-d/$n.time "$@" > $R/steps-d/$n.out 2> $R/steps-d/$n.err; local rc=$?
  echo "$n exit $rc; wall $(( $(date +%s) - t0 )) s; peak rss kB $(grep 'Maximum resident' $R/steps-d/$n.time | awk '{print $NF}')" >> $ST; return $rc; }
so() { echo $O-$1/artifacts/aspis_pool.so; }
FRZ=$W/out/PL-frz-a/artifacts/aspis_pool.so
REV=cfcb11d3f2a752bddd83d28fc5c0fe77f2b52d8d
test -e $F/src-hd2 || step tree bash $F/bin/f3_patch_tree.sh $F/src-hd src-hd2 f3-analysis-fix1.patch
step tools bash $F/bin/f3_build_tools3.sh F3-d$L-tools2 src-hd2 - f3_pool_seq || { echo "FAILED" >> $ST; exit 1; }
step seq2 env ASPIS_SOURCE_REVISION=$REV $O-tools2/f3_pool_seq $F/inputs/aspis $R/seq2.json head=$(so hd-dep) p1=$(so p1-dep) p2=$(so p2-dep) inv=$(so hd-inv) frozen=$FRZ fzinv=$(so fz-inv)
step summary2 python3 $F/bin/f3_seq_worst_summary.py $R/seq2.json $R/seq-worst-summary2.json head=$R/worst-hd.json p1=$R/worst-p1.json p2=$R/worst-p2.json
sha256sum $O-tools2/f3_pool_seq $R/seq2.json $R/seq-worst-summary2.json >> $R/outputs.sha256
echo done >> $ST
