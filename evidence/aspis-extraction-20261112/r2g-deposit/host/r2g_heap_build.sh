#!/bin/bash
# Lane R2G (runs INSIDE fv_slot.sh): heap-probe copies of the round 2f tree and of a round 2g tree
# (r2g-heap-probe.patch: an off-by-default feature; the deployed configuration of the patched tree is built too, to show
# the patch leaves it unchanged), and the Pool SBF builds.
# Usage: r2g_heap_build.sh <label> <r2f tree path> <r2g tree path>
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; L=$1; TF=$2; TG=$3
R=$F/r2g/runs/$L; mkdir -p $R/steps; ST=$R/steps.txt
POOLF=r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit
step() { local n=$1; shift; local t0=$(date +%s); /usr/bin/time -v -o $R/steps/$n.time "$@" > $R/steps/$n.out 2> $R/steps/$n.err; local rc=$?
  echo "$n exit $rc; wall $(( $(date +%s) - t0 )) s; peak rss kB $(grep 'Maximum resident' $R/steps/$n.time | awk '{print $NF}')" >> $ST; return $rc; }
step tree-r2f bash $F/bin/f3_patch_tree.sh $TF r2g/src-$L-r2fheap r2g-heap-probe.patch; cat $R/steps/tree-r2f.out >> $ST
step tree-r2g bash $F/bin/f3_patch_tree.sh $TG r2g/src-$L-r2gheap r2g-heap-probe.patch; cat $R/steps/tree-r2g.out >> $ST
step pool-r2f-heap bash $F/bin/f3_build_pool_sbf.sh R2G-$L-r2fheap r2g/src-$L-r2fheap $POOLF,r2g-heap-probe
step pool-r2g-heap bash $F/bin/f3_build_pool_sbf.sh R2G-$L-r2gheap r2g/src-$L-r2gheap $POOLF,r2g-heap-probe
step pool-r2g-heaptree-deployed bash $F/bin/f3_build_pool_sbf.sh R2G-$L-r2gheapdep r2g/src-$L-r2gheap $POOLF
for a in r2fheap r2gheap r2gheapdep; do echo "  $a: $(cut -d' ' -f1 $F/out/R2G-$L-$a/so.sha256 2>/dev/null) $(awk '{print $5}' $F/out/R2G-$L-$a/so.size 2>/dev/null) bytes" >> $ST; done
echo done >> $ST
