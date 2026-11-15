#!/bin/bash
# Runs INSIDE one fv_slot.sh scope. Builds the verifier program (deployed feature list `aspis`, the devnet Pool and
# registry identifiers) and the Pool program from the plain commit tree src-x8-1 and from the tree with the test
# modules src-x8-2, one after the other, with the lead's recipes fv_frz_build.sh and fv_pool_build.sh, and compares
# the ELF hashes. Time is expected in compilation (four cold SBF builds, about two minutes each on four cores).
# Usage: fv_x8_builds.sh <suffix>
W=/home/dombarker/project-offloads/future-version-20261111
X=$1; OUT=$W/sc-vtests/builds-$X; test ! -e $OUT || { echo "exists: $OUT"; exit 2; }
mkdir -p $OUT; ST=$OUT/steps.txt
bad=0
for t in 1 2; do
  t0=$(date +%s); bash $W/sc-vtests/bin/fv_frz_build.sh VT-v$t-$X src-$t aspis 37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt 9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q > $OUT/verifier-$t.log 2>&1; rc=$?
  echo "verifier src-$t exit $rc; wall $(( $(date +%s) - t0 )) s; $(cat $W/sc-vtests/out/VT-v$t-$X/so.sha256 2>/dev/null)" >> $ST; [ $rc = 0 ] || bad=1
  t0=$(date +%s); bash $W/sc-vtests/bin/fv_pool_build.sh VT-p$t-$X src-$t > $OUT/pool-$t.log 2>&1; rc=$?
  echo "pool src-$t exit $rc; wall $(( $(date +%s) - t0 )) s; $(cat $W/sc-vtests/out/VT-p$t-$X/so.sha256 2>/dev/null)" >> $ST; [ $rc = 0 ] || bad=1
done
v1=$(cut -d' ' -f1 $W/sc-vtests/out/VT-v1-$X/so.sha256); v2=$(cut -d' ' -f1 $W/sc-vtests/out/VT-v2-$X/so.sha256)
p1=$(cut -d' ' -f1 $W/sc-vtests/out/VT-p1-$X/so.sha256); p2=$(cut -d' ' -f1 $W/sc-vtests/out/VT-p2-$X/so.sha256)
[ -n "$v1" ] && [ "$v1" = "$v2" ] && echo "verifier ELF: identical with and without the tests" >> $ST || { echo "verifier ELF: DIFFERENT or missing" >> $ST; bad=1; }
[ -n "$p1" ] && [ "$p1" = "$p2" ] && echo "pool ELF: identical with and without the tests" >> $ST || { echo "pool ELF: DIFFERENT or missing" >> $ST; bad=1; }
[ $bad = 0 ] && echo "status: PASSED" >> $ST || echo "status: FAILED" >> $ST
exit $bad
