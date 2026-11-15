#!/bin/bash
# Lane R2G (runs INSIDE fv_slot.sh): on the round 2g commit's tree and its base's (round 2f fix) tree, both under W/f3/r2g
# from git archive: the round's differential tests printed (--nocapture), the verifier SBF build (deployed features
# aspis, measurement ids; must be 33d66a28...), the Pool SBF builds of both trees at the deployed features, and the heap
# measurement builds of both trees (the committed default-off feature pool-heap-measure-audit of 093bd37aef4 added to
# the deployed features).
# Usage: r2g_final_builds.sh <label> <base tree under W/f3> <round tree under W/f3>
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; L=$1; TB=$2; TG=$3
R=$F/r2g/runs/$L; mkdir -p $R/steps; ST=$R/steps.txt
ENVV="HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4"
POOLF=r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit
step() { local n=$1; shift; local t0=$(date +%s); /usr/bin/time -v -o $R/steps/$n.time "$@" > $R/steps/$n.out 2> $R/steps/$n.err; local rc=$?
  echo "$n exit $rc; wall $(( $(date +%s) - t0 )) s; peak rss kB $(grep 'Maximum resident' $R/steps/$n.time | awk '{print $NF}')" >> $ST; return $rc; }
echo "base tree $TB commit $(cat $F/$TB/FROZEN_COMMIT) files sha256 $(cat $F/$TB/FROZEN_TREE_SHA256)" >> $ST
echo "round tree $TG commit $(cat $F/$TG/FROZEN_COMMIT) files sha256 $(cat $F/$TG/FROZEN_TREE_SHA256)" >> $ST
step x2g-tests bash -c "cd $F/$TG && taskset --cpu-list 0-3 env -i $ENVV CARGO_TARGET_DIR=$F/r2g/target/test-$L cargo +1.94.1 test --release --offline --locked -p aspis-pool --features $POOLF -- x2g_ stored_root_disagrees --nocapture"
grep -E "x2g|test result" $R/steps/x2g-tests.out >> $ST
rm -rf $F/r2g/target/test-$L
step verifier-sbf bash $F/bin/f3_build_sbf.sh R2G-$L-verifier $TG aspis
echo "  verifier: $(cut -d' ' -f1 $F/out/R2G-$L-verifier/so.sha256 2>/dev/null) (02ce4424722f7232966d19cc5080a3c1908542b153cfb6723c78e2d7cb4d5a17 expected at aspis-next 66997aaeea6)" >> $ST
step pool-round bash $F/bin/f3_build_pool_sbf.sh R2G-$L-pool $TG $POOLF
step pool-base bash $F/bin/f3_build_pool_sbf.sh R2G-$L-basepool $TB $POOLF
step pool-baseheap bash $F/bin/f3_build_pool_sbf.sh R2G-$L-baseheap $TB $POOLF,pool-heap-measure-audit
step pool-roundheap bash $F/bin/f3_build_pool_sbf.sh R2G-$L-roundheap $TG $POOLF,pool-heap-measure-audit
for a in pool basepool baseheap roundheap; do echo "  $a: $(cut -d' ' -f1 $F/out/R2G-$L-$a/so.sha256 2>/dev/null) $(awk '{print $5}' $F/out/R2G-$L-$a/so.size 2>/dev/null) bytes" >> $ST; done
echo done >> $ST
