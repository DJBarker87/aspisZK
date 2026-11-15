#!/bin/bash
# Lane R2G follow-up (runs INSIDE fv_slot.sh, FV_CAP_G=4): the Pool crate's tests at the deployed features on the
# follow-up tree, then on its A-out plant (r2g-plant-a-out.patch: decode_deposit_lane_box_v1 calls the non-validating
# decode_lane_account_from_program_invariant_v1) the handler test of check A and the x2g tests, which must fail there.
# The planted tree gets its own cargo target directory: with a shared one, cargo keeps the first tree's test binary
# (its dep-info names the first tree's files, which did not change), as run fu1 showed.
# Usage: r2g_followup_tests.sh <label> <tree under W/f3> <planted tree under W/f3>
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; L=$1; T=$2; TP=$3
R=$F/r2g/runs/$L; mkdir -p $R/steps; ST=$R/steps.txt
ENVV="HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4"
POOLF=r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit
step() { local n=$1; shift; local t0=$(date +%s); /usr/bin/time -v -o $R/steps/$n.time "$@" > $R/steps/$n.out 2> $R/steps/$n.err; local rc=$?
  echo "$n exit $rc; wall $(( $(date +%s) - t0 )) s; peak rss kB $(grep 'Maximum resident' $R/steps/$n.time | awk '{print $NF}')" >> $ST; return $rc; }
echo "tree $T commit $(cat $F/$T/FROZEN_COMMIT 2>/dev/null) files sha256 $(cat $F/$T/FROZEN_TREE_SHA256 2>/dev/null)" >> $ST
echo "planted tree $TP files sha256 $(cd $F/$TP && find crates programs tools -type f | sort | xargs sha256sum | sha256sum | cut -d' ' -f1)" >> $ST
step tests bash -c "cd $F/$T && taskset --cpu-list 0-3 env -i $ENVV CARGO_TARGET_DIR=$F/r2g/target/test-$L cargo +1.94.1 test --release --offline --locked -p aspis-pool --features $POOLF -- --nocapture"
grep -E "^test result|FAILED|panicked|x2g negatives|stored_root_disagrees" $R/steps/tests.out | head -12 >> $ST
step planted-a-out bash -c "cd $F/$TP && taskset --cpu-list 0-3 env -i $ENVV CARGO_TARGET_DIR=$F/r2g/target/test-$L-plant cargo +1.94.1 test --release --offline --locked -p aspis-pool --features $POOLF -- stored_root_disagrees x2g_ --nocapture"
grep -E "^test |^test result|panicked at|left:|right:|x2g negatives" $R/steps/planted-a-out.out | head -20 >> $ST
rm -rf $F/r2g/target/test-$L $F/r2g/target/test-$L-plant
echo done >> $ST
