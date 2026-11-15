#!/bin/bash
# F1 stage S3: the Rust side of the intermediate-value comparison. Appends rust/f1_trace.rs (a cfg(test) module)
# to this lane's COPY of crates/aspis-r1-cost-probe/src/one_tx.rs (once; the hashes before and after are printed),
# builds the verifier crate's lib tests at the crate's `aspis` feature set (the deployed kernels; the same list
# the program's `aspis` feature enables) with overflow checks off, and runs the one test `f1_trace` on a fixture
# list. Runs INSIDE an fv_slot.sh scope. Time is expected in compilation (a cold target directory).
# f1_trace_rust2.sh (round 2h rerun): the pristine one_tx.rs is taken from the tree's own FROZEN archive copy
# (W/f1/cf98.tar, commit cf9838a697c), not from X7's tree.
# Usage: f1_trace_rust2.sh <tree> <target dir> <fixture list> <out dir>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
TREE=$1; TGT=$2; LIST=$3; OUT=$4
F=$TREE/crates/aspis-r1-cost-probe/src/one_tx.rs
mkdir -p $OUT
# start from the commit's own file (the archive of cf9838a697c), then append the module
tar xOf $W/f1/r2i/source.tar crates/aspis-r1-cost-probe/src/one_tx.rs > $F.new
echo "one_tx.rs before: $(sha256sum < $F.new | cut -d' ' -f1)"
cat $W/f1/r2i/rust/f1_trace.rs >> $F.new
mv $F.new $F
echo "one_tx.rs after: $(sha256sum < $F | cut -d' ' -f1); appended module $(sha256sum < $W/f1/r2i/rust/f1_trace.rs | cut -d' ' -f1)"
ENVV=(HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo
  CARGO_TARGET_DIR=$TGT CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4 CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false
  F1_TRACE_LIST=$LIST F1_TRACE_OUT=$OUT)
cd $TREE
taskset --cpu-list 0-3 env -i "${ENVV[@]}" cargo +1.94.1 test --release --offline --locked \
  -p aspis-r1-cost-probe --features aspis --lib f1_trace -- --nocapture --test-threads 1
rc=$?
ls $OUT | wc -l
exit $rc
