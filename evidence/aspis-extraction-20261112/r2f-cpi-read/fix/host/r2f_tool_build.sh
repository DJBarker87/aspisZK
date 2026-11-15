#!/bin/bash
# Lane R2F, fix of round 2f: build r2f_pool_seq_heap (F2's sequence tool with the heap field per step) in a copy of the
# fix's tree (W/r2f/src-304f292cb4d, read only; copied to W/r2f/tool-src), tools/r1-cost-probe, with the recipe of
# F2's tool builds (cargo +1.94.1, release, offline, locked, 4 jobs). Own target W/r2f/target-tool. Runs INSIDE one
# fv_slot.sh scope. Time is expected in compilation (cold target).
set -u
W=/home/dombarker/project-offloads/future-version-20261111
T=$W/r2f/tool-src
if [ ! -d $T ]; then
  mkdir -p $T
  (cd $W/r2f/src-304f292cb4d && tar cf - --exclude=./results --exclude=./evidence --exclude=./audit .) | (cd $T && tar xf -)
fi
cp $W/r2f/bin/r2f_pool_seq_heap.rs $T/tools/r1-cost-probe/src/bin/r2f_pool_seq_heap.rs
cd $T/tools/r1-cost-probe
taskset --cpu-list 0-3 env -i HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo CARGO_TARGET_DIR=$W/r2f/target-tool CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4 cargo +1.94.1 build --release --offline --locked --bin r2f_pool_seq_heap
rc=$?
[ $rc = 0 ] && cp $W/r2f/target-tool/release/r2f_pool_seq_heap $W/r2f/bin/r2f_pool_seq_heap && sha256sum $W/r2f/bin/r2f_pool_seq_heap $T/tools/r1-cost-probe/src/bin/r2f_pool_seq_heap.rs
exit $rc
