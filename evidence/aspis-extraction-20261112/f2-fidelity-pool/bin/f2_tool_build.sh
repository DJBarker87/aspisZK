#!/bin/bash
# F2 (tool record, not a proof): build the replay tool f2_pool_replay, a new binary placed in a COPY of X2d's tool
# tree (W/x2d/tool-tree, commit d78cbfaa403; the tool loads the Pool ELF from a file, so the tree's own Pool source
# does not enter the replay), with the tool recipe of the lead's scripts (cargo +1.94.1, release, offline, locked,
# 4 jobs). Own target directory W/f2/target-tool. Runs INSIDE one fv_slot.sh scope. Time is expected in
# compilation (cold target directory).
set -u
W=/home/dombarker/project-offloads/future-version-20261111
T=$W/f2/tool-tree
if [ ! -d $T/docs ]; then
  mkdir -p $T
  (cd $W/x2d/tool-tree && tar cf - Cargo.toml Cargo.lock crates programs tools docs xtask FROZEN_COMMIT FROZEN_TREE_SHA256) | (cd $T && tar xf -)
fi
cp $W/f2/bin/f2_pool_replay.rs $T/tools/r1-cost-probe/src/bin/f2_pool_replay.rs
cd $T/tools/r1-cost-probe
taskset --cpu-list 0-3 env -i HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo CARGO_TARGET_DIR=$W/f2/target-tool CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4 cargo +1.94.1 build --release --offline --locked --bin f2_pool_replay
rc=$?
[ $rc = 0 ] && cp $W/f2/target-tool/release/f2_pool_replay $W/f2/bin/f2_pool_replay && sha256sum $W/f2/bin/f2_pool_replay $T/tools/r1-cost-probe/src/bin/f2_pool_replay.rs
exit $rc
