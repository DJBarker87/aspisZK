#!/bin/bash
# F2 (tool record, not a proof): the generators for the extended fixtures, built from round 2f's tree 17ac974ab2e:
# a copy of lane R2F's tree W/r2f/src-17ac974ab2e (read only) at W/f2/src-r2f, with three files under
# tools/r1-cost-probe/src/bin: one_tx_worst.rs replaced by F2's copy (spec dump only; diff in the record),
# f2_pool_seq_specs.rs (F3's f3_pool_seq.rs with fix1 and a spec dump) and f2_pool_replay.rs (F2's replay tool).
# Recipe of the lead's tool builds (cargo +1.94.1, release, offline, locked, 4 jobs), --features trace (one_tx_worst
# requires it). Own target W/f2/target-r2f. Runs INSIDE one fv_slot.sh scope. Time is expected in compilation (cold
# target, prover crates).
set -u
W=/home/dombarker/project-offloads/future-version-20261111
T=$W/f2/src-r2f
if [ ! -d $T ]; then
  mkdir -p $T
  (cd $W/r2f/src-17ac974ab2e && tar cf - --exclude=./results --exclude=./evidence --exclude=./audit .) | (cd $T && tar xf -)
fi
B=$T/tools/r1-cost-probe/src/bin
cp $W/f2/bin/one_tx_worst.f2.rs $B/one_tx_worst.rs
cp $W/f2/bin/f2_pool_seq_specs.rs $B/f2_pool_seq_specs.rs
cp $W/f2/bin/f2_pool_replay.rs $B/f2_pool_replay.rs
cd $T/tools/r1-cost-probe
taskset --cpu-list 0-3 env -i HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo CARGO_TARGET_DIR=$W/f2/target-r2f CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4 cargo +1.94.1 build --release --offline --locked --features trace --bin one_tx_worst --bin f2_pool_seq_specs --bin f2_pool_replay
rc=$?
if [ $rc = 0 ]; then
  for b in one_tx_worst f2_pool_seq_specs f2_pool_replay; do cp $W/f2/target-r2f/release/$b $W/f2/bin/$b.r2f; done
  sha256sum $W/f2/bin/*.r2f $B/one_tx_worst.rs $B/f2_pool_seq_specs.rs $B/f2_pool_replay.rs $T/FROZEN_COMMIT
fi
exit $rc
