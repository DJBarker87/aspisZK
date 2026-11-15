#!/bin/bash
# F2 (tool record, not a proof): build F2's generators and reference tools from a source tree: a copy of <tree> at
# <copy> (results, evidence and audit left out), with F2's spec dump inserted into the tree's own one_tx_worst.rs
# (f2_patch_worst.py) and three F2 binaries added under tools/r1-cost-probe/src/bin: f2_pool_seq_specs.rs (lane F3's
# sequence tool with a spec dump; version 2: the raised compute limit only if F2_SEQ_RAISED_LIMIT is set), f2_pool_replay.rs, f2_boundary_unit.rs. Tool recipe (cargo +1.94.1, release, offline,
# locked, 4 jobs), --features trace, own target directory <target>. Binaries copied to <bin out>.
# Runs INSIDE one fv_slot.sh scope. Usage: f2_tools_build.sh <tree> <copy> <target> <bin out>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
TREE=$1; T=$2; TG=$3; BO=$4
test ! -e $T || { echo "exists: $T"; exit 2; }
mkdir -p $T $BO
(cd $TREE && tar cf - --exclude=./results --exclude=./evidence --exclude=./audit .) | (cd $T && tar xf -)
B=$T/tools/r1-cost-probe/src/bin
python3 -I $W/f2/bin/f2_patch_worst.py $B/one_tx_worst.rs || exit 1
cp $W/f2/bin/f2_pool_seq_specs_v2.rs $B/f2_pool_seq_specs.rs; cp $W/f2/bin/f2_pool_replay.rs $W/f2/bin/f2_boundary_unit.rs $B/
cp --reflink=auto -a $W/f2/target-head80 $TG
cd $T/tools/r1-cost-probe
taskset --cpu-list 0-3 env -i HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo CARGO_TARGET_DIR=$TG CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4 cargo +1.94.1 build --release --offline --locked --features trace --bin one_tx_worst --bin f2_pool_seq_specs --bin f2_pool_replay --bin f2_boundary_unit
rc=$?
if [ $rc = 0 ]; then
  for b in one_tx_worst f2_pool_seq_specs f2_pool_replay f2_boundary_unit; do cp $TG/release/$b $BO/$b; done
  sha256sum $BO/* $B/one_tx_worst.rs $B/f2_pool_seq_specs.rs $B/f2_pool_replay.rs $B/f2_boundary_unit.rs $T/FROZEN_COMMIT 2>/dev/null
fi
exit $rc
