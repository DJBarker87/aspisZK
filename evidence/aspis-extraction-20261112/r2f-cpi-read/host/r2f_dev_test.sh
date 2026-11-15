#!/bin/bash
# Lane R2F dev loop: the Pool crate's tests on the dev tree (deployed feature list, release, offline, locked,
# toolchain 1.94.1 as the round gate). Runs INSIDE one fv_slot.sh scope.
# Usage: r2f_dev_test.sh <tree dir> <target dir> [mode: check|test] [test filter]
set -u
T=$1; TG=$2; M=${3:-test}; F=${4:-}
cd $T
E="env -i HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4 CARGO_TARGET_DIR=$TG"
FEAT=r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit
if [ $M = check ]; then
  taskset --cpu-list 0-3 $E cargo +1.94.1 check --release --offline --locked -p aspis-pool --features $FEAT --tests --lib 2>&1
else
  taskset --cpu-list 0-3 $E cargo +1.94.1 test --release --offline --locked -p aspis-pool --features $FEAT $F 2>&1
fi
