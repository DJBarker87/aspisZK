#!/bin/bash
# Status: target not yet established. Build observer with private solana-syscalls recording only.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
export PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin
D=$W/f1/r2i
cd $D/tree/tools/r1-cost-probe
CARGO_TARGET_DIR=$D/target-tools CARGO_BUILD_JOBS=4 CARGO_NET_OFFLINE=true cargo +1.94.1 build --release --offline --bin f1_svm
