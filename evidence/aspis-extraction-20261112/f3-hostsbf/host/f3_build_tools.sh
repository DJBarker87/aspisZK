#!/bin/bash
# Lane F3 (runs INSIDE fv_slot.sh): the SBF harness f3_sbf in the tree's tools/r1-cost-probe crate (its own
# Cargo.lock, --locked, offline, LiteSVM 0.16.0 / agave 4.2.1 as the round gate's replay tool).
# Usage: f3_build_tools.sh <attempt> <tree under W/f3>
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3
A=$1; S=$2
OUT=$F/out/$A; test ! -e $OUT || { echo "exists: $OUT"; exit 2; }
mkdir -p $OUT
ENVV=(HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo
  CARGO_TARGET_DIR=$F/target/tools-$A CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4)
CMD=(cargo +1.94.1 build --release --offline --locked --bin f3_sbf)
printf '%s\n' "${ENVV[@]}" > $OUT/env_exact.txt
printf '%s\n' "${CMD[@]}" > $OUT/cmd.txt
cd $F/$S/tools/r1-cost-probe
taskset --cpu-list 0-3 env -i "${ENVV[@]}" "${CMD[@]}"
rc=$?
[ $rc = 0 ] && cp $F/target/tools-$A/release/f3_sbf $OUT/f3_sbf && sha256sum $OUT/f3_sbf > $OUT/bin.sha256
exit $rc
