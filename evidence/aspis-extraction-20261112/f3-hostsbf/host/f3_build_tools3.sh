#!/bin/bash
# Lane F3 (runs INSIDE fv_slot.sh): harness binaries of the tree's tools/r1-cost-probe crate (its own Cargo.lock,
# --locked, offline), with optional tool features.
# Usage: f3_build_tools3.sh <attempt> <tree under W/f3> <features or -> <bin>...
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3
A=$1; S=$2; FEAT=$3; shift 3
OUT=$F/out/$A; test ! -e $OUT || { echo "exists: $OUT"; exit 2; }
mkdir -p $OUT
ENVV=(HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo
  CARGO_TARGET_DIR=$F/target/tools-$S CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4)
CMD=(cargo +1.94.1 build --release --offline --locked)
for b in "$@"; do CMD+=(--bin $b); done
[ "$FEAT" != "-" ] && CMD+=(--features $FEAT)
printf '%s\n' "${ENVV[@]}" > $OUT/env_exact.txt
printf '%s\n' "${CMD[@]}" > $OUT/cmd.txt
cd $F/$S/tools/r1-cost-probe
taskset --cpu-list 0-3 env -i "${ENVV[@]}" "${CMD[@]}"
rc=$?
if [ $rc = 0 ]; then for b in "$@"; do cp $F/target/tools-$S/release/$b $OUT/$b; done; sha256sum $OUT/* | grep -v "cmd.txt\|env_exact" > $OUT/bin.sha256; fi
exit $rc
