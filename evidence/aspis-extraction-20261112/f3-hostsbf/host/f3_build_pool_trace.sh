#!/bin/bash
# Lane F3 (runs INSIDE fv_slot.sh): the Pool trace runner f3_pool_trace, host build with line tables
# (CARGO_PROFILE_RELEASE_DEBUG=limited, analysis only), features = the deployed list plus f3-tree-log plus any extra.
# Usage: f3_build_pool_trace.sh <attempt> <tree under W/f3> [extra features]
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3
A=$1; S=$2; EXTRA=${3:-}
OUT=$F/out/$A; test ! -e $OUT || { echo "exists: $OUT"; exit 2; }
mkdir -p $OUT
FEAT=r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit,f3-tree-log
[ -n "$EXTRA" ] && FEAT=$FEAT,$EXTRA
ENVV=(HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo
  CARGO_TARGET_DIR=$F/target/host-$A CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4 CARGO_PROFILE_RELEASE_DEBUG=limited)
CMD=(cargo +1.94.1 build --release --offline --locked -p aspis-pool --example f3_pool_trace --features $FEAT)
printf '%s\n' "${ENVV[@]}" > $OUT/env_exact.txt
printf '%s\n' "${CMD[@]}" > $OUT/cmd.txt
cd $F/$S
taskset --cpu-list 0-3 env -i "${ENVV[@]}" "${CMD[@]}"
rc=$?
[ $rc = 0 ] && cp $F/target/host-$A/release/examples/f3_pool_trace $OUT/f3_pool_trace && sha256sum $OUT/f3_pool_trace > $OUT/bin.sha256
exit $rc
