# Status: target not yet established
#!/bin/bash
# Lane F3 (runs INSIDE fv_slot.sh): the host build of the Pool crate (native target, the deployed feature list,
# release profile with overflow checks off) with the measurement feature f3-tree-log, and its example runner
# f3_pool_host.
# Usage: f3_build_pool_host.sh <attempt> <tree under W/f3> [RUSTFLAGS]
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3f
A=$1; S=$2; RF=${3:-}
OUT=$F/out/$A; test ! -e $OUT || { echo "exists: $OUT"; exit 2; }
mkdir -p $OUT
ENVV=(HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo
  CARGO_TARGET_DIR=$F/target/host-$A CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4)
[ -n "$RF" ] && ENVV+=("RUSTFLAGS=$RF")
CMD=(cargo +1.94.1 build --release --offline --locked -p aspis-pool --example f3_pool_host --features r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit,f3-tree-log)
printf '%s\n' "${ENVV[@]}" > $OUT/env_exact.txt
printf '%s\n' "${CMD[@]}" > $OUT/cmd.txt
( cd $F/$S && find crates programs -name '*.rs' -o -name 'Cargo.toml' | sort | xargs sha256sum | sha256sum ) > $OUT/source_tree.sha256
env -i "${ENVV[@]}" rustc +1.94.1 -vV > $OUT/rustc.txt 2>&1
cd $F/$S
taskset --cpu-list 0-3 env -i "${ENVV[@]}" "${CMD[@]}"
rc=$?
[ $rc = 0 ] && cp $F/target/host-$A/release/examples/f3_pool_host $OUT/f3_pool_host && sha256sum $OUT/f3_pool_host > $OUT/bin.sha256
exit $rc
