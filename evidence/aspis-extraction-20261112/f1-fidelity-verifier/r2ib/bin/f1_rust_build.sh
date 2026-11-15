#!/bin/bash
# F1: host build of one F1 Rust example (rust/f1_host.rs or rust/f1_gen.rs) inside this lane's copy of the
# candidate tree, at the deployed configuration of the verifier program: release, overflow checks off
# (CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false, as fv_emit_run.py sets it), the devnet deployment ids of the
# emission (fv_emit_cfg_verifier.json extra_env), Rust 1.94.1, offline, --locked. The example is the only file
# added to the tree; no Cargo.toml or Cargo.lock changes (--locked refuses a lock change).
# Runs INSIDE an fv_slot.sh scope. Time is expected in compilation (a cold target directory).
# Usage: f1_rust_build.sh <tree> <target dir> <example name> <features> [package, default aspis-r1-cost-probe-program]
#        [crate dir of the examples/ folder, default programs/r1-cost-probe]
set -u
W=/home/dombarker/project-offloads/future-version-20261111
TREE=$1; TGT=$2; EX=$3; FEAT=$4; PKG=${5:-aspis-r1-cost-probe-program}; CDIR=${6:-programs/r1-cost-probe}
mkdir -p $TREE/$CDIR/examples
cp $W/f1/r2ib/rust/$EX.rs $TREE/$CDIR/examples/$EX.rs.new
mv $TREE/$CDIR/examples/$EX.rs.new $TREE/$CDIR/examples/$EX.rs
( cd $TREE && sha256sum Cargo.lock $CDIR/Cargo.toml $CDIR/examples/$EX.rs )
ENVV=(HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo
  CARGO_TARGET_DIR=$TGT CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4 CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false
  ASPIS_R1_POOL_PROGRAM_ID=4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1
  ASPIS_R1_REGISTRY_PROGRAM_ID=9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q)
printf '%s\n' "${ENVV[@]}"
cd $TREE
taskset --cpu-list 0-3 env -i "${ENVV[@]}" cargo +1.94.1 build --release --offline --locked \
  -p $PKG --example $EX --features "$FEAT"
rc=$?
sha256sum $TGT/release/examples/$EX 2>/dev/null
exit $rc
