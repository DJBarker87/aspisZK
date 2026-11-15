#!/bin/bash
# F1 (round 2h rerun): the verifier program built for SBF from this lane's tree of cf9838a697c with the deployed
# configuration (features `aspis`) and the DEVNET deployment ids of the emission (Pool 4hxEyoU8..., registry
# 9pWwAcBg..., fv_emit_cfg_verifier.json), with the recipe of fv_frz_build.sh (cargo-build-sbf 3.1.13, --locked,
# offline), its own target directory. Runs INSIDE an fv_slot.sh scope (FV_CAP_G=4).
# Usage: f1_sbf_build.sh <tree> <target dir> <out dir>
set -u
TREE=$1; TGT=$2; OUT=$3
T=/home/dombarker/.local/share/solana/install/releases/3.1.13/solana-release/bin/cargo-build-sbf
test ! -e $OUT || { echo "exists: $OUT"; exit 2; }
mkdir -p $OUT
ENVV=(HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo
  CARGO_TARGET_DIR=$TGT CARGO_NET_OFFLINE=true "CARGO_TARGET_SBPF_SOLANA_SOLANA_RUSTFLAGS=-C link-arg=--threads=4" CARGO_BUILD_JOBS=4
  ASPIS_R1_POOL_PROGRAM_ID=4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1 ASPIS_R1_REGISTRY_PROGRAM_ID=9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q)
CMD=($T --manifest-path $TREE/programs/r1-cost-probe/Cargo.toml --sbf-out-dir $OUT/artifacts --features aspis --skip-tools-install --offline -j 4 -- --locked)
printf '%s\n' "${ENVV[@]}" > $OUT/env_exact.txt
printf '%s\n' "${CMD[@]}" > $OUT/cmd.txt
( cd $TREE && cat FROZEN_COMMIT FROZEN_TREE_SHA256 ) > $OUT/tree.txt
$T --version > $OUT/tool_version.txt 2>&1
cd $TREE
taskset --cpu-list 0-3 env -i "${ENVV[@]}" "${CMD[@]}"
rc=$?
sha256sum $OUT/artifacts/*.so > $OUT/so.sha256 2>/dev/null
cat $OUT/so.sha256
exit $rc
