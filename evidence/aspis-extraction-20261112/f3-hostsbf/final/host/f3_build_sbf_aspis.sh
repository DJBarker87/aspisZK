# Status: target not yet established
#!/bin/bash
# Lane F3 (runs INSIDE fv_slot.sh): the verifier program built with the recipe of W/fv_frz_build.sh (cargo-build-sbf
# 3.1.13, -j 4, --locked, offline, the same CARGO_* environment, the measurement deployment ids of the round gate's
# build out/nx7-meas), from a tree under W/f3, into W/f3/out/<attempt> with its own target directory.
# Usage: f3_build_sbf.sh <attempt> <tree under W/f3> <features>
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3f
A=$1; S=$2; FEATURES=$3
POOL=4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1; REG=9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q
T=/home/dombarker/.local/share/solana/install/releases/3.1.13/solana-release/bin/cargo-build-sbf
OUT=$F/out/$A; test ! -e $OUT || { echo "exists: $OUT"; exit 2; }
mkdir -p $OUT
ENVV=(HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo
  CARGO_TARGET_DIR=$F/aspis-target/sbf-$A CARGO_NET_OFFLINE=true "CARGO_TARGET_SBPF_SOLANA_SOLANA_RUSTFLAGS=-C link-arg=--threads=4" CARGO_BUILD_JOBS=4
  ASPIS_R1_POOL_PROGRAM_ID=$POOL ASPIS_R1_REGISTRY_PROGRAM_ID=$REG)
CMD=($T --manifest-path $F/$S/programs/r1-cost-probe/Cargo.toml --sbf-out-dir $OUT/artifacts --features $FEATURES --skip-tools-install --offline -j 4 -- --locked)
printf '%s\n' "${ENVV[@]}" > $OUT/env_exact.txt
printf '%s\n' "${CMD[@]}" > $OUT/cmd.txt
( cd $F/$S && find crates programs -name '*.rs' -o -name 'Cargo.toml' | sort | xargs sha256sum | sha256sum ) > $OUT/source_tree.sha256
( cd $F/$S && sha256sum Cargo.lock Cargo.toml ) > $OUT/lock.sha256
$T --version > $OUT/tool_version.txt 2>&1
cd $F/$S
taskset --cpu-list 0-3 env -i "${ENVV[@]}" "${CMD[@]}"
rc=$?
sha256sum $OUT/artifacts/*.so > $OUT/so.sha256 2>/dev/null
ls -l $OUT/artifacts/*.so > $OUT/so.size 2>/dev/null
cat $OUT/so.sha256
exit $rc
