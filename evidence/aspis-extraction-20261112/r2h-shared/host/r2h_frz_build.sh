#!/bin/bash
# Lane R2H (runs INSIDE fv_slot.sh): W/fv_frz_build.sh unchanged except that the output and the cargo target directory
# are under W/r2h (W/r2h/out/<attempt>, W/r2h/target/sbf-frz-<attempt>) and the tree is under W/r2h. Same tool
# (cargo-build-sbf 3.1.13), environment, command line and flags; the ELF does not depend on these paths (lane F3's
# copies under W/f3 reproduced 33d66a28...).
# Usage: r2h_frz_build.sh <attempt> <tree under W/r2h> <features> <pool-program-id> <registry-program-id>
# Time is expected in compilation (one SBF build, about two minutes on four cores).
set -u
W=/home/dombarker/project-offloads/future-version-20261111; R=$W/r2h
A=$1; S=$2; FEATURES=$3; POOL=$4; REG=$5
T=/home/dombarker/.local/share/solana/install/releases/3.1.13/solana-release/bin/cargo-build-sbf
OUT=$R/out/$A; test ! -e $OUT || { echo "exists: $OUT"; exit 2; }
mkdir -p $OUT
ENVV=(HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo
  CARGO_TARGET_DIR=$R/target/sbf-frz-$A CARGO_NET_OFFLINE=true "CARGO_TARGET_SBPF_SOLANA_SOLANA_RUSTFLAGS=-C link-arg=--threads=4" CARGO_BUILD_JOBS=4
  ASPIS_R1_POOL_PROGRAM_ID=$POOL ASPIS_R1_REGISTRY_PROGRAM_ID=$REG)
CMD=($T --manifest-path $R/$S/programs/r1-cost-probe/Cargo.toml --sbf-out-dir $OUT/artifacts --features $FEATURES --skip-tools-install --offline -j 4 -- --locked)
printf '%s\n' "${ENVV[@]}" > $OUT/env_exact.txt
printf '%s\n' "${CMD[@]}" > $OUT/cmd.txt
( cd $R/$S && find crates programs -name '*.rs' -o -name 'Cargo.toml' | sort | xargs sha256sum | sha256sum ) > $OUT/source_tree.sha256
( cd $R/$S && sha256sum Cargo.lock Cargo.toml ) > $OUT/lock.sha256
$T --version > $OUT/tool_version.txt 2>&1
cd $R/$S
taskset --cpu-list 0-3 env -i "${ENVV[@]}" "${CMD[@]}"
rc=$?
sha256sum $OUT/artifacts/*.so > $OUT/so.sha256 2>/dev/null
ls -l $OUT/artifacts/*.so > $OUT/so.size 2>/dev/null
cat $OUT/so.sha256
exit $rc
