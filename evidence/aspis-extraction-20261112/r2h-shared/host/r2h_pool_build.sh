#!/bin/bash
# Lane R2H (runs INSIDE fv_slot.sh): W/fv_pool_build.sh unchanged except that the output and the cargo target directory
# are under W/r2h (W/r2h/out/<attempt>, W/r2h/target/sbf-pool-<attempt>) and the tree is under W/r2h. Same tool,
# features (r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit),
# environment and flags.
# Usage: r2h_pool_build.sh <attempt> <tree under W/r2h>
# Time is expected in compilation (one SBF build of the Pool and its two Aspis crates).
set -u
W=/home/dombarker/project-offloads/future-version-20261111; R=$W/r2h
A=$1; S=$2
FEATURES=r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit
T=/home/dombarker/.local/share/solana/install/releases/3.1.13/solana-release/bin/cargo-build-sbf
OUT=$R/out/$A; test ! -e $OUT || { echo "exists: $OUT"; exit 2; }
mkdir -p $OUT
ENVV=(HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo
  CARGO_TARGET_DIR=$R/target/sbf-pool-$A CARGO_NET_OFFLINE=true "CARGO_TARGET_SBPF_SOLANA_SOLANA_RUSTFLAGS=-C link-arg=--threads=4" CARGO_BUILD_JOBS=4)
CMD=($T --manifest-path $R/$S/programs/aspis-pool/Cargo.toml --sbf-out-dir $OUT/artifacts --features $FEATURES --skip-tools-install --offline -j 4 -- --locked)
printf '%s\n' "${ENVV[@]}" > $OUT/env_exact.txt
printf '%s\n' "${CMD[@]}" > $OUT/cmd.txt
( cd $R/$S && find crates/aspis-core crates/aspis-statement programs/aspis-pool -name '*.rs' -o -name 'Cargo.toml' | sort | xargs sha256sum; sha256sum Cargo.lock Cargo.toml ) > $OUT/source_files.sha256
$T --version > $OUT/tool_version.txt 2>&1
cd $R/$S
taskset --cpu-list 0-3 env -i "${ENVV[@]}" "${CMD[@]}"
rc=$?
sha256sum $OUT/artifacts/*.so > $OUT/so.sha256 2>/dev/null
ls -l $OUT/artifacts/*.so > $OUT/so.size 2>/dev/null
exit $rc
