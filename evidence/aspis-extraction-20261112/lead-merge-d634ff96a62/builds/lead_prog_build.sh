#!/bin/bash
# Status: target not yet established. Lead (zk-73), 15 November 2026: SBF build of one Aspis program crate with no
# features (the upload and registry programs declare default = []), with the environment of W/fv_pool_build.sh.
# Runs INSIDE a scope (fv_slot.sh). Usage: lead_prog_build.sh <attempt> <tree name under W> <program dir under programs/>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
A=$1; S=$2; P=$3
T=/home/dombarker/.local/share/solana/install/releases/3.1.13/solana-release/bin/cargo-build-sbf
OUT=$W/lead/out/$A; test ! -e $OUT || { echo "exists: $OUT"; exit 2; }; mkdir -p $OUT
TD=$W/lead/target/sbf-$P-$(basename $S)
ENVV=(HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo
  CARGO_TARGET_DIR=$TD CARGO_NET_OFFLINE=true "CARGO_TARGET_SBPF_SOLANA_SOLANA_RUSTFLAGS=-C link-arg=--threads=4" CARGO_BUILD_JOBS=4)
CMD=($T --manifest-path $W/$S/programs/$P/Cargo.toml --sbf-out-dir $OUT/artifacts --skip-tools-install --offline -j 4 -- --locked)
printf "%s\n" "${ENVV[@]}" > $OUT/env_exact.txt; printf "%s\n" "${CMD[@]}" > $OUT/cmd.txt
( cd $W/$S && cat FROZEN_COMMIT FROZEN_ARCHIVE_SHA256 ) > $OUT/source.txt
$T --version > $OUT/tool_version.txt 2>&1
cd $W/$S
env -i "${ENVV[@]}" "${CMD[@]}"
rc=$?
sha256sum $OUT/artifacts/*.so > $OUT/so.sha256 2>/dev/null; ls -l $OUT/artifacts/*.so > $OUT/so.size 2>/dev/null
rm -rf $TD
exit $rc
