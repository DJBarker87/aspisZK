#!/bin/bash
# Status: target not yet established. Time expected in SBF compilation.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/hb
export PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin
cd "$D/src-d634"
T=/home/dombarker/.local/share/solana/install/releases/3.1.13/solana-release/bin/cargo-build-sbf
mkdir -p "$D/meas-elf"
env CARGO_TARGET_DIR="$D/target-verifier-d634" CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4 CARGO_TARGET_SBPF_SOLANA_SOLANA_RUSTFLAGS='-C link-arg=--threads=4' ASPIS_R1_POOL_PROGRAM_ID=37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt ASPIS_R1_REGISTRY_PROGRAM_ID=9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q "$T" --manifest-path "$D/src-d634/programs/r1-cost-probe/Cargo.toml" --sbf-out-dir "$D/meas-elf" --features aspis --skip-tools-install --offline -j 4 -- --locked > "$D/meas-build.log" 2>&1
sha256sum "$D/meas-elf/"*.so
rm -rf "$D/target-verifier-d634"
