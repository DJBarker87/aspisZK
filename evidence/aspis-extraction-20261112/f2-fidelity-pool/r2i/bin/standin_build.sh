#!/bin/bash
# Status: target not yet established. Time in SBF compilation; test-only.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/f2/r2i
T=/home/dombarker/.local/share/solana/install/releases/3.1.13/solana-release/bin/cargo-build-sbf
cd "$D/standin"
export PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin
export CARGO_TARGET_DIR=$D/target-standin CARGO_BUILD_JOBS=4 CARGO_NET_OFFLINE=true
for mode in none 791 793 decode mismatch error; do
  F2R_MODE=$mode "$T" --manifest-path Cargo.toml --sbf-out-dir "$D/standin-out-v2/$mode" --skip-tools-install --offline -j 4
  sha256sum "$D/standin-out-v2/$mode/f2r_return_standin.so"
done
