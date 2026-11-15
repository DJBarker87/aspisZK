#!/bin/bash
# Status: target not yet established
# Time expected in compilation and the named native differential tests.
set -eu
export PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin
W=/home/dombarker/project-offloads/future-version-20261111
cd "$W/r2i/src-21257e92f27"
export CARGO_TARGET_DIR="$W/r2i/target/native-21257e92f27"
export CARGO_BUILD_JOBS=4 CARGO_NET_OFFLINE=true
mkdir -p "$W/r2i/results/native-2"
cargo +1.94.1 test --release --offline --locked -p aspis-r1-cost-probe-program --features aspis --lib r2i_ -- --nocapture > "$W/r2i/results/native-2/verifier-focused.log" 2>&1
cargo +1.94.1 test --release --offline --locked -p aspis-pool --features r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit --lib r2i_ -- --nocapture > "$W/r2i/results/native-2/pool-focused.log" 2>&1
