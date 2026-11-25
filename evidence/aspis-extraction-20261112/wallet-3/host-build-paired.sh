#!/usr/bin/env bash
# Status: target not yet established. Expected work: benchmark-driver compilation.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-3"
export PATH="$HOME/.cargo/bin:$PATH" CARGO_TARGET_DIR="$W/target" CARGO_BUILD_JOBS=2 TMPDIR="$W/tmp"
cd "$W/src/crates/aspis-wallet"
cargo +1.94.1 build --release --locked --example paired
sha256sum examples/paired.rs "$W/target/release/examples/paired" > "$W/paired-code.sha256"
