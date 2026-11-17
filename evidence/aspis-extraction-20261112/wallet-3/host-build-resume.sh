#!/usr/bin/env bash
# Status: target not yet established. Expected work: local-driver compilation.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-3"
export PATH="$HOME/.cargo/bin:$PATH" CARGO_TARGET_DIR="$W/target" CARGO_BUILD_JOBS=2 TMPDIR="$W/tmp"
cd "$W/src/crates/aspis-wallet"
cargo +1.94.1 build --release --locked --example local
sha256sum examples/local.rs examples/local_rpc.py "$W/target/release/examples/local" > "$W/resume-code.sha256"
