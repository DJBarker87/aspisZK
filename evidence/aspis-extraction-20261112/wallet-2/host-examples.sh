#!/usr/bin/env bash
# Status: target not yet established. Example compilation only.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-2"
mkdir -p "$W/tmp"
export PATH="$HOME/.cargo/bin:$PATH" CARGO_TARGET_DIR="$W/target" CARGO_BUILD_JOBS=2 TMPDIR="$W/tmp"
cd "$W/src/crates/aspis-wallet"
cargo +1.94.1 build --release --locked --examples
