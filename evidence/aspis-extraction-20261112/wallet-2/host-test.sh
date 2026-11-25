#!/usr/bin/env bash
# Status: target not yet established.
# Expected work: compile wallet dependencies, then small unit tests, no proving.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111"
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_TARGET_DIR="$W/wallet-2/target"
export CARGO_BUILD_JOBS=2
mkdir -p "$W/wallet-2/tmp"
export TMPDIR="$W/wallet-2/tmp"
cd "$W/wallet-2/src/crates/aspis-wallet"
cargo +1.94.1 test --release --lib
