#!/usr/bin/env bash
# Status: target not yet established. Expected work: compilation and wallet unit tests only.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-4"
export PATH="$HOME/.cargo/bin:$PATH" CARGO_TARGET_DIR="$W/target" CARGO_BUILD_JOBS=2 TMPDIR="$W/tmp"
cd "$W/src/crates/aspis-wallet"
cargo +1.94.1 test --release --locked --lib
cargo +1.94.1 build --release --locked --example local
sha256sum "$W/target/release/examples/local" Cargo.lock > "$W/binaries.sha256"
