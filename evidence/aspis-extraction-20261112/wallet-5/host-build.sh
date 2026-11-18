#!/bin/bash
# Status: target not yet established. Expected work: optimized compilation + wallet unit suite, no proofs.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-5"
export PATH="$HOME/.cargo/bin:$PATH" CARGO_TARGET_DIR="$W/target" CARGO_BUILD_JOBS=2 TMPDIR="$W/tmp"
cd "$W/src/crates/aspis-wallet"
cargo +1.94.1 test --release --locked --lib
cargo +1.94.1 build --release --locked --example redeem
sha256sum "$CARGO_TARGET_DIR/release/examples/redeem" > "$W/binary.sha256"
