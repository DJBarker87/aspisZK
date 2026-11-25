#!/usr/bin/env bash
# Status: target not yet established. Read-only source/build inventory.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-1"
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_TARGET_DIR="$W/target-core"
cd "$W/src/crates/aspis-wallet"
sha256sum Cargo.toml Cargo.lock src/*.rs > "$W/final-inputs.sha256"
sha256sum ../aspis-pool-wallet-v1/src/tx_v1_ciphertext_carrier_v2.rs > "$W/reused-carrier.sha256"
cargo +1.94.1 tree --locked -e features -i aspis-r1-cost-probe > "$W/client-features.txt"
cargo +1.94.1 --version > "$W/toolchain.txt"
rustc +1.94.1 -Vv >> "$W/toolchain.txt"
sha256sum "$W/base.tar" "$W/include.tar" > "$W/staged-archives.sha256"
