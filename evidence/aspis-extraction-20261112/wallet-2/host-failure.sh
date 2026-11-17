#!/usr/bin/env bash
# Status: target not yet established. Compile and run one real-entry failure test,
# then compile the local example. The planted reservation prevents proof generation.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111"
export PATH="$HOME/.cargo/bin:$PATH" CARGO_TARGET_DIR="$W/wallet-2/target" CARGO_BUILD_JOBS=2
mkdir -p "$W/wallet-2/tmp"
export TMPDIR="$W/wallet-2/tmp"
cd "$W/wallet-2/src/crates/aspis-wallet"
cargo +1.94.1 test --release --locked --lib r2_real_os_entry_nonce_refusal
cargo +1.94.1 build --release --locked --example local
