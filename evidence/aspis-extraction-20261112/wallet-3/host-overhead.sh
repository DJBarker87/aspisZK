#!/usr/bin/env bash
# Status: target not yet established. Expected work: tiny driver compilation,
# then prover-free key generation, secure retention, ledger/inventory fsync only.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-3"
export PATH="$HOME/.cargo/bin:$PATH" CARGO_TARGET_DIR="$W/target" CARGO_BUILD_JOBS=2 TMPDIR="$W/tmp"
cd "$W/src/crates/aspis-wallet"
cargo +1.94.1 test --release --locked --lib wallet_only_overhead_without_prover -- --ignored --nocapture
