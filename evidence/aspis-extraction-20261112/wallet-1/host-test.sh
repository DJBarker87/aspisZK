#!/usr/bin/env bash
# Status: target not yet established.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111"
cd "$W/wallet-1/src/crates/aspis-wallet"
export CARGO_TARGET_DIR="$W/wallet-1/target-core"
export CARGO_BUILD_JOBS=2
# Expected time: dependency compilation, then small wallet unit tests; no prover
# invocation or finite-field elimination in this attempt.
export PATH="$HOME/.cargo/bin:$PATH"
cargo +1.94.1 test --release --lib
