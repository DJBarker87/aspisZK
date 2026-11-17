#!/usr/bin/env bash
# Status: target not yet established. Expected work: compilation and focused tests.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-3"
export PATH="$HOME/.cargo/bin:$PATH" CARGO_TARGET_DIR="$W/target" CARGO_BUILD_JOBS=2 TMPDIR="$W/tmp"
cd "$W/src/crates/aspis-wallet"
find src examples -type f -print0 | sort -z | xargs -0 sha256sum > "$W/final-code.sha256"
cargo +1.94.1 test --release --locked --lib
cargo +1.94.1 build --release --locked --examples
sha256sum "$W/target/release/examples/local" "$W/target/release/examples/paired" Cargo.lock > "$W/final-binaries.sha256"
