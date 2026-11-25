#!/usr/bin/env bash
# Status: target not yet established. One final complete release unit replay
# after the new guard plants passed. No proof generation except a deliberately
# refused real-entry reservation; no broadcast or arithmetic release gate here.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-2"
mkdir -p "$W/tmp"
export PATH="$HOME/.cargo/bin:$PATH" CARGO_TARGET_DIR="$W/target" CARGO_BUILD_JOBS=2 TMPDIR="$W/tmp"
cd "$W/src/crates/aspis-wallet"
cargo +1.94.1 test --release --locked --lib
cargo +1.94.1 metadata --locked --format-version 1 > "$W/cargo-metadata.json"
rustc +1.94.1 --version
