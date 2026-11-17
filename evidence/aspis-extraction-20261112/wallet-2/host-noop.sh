#!/usr/bin/env bash
# Status: target not yet established. Ancillary official SPL Noop build only.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-2"
export PATH="$HOME/.cargo/bin:$HOME/.local/share/solana/install/releases/3.1.13/solana-release/bin:$PATH"
export CARGO_TARGET_DIR="$W/target-noop"
export CARGO_BUILD_JOBS=2
cd "$W/noop-source/spl-noop-1.0.0"
cargo-build-sbf --skip-tools-install --sbf-out-dir "$W/artifacts/noop"
sha256sum "$W/spl-noop.crate" "$W/artifacts/noop/"*.so
