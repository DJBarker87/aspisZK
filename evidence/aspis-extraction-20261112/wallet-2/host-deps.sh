#!/usr/bin/env bash
# Status: target not yet established. Compilation/setup only, no proof generation.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-2"
export PATH="$HOME/.cargo/bin:$HOME/.local/share/solana/install/active_release/bin:$PATH"
python3 -m venv "$W/venv"
"$W/venv/bin/pip" install solders==0.27.1
mkdir -p "$W/noop-source"
curl -fsSL https://crates.io/api/v1/crates/spl-noop/1.0.0/download -o "$W/spl-noop.crate"
tar xf "$W/spl-noop.crate" -C "$W/noop-source"
cat "$W/noop-source/spl-noop-1.0.0/src/lib.rs"
