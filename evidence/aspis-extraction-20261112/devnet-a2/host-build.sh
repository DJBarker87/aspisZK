#!/usr/bin/env bash
# Status: target not yet established. Expected work: optimized runner compilation.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/devnet-a2"
export PATH="$HOME/.cargo/bin:$PATH" CARGO_TARGET_DIR="$W/target" CARGO_BUILD_JOBS=2 TMPDIR="$W/tmp"
cd "$W/src/crates/aspis-wallet"
# The separate old-fixture example changes only the expected old verifier hash.
python3 - <<'OLD'
from pathlib import Path
s=Path('examples/devnet_a2.rs').read_text().replace('ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9','6f53dc5a923ad2beecc9ee11f59ce2f1c16ac388a82a5cfcd7855f31994d5890')
# Old-pool migration control only needs a provisioned output lane, not rollover.
s=s.replace('            256\n', '            if before_lane.tree.next_leaf_index == 0 { 1 } else { before_lane.tree.next_leaf_index }\n')
Path('examples/devnet_a2_old.rs').write_text(s)
OLD
cargo +1.94.1 build --release --locked --example devnet_a2 --example devnet_a2_old
sha256sum "$CARGO_TARGET_DIR/release/examples/devnet_a2" Cargo.lock > "$W/binaries.sha256"
