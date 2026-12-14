#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
python3 mask_check.py
python3 theta_check.py
cp theta_check.rs stage/proofs/emission/r1-cost-probe/src/bin/
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --locked --offline -j2 --manifest-path stage/proofs/emission/r1-cost-probe/Cargo.toml --features r1p-check --bin theta_check >wide/check.log 2>&1 || { tail -24 wide/check.log; exit 1; }
stage2-target/release/theta_check wide/stage2-fixtures/withdrawal-37-*.bin
