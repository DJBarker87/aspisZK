#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
python3 mask_check.py
python3 theta_check.py
python3 copy_rank.py
python3 copy_check.py
cp copy_rank.rs stage/proofs/emission/r1-cost-probe/src/bin/
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --locked --offline -j2 --manifest-path stage/proofs/emission/r1-cost-probe/Cargo.toml --features r1p-check --bin copy_rank >wide/check.log 2>&1 || { tail -24 wide/check.log; exit 1; }
stage2-target/release/copy_rank wide/stage2-fixtures/withdrawal-37-*.bin
