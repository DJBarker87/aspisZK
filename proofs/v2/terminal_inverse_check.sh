#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
h=stage/proofs/emission/r1-cost-probe
cp terminal_inverse_check.rs "$h/src/bin/terminal_check.rs"
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 run --release --offline --locked -j2 --manifest-path "$h/Cargo.toml" --features r1p-check --bin terminal_check -- seed1/stage2-fixtures > inverse/check.log 2>&1 || { tail -18 inverse/check.log; exit 1; }
tail -1 inverse/check.log
