#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
h=stage/proofs/emission/r1-cost-probe
cp terminal_check.rs "$h/src/bin/terminal_check.rs"
COMPARE=1 python3 terminal_six.py
trap 'python3 terminal_six.py' EXIT
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 run --release --offline --locked -j2 --manifest-path "$h/Cargo.toml" --features r1p-check --bin terminal_check -- "${1:?original seed 1 cache}" > six/check.log 2>&1 || { tail -22 six/check.log; exit 1; }
tail -3 six/check.log
