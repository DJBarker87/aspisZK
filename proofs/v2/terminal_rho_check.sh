#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
h=stage/proofs/emission/r1-cost-probe
export MODE=${MODE:-rho}
trap "python3 terminal_${MODE}.py" EXIT
python3 terminal_rho_check.py
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 run --release --offline --locked -j2 --manifest-path "$h/Cargo.toml" --features r1p-check --bin terminal_check -- inverse/stage2-fixtures > $MODE/check.log 2>&1 || { tail -18 $MODE/check.log; exit 1; }
tail -1 $MODE/check.log
