#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
cases=${CASES:-spaced}
h=stage/proofs/emission/r1-cost-probe
cp crates/aspis-r1-cost-probe/src/one_tx.rs "$cases"/before_check.rs
trap 'cp "$cases"/before_check.rs crates/aspis-r1-cost-probe/src/one_tx.rs' EXIT
python3 terminal_domain_check.py
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 run --release --offline --locked -j2 --manifest-path "$h/Cargo.toml" --features r1p-check --bin terminal_check -- "$cases"/stage2-fixtures > "$cases"/check.log 2>&1 || { tail -18 "$cases"/check.log; exit 1; }
tail -1 "$cases"/check.log
