#!/usr/bin/env bash
# Run after semantic_wide.sh in the same scratch tree.
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
LOW_CAP=1 python3 signed.py
grep -q '1_299_999' stage/proofs/emission/r1-cost-probe/src/bin/relayer_stage2.rs
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --locked --offline -j2 --manifest-path stage/proofs/emission/r1-cost-probe/Cargo.toml --features r1p-check --bin relayer_stage2 >wide/low.log 2>&1
cp stage2-target/release/relayer_stage2 runner_wide
bash terminal_domain_fill.sh
for f in wide/stage2-fixtures/*.bin; do stage2-target/release/semantic_wide "$f"; done
COUNT=17 SEM12=1 python3 terminal_domain_results.py wide >semantic_wide.csv
cat semantic_wide.csv | cut -d, -f1-5
