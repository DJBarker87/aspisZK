#!/usr/bin/env bash
# Run after mask_wide.sh in the same scratch tree.
# The replay script uses the same eight proof files with the cheaper verifier.
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
LOW_CAP=1 python3 signed.py
grep -q '1_299_999' stage/proofs/emission/r1-cost-probe/src/bin/relayer_stage2.rs
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --locked --offline -j2 --manifest-path stage/proofs/emission/r1-cost-probe/Cargo.toml --features r1p-check --bin relayer_stage2 >wide/low.log 2>&1
cp stage2-target/release/relayer_stage2 runner_wide
bash terminal_domain_fill.sh
for f in wide/stage2-fixtures/*.bin; do stage2-target/release/mask_check "$f"; done
COUNT=17 SEM12=mask python3 terminal_domain_results.py wide >mask_wide.csv
cat mask_wide.csv | cut -d, -f1-5
bash mask_units.sh
bash mask_replay.sh
