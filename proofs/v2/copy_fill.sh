#!/usr/bin/env bash
# Run after copy_shared.sh in the same scratch tree.
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
LOW_CAP=1 python3 signed.py
grep -q '1_299_999' stage/proofs/emission/r1-cost-probe/src/bin/relayer_stage2.rs
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --locked --offline -j2 --manifest-path stage/proofs/emission/r1-cost-probe/Cargo.toml --features r1p-check --bin relayer_stage2 >wide/low.log 2>&1
cp stage2-target/release/relayer_stage2 runner_low
mv runner_low runner_wide
# Only generate the seven additional proof files with the original prover.
sed '/^export QUERIES=/,$d' terminal_domain_fill.sh | bash
