#!/usr/bin/env bash
# Run after theta_pair.sh in the same scratch tree.
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
LOW_CAP=1 python3 signed.py
grep -q '1_299_999' stage/proofs/emission/r1-cost-probe/src/bin/relayer_stage2.rs
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --locked --offline -j2 --manifest-path stage/proofs/emission/r1-cost-probe/Cargo.toml --features r1p-check --bin relayer_stage2 >wide/low.log 2>&1
cp stage2-target/release/relayer_stage2 runner_low
mv runner_low runner_wide
# Only generate the seven additional proof files with the original prover.
sed '/^export QUERIES=/,$d' terminal_domain_fill.sh | bash
bash theta_horner.sh
sha256sum -c theta.sha256
python3 mask_check.py
python3 theta_check.py
python3 copy_rank.py
cp copy_rank.rs stage/proofs/emission/r1-cost-probe/src/bin/
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --locked --offline -j2 --manifest-path stage/proofs/emission/r1-cost-probe/Cargo.toml --features r1p-check --bin copy_rank >wide/rank.log 2>&1
bash theta_replay.sh
