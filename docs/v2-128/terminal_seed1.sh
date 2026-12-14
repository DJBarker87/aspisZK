#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH" QUERIES=25
unset LOW_CAP DIAG
python3 terminal.py
python3 terminal_digits.py
python3 signed.py
mkdir seed1
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --locked --offline -j2 --manifest-path stage/proofs/emission/r1-cost-probe/Cargo.toml --features r1p-check --bin relayer_stage2 >seed1/host.log 2>&1 || { tail -18 seed1/host.log; exit 1; }
cp stage2-target/release/relayer_stage2 runner1
sed 's/m=shared/m=digits/;s/holdout/seed1/g;s/signed_runner/runner1/g' holdout.sh | bash
