#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH" QUERIES=25
unset LOW_CAP DIAG
python3 terminal_domain_guard.py
mkdir -p spaced
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --locked --offline -j2 --manifest-path stage/proofs/emission/r1-cost-probe/Cargo.toml --features r1p-check --bin relayer_stage2 >spaced/host.log 2>&1 || { grep -A8 '^error' spaced/host.log |head -24; exit 1; }
cp stage2-target/release/relayer_stage2 runner_spaced
sed 's/m=shared/m=domain/;s/holdout/spaced/g;s/signed_runner/runner_spaced/g;s/unset DIAG/export DIAG=1/;s/-strict/-diag/g' holdout.sh | bash
