#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$HOME/.local/share/solana/install/active_release/bin:$PATH" CARGO_NET_OFFLINE=true QUERIES=25
export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
unset LOW_CAP DIAG
python3 terminal_split.py
python3 signed.py
mkdir -p split
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --locked --offline -j2 --manifest-path stage/proofs/emission/r1-cost-probe/Cargo.toml --features r1p-check --bin relayer_stage2 >split/host.log 2>&1 || { grep -A8 '^error' split/host.log | head -24; exit 1; }
cp stage2-target/release/relayer_stage2 runner_split
cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$PWD/split" --features aspis --tools-version v1.57 --arch v3 -j 3 -- --locked >split/sbf.log 2>&1 || { tail -14 split/sbf.log; exit 1; }
cp split/aspis_r1_cost_probe_program.so split.so
grep -c 'overflows the maximum' split/sbf.log || true
sed 's/m=shared/m=split/;s/holdout/split/g;s/signed_runner/runner_split/g;s/unset DIAG/export DIAG=1/;s/-strict/-diag/g' holdout.sh | bash
