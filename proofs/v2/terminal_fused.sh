#!/usr/bin/env bash
set -eu
export PATH="$HOME/.cargo/bin:$HOME/.local/share/solana/install/active_release/bin:$PATH" CARGO_NET_OFFLINE=true QUERIES=25
export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
unset LOW_CAP
python3 terminal_fused.py
mkdir fused
cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$PWD/fused" --features aspis --tools-version v1.57 --arch v3 -j 3 -- --locked >fused/sbf.log 2>&1 || { tail -20 fused/sbf.log; exit 1; }
cp fused/aspis_r1_cost_probe_program.so fused.so
cp -r split/stage2-fixtures fused/
sed 's/m=shared/m=fused/;s/holdout/fused/g;s/signed_runner/runner_split/g;s/unset DIAG/export DIAG=1/;s/-strict/-diag/g' holdout.sh | bash
