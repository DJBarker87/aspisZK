#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$HOME/.local/share/solana/install/active_release/bin:$PATH" CARGO_NET_OFFLINE=true QUERIES=25
export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
mkdir horner
python3 theta_horner.py
cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$PWD/horner" --features aspis --tools-version v1.57 --arch v3 -j 3 -- --locked >horner/sbf.log 2>&1 || { tail -24 horner/sbf.log; exit 1; }
cp horner/aspis_r1_cost_probe_program.so horner.so
ln -s ../wide/stage2-fixtures horner/stage2-fixtures
grep -c 'overflows the maximum' horner/sbf.log
sed 's/m=wide/m=horner/g;s|holdout/wide|holdout/horner|' terminal_domain_peak.sh | bash
