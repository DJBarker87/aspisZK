#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$HOME/.local/share/solana/install/active_release/bin:$PATH" CARGO_NET_OFFLINE=true QUERIES=25
export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
mkdir short
python3 copy_short.py
cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$PWD/short" --features aspis --tools-version v1.57 --arch v3 -j 3 -- --locked >short/sbf.log 2>&1 || { tail -24 short/sbf.log; exit 1; }
cp short/aspis_r1_cost_probe_program.so short.so
ln -s ../wide/stage2-fixtures short/stage2-fixtures
grep -c 'overflows the maximum' short/sbf.log
sed 's/m=wide/m=short/g;s|holdout/wide|holdout/short|' terminal_domain_peak.sh | bash
