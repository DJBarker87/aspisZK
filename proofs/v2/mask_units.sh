#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$HOME/.local/share/solana/install/active_release/bin:$PATH" CARGO_NET_OFFLINE=true QUERIES=25
export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
mkdir units
python3 mask_units.py
sha256sum -c mask_wide.sha256
cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$PWD/units" --features aspis --tools-version v1.57 --arch v3 -j 3 -- --locked >units/sbf.log 2>&1 || { tail -24 units/sbf.log; exit 1; }
cp units/aspis_r1_cost_probe_program.so units.so
ln -s ../wide/stage2-fixtures units/stage2-fixtures
grep -c 'overflows the maximum' units/sbf.log
sed 's/m=wide/m=units/g;s|holdout/wide|holdout/units|' terminal_domain_peak.sh | bash
