#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$HOME/.local/share/solana/install/active_release/bin:$PATH" CARGO_NET_OFFLINE=true QUERIES=25
export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
test -f clean/sampler.rs || cp crates/aspis-r1-cost-probe/src/sampler.rs clean/
unset LOW_CAP DIAG
m=${1:-factor}
python3 "${2:-terminal_factor.py}"
mkdir "$m"
cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$PWD/$m" --features aspis --tools-version v1.57 --arch v3 -j 3 -- --locked >"$m/sbf.log" 2>&1 || { tail -20 "$m/sbf.log"; exit 1; }
cp "$m/aspis_r1_cost_probe_program.so" "$m.so"
grep -c 'overflows the maximum' "$m/sbf.log" || true
cp -r seed1/stage2-fixtures "$m/"
sed "s/m=shared/m=$m/;s/holdout/$m/g;s/signed_runner/runner1/g" holdout.sh | bash
