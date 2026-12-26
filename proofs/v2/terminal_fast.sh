#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$HOME/.local/share/solana/install/active_release/bin:$PATH" CARGO_NET_OFFLINE=true QUERIES=25
export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
test -f clean/sampler.rs || cp crates/aspis-r1-cost-probe/src/sampler.rs clean/
test -f clean/wide_exact.rs || cp crates/aspis-core/src/field/wide_exact.rs clean/
python3 "${2:-terminal_mul.py}"
m=${1:-fast_e}
mkdir "$m"
cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$PWD/$m" --features aspis --tools-version v1.57 --arch v3 -j 3 -- --locked >"$m/sbf.log" 2>&1 || { tail -20 "$m/sbf.log"; exit 1; }
cp "$m/aspis_r1_cost_probe_program.so" "$m.so"
grep -c 'overflows the maximum' "$m/sbf.log" || true
cp -r terminal/stage2-fixtures "$m/"
unset LOW_CAP DIAG
case "$m" in
  fast_e|lazy_e) mode='s/unset DIAG/export DIAG=1/;s/-strict/-diag/g' ;;
  *) mode='' ;;
esac
sed "s/m=shared/m=$m/;s/holdout/$m/g;$mode" holdout.sh | bash
