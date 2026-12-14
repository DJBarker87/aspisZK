#!/usr/bin/env bash
set -euo pipefail
name=${1:-five}
export PATH="$HOME/.cargo/bin:$HOME/.local/share/solana/install/active_release/bin:$PATH" CARGO_NET_OFFLINE=true
export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
# verifier::PROOF_BYTES is the compact size; one_tx::format::PROOF_BYTES is 102763.
sed -i 's/PROOF_BYTES==100183/PROOF_BYTES==102039/' programs/r1-cost-probe/src/lib.rs
sed -i 's/^#\[cfg(feature="prover")\] pub mod point_verify;/pub mod point_verify;/' crates/aspis-r1-cost-probe/src/lib.rs
mkdir -p "$name"
cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$PWD/$name" --features aspis --tools-version v1.57 --arch v3 -j 3 -- --locked >"$name/sbf.log" 2>&1 || { grep -A6 '^error' "$name/sbf.log"|head -42; tail -6 "$name/sbf.log"; exit 1; }
cp "$name/aspis_r1_cost_probe_program.so" "$name.so"
grep -c 'overflows the maximum' "$name/sbf.log" || true
