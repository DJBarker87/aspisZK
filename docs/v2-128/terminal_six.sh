#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$HOME/.local/share/solana/install/active_release/bin:$PATH" CARGO_NET_OFFLINE=true QUERIES=25
export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
unset LOW_CAP DIAG
python3 terminal_six.py
python3 signed.py
mkdir six
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --locked --offline -j2 --manifest-path stage/proofs/emission/r1-cost-probe/Cargo.toml --features r1p-check --bin relayer_stage2 >six/host.log 2>&1 || { grep -A8 '^error' six/host.log | head -24; exit 1; }
cp stage2-target/release/relayer_stage2 runner6
cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$PWD/six" --features aspis --tools-version v1.57 --arch v3 -j 3 -- --locked >six/sbf.log 2>&1 || { tail -14 six/sbf.log; exit 1; }
cp six/aspis_r1_cost_probe_program.so six.so
grep -c 'overflows the maximum' six/sbf.log || true
sed 's/m=shared/m=six/;s/holdout/six/g;s/signed_runner/runner6/g' holdout.sh | bash
