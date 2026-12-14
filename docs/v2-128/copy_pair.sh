#!/usr/bin/env bash
# Start with the paired theta tree. Use an empty fixture cache.
set -euo pipefail
export PATH="$HOME/.cargo/bin:$HOME/.local/share/solana/install/active_release/bin:$PATH" CARGO_NET_OFFLINE=true QUERIES=25
export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
unset LOW_CAP DIAG
mkdir -p domain wide
python3 copy_pair.py
python3 copy_layout.py
python3 signed.py
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --locked --offline -j2 --manifest-path stage/proofs/emission/r1-cost-probe/Cargo.toml --features r1p-check --bin relayer_stage2 >wide/host.log 2>&1 || { grep -A8 '^error' wide/host.log |head -32; exit 1; }
cp stage2-target/release/relayer_stage2 runner_wide
cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$PWD/wide" --features aspis --tools-version v1.57 --arch v3 -j 3 -- --locked >wide/sbf.log 2>&1 || { tail -20 wide/sbf.log; exit 1; }
if grep -E 'wide_round.*overflows|terminal_v2.*overflows' wide/sbf.log; then exit 1; fi
cp wide/aspis_r1_cost_probe_program.so wide.so
if ! bash terminal_domain_peak.sh; then
    grep -q '^FAIL .*cu=1400000 .*exceeded CUs meter' wide-spl-peak.log || exit 1
    test "$(find wide/stage2-fixtures -name '*.bin' | wc -l)" = 1
    echo "Unshared withdrawal exceeded the budget. Retained the proof for copy_shared.sh."
fi
