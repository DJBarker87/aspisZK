#!/usr/bin/env bash
# In a fresh rank25 scratch copy. Run under a memory-limited systemd scope.
set -euo pipefail
export PATH="$HOME/.cargo/bin:$HOME/.local/share/solana/install/active_release/bin:$PATH" CARGO_NET_OFFLINE=true QUERIES=25
export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
unset LOW_CAP DIAG
mkdir -p clean
for f in one_tx weights; do
  test -f clean/$f.rs || cp crates/aspis-r1-cost-probe/src/$f.rs clean/
done
python3 terminal.py
python3 signed2.py
mkdir -p terminal
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --locked --offline -j2 --manifest-path stage/proofs/emission/r1-cost-probe/Cargo.toml --features r1p-check --bin relayer_stage2 > terminal/host.log 2>&1 || { grep -A10 '^error' terminal/host.log|head -50; exit 1; }
cp stage2-target/release/relayer_stage2 signed_runner
cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$PWD/terminal" --features aspis --tools-version v1.57 --arch v3 -j 3 -- --locked >terminal/sbf.log 2>&1 || { tail -20 terminal/sbf.log; exit 1; }
if grep "overflows the maximum" terminal/sbf.log | grep -E "final_sumcheck_checks|equality_tables|query_weight_mle|mle_at"; then exit 1; fi
cp terminal/aspis_r1_cost_probe_program.so terminal.so
sed 's/m=shared/m=terminal/;s/holdout/terminal/g;s/unset DIAG/export DIAG=1/;s/-strict/-diag/g' holdout.sh | bash
