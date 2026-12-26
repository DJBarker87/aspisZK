#!/usr/bin/env bash
# Replay existing payments with the signed compute budget fixed below 1.3M.
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH" QUERIES=25 LOW_CAP=1
unset DIAG
test "$(find wide/stage2-fixtures -name '*.bin' | wc -l)" = 8
mkdir limited
cp -r wide/stage2-fixtures limited/
python3 signed.py
grep -q 'transaction(&s, ix.clone(), 1_299_999)?' stage/proofs/emission/r1-cost-probe/src/bin/relayer_stage2.rs
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --locked --offline -j2 --manifest-path stage/proofs/emission/r1-cost-probe/Cargo.toml --features r1p-check --bin relayer_stage2 >limited/host.log 2>&1 || { tail -18 limited/host.log; exit 1; }
cp stage2-target/release/relayer_stage2 runner_limited
sed 's/m=shared/m=wide/;s/holdout/limited/g;s/signed_runner/runner_limited/g' holdout.sh | bash
