#!/usr/bin/env bash
# Compare one complete proof against the previous full-memory host encoder.
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH" QUERIES=25
unset LOW_CAP DIAG NATIVE
mkdir rebuilt
python3 terminal_domain_chunks.py
trap 'cp clean/host_commitment.rs crates/aspis-r1-cost-probe/src/host_commitment.rs' EXIT
python3 signed.py
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --locked --offline -j2 --manifest-path stage/proofs/emission/r1-cost-probe/Cargo.toml --features r1p-check --bin relayer_stage2 >rebuilt/host.log 2>&1 || { tail -20 rebuilt/host.log; exit 1; }
cp stage2-target/release/relayer_stage2 runner_rebuilt
sed 's/for asset in spl sol/for asset in spl/;s/m=shared/m=reduce/;s/holdout/rebuilt/g;s/signed_runner/runner_rebuilt/g;s/-strict/-peak/g;s/json" >/json" --cpi-only >/;s/ = 4$/ = 1/' holdout.sh | bash
cmp rebuilt/stage2-fixtures/withdrawal-37-*.bin spaced/stage2-fixtures/withdrawal-37-*.bin
sha256sum rebuilt/stage2-fixtures/withdrawal-37-*.bin
