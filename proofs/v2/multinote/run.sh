#!/usr/bin/env bash
# Run in a disposable workspace containing src, pin5, twoin and multinote.
set -euo pipefail
export CARGO_NET_OFFLINE=true RUSTUP_TOOLCHAIN=1.94.1
W=$PWD
run_capped() {
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f 'exit=%x wall=%e rss_kib=%M swaps=%W' "$@"
}
python3 -B multinote/overlay.py src
export CARGO_TARGET_DIR=$W/harness-target
run_capped cargo build -j2 --release --offline --manifest-path driver/Cargo.toml
export CARGO_TARGET_DIR=$W/sbf-target
mkdir -p "$W/out"
run_capped cargo-build-sbf --manifest-path src/programs/twoin-bench/Cargo.toml \
    --sbf-out-dir "$W/out" --tools-version v1.57 --arch v3 --offline -j 2
sha256sum out/twoin_bench.so
run_capped harness-target/release/multinote-driver out/twoin_bench.so | tee measured.txt
run_capped python3 -B multinote/ranks.py
python3 -B multinote/host.py
export CARGO_TARGET_DIR=$W/harness-target
run_capped cargo run --manifest-path src/Cargo.toml --release --offline -j2 \
  -p aspis-statement --features r0,pool-v1-kernel,pool-v1-pair-forest-packed-range-audit,pool-v1-pair-forest-semantic-factor-audit --example near
python3 -B multinote/parents.py
export CARGO_TARGET_DIR=$W/sbf-target
mkdir -p "$W/parents"
run_capped cargo-build-sbf --manifest-path src/programs/twoin-bench/Cargo.toml \
    --sbf-out-dir "$W/parents" --tools-version v1.57 --arch v3 --offline -j 2
sha256sum parents/twoin_bench.so
run_capped harness-target/release/multinote-driver parents/twoin_bench.so | tee parents.txt
run_capped python3 -B multinote/browser.py
python3 -B multinote/folds.py
export CARGO_TARGET_DIR=$W/sbf-target
mkdir -p "$W/folds"
run_capped cargo-build-sbf --manifest-path src/programs/twoin-bench/Cargo.toml \
    --sbf-out-dir "$W/folds" --tools-version v1.57 --arch v3 --offline -j 2
sha256sum folds/twoin_bench.so
run_capped harness-target/release/multinote-driver folds/twoin_bench.so | tee folds.txt
python3 -B multinote/model.py .
python3 -B multinote/openings.py
