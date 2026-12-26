#!/usr/bin/env bash
# Start in the disposable build directory with an instrumented source/ tree.
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_TARGET_DIR="$PWD/target"
scope=(systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0)
printf 'target\texit\twall_s\trss_kib\tswap\n' >native.tsv
run() {
    local label=$1
    shift
    "${scope[@]}" /usr/bin/time -a -o native.tsv -f "$label\t%x\t%e\t%M\t%W" "$@"
}
# Compilation first, then a single attempt including proof generation and rank guards.
run build cargo +1.94.1 build --manifest-path source/Cargo.toml --release --locked --offline \
    -j3 -p aspis-r1-cost-probe --features r1p-check,aspis,deterministic-test-seed --example prover13
run withdrawal target/release/examples/prover13 > withdrawal.txt
cat withdrawal.txt
