#!/usr/bin/env bash
# Build and run the four Aspis V2 fuzz targets against any reconstructed V2 tree
# (V2-PIN-2 or V2-PIN-3) without modifying the target source tree.
#
# Required environment variables:
#   V2_TREE    Path to the reconstructed V2 tree containing source/{crates,programs}
#   WORK_DIR   Scratch directory for generated Cargo.toml, target cache, and logs
# Optional environment variables:
#   CORPUS_DIR Directory of .bin proof fixtures (default: empty)
#   OUT_DIR    Directory for JSON summary reports (default: $WORK_DIR/results)
#   EXECS      Target iterations per harness (default: 10000000)
#   MAX_SECS   Wall-clock cap per harness in seconds (default: 1800)
#   SEED       Base PRNG seed override (optional)
#   TARGETS    Space-separated list of targets (default: all four)
#   JOBS       Cargo parallel jobs (default: 3)
set -euo pipefail

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
V2_TREE=${V2_TREE:?set V2_TREE to reconstructed V2 tree path}
WORK_DIR=${WORK_DIR:?set WORK_DIR to scratch output directory}
CORPUS_DIR=${CORPUS_DIR:-}
OUT_DIR=${OUT_DIR:-"$WORK_DIR/results"}
EXECS=${EXECS:-10000000}
MAX_SECS=${MAX_SECS:-1800}
JOBS=${JOBS:-3}
TARGETS=${TARGETS:-"fuzz_field_fg fuzz_wire_w24 fuzz_pool_w24 fuzz_retdata_w24"}

BUILD_DIR="$WORK_DIR/fuzz-build"
TARGET_DIR="${CARGO_TARGET_DIR:-$WORK_DIR/target}"
mkdir -p "$BUILD_DIR/src/bin" "$OUT_DIR" "$WORK_DIR/crashes"

cp "$SCRIPT_DIR/src/lib.rs" "$SCRIPT_DIR/src/rng.rs" "$BUILD_DIR/src/"
for t in $TARGETS; do
    cp "$SCRIPT_DIR/src/bin/$t.rs" "$BUILD_DIR/src/bin/$t.rs"
done

cat > "$BUILD_DIR/Cargo.toml" <<EOF
[package]
name = "aspis-v2-fuzz"
version = "0.1.0"
edition = "2021"
publish = false

[workspace]

[dependencies]
aspis-core = { path = "$V2_TREE/source/crates/aspis-core", features = ["r0"] }
aspis-statement = { path = "$V2_TREE/source/crates/aspis-statement", features = ["r0", "pool-v1-kernel"] }
aspis-r1-cost-probe = { path = "$V2_TREE/source/crates/aspis-r1-cost-probe", features = ["optimized-terminal"] }
aspis-pool = { path = "$V2_TREE/source/programs/aspis-pool", features = ["no-entrypoint", "pair-forest-account-evidence", "pair-forest-verifier-lane-invariant-audit", "r1-split-checkpoint", "v7-pair-forest-one-tx-candidate"] }
sha2 = "0.10.8"
solana-program = "=2.3.0"
solana-sdk-ids = "2.2.1"

[profile.release]
opt-level = 3
overflow-checks = true
debug = 1
EOF

run_capped() {
    systemd-run --user --scope -q \
        -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
        /usr/bin/time -f "%x\t%e\t%M\t%W" "$@"
}

echo "=== Building fuzz targets (opt-level=3, overflow-checks=true, -j$JOBS) ==="
BIN_FLAGS=""
for t in $TARGETS; do
    BIN_FLAGS+=" --bin $t"
done
(
    cd "$BUILD_DIR"
    CARGO_TARGET_DIR="$TARGET_DIR" \
        run_capped -o "$OUT_DIR/build.time" \
        cargo +1.94.1 build --release -j "$JOBS" $BIN_FLAGS
) 2>&1 | tee "$OUT_DIR/build.log"

echo "=== Running fuzz targets (execs=$EXECS, max_secs=$MAX_SECS) ==="
for t in $TARGETS; do
    echo "--- $t ---"
    CORPUS_ARGS=()
    if [[ -n "$CORPUS_DIR" && -d "$CORPUS_DIR" ]]; then
        CORPUS_ARGS=(--corpus "$CORPUS_DIR")
    fi
    SEED_ARGS=()
    if [[ -n "${SEED:-}" ]]; then
        SEED_ARGS=(--seed "$SEED")
    fi
    run_capped -o "$OUT_DIR/$t.time" \
        "$TARGET_DIR/release/$t" \
        --execs "$EXECS" \
        --max-secs "$MAX_SECS" \
        --crash-dir "$WORK_DIR/crashes/$t" \
        --json "$OUT_DIR/$t.json" \
        "${CORPUS_ARGS[@]}" \
        "${SEED_ARGS[@]}"
done
echo "=== DONE ==="
