#!/usr/bin/env bash
# Build phase-instrumented SBF v3 ELFs for Aspis V2 ASQ2 profiling from a
# disposable copy of V2_TREE/source (leaves V2_TREE untouched).
#
# Required env:
#   V2_TREE   Reconstructed V2 tree containing source/{crates,programs}
#   OUT_DIR   Output directory for instrumented .so ELFs
#   WORK_DIR  Scratch directory for the instrumented source copy
# Optional env:
#   SBF_TARGET_DIR  Shared cargo-build-sbf target cache directory
#   JOBS            Parallel cargo jobs (default: 3)
set -euo pipefail

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
V2_TREE=${V2_TREE:?set V2_TREE}
OUT_DIR=${OUT_DIR:?set OUT_DIR}
WORK_DIR=${WORK_DIR:?set WORK_DIR}
JOBS=${JOBS:-3}
PROF_SRC="$WORK_DIR/prof-source"

mkdir -p "$OUT_DIR" "$WORK_DIR"
rm -rf "$PROF_SRC"
cp -a "$V2_TREE/source" "$PROF_SRC"

python3 "$SCRIPT_DIR/overlay_profile.py" "$PROF_SRC"

run_capped() {
    systemd-run --user --scope -q \
        -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
        /usr/bin/time -f "%x\t%e\t%M\t%W" "$@"
}

export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
if [[ -n "${SBF_TARGET_DIR:-}" ]]; then
    export CARGO_TARGET_DIR="$SBF_TARGET_DIR"
fi

echo "=== Building instrumented verifier SBF v3 ELF ==="
(
    cd "$PROF_SRC"
    run_capped -o "$OUT_DIR/verifier_sbf.time" \
        cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml \
        --sbf-out-dir "$OUT_DIR" \
        --features aspis --tools-version v1.57 --arch v3 -j "$JOBS" -- --locked
) 2>&1 | tee "$OUT_DIR/verifier_sbf.log"

echo "=== Building instrumented Pool SBF v3 ELF ==="
(
    cd "$PROF_SRC"
    run_capped -o "$OUT_DIR/pool_sbf.time" \
        cargo-build-sbf --manifest-path programs/aspis-pool/Cargo.toml \
        --sbf-out-dir "$OUT_DIR" \
        --features v7-pair-forest-one-tx-candidate,r1-split-checkpoint \
        --tools-version v1.57 --arch v3 -j "$JOBS" -- --locked
) 2>&1 | tee "$OUT_DIR/pool_sbf.log"

sha256sum "$OUT_DIR/aspis_r1_cost_probe_program.so" "$OUT_DIR/aspis_pool.so" | tee "$OUT_DIR/profile_elfs.sha256"
