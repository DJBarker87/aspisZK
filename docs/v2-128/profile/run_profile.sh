#!/usr/bin/env bash
# End-to-end Aspis V2 ASQ2 per-phase CU profiling driver (LiteSVM, signed tx).
#
# Runs:
#   1. Uninstrumented pinned ELFs under the strict 1,299,999-CU limit ("baseline").
#   2. Phase-instrumented ELFs (built via build.sh) under a 1,400,000-CU diagnostic
#      budget ("observed") to capture adjacent `0x42494e43` marker readings.
#   3. phases.py to produce raw and marker-overhead-corrected (net) CU tables.
#
# Required env:
#   V2_TREE        Reconstructed V2 tree containing source/{crates,programs}
#   PINNED_ELFS    Directory containing pinned aspis_pool.so & aspis_r1_cost_probe_program.so
#   NOOP_ELF       Path to spl_noop.so
#   SIM_SIGNER     Path to simulator keypair (read-only)
#   CACHE_DIR      Proof cache directory containing genesis-*.bin fixtures
#   WORK_DIR       Scratch directory for instrumented build, logs, and outputs
#   DRIVER_BIN     Prebuilt or freshly compiled v2_profile_driver binary
set -euo pipefail

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
V2_TREE=${V2_TREE:?set V2_TREE}
PINNED_ELFS=${PINNED_ELFS:?set PINNED_ELFS}
NOOP_ELF=${NOOP_ELF:?set NOOP_ELF}
SIM_SIGNER=${SIM_SIGNER:?set SIM_SIGNER}
CACHE_DIR=${CACHE_DIR:?set CACHE_DIR}
WORK_DIR=${WORK_DIR:?set WORK_DIR}
DRIVER_BIN=${DRIVER_BIN:?set DRIVER_BIN}
PROF_ELFS="$WORK_DIR/prof-elfs"
MEASUREMENTS="$WORK_DIR/measurements.txt"

mkdir -p "$WORK_DIR" "$PROF_ELFS"
rm -f "$MEASUREMENTS"

V2_TREE="$V2_TREE" OUT_DIR="$PROF_ELFS" WORK_DIR="$WORK_DIR" bash "$SCRIPT_DIR/build.sh"

run_capped() {
    systemd-run --user --scope -q \
        -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
        /usr/bin/time -f "%x\t%e\t%M\t%W" "$@"
}

echo "=== Baseline (pinned uninstrumented ELFs, strict 1,299,999 CU) ==="
SIM_SIGNER="$SIM_SIGNER" run_capped -o "$WORK_DIR/baseline.time" \
    "$DRIVER_BIN" \
    "$PINNED_ELFS/aspis_pool.so" \
    "$PINNED_ELFS/aspis_r1_cost_probe_program.so" \
    "$NOOP_ELF" \
    "$WORK_DIR/baseline.json" \
    "$CACHE_DIR" \
    baseline 1299999 "$MEASUREMENTS"

echo "=== Observed (instrumented ELFs, 1,400,000 CU diagnostic budget) ==="
SIM_SIGNER="$SIM_SIGNER" run_capped -o "$WORK_DIR/observed.time" \
    "$DRIVER_BIN" \
    "$PROF_ELFS/aspis_pool.so" \
    "$PROF_ELFS/aspis_r1_cost_probe_program.so" \
    "$NOOP_ELF" \
    "$WORK_DIR/observed.json" \
    "$CACHE_DIR" \
    observed 1400000 "$MEASUREMENTS"

echo "=== Per-phase CU summary ==="
python3 "$SCRIPT_DIR/phases.py" "$MEASUREMENTS" | tee "$WORK_DIR/profile_table.md"
sha256sum "$PINNED_ELFS/aspis_pool.so" "$PINNED_ELFS/aspis_r1_cost_probe_program.so" \
    "$PROF_ELFS/aspis_pool.so" "$PROF_ELFS/aspis_r1_cost_probe_program.so" \
    | tee "$WORK_DIR/programs.sha256"
