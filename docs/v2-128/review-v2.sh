#!/usr/bin/env bash
# Aspis V2-PIN-5R reviewer entry point (equivalent to V1's ./review.sh).
#
# Runs locally on macOS or Linux with stable Rust and Python 3.10+, without
# Lean, a build host, network access, or secrets. Operates directly on the
# relocated V2-PIN-5R workspace crates (crates/aspis-core, crates/aspis-statement,
# crates/aspis-r1-cost-probe).
#
# Steps:
#   (a) Run the V2-PIN-5 and V2-PIN-5R2 integrity gates (pin_check5.sh and pin_check7.sh).
#   (b) Check docs/v2-128/review/SHA256SUMS across recorded fixtures, LiteSVM receipts,
#       relocated verifier sources, Cargo.lock, and replay manifests.
#   (c) Replay the recorded LiteSVM receipts (CU per phase, peak, ELF and proof hashes,
#       conservation, negative and mutation counts) against the 1,299,999-CU limit.
#   (d) Build the zero-external-dependency offline native verifier (release mode) from
#       the relocated V2-PIN-5R crates, accept both recorded PIN-5 linked-chain proofs
#       (65,372 B each: transfer occ=0 and withdrawal occ=1), time 31 runs per proof,
#       and reject 80 tampered statement and proof mutations (24 statement, 56 proof).
#   (e) With --sources (or --lean), verify every Lean source hash in docs/v2-128/replay,
#       walk the import graph of every headline target, and check committed #print axioms
#       records against ALLOWLIST.tsv (does not invoke Lean).
#
# Usage:
#   bash docs/v2-128/review-v2.sh [options]
#
# Options:
#   --sources            Also check docs/v2-128/replay Lean source hashes, headline
#                        import graphs, and committed #print axioms logs (no Lean).
#   --lean               Alias for --sources.
#   --work DIR           Persistent build/log directory (reuses Cargo target cache;
#                        default: temporary directory removed on exit unless --keep).
#   --keep               Keep an auto-created temporary directory.
#   -j N                 Cargo parallelism (default: 2).
#   -h, --help           Show this help message.
#
# Environment variables:
#   MEMORY_HIGH          Linux systemd user scope MemoryHigh (default: 6G).
#   MEMORY_MAX           Linux systemd user scope MemoryMax  (default: 8G).
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
V2_DIR="$SCRIPT_DIR"
REPO_ROOT=$(git -C "$V2_DIR" rev-parse --show-toplevel)
REVIEW_DIR="$V2_DIR/review"

WORK=""
KEEP_WORK=0
RUN_SOURCES=0
JOBS=2

usage() {
    awk 'NR==1{next} /^#/{sub(/^# ?/,""); print; next} {exit}' "$0"
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        --sources|--lean) RUN_SOURCES=1; shift ;;
        --work) WORK="${2:?--work requires a directory}"; shift 2 ;;
        --keep) KEEP_WORK=1; shift ;;
        -j|--jobs) JOBS="${2:?-j requires an integer}"; shift 2 ;;
        -h|--help) usage; exit 0 ;;
        *) echo "Unknown option: $1" >&2; usage >&2; exit 2 ;;
    esac
done

now_s() {
    python3 -c 'import time; print(f"{time.monotonic():.2f}")'
}

elapsed_since() {
    python3 -c 'import sys, time; print(f"{time.monotonic() - float(sys.argv[1]):.2f}")' "$1"
}

MEM_HIGH="${MEMORY_HIGH:-6G}"
MEM_MAX="${MEMORY_MAX:-8G}"
USE_SYSTEMD=0
if command -v systemd-run >/dev/null 2>&1 && systemd-run --user --scope -q true >/dev/null 2>&1; then
    USE_SYSTEMD=1
fi

run_capped() {
    if ((USE_SYSTEMD)); then
        systemd-run --user --scope -q -p "MemoryHigh=$MEM_HIGH" -p "MemoryMax=$MEM_MAX" -p MemorySwapMax=0 "$@"
    else
        "$@"
    fi
}

CREATED_WORK=0
if [[ -z "$WORK" ]]; then
    WORK=$(mktemp -d "${TMPDIR:-/tmp}/aspis-v2-review.XXXXXX")
    CREATED_WORK=1
else
    mkdir -p "$WORK"
    WORK=$(cd "$WORK" && pwd)
fi
mkdir -p "$WORK/logs" "$WORK/target"

cleanup() {
    if ((CREATED_WORK && !KEEP_WORK)); then
        rm -rf "$WORK"
    fi
}
trap cleanup EXIT

cd "$REPO_ROOT"

STEP_PIN_STATUS="SKIP"; STEP_PIN_TIME="-"; STEP_PIN_DETAIL="-"
STEP_BLD_STATUS="SKIP"; STEP_BLD_TIME="-"; STEP_BLD_DETAIL="-"
STEP_CHK_STATUS="SKIP"; STEP_CHK_TIME="-"; STEP_CHK_DETAIL="-"
STEP_SRC_STATUS="SKIP"; STEP_SRC_TIME="-"; STEP_SRC_DETAIL="-"
TOTAL_T0=$(now_s)
OVERALL_OK=1

echo "Aspis V2-PIN-5R reviewer check"
echo "Repository:    $REPO_ROOT"
echo "Commit:        $(git -C "$REPO_ROOT" rev-parse --short HEAD)"
echo "Platform:      $(uname -sm)"
echo "Rust cargo:    $(cargo --version)"
echo "Python:        $(python3 --version 2>&1)"
if ((USE_SYSTEMD)); then
    echo "Memory cap:    systemd scope MemoryHigh=$MEM_HIGH MemoryMax=$MEM_MAX MemorySwapMax=0 (-j$JOBS)"
else
    echo "Memory cap:    no systemd user scope detected; running with -j$JOBS"
fi
echo "Workspace:     $WORK"
echo ""

# (a) V2-PIN-5 and V2-PIN-5R2 integrity gates
echo "=== (a) Pin gates (pin_check5.sh and pin_check7.sh) ==="
t0=$(now_s)
if bash "$V2_DIR/pin_check5.sh" "$REPO_ROOT" >"$WORK/logs/pin5.log" 2>&1 \
    && bash "$V2_DIR/pin_check7.sh" "$REPO_ROOT" >"$WORK/logs/pin7.log" 2>&1; then
    s5=$(awk -F': ' '/^=== Summary:/{sub(/ ===$/,"",$2); print $2}' "$WORK/logs/pin5.log" | tail -n1)
    s6=$(awk -F': ' '/^=== Summary:/{sub(/ ===$/,"",$2); print $2}' "$WORK/logs/pin7.log" | tail -n1)
    echo "PASS pin_check5.sh ($s5)"
    echo "PASS pin_check7.sh ($s6)"
    STEP_PIN_STATUS="PASS"
    STEP_PIN_DETAIL="pin5: $s5; pin7: $s6"
else
    cat "$WORK/logs/pin5.log" >&2 || true
    cat "$WORK/logs/pin7.log" >&2 || true
    STEP_PIN_STATUS="FAIL"
    STEP_PIN_DETAIL="pin gate failed"
    OVERALL_OK=0
fi
STEP_PIN_TIME="$(elapsed_since "$t0")s"
echo ""

if [[ "$STEP_PIN_STATUS" != "PASS" ]]; then
    echo "Stopping because pin gates failed." >&2
    exit 1
fi

# (b) Build zero-external-dependency offline native verifier against relocated crates
echo "=== (b) Build native V2-PIN-5R verifier (release, offline, -j$JOBS) ==="
t0=$(now_s)
MANIFEST="$REVIEW_DIR/verify_v2/Cargo.toml"
LOCK_FLAG=()
if [[ -f "$REVIEW_DIR/verify_v2/Cargo.lock" ]]; then
    LOCK_FLAG=(--locked)
fi
if run_capped cargo build --manifest-path "$MANIFEST" --release --offline \
        ${LOCK_FLAG[@]+"${LOCK_FLAG[@]}"} -j"$JOBS" --target-dir "$WORK/target" \
        >"$WORK/logs/build_verifier.log" 2>&1; then
    STEP_BLD_STATUS="PASS"
    STEP_BLD_DETAIL="offline release build (0 external crates)"
    echo "PASS built aspis-v2-review (release, offline, zero external crates)"
else
    tail -n 40 "$WORK/logs/build_verifier.log" >&2
    STEP_BLD_STATUS="FAIL"
    STEP_BLD_DETAIL="see $WORK/logs/build_verifier.log"
    OVERALL_OK=0
fi
STEP_BLD_TIME="$(elapsed_since "$t0")s"
echo ""

# (c)+(d) SHA256SUMS, LiteSVM receipt replay, native proof verification & mutations
if [[ "$STEP_BLD_STATUS" == "PASS" ]]; then
    echo "=== (c) SHA256SUMS, LiteSVM receipt replay, and native proof checks ==="
    t0=$(now_s)
    VERIFIER_BIN="$WORK/target/release/aspis-v2-review"
    if run_capped python3 -B "$REVIEW_DIR/check.py" --verifier-bin "$VERIFIER_BIN" \
            | tee "$WORK/logs/check.log"; then
        STEP_CHK_STATUS="PASS"
        STEP_CHK_DETAIL="hashes, receipts, 2 PIN-5 proofs, 80 mutations rejected"
    else
        STEP_CHK_STATUS="FAIL"
        STEP_CHK_DETAIL="see $WORK/logs/check.log"
        OVERALL_OK=0
    fi
    STEP_CHK_TIME="$(elapsed_since "$t0")s"
    echo ""
fi

# (e) Optional --sources: replay manifest Lean source hashes, import graph, axiom logs
if ((RUN_SOURCES)); then
    echo "=== (d) Lean replay manifest source hashes and import graph (no Lean) ==="
    t0=$(now_s)
    if run_capped python3 -B "$REVIEW_DIR/sources.py" | tee "$WORK/logs/sources.log"; then
        STEP_SRC_STATUS="PASS"
        STEP_SRC_DETAIL="manifest, source hashes, import graph, committed axioms"
    else
        STEP_SRC_STATUS="FAIL"
        STEP_SRC_DETAIL="see $WORK/logs/sources.log"
        OVERALL_OK=0
    fi
    STEP_SRC_TIME="$(elapsed_since "$t0")s"
    echo ""
fi

TOTAL_TIME="$(elapsed_since "$TOTAL_T0")s"
echo "=== Summary (V2-PIN-5R) ==="
printf '%-40s %-6s %9s  %s\n' "Step" "Status" "Time" "Result"
printf '%-40s %-6s %9s  %s\n' "----------------------------------------" "------" "---------" "----------------------------------------"
printf '%-40s %-6s %9s  %s\n' "(a) Pin gates (pin_check5 & pin_check7)" "$STEP_PIN_STATUS" "$STEP_PIN_TIME" "$STEP_PIN_DETAIL"
printf '%-40s %-6s %9s  %s\n' "(b) Native verifier build (offline)" "$STEP_BLD_STATUS" "$STEP_BLD_TIME" "$STEP_BLD_DETAIL"
printf '%-40s %-6s %9s  %s\n' "(c) Hashes, receipts, proofs, mutations" "$STEP_CHK_STATUS" "$STEP_CHK_TIME" "$STEP_CHK_DETAIL"
printf '%-40s %-6s %9s  %s\n' "(d) --sources (Lean manifest & graph)" "$STEP_SRC_STATUS" "$STEP_SRC_TIME" "$STEP_SRC_DETAIL"
printf '%-40s %-6s %9s  %s\n' "Total" "$( ((OVERALL_OK)) && echo PASS || echo FAIL )" "$TOTAL_TIME" "commit $(git -C "$REPO_ROOT" rev-parse --short HEAD)"
echo ""
echo "NOT CHECKED: fresh Lean type checking, SBF ELF rebuilds, and live LiteSVM execution (see docs/v2-128/REVIEW-V2.md)."

if ((OVERALL_OK)); then
    exit 0
else
    exit 1
fi
