#!/usr/bin/env bash
# Aspis V2 reviewer entry point (on-chain V2-PIN-5, client V2-PIN-5R9).
#
# Runs locally on macOS or Linux with stable Rust and Python 3.10+, without
# Lean, a build host, network access, or secrets. Operates directly on the
# relocated workspace crates (crates/aspis-core, crates/aspis-statement,
# crates/aspis-r1-cost-probe) and the bundled devnet5 receipt under
# docs/v2-128/review/verify_v2/devnet5/.
#
# Steps:
#   (a) Run the V2-PIN-5 (pin_check5.sh) and V2-PIN-5R9 (pin_check15.sh) gates.
#   (b) Cross-check the pinned ELF hashes across pin5/pin5-elf.tsv,
#       pin15/artifacts.tsv, and the bundled devnet5 receipts.
#   (c) Build the zero-external-dependency offline native verifier (release mode)
#       from docs/v2-128/review/verify_v2/ against the workspace crates.
#   (d) Run review/check.py: verify all 52 SHA256SUMS, devnet5 receipt
#       consistency (4 program IDs, 8-payment matrix, 12 rejected attacks,
#       authorities, lamport reconciliation), recorded LiteSVM receipts, both
#       V2-PIN-5 linked-chain proofs (65,372 B each), and 80 rejected mutations.
#   (e) With --sources (or --lean), verify every Lean source hash in
#       docs/v2-128/replay, walk the import graph of every headline target, and
#       check committed #print axioms records against ALLOWLIST.tsv (no Lean).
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

CURRENT_ONCHAIN_PIN="V2-PIN-5"
CURRENT_CLIENT_PIN="V2-PIN-5R9"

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

STEP_PIN5_STATUS="SKIP"; STEP_PIN5_TIME="-"; STEP_PIN5_DETAIL="-"
STEP_PIN15_STATUS="SKIP"; STEP_PIN15_TIME="-"; STEP_PIN15_DETAIL="-"
STEP_ELF_STATUS="SKIP"; STEP_ELF_TIME="-"; STEP_ELF_DETAIL="-"
STEP_BLD_STATUS="SKIP"; STEP_BLD_TIME="-"; STEP_BLD_DETAIL="-"
STEP_CHK_STATUS="SKIP"; STEP_CHK_TIME="-"; STEP_CHK_DETAIL="-"
STEP_SRC_STATUS="SKIP"; STEP_SRC_TIME="-"; STEP_SRC_DETAIL="-"
TOTAL_T0=$(now_s)
OVERALL_OK=1

echo "Aspis V2 reviewer check (on-chain $CURRENT_ONCHAIN_PIN, client $CURRENT_CLIENT_PIN)"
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

# (a1) On-chain pin gate: V2-PIN-5 (pin_check5.sh)
echo "=== (a) Pin gate: $CURRENT_ONCHAIN_PIN (pin_check5.sh) ==="
t0=$(now_s)
if bash "$V2_DIR/pin_check5.sh" "$REPO_ROOT" >"$WORK/logs/pin5.log" 2>&1; then
    s5=$(awk -F': ' '/^=== Summary:/{sub(/ ===$/,"",$2); print $2}' "$WORK/logs/pin5.log" | tail -n1)
    echo "PASS pin_check5.sh ($s5)"
    STEP_PIN5_STATUS="PASS"
    STEP_PIN5_DETAIL="$s5"
else
    cat "$WORK/logs/pin5.log" >&2 || true
    STEP_PIN5_STATUS="FAIL"
    STEP_PIN5_DETAIL="see $WORK/logs/pin5.log"
    OVERALL_OK=0
fi
STEP_PIN5_TIME="$(elapsed_since "$t0")s"
echo ""

# (a2) Client pin gate: V2-PIN-5R9 (pin_check15.sh)
echo "=== (b) Pin gate: $CURRENT_CLIENT_PIN (pin_check15.sh) ==="
t0=$(now_s)
if bash "$V2_DIR/pin_check15.sh" "$REPO_ROOT" >"$WORK/logs/pin15.log" 2>&1; then
    s15=$(awk -F': ' '/^=== Summary:/{sub(/ ===$/,"",$2); print $2}' "$WORK/logs/pin15.log" | tail -n1)
    echo "PASS pin_check15.sh ($s15)"
    STEP_PIN15_STATUS="PASS"
    STEP_PIN15_DETAIL="$s15"
else
    cat "$WORK/logs/pin15.log" >&2 || true
    STEP_PIN15_STATUS="FAIL"
    STEP_PIN15_DETAIL="see $WORK/logs/pin15.log"
    OVERALL_OK=0
fi
STEP_PIN15_TIME="$(elapsed_since "$t0")s"
echo ""

# (b) ELF hash check against pinned build manifests and bundled devnet5 receipt
echo "=== (c) ELF hash check (pin5-elf.tsv, pin15/artifacts.tsv, devnet5) ==="
t0=$(now_s)
if python3 -B - "$REPO_ROOT" >"$WORK/logs/elf.log" 2>&1 <<'PY'
import csv, json, sys
from pathlib import Path

root = Path(sys.argv[1])
v2 = root / "docs/v2-128"
with (v2 / "pin5/pin5-elf.tsv").open() as f:
    pin5 = {r["artifact"]: (int(r["bytes"]), r["sha256"]) for r in csv.DictReader(f, delimiter="\t")}
with (v2 / "pin15/artifacts.tsv").open() as f:
    pin15 = {r["file"]: (int(r["bytes"]), r["sha256"]) for r in csv.DictReader(f, delimiter="\t")}
ev = json.loads((v2 / "review/verify_v2/devnet5/devnet5_evidence.json").read_text())

assert pin15["aspis_r1_cost_probe_program.so"] == pin5["aspis_r1_cost_probe_program.so"], "verifier mismatch pin15 vs pin5"
assert pin15["aspis_pool.so"] == pin5["aspis_pool.so"], "pool mismatch pin15 vs pin5"
assert ev["programs"]["aspis_pool"]["elf_sha256"] == pin5["aspis_pool.so"][1], "devnet5 pool ELF mismatch"
assert ev["programs"]["aspis_pool"]["elf_bytes"] == pin5["aspis_pool.so"][0], "devnet5 pool bytes mismatch"
assert ev["programs"]["aspis_registry"]["elf_sha256"] == pin15["aspis_registry.so"][1], "devnet5 registry ELF mismatch"
assert ev["programs"]["aspis_upload"]["elf_sha256"] == pin15["aspis_upload.so"][1], "devnet5 upload ELF mismatch"
assert ev["programs"]["aspis_r1_cost_probe_program"]["elf_bytes"] == pin5["aspis_r1_cost_probe_program.so"][0], "devnet5 verifier bytes mismatch"

for name in ("aspis_r1_cost_probe_program.so", "aspis_pool.so", "aspis_registry.so", "aspis_upload.so"):
    b, h = pin15[name]
    print(f"PASS {name}: {b} B, sha256={h}")
print(f"PASS devnet5 verifier ID-bound: {ev['programs']['aspis_r1_cost_probe_program']['elf_bytes']} B, sha256={ev['programs']['aspis_r1_cost_probe_program']['elf_sha256_id_bound']}")
PY
then
    cat "$WORK/logs/elf.log"
    STEP_ELF_STATUS="PASS"
    STEP_ELF_DETAIL="4 canonical ELFs + devnet5 ID-bound verifier match"
else
    cat "$WORK/logs/elf.log" >&2 || true
    STEP_ELF_STATUS="FAIL"
    STEP_ELF_DETAIL="see $WORK/logs/elf.log"
    OVERALL_OK=0
fi
STEP_ELF_TIME="$(elapsed_since "$t0")s"
echo ""

if [[ "$STEP_PIN5_STATUS" != "PASS" || "$STEP_PIN15_STATUS" != "PASS" || "$STEP_ELF_STATUS" != "PASS" ]]; then
    echo "Stopping because pin or ELF hash gates failed." >&2
    exit 1
fi

# (c) Build zero-external-dependency offline native verifier against workspace crates
echo "=== (d) Build native verifier (release, offline, -j$JOBS) ==="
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

# (d) SHA256SUMS, ELF/devnet5 receipt checks, LiteSVM receipt replay, native proof checks
if [[ "$STEP_BLD_STATUS" == "PASS" ]]; then
    echo "=== (e) SHA256SUMS, devnet5 receipt, LiteSVM replay, native proofs ==="
    t0=$(now_s)
    VERIFIER_BIN="$WORK/target/release/aspis-v2-review"
    if run_capped python3 -B "$REVIEW_DIR/check.py" --verifier-bin "$VERIFIER_BIN" \
            | tee "$WORK/logs/check.log"; then
        STEP_CHK_STATUS="PASS"
        STEP_CHK_DETAIL="52 hashes, devnet5, receipts, 2 proofs, 80 mutations"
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
    echo "=== (f) Lean replay manifest source hashes and import graph (no Lean) ==="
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
echo "=== Summary ($CURRENT_ONCHAIN_PIN / $CURRENT_CLIENT_PIN) ==="
printf '%-40s %-6s %9s  %s\n' "Check" "Status" "Time" "Result"
printf '%-40s %-6s %9s  %s\n' "----------------------------------------" "------" "---------" "----------------------------------------"
printf '%-40s %-6s %9s  %s\n' "On-chain pin (pin_check5.sh)" "$STEP_PIN5_STATUS" "$STEP_PIN5_TIME" "$STEP_PIN5_DETAIL"
printf '%-40s %-6s %9s  %s\n' "Client pin (pin_check15.sh)" "$STEP_PIN15_STATUS" "$STEP_PIN15_TIME" "$STEP_PIN15_DETAIL"
printf '%-40s %-6s %9s  %s\n' "ELF hashes (pin5, pin15, devnet5)" "$STEP_ELF_STATUS" "$STEP_ELF_TIME" "$STEP_ELF_DETAIL"
printf '%-40s %-6s %9s  %s\n' "Native verifier build (offline)" "$STEP_BLD_STATUS" "$STEP_BLD_TIME" "$STEP_BLD_DETAIL"
printf '%-40s %-6s %9s  %s\n' "Hashes, devnet5, receipts, mutations" "$STEP_CHK_STATUS" "$STEP_CHK_TIME" "$STEP_CHK_DETAIL"
printf '%-40s %-6s %9s  %s\n' "--sources (Lean manifest & graph)" "$STEP_SRC_STATUS" "$STEP_SRC_TIME" "$STEP_SRC_DETAIL"
printf '%-40s %-6s %9s  %s\n' "Total" "$( ((OVERALL_OK)) && echo PASS || echo FAIL )" "$TOTAL_TIME" "commit $(git -C "$REPO_ROOT" rev-parse --short HEAD)"
echo ""
echo "NOT CHECKED: fresh Lean type checking, SBF ELF rebuilds, and live RPC execution (see docs/v2-128/REVIEW-V2.md)."

if ((OVERALL_OK)); then
    exit 0
else
    exit 1
fi
