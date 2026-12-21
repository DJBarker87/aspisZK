#!/usr/bin/env bash
# Aspis V2 reviewer entry point.
#
# Runs from a fresh clone of this branch on a local machine without a build host.
# Steps:
#   (a) Run the integrity check for CURRENT_PIN (switch one line when a new pin lands).
#   (b) Reconstruct the pinned source trees, build the optimised host prover/verifier
#       harness (v2_record_fixture), generate and natively verify a withdrawal proof
#       and a transfer proof, check their pinned SHA-256 digests, and require 672/672
#       mutations rejected on both.
#   (c) Build or load the Pool, verifier and noop SBF v3 ELFs, run the signed LiteSVM
#       eight-payment genesis lifecycle matrix with empty proof cache under a strict
#       1,299,999-CU budget, and print CU per case against 1,300,000.
#   (d) With --lean, run replay/verify-v2.sh --check-only and print the headline
#       theorems from replay/HEADLINES.tsv with their committed #print axioms records
#       checked against replay/ALLOWLIST.tsv (does not invoke Lean).
#   (e) Print a short summary table.
#
# Usage:
#   bash docs/v2-128/review-v2.sh [options]
#
# Options:
#   --work DIR           Persistent workspace directory (reuses trees and cargo cache;
#                        default: temporary directory under TMPDIR or /tmp, removed on
#                        exit unless --keep is given).
#   --keep               Keep an auto-created temporary workspace directory.
#   --lean               Also run replay/verify-v2.sh --check-only and list headline
#                        theorems with their committed #print axioms records.
#   --pool-elf PATH      Use a prebuilt Pool SBF v3 ELF (skips local Pool SBF build).
#   --verifier-elf PATH  Use a prebuilt verifier SBF v3 ELF (skips local verifier build).
#   --noop-elf PATH      Use a prebuilt SPL noop SBF v3 ELF (skips local noop build).
#   --skip-matrix        Skip step (c) LiteSVM signed payment matrix.
#   -j N                 Cargo parallelism (default: 2; keep <= 3 on capped hosts).
#   -h, --help           Show this help message.
#
# Environment variables:
#   SIM_SIGNER           Optional existing Solana JSON keypair for signing LiteSVM
#                        transactions (read-only; if unset, a disposable keypair is
#                        generated inside the workspace).
#   SBF_TOOLS_VERSION    Optional platform-tools version passed to cargo-build-sbf
#                        (default: tools_version from pin${PIN_NUM}-elf.tsv, i.e. v1.57).
#   MEMORY_HIGH          Linux systemd user scope MemoryHigh (default: 6G).
#   MEMORY_MAX           Linux systemd user scope MemoryMax  (default: 8G).
#   V2_POOL_ELF          Fallback for --pool-elf.
#   V2_VERIFIER_ELF      Fallback for --verifier-elf.
#   SPL_NOOP_SO          Fallback for --noop-elf.
#
# Requirements (local, no build host):
#   Git, Python 3.10+, Rust (1.94.1 preferred if installed via rustup), and
#   cargo-build-sbf (unless both --pool-elf and --verifier-elf plus --noop-elf
#   are supplied, or --skip-matrix is passed).
#
# Expected resources (optimised builds, -j2):
#   RAM: measured < 850 MiB peak RSS across all steps (0 swaps) on macOS arm64;
#        capped at 6G/8G with MemorySwapMax=0 on Linux user systemd sessions.
#   Time: measured on macOS arm64 (-j2): ~132 s warm --work run including --lean
#         (proof generation ~8.6-8.8 s per fixture, matrix ~86 s, Lean manifest
#         and axiom-log check ~13 s); add ~2 min for cold cargo/SBF v1.57 builds
#         (plus platform-tools v1.57 download on first run).
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C

# ---------------------------------------------------------------------------
# Pin of record: change this single line when a new pin (e.g. V2-PIN-4) lands.
# ---------------------------------------------------------------------------
CURRENT_PIN="V2-PIN-3"

PIN_NUM="${CURRENT_PIN##*-}"
SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
V2_DIR="$SCRIPT_DIR"
REPO_ROOT=$(git -C "$V2_DIR" rev-parse --show-toplevel)

PIN_CHECK="$V2_DIR/pin_check${PIN_NUM}.sh"
PIN_DIR="$V2_DIR/pin${PIN_NUM}"
PREPARE_VP="$PIN_DIR/prepare_v2_pin${PIN_NUM}.sh"
PREPARE_PROVER="$PIN_DIR/prepare_v2_pin${PIN_NUM}_prover.sh"
PATCH_HARNESS="$PIN_DIR/patch_harnesses_pin${PIN_NUM}.py"
MATRIX_BIN="v2_pin${PIN_NUM}_lifecycle_matrix"
MATRIX_SRC="$PIN_DIR/${MATRIX_BIN}.rs"
ELF_TSV="$PIN_DIR/pin${PIN_NUM}-elf.tsv"
FIXTURES_TSV="$PIN_DIR/pin${PIN_NUM}-fixtures.tsv"
CU_CEILING=1300000
STRICT_CU_LIMIT=1299999
EXPECTED_MUTATIONS=672
EXPECTED_PROOF_BYTES=65372

usage() {
    awk 'NR==1{next} /^#/{sub(/^# ?/,""); print; next} {exit}' "$0"
}

WORK=""
KEEP_WORK=0
RUN_LEAN=0
SKIP_MATRIX=0
POOL_ELF="${V2_POOL_ELF:-}"
VERIFIER_ELF="${V2_VERIFIER_ELF:-}"
NOOP_ELF="${SPL_NOOP_SO:-}"
JOBS=2

while [[ $# -gt 0 ]]; do
    case "$1" in
        --work) WORK="${2:?--work requires a directory}"; shift 2 ;;
        --keep) KEEP_WORK=1; shift ;;
        --lean) RUN_LEAN=1; shift ;;
        --pool-elf) POOL_ELF="${2:?--pool-elf requires a path}"; shift 2 ;;
        --verifier-elf) VERIFIER_ELF="${2:?--verifier-elf requires a path}"; shift 2 ;;
        --noop-elf) NOOP_ELF="${2:?--noop-elf requires a path}"; shift 2 ;;
        --skip-matrix) SKIP_MATRIX=1; shift ;;
        -j|--jobs) JOBS="${2:?-j requires an integer}"; shift 2 ;;
        -h|--help) usage; exit 0 ;;
        *) echo "Unknown option: $1" >&2; usage >&2; exit 2 ;;
    esac
done

for req in "$PIN_CHECK" "$PREPARE_VP" "$PREPARE_PROVER" "$PATCH_HARNESS" "$MATRIX_SRC" "$ELF_TSV" "$FIXTURES_TSV"; do
    if [[ ! -f "$req" ]]; then
        echo "FAIL: missing required file for $CURRENT_PIN: ${req#"$REPO_ROOT"/}" >&2
        exit 1
    fi
done

if command -v sha256sum >/dev/null 2>&1; then
    SHA_CMD=(sha256sum)
else
    SHA_CMD=(shasum -a 256)
fi

sha256_of() {
    "${SHA_CMD[@]}" "$1" | awk '{print $1}'
}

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

CARGO_TC=()
if command -v rustup >/dev/null 2>&1 && rustup toolchain list 2>/dev/null | grep -q '^1\.94\.1'; then
    CARGO_TC=(+1.94.1)
fi

# Workspace setup (auto-created temp dir cleaned up unless --keep or --work is given).
CREATED_WORK=0
if [[ -z "$WORK" ]]; then
    WORK=$(mktemp -d "${TMPDIR:-/tmp}/aspis-v2-review.XXXXXX")
    CREATED_WORK=1
else
    mkdir -p "$WORK"
    WORK=$(cd "$WORK" && pwd)
fi
mkdir -p "$WORK/logs" "$WORK/fixtures" "$WORK/elf"

ORIG_ONE_TX_BAK=""
VP_SRC=""
cleanup() {
    if [[ -n "$ORIG_ONE_TX_BAK" && -f "$ORIG_ONE_TX_BAK" && -n "$VP_SRC" && -d "$VP_SRC" ]]; then
        cp "$ORIG_ONE_TX_BAK" "$VP_SRC/crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs"
    fi
    if ((CREATED_WORK && !KEEP_WORK)); then
        rm -rf "$WORK"
    fi
}
trap cleanup EXIT

# Summary tracking.
STEP_PIN_STATUS="SKIP"; STEP_PIN_TIME="-"; STEP_PIN_DETAIL="-"
STEP_HOST_STATUS="SKIP"; STEP_HOST_TIME="-"; STEP_HOST_DETAIL="-"
STEP_MAT_STATUS="SKIP"; STEP_MAT_TIME="-"; STEP_MAT_DETAIL="-"
STEP_LEAN_STATUS="SKIP"; STEP_LEAN_TIME="-"; STEP_LEAN_DETAIL="-"
TOTAL_T0=$(now_s)
OVERALL_OK=1

echo "Aspis V2 reviewer check"
echo "Pin of record: $CURRENT_PIN"
echo "Repository:    $REPO_ROOT"
echo "Commit:        $(git -C "$REPO_ROOT" rev-parse --short HEAD)"
echo "Rust cargo:    $(cargo "${CARGO_TC[@]}" --version)"
if ((USE_SYSTEMD)); then
    echo "Memory cap:    systemd scope MemoryHigh=$MEM_HIGH MemoryMax=$MEM_MAX MemorySwapMax=0 (-j$JOBS)"
else
    echo "Memory cap:    no systemd user scope detected; running with -j$JOBS"
fi
echo "Workspace:     $WORK"
echo ""

# ---------------------------------------------------------------------------
# Step (a): Pin integrity check for CURRENT_PIN
# ---------------------------------------------------------------------------
echo "=== (a) Pin check ($CURRENT_PIN) ==="
t0=$(now_s)
pin_args=("$REPO_ROOT")
[[ -n "$VERIFIER_ELF" ]] && pin_args+=(--elf "$VERIFIER_ELF")
[[ -n "$POOL_ELF" ]] && pin_args+=(--pool-elf "$POOL_ELF")
if bash "$PIN_CHECK" "${pin_args[@]}" | tee "$WORK/logs/pin_check.log"; then
    STEP_PIN_STATUS="PASS"
    STEP_PIN_DETAIL=$(awk -F': ' '/^=== Summary:/{sub(/ ===$/,"",$2); print $2}' "$WORK/logs/pin_check.log" | tail -n1)
else
    STEP_PIN_STATUS="FAIL"
    STEP_PIN_DETAIL="pin_check${PIN_NUM}.sh failed"
    OVERALL_OK=0
fi
STEP_PIN_TIME="$(elapsed_since "$t0")s"
echo ""

if [[ "$STEP_PIN_STATUS" != "PASS" ]]; then
    echo "Stopping because $CURRENT_PIN pin check failed." >&2
    exit 1
fi

# ---------------------------------------------------------------------------
# Step (b): Rebuild host prover & verifier, generate & verify proofs + 672 mutations
# ---------------------------------------------------------------------------
echo "=== (b) Host prover + verifier build, proof generation, 672 mutations ==="
t0=$(now_s)
host_ok=1

VP_DIR="$WORK/vp"
VP_SRC="$VP_DIR/source"
if [[ ! -d "$VP_SRC" ]]; then
    bash "$PREPARE_VP" "$VP_DIR" >"$WORK/logs/prepare_vp.log" 2>&1 || {
        tail -n 30 "$WORK/logs/prepare_vp.log" >&2
        host_ok=0
    }
else
    echo "Reusing existing verifier-pool tree at $VP_DIR"
fi

PROVER_DIR="$WORK/prover"
if ((host_ok)) && [[ ! -d "$PROVER_DIR/source" ]]; then
    bash "$PREPARE_PROVER" "$PROVER_DIR" >"$WORK/logs/prepare_prover.log" 2>&1 || {
        tail -n 30 "$WORK/logs/prepare_prover.log" >&2
        host_ok=0
    }
elif ((host_ok)); then
    echo "Reusing existing prover tree at $PROVER_DIR"
fi

if ((host_ok)); then
    cp "$V2_DIR/v2_record_fixture.rs" "$VP_SRC/crates/aspis-r1-cost-probe/examples/v2_record_fixture.rs"
    python3 "$PATCH_HARNESS" "$VP_SRC/crates/aspis-r1-cost-probe/examples/v2_record_fixture.rs" \
        >"$WORK/logs/patch_fixture.log" 2>&1

    # Temporarily apply prover-cfg-only test exports so SBF source stays untouched.
    ORIG_ONE_TX_BAK="$WORK/f5w24_one_tx.rs.orig"
    cp "$VP_SRC/crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs" "$ORIG_ONE_TX_BAK"
    python3 "$V2_DIR/v2_record_test_exports.py" "$VP_SRC" >"$WORK/logs/test_exports.log" 2>&1

    echo "Building host v2_record_fixture (release, -j$JOBS)..."
    if ! (cd "$VP_SRC" && run_capped cargo "${CARGO_TC[@]}" build --locked --release -j"$JOBS" \
            -p aspis-r1-cost-probe --features r1p-check,aspis --example v2_record_fixture \
            >"$WORK/logs/build_fixture.log" 2>&1); then
        tail -n 40 "$WORK/logs/build_fixture.log" >&2
        host_ok=0
    fi
    cp "$ORIG_ONE_TX_BAK" "$VP_SRC/crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs"
    ORIG_ONE_TX_BAK=""
fi

FIXTURE_BIN="$VP_SRC/target/release/examples/v2_record_fixture"
HOST_DETAIL_PARTS=()
if ((host_ok)); then
    for kind in withdrawal transfer; do
        log="$WORK/logs/fixture_${kind}.log"
        echo "Running v2_record_fixture $kind..."
        if ! run_capped "$FIXTURE_BIN" "$kind" >"$log" 2>&1; then
            tail -n 30 "$log" >&2
            host_ok=0
            break
        fi
        cat "$log"
        exp_bytes=$(awk -v k="$kind" '$1=="v2_record_fixture" && $2==k {print $3}' "$FIXTURES_TSV")
        exp_sha=$(awk -v k="$kind" '$1=="v2_record_fixture" && $2==k {print $4}' "$FIXTURES_TSV")
        got_bytes=$(grep -oE "proof_bytes=[0-9]+" "$log" | tail -n1 | cut -d= -f2 || true)
        got_sha=$(grep -oE "sha256=[0-9a-f]{64}" "$log" | tail -n1 | cut -d= -f2 || true)
        if [[ "$got_bytes" != "$exp_bytes" || "$got_sha" != "$exp_sha" ]]; then
            echo "FAIL: $kind fixture mismatch: expected $exp_bytes B $exp_sha, got ${got_bytes:-?} B ${got_sha:-<missing>}" >&2
            host_ok=0
            break
        fi
        mut_str=$(grep -oE "mutations=[0-9]+/[0-9]+" "$log" | tail -n1 || true)
        if [[ "$mut_str" != "mutations=${EXPECTED_MUTATIONS}/${EXPECTED_MUTATIONS}" ]]; then
            echo "FAIL: $kind expected mutations=${EXPECTED_MUTATIONS}/${EXPECTED_MUTATIONS}, got ${mut_str:-<missing>}" >&2
            host_ok=0
            break
        fi
        prove_ms=$(grep -oE "prove_ms=[0-9.]+" "$log" | tail -n1 | cut -d= -f2 || true)
        HOST_DETAIL_PARTS+=("${kind}=${got_sha:0:8} (${prove_ms:-?} ms, ${mut_str#mutations=})")
    done
fi

if ((host_ok)); then
    STEP_HOST_STATUS="PASS"
    STEP_HOST_DETAIL=$(IFS='; '; echo "${HOST_DETAIL_PARTS[*]}")
else
    STEP_HOST_STATUS="FAIL"
    STEP_HOST_DETAIL="see $WORK/logs/"
    OVERALL_OK=0
fi
STEP_HOST_TIME="$(elapsed_since "$t0")s"
echo ""

# ---------------------------------------------------------------------------
# Step (c): LiteSVM signed payment matrix against 1,300,000 CU
# ---------------------------------------------------------------------------
if ((SKIP_MATRIX)); then
    echo "=== (c) LiteSVM signed payment matrix (SKIPPED via --skip-matrix) ==="
    STEP_MAT_STATUS="SKIP"
    STEP_MAT_DETAIL="skipped via --skip-matrix"
else
    echo "=== (c) LiteSVM signed payment matrix (limit: 1,299,999 CU / ceiling: 1,300,000 CU) ==="
    t0=$(now_s)
    mat_ok=1

    EXP_POOL_SHA=$(awk '$1=="aspis_pool.so"{print $3}' "$ELF_TSV")
    EXP_POOL_FEAT=$(awk '$1=="aspis_pool.so"{print $4}' "$ELF_TSV")
    EXP_POOL_TOOLS=$(awk '$1=="aspis_pool.so"{print $5}' "$ELF_TSV")
    EXP_POOL_ARCH=$(awk '$1=="aspis_pool.so"{print $6}' "$ELF_TSV")
    EXP_VER_SHA=$(awk '$1=="aspis_r1_cost_probe_program.so"{print $3}' "$ELF_TSV")
    EXP_VER_FEAT=$(awk '$1=="aspis_r1_cost_probe_program.so"{print $4}' "$ELF_TSV")
    EXP_VER_TOOLS=$(awk '$1=="aspis_r1_cost_probe_program.so"{print $5}' "$ELF_TSV")
    EXP_VER_ARCH=$(awk '$1=="aspis_r1_cost_probe_program.so"{print $6}' "$ELF_TSV")

    # Default to the pinned tools_version (v1.57 for V2-PIN-3; rustc >= 1.88 required for slice::as_chunks).
    SBF_TOOLS_VER="${SBF_TOOLS_VERSION-$EXP_POOL_TOOLS}"
    SBF_ARGS=()
    if [[ -n "$SBF_TOOLS_VER" ]]; then
        SBF_ARGS+=(--tools-version "$SBF_TOOLS_VER")
    fi

    need_sbf=0
    [[ -z "$POOL_ELF" || -z "$VERIFIER_ELF" || -z "$NOOP_ELF" ]] && need_sbf=1
    if ((need_sbf)) && ! command -v cargo-build-sbf >/dev/null 2>&1; then
        echo "FAIL: cargo-build-sbf not found; install Solana platform-tools or pass --pool-elf, --verifier-elf, --noop-elf" >&2
        mat_ok=0
    fi

    if ((mat_ok)) && [[ -z "$NOOP_ELF" ]]; then
        noop_dir="$WORK/spl-noop"
        NOOP_ELF="$noop_dir/out/aspis_spl_noop.so"
        if [[ ! -f "$NOOP_ELF" ]]; then
            echo "Building minimal SPL noop SBF $EXP_POOL_ARCH stub..."
            mkdir -p "$noop_dir/src" "$noop_dir/out"
            cat >"$noop_dir/Cargo.toml" <<'EOF'
[package]
name = "aspis-spl-noop"
version = "0.1.0"
edition = "2021"
[lib]
crate-type = ["cdylib"]
[workspace]
EOF
            cat >"$noop_dir/src/lib.rs" <<'EOF'
#![no_std]
#[no_mangle]
pub unsafe extern "C" fn entrypoint(_input: *mut u8) -> u64 { 0 }
#[cfg(target_os = "solana")]
#[panic_handler]
fn panic(_info: &core::panic::PanicInfo<'_>) -> ! { loop {} }
EOF
            if ! run_capped cargo-build-sbf --manifest-path "$noop_dir/Cargo.toml" \
                    ${SBF_ARGS[@]+"${SBF_ARGS[@]}"} --arch "$EXP_POOL_ARCH" -j"$JOBS" \
                    --sbf-out-dir "$noop_dir/out" >"$WORK/logs/build_noop.log" 2>&1; then
                tail -n 30 "$WORK/logs/build_noop.log" >&2
                mat_ok=0
            fi
        fi
    fi

    # Pass -- --locked to match the pinned build invocation in pin${PIN_NUM}/run_mutations_pin${PIN_NUM}.py.
    if ((mat_ok)) && [[ -z "$POOL_ELF" ]]; then
        POOL_ELF="$WORK/elf/aspis_pool.so"
        if [[ ! -f "$POOL_ELF" ]]; then
            echo "Building aspis_pool.so (features=$EXP_POOL_FEAT, arch=$EXP_POOL_ARCH, -j$JOBS)..."
            if ! (cd "$VP_SRC" && run_capped cargo-build-sbf \
                    --manifest-path programs/aspis-pool/Cargo.toml \
                    --features "$EXP_POOL_FEAT" \
                    ${SBF_ARGS[@]+"${SBF_ARGS[@]}"} --arch "$EXP_POOL_ARCH" -j"$JOBS" \
                    --sbf-out-dir "$WORK/elf" -- --locked >"$WORK/logs/build_pool_sbf.log" 2>&1); then
                tail -n 40 "$WORK/logs/build_pool_sbf.log" >&2
                mat_ok=0
            fi
        fi
    fi

    if ((mat_ok)) && [[ -z "$VERIFIER_ELF" ]]; then
        VERIFIER_ELF="$WORK/elf/aspis_r1_cost_probe_program.so"
        if [[ ! -f "$VERIFIER_ELF" ]]; then
            echo "Building aspis_r1_cost_probe_program.so (features=$EXP_VER_FEAT, arch=$EXP_VER_ARCH, -j$JOBS)..."
            if ! (cd "$VP_SRC" && run_capped cargo-build-sbf \
                    --manifest-path programs/r1-cost-probe/Cargo.toml \
                    --features "$EXP_VER_FEAT" \
                    ${SBF_ARGS[@]+"${SBF_ARGS[@]}"} --arch "$EXP_VER_ARCH" -j"$JOBS" \
                    --sbf-out-dir "$WORK/elf" -- --locked >"$WORK/logs/build_verifier_sbf.log" 2>&1); then
                tail -n 40 "$WORK/logs/build_verifier_sbf.log" >&2
                mat_ok=0
            fi
        fi
    fi

    ELF_NOTE=""
    if ((mat_ok)); then
        got_pool_sha=$(sha256_of "$POOL_ELF")
        got_ver_sha=$(sha256_of "$VERIFIER_ELF")
        if [[ "$got_pool_sha" == "$EXP_POOL_SHA" && "$got_ver_sha" == "$EXP_VER_SHA" ]]; then
            echo "ELF SHA-256: MATCH pinned $CURRENT_PIN (pool=${got_pool_sha:0:8}, verifier=${got_ver_sha:0:8})"
            ELF_NOTE="pinned ELF match"
        else
            if [[ -n "$SBF_TOOLS_VER" ]]; then
                echo "ELF SHA-256: local build (--tools-version $SBF_TOOLS_VER) differs from pinned $EXP_POOL_TOOLS ELFs"
            else
                echo "ELF SHA-256: prebuilt/local ELFs differ from pinned $EXP_POOL_TOOLS ELFs"
            fi
            echo "  pool:     got=$got_pool_sha pinned=$EXP_POOL_SHA"
            echo "  verifier: got=$got_ver_sha pinned=$EXP_VER_SHA"
            ELF_NOTE="local SBF build"
        fi
    fi

    # Build LiteSVM lifecycle matrix harness inside the reconstructed tree's emission crate.
    HARNESS_DIR="$VP_SRC/build/proofs/emission/r1-cost-probe"
    HARNESS_BIN="$HARNESS_DIR/target/release/$MATRIX_BIN"
    if ((mat_ok)); then
        if [[ ! -f "$HARNESS_DIR/Cargo.toml" ]]; then
            BASE_COMMIT=$(sed -n 's/^BASE_COMMIT="\([0-9a-f]*\)"/\1/p' "$PIN_CHECK" | head -n1)
            if [[ -z "$BASE_COMMIT" ]]; then
                echo "FAIL: could not read BASE_COMMIT from $PIN_CHECK" >&2
                mat_ok=0
            else
                git -C "$REPO_ROOT" archive "$BASE_COMMIT" build/proofs/emission/r1-cost-probe | tar -x -C "$VP_SRC"
            fi
        fi
    fi
    if ((mat_ok)); then
        mkdir -p "$HARNESS_DIR/src/bin"
        cp "$MATRIX_SRC" "$HARNESS_DIR/src/bin/${MATRIX_BIN}.rs"
        echo "Building $MATRIX_BIN (release, -j$JOBS)..."
        if ! (cd "$HARNESS_DIR" && run_capped cargo "${CARGO_TC[@]}" build --release -j"$JOBS" \
                --manifest-path "$HARNESS_DIR/Cargo.toml" \
                --features r1p-check,aspis-r1-cost-probe/aspis \
                --bin "$MATRIX_BIN" >"$WORK/logs/build_matrix.log" 2>&1); then
            tail -n 40 "$WORK/logs/build_matrix.log" >&2
            mat_ok=0
        fi
    fi

    # Ensure SIM_SIGNER exists without touching any user keypair.
    RUN_SIM_SIGNER="${SIM_SIGNER:-}"
    if ((mat_ok)) && [[ -z "$RUN_SIM_SIGNER" ]]; then
        RUN_SIM_SIGNER="$WORK/sim-signer.json"
        if [[ ! -f "$RUN_SIM_SIGNER" ]]; then
            if command -v solana-keygen >/dev/null 2>&1; then
                solana-keygen new --no-bip39-passphrase --force --silent -o "$RUN_SIM_SIGNER" >/dev/null
            else
                cat >"$HARNESS_DIR/src/bin/_gen_sim_key.rs" <<'EOF'
use solana_keypair::Keypair;
use solana_signer::EncodableKey;
fn main() {
    let out = std::env::args().nth(1).expect("output path");
    Keypair::new().write_to_file(&out).expect("write keypair");
}
EOF
                if ! (cd "$HARNESS_DIR" && run_capped cargo "${CARGO_TC[@]}" run --quiet --release -j"$JOBS" \
                        --manifest-path "$HARNESS_DIR/Cargo.toml" \
                        --features r1p-check,aspis-r1-cost-probe/aspis \
                        --bin _gen_sim_key -- "$RUN_SIM_SIGNER" >"$WORK/logs/gen_key.log" 2>&1); then
                    tail -n 20 "$WORK/logs/gen_key.log" >&2
                    mat_ok=0
                fi
                rm -f "$HARNESS_DIR/src/bin/_gen_sim_key.rs"
            fi
        fi
    fi

    MAT_JSON="$WORK/matrix.json"
    if ((mat_ok)); then
        rm -rf "$WORK/genesis-empty-cache"
        mkdir -p "$WORK/genesis-empty-cache"
        echo "Running $MATRIX_BIN (empty proof cache, sigverify enabled)..."
        if ! SIM_SIGNER="$RUN_SIM_SIGNER" run_capped "$HARNESS_BIN" \
                "$POOL_ELF" "$VERIFIER_ELF" "$NOOP_ELF" "$MAT_JSON" "$WORK/genesis-empty-cache" \
                >"$WORK/logs/matrix.log" 2>&1; then
            tail -n 40 "$WORK/logs/matrix.log" >&2
            mat_ok=0
        fi
    fi

    if ((mat_ok)); then
        if ! mat_summary=$(python3 - "$MAT_JSON" "$FIXTURES_TSV" "$MATRIX_BIN" "$CU_CEILING" "$STRICT_CU_LIMIT" "$EXPECTED_PROOF_BYTES" 2>"$WORK/logs/matrix_summary.txt" <<'PY'
import json, sys
from pathlib import Path

mat_path, fix_path, suite = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3]
ceiling, strict_lim, exp_bytes = int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
data = json.loads(mat_path.read_text())

pinned_shas = {}
for line in fix_path.read_text().splitlines()[1:]:
    parts = line.split("\t")
    if len(parts) == 4 and parts[0] == suite:
        pinned_shas[parts[1]] = (int(parts[2]), parts[3])

print(f"{'Case':<24} {'CU':>10} {'Headroom':>10} {'Limit':>10} {'Bytes':>7} {'Replay':>7} {'Proof SHA':>10}")
print("-" * 86)
peak = 0
peak_case = ""
bad = []
for c in data["cases"]:
    name = c["case"]
    cu = int(c["transaction_cu"])
    hr = ceiling - cu
    pb = int(c["proof_bytes"])
    rep = bool(c["replay_unchanged"])
    sha = c["proof_sha256"]
    sha_note = sha[:8]
    if name in pinned_shas and pinned_shas[name][1] == sha:
        sha_note = sha[:8] + "*"
    print(f"{name:<24} {cu:>10,} {hr:>+10,} {strict_lim:>10,} {pb:>7} {str(rep):>7} {sha_note:>10}")
    if cu > peak:
        peak, peak_case = cu, name
    if cu > strict_lim or pb != exp_bytes or not rep:
        bad.append(f"{name}: cu={cu}, bytes={pb}, replay_unchanged={rep}")

print("-" * 86)
pbi = data.get("peak_cu_by_instruction", {})
if pbi:
    parts = [f"{k}={v:,}" for k, v in sorted(pbi.items())]
    print("Peak CU by instruction: " + ", ".join(parts))
    for k, v in pbi.items():
        if v > strict_lim:
            bad.append(f"{k}: peak_cu={v}")

if bad:
    print("FAIL: " + "; ".join(bad), file=sys.stderr)
    sys.exit(1)
print(f"SUMMARY\t8/8 under 1,300,000 CU; peak {peak_case} {peak:,} CU (+{ceiling - peak:,})", file=sys.stderr)
PY
        ); then
            cat "$WORK/logs/matrix_summary.txt" >&2
            mat_ok=0
        else
            echo "$mat_summary"
            line=$(grep '^SUMMARY	' "$WORK/logs/matrix_summary.txt" | cut -f2- || true)
            STEP_MAT_DETAIL="${line} ($ELF_NOTE)"
        fi
    fi

    if ((mat_ok)); then
        STEP_MAT_STATUS="PASS"
    else
        STEP_MAT_STATUS="FAIL"
        STEP_MAT_DETAIL="see $WORK/logs/"
        OVERALL_OK=0
    fi
    STEP_MAT_TIME="$(elapsed_since "$t0")s"
fi
echo ""

# ---------------------------------------------------------------------------
# Step (d): Optional --lean manifest check and committed #print axioms listing
# ---------------------------------------------------------------------------
if ((RUN_LEAN)); then
    echo "=== (d) Lean manifest check and committed #print axioms listing ==="
    t0=$(now_s)
    lean_ok=1
    if bash "$V2_DIR/replay/verify-v2.sh" "$WORK/lean-check" --check-only >"$WORK/logs/lean_check.log" 2>&1; then
        cat "$WORK/logs/lean_check.log"
    else
        cat "$WORK/logs/lean_check.log" >&2
        lean_ok=0
    fi

    if ((lean_ok)); then
        if ! python3 - "$V2_DIR" <<'PY' >"$WORK/logs/lean_axioms_report.txt" 2>"$WORK/logs/lean_axioms_err.txt"
import csv, re, sys
from collections import defaultdict
from pathlib import Path

v2 = Path(sys.argv[1])
headlines = list(csv.DictReader((v2 / "replay/HEADLINES.tsv").open(), delimiter="\t"))

raw_allow = defaultdict(set)
for r in csv.DictReader((v2 / "replay/ALLOWLIST.tsv").open(), delimiter="\t"):
    raw_allow[r["profile"]].add(r["axiom"])

allow_map = {
    "standard": set(raw_allow["standard"]),
    "verifier_pure": raw_allow["standard"] | raw_allow["verifier_pure"],
    "verifier_host": raw_allow["standard"] | raw_allow["verifier_pure"] | raw_allow["verifier_host"],
    "verifier_adapter_host": (
        raw_allow["standard"] | raw_allow["verifier_pure"] | raw_allow["verifier_host"] | raw_allow["verifier_adapter_host"]
    ),
    "prover_host": raw_allow["standard"] | raw_allow["prover_host"],
    "pool_host": raw_allow["standard"] | raw_allow["pool_host"],
    "joint_pool_verifier_pure": raw_allow["standard"] | raw_allow["verifier_pure"] | raw_allow["pool_host"],
    "joint_pool_verifier_host": (
        raw_allow["standard"] | raw_allow["verifier_pure"] | raw_allow["verifier_host"] | raw_allow["pool_host"]
    ),
    "joint_pool_verifier_adapter": (
        raw_allow["standard"] | raw_allow["verifier_pure"] | raw_allow["verifier_host"]
        | raw_allow["verifier_adapter_host"] | raw_allow["pool_host"]
    ),
}
forbidden = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}

recorded = {}
for p in sorted(v2.rglob("*axiom*")):
    if p.suffix not in (".tsv", ".txt") or not p.is_file():
        continue
    rel = str(p.relative_to(v2))
    if rel.startswith("lean/"):
        continue
    text = p.read_text(errors="replace")
    if p.suffix == ".tsv":
        lines = text.splitlines()
        if lines:
            hdr = [h.strip() for h in lines[0].split("\t")]
            di = hdr.index("declaration") if "declaration" in hdr else (hdr.index("name") if "name" in hdr else -1)
            if di >= 0 and "axioms" in hdr:
                ai = hdr.index("axioms")
                for ln in lines[1:]:
                    parts = ln.split("\t")
                    if len(parts) > max(di, ai):
                        raw_ax = re.sub(r"\s+", " ", parts[ai].strip()).strip("[]")
                        axs = [x.strip() for x in re.split(r"[,;]", raw_ax) if x.strip() and x.strip() not in ("none", "[]", "-")]
                        recorded[parts[di].strip()] = (sorted(set(axs)), rel)
            elif di >= 0 and "standard_axioms" in hdr and "opaque_extern_axioms" in hdr:
                si, oi = hdr.index("standard_axioms"), hdr.index("opaque_extern_axioms")
                for ln in lines[1:]:
                    parts = ln.split("\t")
                    if len(parts) > max(di, si):
                        s_raw = parts[si].strip().strip("[]")
                        o_raw = parts[oi].strip().strip("[]") if len(parts) > oi else ""
                        axs = [x.strip() for x in re.split(r"[,;]", s_raw + "," + o_raw) if x.strip() and x.strip() not in ("none", "[]", "-")]
                        recorded[parts[di].strip()] = (sorted(set(axs)), rel)
            elif di >= 0 and "standard" in hdr and "imported_externs" in hdr:
                si, oi = hdr.index("standard"), hdr.index("imported_externs")
                for ln in lines[1:]:
                    parts = ln.split("\t")
                    if len(parts) > max(di, si):
                        s_raw = parts[si].strip().strip("[]")
                        o_raw = parts[oi].strip().strip("[]") if len(parts) > oi else ""
                        axs = [x.strip() for x in re.split(r"[,;]", s_raw + "," + o_raw) if x.strip() and x.strip() not in ("none", "[]", "-")]
                        recorded[parts[di].strip()] = (sorted(set(axs)), rel)
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S):
        raw_ax = re.sub(r"\s+", " ", m.group(2).strip())
        axs = [x.strip() for x in raw_ax.split(",") if x.strip()]
        recorded[m.group(1)] = (sorted(set(axs)), rel)
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
        recorded[m.group(1)] = ([], rel)

by_group = defaultdict(lambda: [0, 0, 0])  # total, found, ok
bad = []
print("Committed #print axioms records (not a fresh Lean replay):")
print(f"{'Group':<16} {'Profile':<22} {'Status':<10} {'Declaration'} -> axioms")
print("-" * 100)
for r in headlines:
    g, prof, decl = r["group"], r["axiom_profile"], r["declaration"]
    by_group[g][0] += 1
    if decl not in recorded:
        print(f"{g:<16} {prof:<22} {'NO-LOG':<10} {decl}")
        continue
    axs, src = recorded[decl]
    by_group[g][1] += 1
    ax_set = set(axs)
    allowed = allow_map.get(prof, set())
    forb = ax_set & forbidden
    is_pool = prof == "pool_host" or prof.startswith("joint_pool_")
    extra = {
        a for a in ax_set
        if a not in allowed and not (is_pool and f"AspisV2Pool.{a}" in allowed)
    }
    if forb or extra:
        st = "FAIL"
        bad.append(f"{decl} ({prof}): forbidden={sorted(forb)} extra={sorted(extra)} [{src}]")
    else:
        st = "ALLOW"
        by_group[g][2] += 1
    ax_disp = ", ".join(axs) if axs else "none"
    if len(ax_disp) > 96:
        ax_disp = f"{len(axs)} axioms (see {src})"
    print(f"{g:<16} {prof:<22} {st:<10} {decl} -> [{ax_disp}]")

print("-" * 100)
tot = sum(v[0] for v in by_group.values())
fnd = sum(v[1] for v in by_group.values())
okc = sum(v[2] for v in by_group.values())
print(f"Group summary (total / committed-log / allow-listed):")
for g in sorted(by_group):
    t, f, o = by_group[g]
    print(f"  {g:<18} {t:>3} / {f:>3} / {o:>3}")
print(f"TOTAL: {tot} headlines, {fnd} with committed #print axioms, {okc} matching ALLOWLIST.tsv, {len(bad)} violations")
if bad:
    for msg in bad:
        print("VIOLATION: " + msg, file=sys.stderr)
    sys.exit(1)
print(f"SUMMARY\t{tot} headlines ({fnd} committed #print axioms, {okc} allow-listed, 0 violations)", file=sys.stderr)
PY
        then
            cat "$WORK/logs/lean_axioms_err.txt" >&2
            lean_ok=0
        else
            tail -n 30 "$WORK/logs/lean_axioms_report.txt"
            echo "Full headline axiom table written to $WORK/logs/lean_axioms_report.txt"
            line=$(grep '^SUMMARY	' "$WORK/logs/lean_axioms_err.txt" | cut -f2- || true)
            STEP_LEAN_DETAIL="manifest OK; $line"
        fi
    fi

    if ((lean_ok)); then
        STEP_LEAN_STATUS="PASS"
    else
        STEP_LEAN_STATUS="FAIL"
        STEP_LEAN_DETAIL="see $WORK/logs/"
        OVERALL_OK=0
    fi
    STEP_LEAN_TIME="$(elapsed_since "$t0")s"
    echo ""
fi

# ---------------------------------------------------------------------------
# Step (e): Summary table
# ---------------------------------------------------------------------------
TOTAL_TIME="$(elapsed_since "$TOTAL_T0")s"
echo "=== (e) Summary ($CURRENT_PIN) ==="
printf '%-38s %-6s %9s  %s\n' "Step" "Status" "Time" "Result"
printf '%-38s %-6s %9s  %s\n' "--------------------------------------" "------" "---------" "------------------------------"
printf '%-38s %-6s %9s  %s\n' "(a) Pin check ($CURRENT_PIN)" "$STEP_PIN_STATUS" "$STEP_PIN_TIME" "$STEP_PIN_DETAIL"
printf '%-38s %-6s %9s  %s\n' "(b) Host proofs + 672 mutations" "$STEP_HOST_STATUS" "$STEP_HOST_TIME" "$STEP_HOST_DETAIL"
printf '%-38s %-6s %9s  %s\n' "(c) LiteSVM signed payment matrix" "$STEP_MAT_STATUS" "$STEP_MAT_TIME" "$STEP_MAT_DETAIL"
printf '%-38s %-6s %9s  %s\n' "(d) Lean manifest + #print axioms" "$STEP_LEAN_STATUS" "$STEP_LEAN_TIME" "$STEP_LEAN_DETAIL"
printf '%-38s %-6s %9s  %s\n' "Total" "$( ((OVERALL_OK)) && echo PASS || echo FAIL )" "$TOTAL_TIME" "commit $(git -C "$REPO_ROOT" rev-parse --short HEAD)"
echo ""
echo "Target not yet established: see docs/v2-128/${CURRENT_PIN}.md for open obligations."

if ((OVERALL_OK)); then
    exit 0
else
    exit 1
fi
