#!/usr/bin/env bash
# Fast integrity checker for Aspis V2-PIN-2.
# Verifies pinned base commit, ordered V2-PIN-1 + V2-PIN-2 source overlays,
# committed Lean model and refinement manifests, byte-identical verifier/prover
# extraction records, new V2-PIN-2 Pool extraction records, and (optionally,
# locally or on a build host via SSH) emitted Pool/verifier/prover Lean modules,
# LLBCs, Aeneas library/tools, and compiled SBF v3 ELFs. Does not rebuild anything.
set -euo pipefail

usage() {
    cat <<'EOF'
Usage: pin_check2.sh [WORKTREE] [USER@HOST] [options]

Positional arguments (both optional):
  WORKTREE               Repository worktree root (default: repo root of this script)
  USER@HOST              Optional SSH target for build-host artifact checks

Options:
  --worktree DIR         Repository worktree root
  --host USER@HOST       Optional SSH target (overrides env V2_PIN_HOST)
  --pool-emit DIR        Pool emission dir or parent containing emission/
  --verifier-emit DIR    Verifier emission dir or parent containing emission/
  --prover-emit DIR      Prover emission dir or parent containing emission/
  --elf PATH             Rewritten verifier SBF v3 ELF path to verify
  --pool-elf PATH        V2-PIN-2 Pool SBF v3 ELF path to verify
  --tools-bin DIR        Directory containing charon, charon-driver, aeneas
  --aeneas-lean DIR      Precompiled Aeneas backends/lean directory
  --skip-lean-models     Skip committed docs/v2-128/lean/*.sha256 and refine/*runs.tsv
  -h, --help             Show this help message

Environment fallbacks (overridden by flags):
  V2_PIN_HOST, V2_PIN2_POOL_EMIT, V2_PIN_VERIFIER_EMIT, V2_PIN_PROVER_EMIT,
  V2_PIN_ELF, V2_PIN2_POOL_ELF, ASPIS_TOOLS_BIN, AENEAS_LEAN
EOF
}

# Pinned V2-PIN-2 constants
PIN_NAME="V2-PIN-2"
BASE_COMMIT="43efee80665356da7e07ca4cbb9617f7f1f01cbc"

# Verifier ELF: byte-identical to V2-PIN-1
VERIFIER_ELF_SHA="86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d"
VERIFIER_ELF_BYTES="1751744"
SUPERSEDED_VERIFIER_ELF_SHA="26413556643c199929b383d1a0d656436561caf43807e9408f90cc9322bf82f5"

# Pool ELF: repaired V2-PIN-2 build (supersedes V2-PIN-1 Pool ELF and rejected V2-PIN-2 candidate)
POOL_ELF_SHA="af42551c000e2e5a50204fdf8f72d8885a114831614e84a727cbb0968486f640"
POOL_ELF_BYTES="505440"
SUPERSEDED_POOL_ELF_SHA="a0f5175f7b1bba93b6b658e0ac274540b9b7547b323bd797ce1d415f2632e16b"
REJECTED_PIN2_POOL_ELF_SHA="b3a7ba3e7b541e03d34adcea50a4fd8b5fc7d5b88b2ad13ebff70f24ec2cfa3d"

# Verifier & Prover extraction hashes (byte-identical to V2-PIN-1)
VERIFIER_LLBC_SHA="a5909fc8badebb4bf932f305551c2de508df6707616442d2dbb3018cdcd71e23"
PROVER_LLBC_SHA="a0699210747ddeaefe24bf7270a64b620a8e2061f59db0bd6f277ebee6b00e32"

VERIFIER_TREE_SHA="de79da2043edf24411eaf93b126581f8b9fa257e47f75af52563ffbc87ab5e44"
PROVER_TREE_SHA="29144bdd19cdb44c68e998421df8e785ed9ac2a11e777b89be508313db57c0cc"

VERIFIER_FUNS_SHA="d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1"
VERIFIER_FUNS_EXT_SHA="55183fd49641edf1f4a36ee6ec2d7c0548d9fb0b4ceffaf8b793ae3399c96181"
VERIFIER_TYPES_SHA="fd567f06e073d65d901dbb6383f2b9dbc243732d97fcb03d4fa96b9f7bac6030"
VERIFIER_TYPES_EXT_SHA="0319aaf1b8ec5368ebb24de525da05a86fb966e625acd8eb0d9086592c6c8910"

PROVER_FUNS_SHA="4dced9af8d93dbef2d319e63aecf00a6b27412d048457dbc45b81e44cb43ff9d"
PROVER_FUNS_EXT_SHA="dd9cba183d7f9a0c2923aa3c74112c3815f528f81f697080d7f0effd02748dfb"
PROVER_TYPES_SHA="5d4485fb0be7cf79fa03c22f2086780a725d177e40c75d181b06987638f49ff9"
PROVER_TYPES_EXT_SHA="21a65c6e70be49f22aeaa32675f8c76497a481c88787f6f7be7b999ff8626f3d"

# V2-PIN-2 Pool extraction hashes (two identical strict runs)
POOL_TREE_SHA="e04cc1a792633cdd5835f9b27f257d58c08baf79eca5f4a1891c97e2016074c4"
POOL_LLBC_SHA="ded7f17cd475af3c2fe1cb4a7b18089a7e6bb16c4dcb0481543e842551b463cd"
POOL_FUNS_SHA="19acebaa3332f0b5222d71c257a352b610c570575e0aec3c9068f543caf50d9b"
POOL_FUNS_EXT_SHA="ec2903ec8c2f5a234c9293dd86a10b345f49b9b4c280b5f6e19b15d146305717"
POOL_TYPES_SHA="03cdf99dedf165ea67cdea6ab2f5c04bbad203b41bd0331f2f019c74005d2e78"
POOL_TYPES_EXT_SHA="35a52c2ffa51af11791d917a487cb85fa2097fc10ac9af09e4a0d7e062b6f6f4"

AENEAS_OLEAN_SHA="1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608"
AENEAS_COMMIT="0d21a9ec7bbbb110110cacc14464a47fd71c8705"
MATHLIB_COMMIT="9d581dfff2e41de989072ea63abf3daf69311520"
LEAN_COMMIT="b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a"

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
WORKTREE=""
HOST="${V2_PIN_HOST:-}"
POOL_EMIT="${V2_PIN2_POOL_EMIT:-}"
VERIFIER_EMIT="${V2_PIN_VERIFIER_EMIT:-}"
PROVER_EMIT="${V2_PIN_PROVER_EMIT:-}"
ELF_PATH="${V2_PIN_ELF:-}"
POOL_ELF_PATH="${V2_PIN2_POOL_ELF:-}"
TOOLS_BIN="${ASPIS_TOOLS_BIN:-}"
AENEAS_LEAN_DIR="${AENEAS_LEAN:-}"
SKIP_LEAN_MODELS=0

while [[ $# -gt 0 ]]; do
    case "$1" in
        --worktree) WORKTREE="$2"; shift 2 ;;
        --host) HOST="$2"; shift 2 ;;
        --pool-emit) POOL_EMIT="$2"; shift 2 ;;
        --verifier-emit) VERIFIER_EMIT="$2"; shift 2 ;;
        --prover-emit) PROVER_EMIT="$2"; shift 2 ;;
        --elf) ELF_PATH="$2"; shift 2 ;;
        --pool-elf) POOL_ELF_PATH="$2"; shift 2 ;;
        --tools-bin) TOOLS_BIN="$2"; shift 2 ;;
        --aeneas-lean) AENEAS_LEAN_DIR="$2"; shift 2 ;;
        --skip-lean-models) SKIP_LEAN_MODELS=1; shift ;;
        -h|--help) usage; exit 0 ;;
        -*) echo "Unknown option: $1" >&2; usage >&2; exit 2 ;;
        *)
            if [[ -z "$WORKTREE" ]]; then
                WORKTREE="$1"
            elif [[ -z "$HOST" ]]; then
                HOST="$1"
            else
                echo "Unexpected positional argument: $1" >&2
                usage >&2
                exit 2
            fi
            shift
            ;;
    esac
done

if [[ -z "$WORKTREE" ]]; then
    WORKTREE=$(git -C "$SCRIPT_DIR" rev-parse --show-toplevel)
fi
WORKTREE=$(cd "$WORKTREE" && pwd)
V2_DIR="$WORKTREE/docs/v2-128"

if [[ ! -d "$V2_DIR" ]]; then
    echo "FAIL: missing docs/v2-128 in worktree $WORKTREE" >&2
    exit 1
fi

if command -v sha256sum >/dev/null 2>&1; then
    SHA_CMD=(sha256sum)
else
    SHA_CMD=(shasum -a 256)
fi

PASS_COUNT=0
FAIL_COUNT=0

ok()   { PASS_COUNT=$((PASS_COUNT + 1)); printf 'PASS  %s\n' "$1"; }
fail() { FAIL_COUNT=$((FAIL_COUNT + 1)); printf 'FAIL  %s\n' "$1" >&2; }

check_eq() {
    local label=$1 expected=$2 actual=$3
    if [[ "$actual" == "$expected" ]]; then
        ok "$label ($expected)"
    else
        fail "$label: expected $expected, got ${actual:-<empty>}"
    fi
}

echo "=== $PIN_NAME verification ==="
echo "Worktree: $WORKTREE"
if [[ -n "$HOST" ]]; then
    echo "Build host: [configured via --host]"
fi

# 1. Base Rust commit check
if git -C "$WORKTREE" cat-file -t "$BASE_COMMIT" 2>/dev/null | grep -qx commit; then
    ok "git base commit $BASE_COMMIT present"
else
    fail "git base commit $BASE_COMMIT missing from repository"
fi

if grep -q "rev=$BASE_COMMIT" "$V2_DIR/prepare_review_v2.sh" && \
   grep -q "rev='$BASE_COMMIT'" "$V2_DIR/generate.py"; then
    ok "prepare_review_v2.sh and generate.py pin base commit $BASE_COMMIT"
else
    fail "prepare scripts do not match base commit $BASE_COMMIT"
fi

# 2. Inherited V2-PIN-1 base overlays (170 files) + V2-PIN-2 overlay/driver/evidence manifest (18 files)
if [[ -f "$V2_DIR/v2-pin1.sha256" ]]; then
    if (cd "$V2_DIR" && "${SHA_CMD[@]}" -c v2-pin1.sha256 >/dev/null 2>&1); then
        n_pin1=$(wc -l < "$V2_DIR/v2-pin1.sha256" | tr -d ' ')
        ok "inherited V2-PIN-1 base overlay manifest v2-pin1.sha256 ($n_pin1 files)"
    else
        fail "v2-pin1.sha256 checksum mismatch"
        (cd "$V2_DIR" && "${SHA_CMD[@]}" -c v2-pin1.sha256 2>&1 | grep -v ': OK$' >&2 || true)
    fi
else
    fail "missing docs/v2-128/v2-pin1.sha256"
fi

if [[ -f "$V2_DIR/v2-pin2.sha256" ]]; then
    if (cd "$V2_DIR" && "${SHA_CMD[@]}" -c v2-pin2.sha256 >/dev/null 2>&1); then
        n_pin2=$(wc -l < "$V2_DIR/v2-pin2.sha256" | tr -d ' ')
        ok "V2-PIN-2 overlay, extraction and evidence manifest v2-pin2.sha256 ($n_pin2 files)"
    else
        fail "v2-pin2.sha256 checksum mismatch"
        (cd "$V2_DIR" && "${SHA_CMD[@]}" -c v2-pin2.sha256 2>&1 | grep -v ': OK$' >&2 || true)
    fi
else
    fail "missing docs/v2-128/v2-pin2.sha256"
fi

# 3. Byte-identical verifier and prover committed extraction records
check_eq "extract/elf.tsv verifier ELF SHA-256" "$VERIFIER_ELF_SHA" \
    "$(awk '$1=="fixture13"{print $3}' "$V2_DIR/extract/elf.tsv")"
check_eq "extract/elf.tsv verifier ELF bytes" "$VERIFIER_ELF_BYTES" \
    "$(awk '$1=="fixture13"{print $2}' "$V2_DIR/extract/elf.tsv")"
check_eq "extract/llbc.tsv verifier normalised LLBC" "$VERIFIER_LLBC_SHA" \
    "$(awk '$1=="strict13"{print $5}' "$V2_DIR/extract/llbc.tsv")"
check_eq "extract/llbc.tsv prover normalised LLBC" "$PROVER_LLBC_SHA" \
    "$(awk '$1=="guarded"{print $5}' "$V2_DIR/extract/llbc.tsv")"
check_eq "extract/trees.tsv AspisV2 tree" "$VERIFIER_TREE_SHA" \
    "$(awk '$1=="AspisV2"{print $3}' "$V2_DIR/extract/trees.tsv")"
check_eq "extract/trees.tsv AspisV2Prover tree" "$PROVER_TREE_SHA" \
    "$(awk '$1=="AspisV2Prover"{print $3}' "$V2_DIR/extract/trees.tsv")"
check_eq "extract/lean.sha256 verifier Funs.lean" "$VERIFIER_FUNS_SHA" \
    "$(awk '$2=="strict13/raw/AspisV2/Funs.lean"{print $1}' "$V2_DIR/extract/lean.sha256")"
check_eq "extract/lean.sha256 prover Funs.lean" "$PROVER_FUNS_SHA" \
    "$(awk '$2=="guarded/raw/AspisV2Prover/Funs.lean"{print $1}' "$V2_DIR/extract/lean.sha256")"

# 4. V2-PIN-2 Pool committed extraction and ELF records
check_eq "pin2/pool-elf.tsv aspis_pool.so SHA-256" "$POOL_ELF_SHA" \
    "$(awk '$1=="aspis_pool.so"{print $3}' "$V2_DIR/pin2/pool-elf.tsv")"
check_eq "pin2/pool-elf.tsv aspis_pool.so bytes" "$POOL_ELF_BYTES" \
    "$(awk '$1=="aspis_pool.so"{print $2}' "$V2_DIR/pin2/pool-elf.tsv")"
check_eq "pin2/pool-elf.tsv verifier ELF byte-identical" "$VERIFIER_ELF_SHA" \
    "$(awk '$1=="aspis_r1_cost_probe_program.so"{print $3}' "$V2_DIR/pin2/pool-elf.tsv")"
check_eq "pin2/pool-trees.tsv AspisV2PoolPin2 tree" "$POOL_TREE_SHA" \
    "$(awk '$1=="AspisV2PoolPin2"{print $3}' "$V2_DIR/pin2/pool-trees.tsv")"
check_eq "pin2/pool-llbc.tsv run1 normalised LLBC" "$POOL_LLBC_SHA" \
    "$(awk '$1=="pin2-emit-run1"{print $5}' "$V2_DIR/pin2/pool-llbc.tsv")"
check_eq "pin2/pool-llbc.tsv run2 normalised LLBC" "$POOL_LLBC_SHA" \
    "$(awk '$1=="pin2-emit-run2"{print $5}' "$V2_DIR/pin2/pool-llbc.tsv")"

check_eq "pin2/pool-lean.sha256 AspisV2Pool/Funs.lean" "$POOL_FUNS_SHA" \
    "$(awk '$2=="raw/AspisV2Pool/Funs.lean"{print $1}' "$V2_DIR/pin2/pool-lean.sha256")"
check_eq "pin2/pool-lean.sha256 AspisV2Pool/FunsExternal_Template.lean" "$POOL_FUNS_EXT_SHA" \
    "$(awk '$2=="raw/AspisV2Pool/FunsExternal_Template.lean"{print $1}' "$V2_DIR/pin2/pool-lean.sha256")"
check_eq "pin2/pool-lean.sha256 AspisV2Pool/Types.lean" "$POOL_TYPES_SHA" \
    "$(awk '$2=="raw/AspisV2Pool/Types.lean"{print $1}' "$V2_DIR/pin2/pool-lean.sha256")"
check_eq "pin2/pool-lean.sha256 AspisV2Pool/TypesExternal_Template.lean" "$POOL_TYPES_EXT_SHA" \
    "$(awk '$2=="raw/AspisV2Pool/TypesExternal_Template.lean"{print $1}' "$V2_DIR/pin2/pool-lean.sha256")"

if grep -q "aeneas $AENEAS_COMMIT" "$V2_DIR/pin2/versions.txt" && \
   grep -q "commit $LEAN_COMMIT" "$V2_DIR/pin2/versions.txt"; then
    ok "pin2/versions.txt records Aeneas $AENEAS_COMMIT and Lean $LEAN_COMMIT"
else
    fail "pin2/versions.txt toolchain commit mismatch"
fi

if ! grep -Eq '^(sorry|axiom|opaque) [1-9]' "$V2_DIR/pin2/pool-boundaries.txt"; then
    ok "pin2/pool-boundaries.txt records zero sorry/axiom/opaque in Types.lean and Funs.lean"
else
    fail "pin2/pool-boundaries.txt contains non-zero sorry/axiom/opaque"
fi

# 5. Committed Lean model and refinement hashes (preserved from V2-PIN-1)
if [[ "$SKIP_LEAN_MODELS" -eq 0 ]]; then
    for mf in lean/P4.sha256 lean/P8.sha256 lean/P9.sha256 lean/P10.sha256 \
              lean/P11.sha256 lean/P12.sha256 lean/P13.sha256 lean/ZK.sha256; do
        if [[ -f "$V2_DIR/$mf" ]]; then
            if (cd "$V2_DIR" && "${SHA_CMD[@]}" -c "$mf" >/dev/null 2>&1); then
                cnt=$(wc -l < "$V2_DIR/$mf" | tr -d ' ')
                ok "committed Lean manifest $mf ($cnt files)"
            else
                fail "committed Lean manifest $mf mismatch"
            fi
        fi
    done

    if [[ -d "$V2_DIR/refine" ]]; then
        if n_refine=$(python3 - "$V2_DIR/refine" <<'PY'
import csv, hashlib, sys
from pathlib import Path

ref = Path(sys.argv[1])
seen = {}
for tsv in sorted(ref.glob("*runs.tsv")):
    with tsv.open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            t = row["target"]
            cand = ref / t[len("Refine/"):] if t.startswith("Refine/") else ref / t
            if cand.exists():
                seen.setdefault(cand, set()).add(row["source_sha256"])
bad = []
for cand, hashes in seen.items():
    actual = hashlib.sha256(cand.read_bytes()).hexdigest()
    if actual not in hashes:
        bad.append((cand.name, sorted(hashes), actual))
if bad:
    for item in bad:
        print(f"MISMATCH {item[0]}: no receipt records {item[2]}", file=sys.stderr)
    sys.exit(1)
print(len(seen))
PY
        ); then
            ok "every committed refine proof file matches a recorded run ($n_refine files)"
        else
            fail "committed docs/v2-128/refine/*runs.tsv source hash mismatch"
        fi
    fi
fi

# Helper to execute a command locally or via SSH when --host is set
run_target() {
    if [[ -n "$HOST" ]]; then
        ssh -n -o BatchMode=yes "$HOST" "$@"
    else
        bash -c "$1"
    fi
}

target_sha_size() {
    local p=$1
    run_target "python3 -c '
import hashlib, os, sys
p = sys.argv[1]
if not os.path.isfile(p):
    sys.exit(3)
with open(p, \"rb\") as f:
    h = hashlib.sha256()
    for chunk in iter(lambda: f.read(1 << 20), b\"\"):
        h.update(chunk)
print(h.hexdigest(), os.path.getsize(p))
' $(printf '%q' "$p")"
}

# 6. Optional emitted Pool Lean / LLBC check
if [[ -n "$POOL_EMIT" ]]; then
    PL_BASE=$(run_target "if [ -d $(printf '%q' "$POOL_EMIT/emission") ]; then echo $(printf '%q' "$POOL_EMIT/emission"); else echo $(printf '%q' "$POOL_EMIT"); fi")
    for pair in \
        "raw/AspisV2Pool/Funs.lean:$POOL_FUNS_SHA" \
        "raw/AspisV2Pool/FunsExternal_Template.lean:$POOL_FUNS_EXT_SHA" \
        "raw/AspisV2Pool/Types.lean:$POOL_TYPES_SHA" \
        "raw/AspisV2Pool/TypesExternal_Template.lean:$POOL_TYPES_EXT_SHA"; do
        rel="${pair%%:*}"
        exp="${pair#*:}"
        if out=$(target_sha_size "$PL_BASE/$rel" 2>/dev/null); then
            got="${out%% *}"
            check_eq "emitted pool $rel" "$exp" "$got"
        else
            fail "missing emitted pool file $rel"
        fi
    done
    if llbc_actual=$(run_target "if [ -f $(printf '%q' "$PL_BASE/inventory.log") ]; then awk '/paths normalised/{print \$1}' $(printf '%q' "$PL_BASE/inventory.log"); fi" 2>/dev/null) && [[ -n "$llbc_actual" ]]; then
        check_eq "emitted pool normalised LLBC" "$POOL_LLBC_SHA" "$llbc_actual"
    fi
fi

# 7. Optional emitted verifier Lean / LLBC check
if [[ -n "$VERIFIER_EMIT" ]]; then
    V_BASE=$(run_target "if [ -d $(printf '%q' "$VERIFIER_EMIT/emission") ]; then echo $(printf '%q' "$VERIFIER_EMIT/emission"); else echo $(printf '%q' "$VERIFIER_EMIT"); fi")
    for pair in \
        "raw/AspisV2/Funs.lean:$VERIFIER_FUNS_SHA" \
        "raw/AspisV2/FunsExternal_Template.lean:$VERIFIER_FUNS_EXT_SHA" \
        "raw/AspisV2/Types.lean:$VERIFIER_TYPES_SHA" \
        "raw/AspisV2/TypesExternal_Template.lean:$VERIFIER_TYPES_EXT_SHA"; do
        rel="${pair%%:*}"
        exp="${pair#*:}"
        if out=$(target_sha_size "$V_BASE/$rel" 2>/dev/null); then
            got="${out%% *}"
            check_eq "emitted verifier $rel" "$exp" "$got"
        else
            fail "missing emitted verifier file $rel"
        fi
    done
    if llbc_actual=$(run_target "if [ -f $(printf '%q' "$V_BASE/inventory.log") ]; then awk '/paths normalised/{print \$1}' $(printf '%q' "$V_BASE/inventory.log"); fi" 2>/dev/null) && [[ -n "$llbc_actual" ]]; then
        check_eq "emitted verifier normalised LLBC" "$VERIFIER_LLBC_SHA" "$llbc_actual"
    fi
fi

# 8. Optional emitted prover Lean / LLBC check
if [[ -n "$PROVER_EMIT" ]]; then
    P_BASE=$(run_target "if [ -d $(printf '%q' "$PROVER_EMIT/emission") ]; then echo $(printf '%q' "$PROVER_EMIT/emission"); else echo $(printf '%q' "$PROVER_EMIT"); fi")
    for pair in \
        "raw/AspisV2Prover/Funs.lean:$PROVER_FUNS_SHA" \
        "raw/AspisV2Prover/FunsExternal_Template.lean:$PROVER_FUNS_EXT_SHA" \
        "raw/AspisV2Prover/Types.lean:$PROVER_TYPES_SHA" \
        "raw/AspisV2Prover/TypesExternal_Template.lean:$PROVER_TYPES_EXT_SHA"; do
        rel="${pair%%:*}"
        exp="${pair#*:}"
        if out=$(target_sha_size "$P_BASE/$rel" 2>/dev/null); then
            got="${out%% *}"
            check_eq "emitted prover $rel" "$exp" "$got"
        else
            fail "missing emitted prover file $rel"
        fi
    done
    if llbc_actual=$(run_target "if [ -f $(printf '%q' "$P_BASE/inventory.log") ]; then awk '/paths normalised/{print \$1}' $(printf '%q' "$P_BASE/inventory.log"); fi" 2>/dev/null) && [[ -n "$llbc_actual" ]]; then
        check_eq "emitted prover normalised LLBC" "$PROVER_LLBC_SHA" "$llbc_actual"
    fi
fi

# 9. Optional verifier SBF v3 ELF check (explicitly flags superseded ELF)
if [[ -n "$ELF_PATH" ]]; then
    if out=$(target_sha_size "$ELF_PATH" 2>/dev/null); then
        got_sha="${out%% *}"
        got_sz="${out#* }"
        if [[ "$got_sha" == "$SUPERSEDED_VERIFIER_ELF_SHA" ]]; then
            fail "verifier ELF matches SUPERSEDED record ELF $SUPERSEDED_VERIFIER_ELF_SHA (expected $VERIFIER_ELF_SHA)"
        else
            check_eq "verifier SBF v3 ELF SHA-256 (byte-identical to V2-PIN-1)" "$VERIFIER_ELF_SHA" "$got_sha"
            check_eq "verifier SBF v3 ELF bytes" "$VERIFIER_ELF_BYTES" "$got_sz"
        fi
    else
        fail "verifier ELF not found at supplied path"
    fi
fi

# 10. Optional pool SBF v3 ELF check (explicitly flags superseded V2-PIN-1 Pool ELF)
if [[ -n "$POOL_ELF_PATH" ]]; then
    if out=$(target_sha_size "$POOL_ELF_PATH" 2>/dev/null); then
        got_sha="${out%% *}"
        got_sz="${out#* }"
        if [[ "$got_sha" == "$SUPERSEDED_POOL_ELF_SHA" ]]; then
            fail "pool ELF matches SUPERSEDED V2-PIN-1 Pool ELF $SUPERSEDED_POOL_ELF_SHA (expected $PIN_NAME Pool ELF $POOL_ELF_SHA)"
        elif [[ "$got_sha" == "$REJECTED_PIN2_POOL_ELF_SHA" ]]; then
            fail "pool ELF matches REJECTED V2-PIN-2 candidate Pool ELF $REJECTED_PIN2_POOL_ELF_SHA (F1 marker-bump vulnerability; expected $POOL_ELF_SHA)"
        else
            check_eq "pool SBF v3 ELF SHA-256" "$POOL_ELF_SHA" "$got_sha"
            check_eq "pool SBF v3 ELF bytes" "$POOL_ELF_BYTES" "$got_sz"
        fi
    else
        fail "pool ELF not found at supplied path"
    fi
fi

# 11. Optional Charon/Aeneas binary hashes
if [[ -n "$TOOLS_BIN" ]]; then
    while read -r exp name; do
        if out=$(target_sha_size "$TOOLS_BIN/$name" 2>/dev/null); then
            check_eq "tool binary $name" "$exp" "${out%% *}"
        else
            fail "tool binary $name not found in tools-bin"
        fi
    done < "$V2_DIR/extract/tools.sha256"
fi

# 12. Optional Aeneas Lean library & Mathlib pin check
if [[ -n "$AENEAS_LEAN_DIR" ]]; then
    if out=$(target_sha_size "$AENEAS_LEAN_DIR/.lake/build/lib/lean/Aeneas.olean" 2>/dev/null); then
        check_eq "Aeneas.olean SHA-256" "$AENEAS_OLEAN_SHA" "${out%% *}"
    else
        fail "Aeneas.olean not found under aeneas-lean directory"
    fi
    if a_rev=$(run_target "git -C $(printf '%q' "$AENEAS_LEAN_DIR") rev-parse HEAD 2>/dev/null || true") && [[ -n "$a_rev" ]]; then
        check_eq "Aeneas git commit" "$AENEAS_COMMIT" "$a_rev"
    fi
    if m_rev=$(run_target "git -C $(printf '%q' "$AENEAS_LEAN_DIR/.lake/packages/mathlib") rev-parse HEAD 2>/dev/null || true") && [[ -n "$m_rev" ]]; then
        check_eq "Mathlib git commit" "$MATHLIB_COMMIT" "$m_rev"
    fi
fi

echo "=== Summary: $PASS_COUNT passed, $FAIL_COUNT failed ==="
if [[ "$FAIL_COUNT" -ne 0 ]]; then
    exit 1
fi
