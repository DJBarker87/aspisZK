#!/usr/bin/env bash
# Fast integrity checker for Aspis V2-PIN-3 (Faerie Gold on width-24 Poseidon2).
# Verifies pinned base commit, V2-PIN-1 + V2-PIN-2 + V2-PIN-3 source overlay
# manifests, all three V2-PIN-3 Aeneas extractions (AspisV2, AspisV2Prover,
# AspisV2Pool), both SBF v3 ELF records, fixtures, masking rank certificate, and
# (optionally, locally or on a build host via SSH) emitted Lean modules, LLBCs,
# Aeneas library/tools and compiled ELFs. Does not rebuild anything.
set -euo pipefail

usage() {
    cat <<'EOF'
Usage: pin_check3.sh [WORKTREE] [USER@HOST] [options]

Positional arguments (both optional):
  WORKTREE               Repository worktree root (default: repo root of this script)
  USER@HOST              Optional SSH target for build-host artifact checks

Options:
  --worktree DIR         Repository worktree root
  --host USER@HOST       Optional SSH target (overrides env V2_PIN_HOST)
  --pool-emit DIR        Pool emission dir or parent containing emission/
  --verifier-emit DIR    Verifier emission dir or parent containing emission/
  --prover-emit DIR      Prover emission dir or parent containing emission/
  --elf PATH             V2-PIN-3 verifier SBF v3 ELF path to verify
  --pool-elf PATH        V2-PIN-3 Pool SBF v3 ELF path to verify
  --tools-bin DIR        Directory containing charon, charon-driver, aeneas
  --aeneas-lean DIR      Precompiled Aeneas backends/lean directory
  -h, --help             Show this help message

Environment fallbacks (overridden by flags):
  V2_PIN_HOST, V2_PIN3_POOL_EMIT, V2_PIN3_VERIFIER_EMIT, V2_PIN3_PROVER_EMIT,
  V2_PIN3_ELF, V2_PIN3_POOL_ELF, ASPIS_TOOLS_BIN, AENEAS_LEAN
EOF
}

PIN_NAME="V2-PIN-3"
BASE_COMMIT="43efee80665356da7e07ca4cbb9617f7f1f01cbc"

# V2-PIN-3 compiled SBF v3 ELFs (post-D1/D2/D3 remediation)
VERIFIER_ELF_SHA="682fb573675f2e22543a1ed333bafe3a542348f226f1bd1806d8cd2155a66239"
VERIFIER_ELF_BYTES="1796096"
POOL_ELF_SHA="f1eb3289fa208abe5e587cad3df4109bcd1fa1959c87d2cf4f0dce578fa5db4f"
POOL_ELF_BYTES="505312"

# Superseded ELFs (explicitly rejected if passed)
SUPERSEDED_VERIFIER_PIN3CAND_SHA="98a4206a6bca4e872146d706db004f90ac6f00d72580e626d748b5853985957e"
SUPERSEDED_POOL_PIN3CAND_SHA="8b3c6b634e0adb4527eb7f2cedb37453d8497be19666be41b38224d912f6183e"
SUPERSEDED_VERIFIER_PIN12_SHA="86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d"
SUPERSEDED_VERIFIER_REC_SHA="26413556643c199929b383d1a0d656436561caf43807e9408f90cc9322bf82f5"
SUPERSEDED_POOL_PIN2_SHA="af42551c000e2e5a50204fdf8f72d8885a114831614e84a727cbb0968486f640"
SUPERSEDED_POOL_PIN1_SHA="a0f5175f7b1bba93b6b658e0ac274540b9b7547b323bd797ce1d415f2632e16b"
REJECTED_POOL_PIN2_SHA="b3a7ba3e7b541e03d34adcea50a4fd8b5fc7d5b88b2ad13ebff70f24ec2cfa3d"

# V2-PIN-3 reconstructed source trees
VERIFIER_TREE_SHA="eabd45cf39bd8ebb80564aac281705b7c6354691e217d11ee1f83ac89d8b09c6"
PROVER_TREE_SHA="1810982d962a820124339097e052fb70dc509b10c25f5b102522fea3032dd728"
POOL_TREE_SHA="eabd45cf39bd8ebb80564aac281705b7c6354691e217d11ee1f83ac89d8b09c6"

# V2-PIN-3 normalised LLBC hashes
VERIFIER_LLBC_SHA="7d27c42f64fd727c09203766b710a5272c9504f0205f22dfe5a25994e7fc51fe"
PROVER_LLBC_SHA="0f85073b45d31239cc58b4d04ab70616903c59f5ebcac4e9a05d13a8b3d5e9e0"
POOL_LLBC_SHA="39784f6faa8cc32d03c2c5ac1f59f973bdac27963088522d1c5b9a12543b41b4"

# V2-PIN-3 Aeneas emitted Lean modules
VERIFIER_FUNS_SHA="fe9969ccac470594c2c87d6e39ec4274f43cfd735b568d420e08c2841780ae6c"
VERIFIER_FUNS_EXT_SHA="55183fd49641edf1f4a36ee6ec2d7c0548d9fb0b4ceffaf8b793ae3399c96181"
VERIFIER_TYPES_SHA="644ae3cea5854460d16f257efa46707d8a07d43f576ae2b720790113762a8cae"
VERIFIER_TYPES_EXT_SHA="0319aaf1b8ec5368ebb24de525da05a86fb966e625acd8eb0d9086592c6c8910"

PROVER_FUNS_SHA="54792cd604c2bf59077f3d64a9c445be07f1c8cb8d715a27163623a638894a83"
PROVER_FUNS_EXT_SHA="1a966f92c9c22d27405300a8d9ebf04f93675df4bba909cf2702f917f91cf849"
PROVER_TYPES_SHA="fa1fb4c01a8d26d3ca79d0cbda35a7b08f8d8666c5b6f9f2832f22cdd169e215"
PROVER_TYPES_EXT_SHA="42943cc4254bd00249c0633ae5a207084c28c2cf24ddd699294c4f712f33633c"

POOL_FUNS_SHA="d9243c1dbb4f67a72006484001a8dbcadd8703699c7f9f5c365ab216f0993df7"
POOL_FUNS_EXT_SHA="ec2903ec8c2f5a234c9293dd86a10b345f49b9b4c280b5f6e19b15d146305717"
POOL_TYPES_SHA="a62b7fca6646c26071567ba1cc005f2f18b94a0bd6d6bdbb2e74d3a5130098f3"
POOL_TYPES_EXT_SHA="35a52c2ffa51af11791d917a487cb85fa2097fc10ac9af09e4a0d7e062b6f6f4"

# Native fixtures (v2_record_fixture, 65372 B)
FIXTURE_WD_SHA="5406a31451950239062bfde2be949c4356628421c6dbb541b08e20f745a5d628"
FIXTURE_TR_SHA="aae7ac78017b7e545a838db38536475077ca02fdae05d38062f581635fef6877"

# Toolchain pins (unchanged from V2-PIN-1 / V2-PIN-2)
AENEAS_OLEAN_SHA="1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608"
AENEAS_COMMIT="0d21a9ec7bbbb110110cacc14464a47fd71c8705"
MATHLIB_COMMIT="9d581dfff2e41de989072ea63abf3daf69311520"
LEAN_COMMIT="b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a"

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
WORKTREE=""
HOST="${V2_PIN_HOST:-}"
POOL_EMIT="${V2_PIN3_POOL_EMIT:-}"
VERIFIER_EMIT="${V2_PIN3_VERIFIER_EMIT:-}"
PROVER_EMIT="${V2_PIN3_PROVER_EMIT:-}"
ELF_PATH="${V2_PIN3_ELF:-}"
POOL_ELF_PATH="${V2_PIN3_POOL_ELF:-}"
TOOLS_BIN="${ASPIS_TOOLS_BIN:-}"
AENEAS_LEAN_DIR="${AENEAS_LEAN:-}"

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

# 2. Inherited V2-PIN-1, V2-PIN-2, and new V2-PIN-3 manifests
for mf in v2-pin1.sha256 v2-pin2.sha256 v2-pin3.sha256; do
    if [[ -f "$V2_DIR/$mf" ]]; then
        if (cd "$V2_DIR" && "${SHA_CMD[@]}" -c "$mf" >/dev/null 2>&1); then
            n_f=$(wc -l < "$V2_DIR/$mf" | tr -d ' ')
            ok "manifest $mf ($n_f files)"
        else
            fail "$mf checksum mismatch"
            (cd "$V2_DIR" && "${SHA_CMD[@]}" -c "$mf" 2>&1 | grep -v ': OK$' >&2 || true)
        fi
    else
        fail "missing docs/v2-128/$mf"
    fi
done

# 3. Committed V2-PIN-3 ELF, tree, LLBC, Lean and fixture records
check_eq "pin3/pin3-elf.tsv verifier ELF SHA-256" "$VERIFIER_ELF_SHA" \
    "$(awk '$1=="aspis_r1_cost_probe_program.so"{print $3}' "$V2_DIR/pin3/pin3-elf.tsv")"
check_eq "pin3/pin3-elf.tsv verifier ELF bytes" "$VERIFIER_ELF_BYTES" \
    "$(awk '$1=="aspis_r1_cost_probe_program.so"{print $2}' "$V2_DIR/pin3/pin3-elf.tsv")"
check_eq "pin3/pin3-elf.tsv pool ELF SHA-256" "$POOL_ELF_SHA" \
    "$(awk '$1=="aspis_pool.so"{print $3}' "$V2_DIR/pin3/pin3-elf.tsv")"
check_eq "pin3/pin3-elf.tsv pool ELF bytes" "$POOL_ELF_BYTES" \
    "$(awk '$1=="aspis_pool.so"{print $2}' "$V2_DIR/pin3/pin3-elf.tsv")"

check_eq "pin3/pin3-trees.tsv AspisV2Pin3 tree" "$VERIFIER_TREE_SHA" \
    "$(awk '$1=="AspisV2Pin3"{print $3}' "$V2_DIR/pin3/pin3-trees.tsv")"
check_eq "pin3/pin3-trees.tsv AspisV2ProverPin3 tree" "$PROVER_TREE_SHA" \
    "$(awk '$1=="AspisV2ProverPin3"{print $3}' "$V2_DIR/pin3/pin3-trees.tsv")"
check_eq "pin3/pin3-trees.tsv AspisV2PoolPin3 tree" "$POOL_TREE_SHA" \
    "$(awk '$1=="AspisV2PoolPin3"{print $3}' "$V2_DIR/pin3/pin3-trees.tsv")"

check_eq "pin3/pin3-llbc.tsv verifier normalised LLBC" "$VERIFIER_LLBC_SHA" \
    "$(awk '$1=="pin3-verifier"{print $5}' "$V2_DIR/pin3/pin3-llbc.tsv")"
check_eq "pin3/pin3-llbc.tsv prover normalised LLBC" "$PROVER_LLBC_SHA" \
    "$(awk '$1=="pin3-prover"{print $5}' "$V2_DIR/pin3/pin3-llbc.tsv")"
check_eq "pin3/pin3-llbc.tsv pool normalised LLBC" "$POOL_LLBC_SHA" \
    "$(awk '$1=="pin3-pool"{print $5}' "$V2_DIR/pin3/pin3-llbc.tsv")"

check_eq "pin3/pin3-lean.sha256 AspisV2/Funs.lean" "$VERIFIER_FUNS_SHA" \
    "$(awk '$2=="verifier/raw/AspisV2/Funs.lean"{print $1}' "$V2_DIR/pin3/pin3-lean.sha256")"
check_eq "pin3/pin3-lean.sha256 AspisV2/FunsExternal_Template.lean" "$VERIFIER_FUNS_EXT_SHA" \
    "$(awk '$2=="verifier/raw/AspisV2/FunsExternal_Template.lean"{print $1}' "$V2_DIR/pin3/pin3-lean.sha256")"
check_eq "pin3/pin3-lean.sha256 AspisV2/Types.lean" "$VERIFIER_TYPES_SHA" \
    "$(awk '$2=="verifier/raw/AspisV2/Types.lean"{print $1}' "$V2_DIR/pin3/pin3-lean.sha256")"
check_eq "pin3/pin3-lean.sha256 AspisV2/TypesExternal_Template.lean" "$VERIFIER_TYPES_EXT_SHA" \
    "$(awk '$2=="verifier/raw/AspisV2/TypesExternal_Template.lean"{print $1}' "$V2_DIR/pin3/pin3-lean.sha256")"

check_eq "pin3/pin3-lean.sha256 AspisV2Prover/Funs.lean" "$PROVER_FUNS_SHA" \
    "$(awk '$2=="prover/raw/AspisV2Prover/Funs.lean"{print $1}' "$V2_DIR/pin3/pin3-lean.sha256")"
check_eq "pin3/pin3-lean.sha256 AspisV2Prover/FunsExternal_Template.lean" "$PROVER_FUNS_EXT_SHA" \
    "$(awk '$2=="prover/raw/AspisV2Prover/FunsExternal_Template.lean"{print $1}' "$V2_DIR/pin3/pin3-lean.sha256")"
check_eq "pin3/pin3-lean.sha256 AspisV2Prover/Types.lean" "$PROVER_TYPES_SHA" \
    "$(awk '$2=="prover/raw/AspisV2Prover/Types.lean"{print $1}' "$V2_DIR/pin3/pin3-lean.sha256")"
check_eq "pin3/pin3-lean.sha256 AspisV2Prover/TypesExternal_Template.lean" "$PROVER_TYPES_EXT_SHA" \
    "$(awk '$2=="prover/raw/AspisV2Prover/TypesExternal_Template.lean"{print $1}' "$V2_DIR/pin3/pin3-lean.sha256")"

check_eq "pin3/pin3-lean.sha256 AspisV2Pool/Funs.lean" "$POOL_FUNS_SHA" \
    "$(awk '$2=="pool/raw/AspisV2Pool/Funs.lean"{print $1}' "$V2_DIR/pin3/pin3-lean.sha256")"
check_eq "pin3/pin3-lean.sha256 AspisV2Pool/FunsExternal_Template.lean" "$POOL_FUNS_EXT_SHA" \
    "$(awk '$2=="pool/raw/AspisV2Pool/FunsExternal_Template.lean"{print $1}' "$V2_DIR/pin3/pin3-lean.sha256")"
check_eq "pin3/pin3-lean.sha256 AspisV2Pool/Types.lean" "$POOL_TYPES_SHA" \
    "$(awk '$2=="pool/raw/AspisV2Pool/Types.lean"{print $1}' "$V2_DIR/pin3/pin3-lean.sha256")"
check_eq "pin3/pin3-lean.sha256 AspisV2Pool/TypesExternal_Template.lean" "$POOL_TYPES_EXT_SHA" \
    "$(awk '$2=="pool/raw/AspisV2Pool/TypesExternal_Template.lean"{print $1}' "$V2_DIR/pin3/pin3-lean.sha256")"

check_eq "pin3/pin3-fixtures.tsv native withdrawal proof SHA-256" "$FIXTURE_WD_SHA" \
    "$(awk '$1=="v2_record_fixture" && $2=="withdrawal"{print $4}' "$V2_DIR/pin3/pin3-fixtures.tsv")"
check_eq "pin3/pin3-fixtures.tsv native transfer proof SHA-256" "$FIXTURE_TR_SHA" \
    "$(awk '$1=="v2_record_fixture" && $2=="transfer"{print $4}' "$V2_DIR/pin3/pin3-fixtures.tsv")"

if grep -q "aeneas $AENEAS_COMMIT" "$V2_DIR/pin3/versions.txt" && \
   grep -q "commit $LEAN_COMMIT" "$V2_DIR/pin3/versions.txt"; then
    ok "pin3/versions.txt records Aeneas $AENEAS_COMMIT and Lean $LEAN_COMMIT"
else
    fail "pin3/versions.txt toolchain commit mismatch"
fi

for bf in pin3/pin3-verifier-boundaries.txt pin3/pin3-prover-boundaries.txt pin3/pin3-pool-boundaries.txt; do
    if ! grep -Eq '^(sorry|axiom|opaque) [1-9]' "$V2_DIR/$bf"; then
        ok "$bf records zero sorry/axiom/opaque"
    else
        fail "$bf contains non-zero sorry/axiom/opaque"
    fi
done

# 4. Verify Phase 2 evidence gates (CU <= 1,299,999, 151/151 neg, 61/61 rec, 44/44 mutants, rank certificate, prover timing)
if python3 - "$V2_DIR/v2-pin3-evidence" "$VERIFIER_ELF_SHA" "$POOL_ELF_SHA" <<'PY'
import json, sys
from pathlib import Path

ev = Path(sys.argv[1])
ver_sha, pool_sha = sys.argv[2], sys.argv[3]

lm = json.loads((ev / "v2_pin3_lifecycle_matrix.json").read_text())
assert lm["verifier_elf_sha256"] == ver_sha and lm["pool_elf_sha256"] == pool_sha
assert len(lm["cases"]) == 8
assert all(c["transaction_cu"] <= 1299999 and c["proof_bytes"] == 65372 and c["replay_unchanged"] for c in lm["cases"])
assert all(v <= 1299999 for v in lm["peak_cu_by_instruction"].values())

fm = json.loads((ev / "v2_pin3_f5w24_matrix.json").read_text())
assert fm["verifier_elf_sha256"] == ver_sha and fm["pool_elf_sha256"] == pool_sha
assert len(fm["cases"]) == 8
assert all(c["transaction_cu"] <= 1299999 and c["proof_bytes"] == 65372 and c["replay_unchanged"] for c in fm["cases"])

wp = json.loads((ev / "v2_pin3_worst_lifecycle_probes.json").read_text())
assert wp["verifier_elf_sha256"] == ver_sha and wp["pool_elf_sha256"] == pool_sha
assert len(wp["worst_lifecycle_cu"]) == 10 and all(r["cu"] <= 1299999 for r in wp["worst_lifecycle_cu"])

wc = json.loads((ev / "v2_worst_cu_pin3.json").read_text())
assert wc["verifier_elf_sha256"] == ver_sha and wc["pool_elf_sha256"] == pool_sha
assert len(wc["cases"]) == 11 and all(c["strict_pass"] and c["cu"] <= 1299999 for c in wc["cases"])

rn = json.loads((ev / "v2_record_negative_pin3.json").read_text())
assert rn["verifier_elf_sha256"] == ver_sha and rn["pool_elf_sha256"] == pool_sha
assert rn["all_passed"] and rn["total_tests"] == 61

neg = json.loads((ev / "v2_pin3_negative.json").read_text())
assert neg["pool_elf_sha256"] == pool_sha and neg["total"] == 164 and neg["negative_passed"] == 147 and neg["positive_passed"] == 17

mut = json.loads((ev / "v2_pin3_mutations.json").read_text())
assert mut["total_killed"] == mut["total_mutants"] == 51 and mut["fg_killed"] == 14

rk = json.loads((ev / "v2_pin3_rank_certificate.json").read_text())
assert rk["privacy"]["relation_free_base_draws_row_lt_1023"] == 8246
assert rk["minors"]["trace"]["rank"] == 119
assert rk["minors"]["helper"]["rank"] == 209
assert rk["minors"]["D"]["rank"] == 319

pt = json.loads((ev / "v2_pin3_prover_timing.json").read_text())
assert pt["medians"]["withdrawal"]["within_plus_10pct"] and pt["medians"]["transfer"]["within_plus_10pct"]
PY
then
    ok "v2-pin3-evidence JSON gates consistent (CU <= 1,299,999, 164/164 neg, 61/61 rec, 51/51 mutants, ranks 119/209/319, timing <= +10%)"
else
    fail "v2-pin3-evidence JSON gate check failed"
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

# 5. Optional emitted Pool / Verifier / Prover Lean & LLBC checks
check_emit_dir() {
    local label=$1 dir=$2 ns=$3 llbc_exp=$4 funs_exp=$5 funs_ext_exp=$6 types_exp=$7 types_ext_exp=$8
    local base
    base=$(run_target "if [ -d $(printf '%q' "$dir/emission") ]; then echo $(printf '%q' "$dir/emission"); else echo $(printf '%q' "$dir"); fi")
    for pair in \
        "raw/$ns/Funs.lean:$funs_exp" \
        "raw/$ns/FunsExternal_Template.lean:$funs_ext_exp" \
        "raw/$ns/Types.lean:$types_exp" \
        "raw/$ns/TypesExternal_Template.lean:$types_ext_exp"; do
        rel="${pair%%:*}"
        exp="${pair#*:}"
        if out=$(target_sha_size "$base/$rel" 2>/dev/null); then
            check_eq "emitted $label $rel" "$exp" "${out%% *}"
        else
            fail "missing emitted $label file $rel"
        fi
    done
    if llbc_actual=$(run_target "if [ -f $(printf '%q' "$base/inventory.log") ]; then awk '/paths normalised/{print \$1}' $(printf '%q' "$base/inventory.log"); fi" 2>/dev/null) && [[ -n "$llbc_actual" ]]; then
        check_eq "emitted $label normalised LLBC" "$llbc_exp" "$llbc_actual"
    fi
}

[[ -n "$VERIFIER_EMIT" ]] && check_emit_dir verifier "$VERIFIER_EMIT" AspisV2 "$VERIFIER_LLBC_SHA" "$VERIFIER_FUNS_SHA" "$VERIFIER_FUNS_EXT_SHA" "$VERIFIER_TYPES_SHA" "$VERIFIER_TYPES_EXT_SHA"
[[ -n "$PROVER_EMIT" ]]   && check_emit_dir prover   "$PROVER_EMIT"   AspisV2Prover "$PROVER_LLBC_SHA" "$PROVER_FUNS_SHA" "$PROVER_FUNS_EXT_SHA" "$PROVER_TYPES_SHA" "$PROVER_TYPES_EXT_SHA"
[[ -n "$POOL_EMIT" ]]     && check_emit_dir pool     "$POOL_EMIT"     AspisV2Pool "$POOL_LLBC_SHA" "$POOL_FUNS_SHA" "$POOL_FUNS_EXT_SHA" "$POOL_TYPES_SHA" "$POOL_TYPES_EXT_SHA"

# 6. Optional verifier SBF v3 ELF check
if [[ -n "$ELF_PATH" ]]; then
    if out=$(target_sha_size "$ELF_PATH" 2>/dev/null); then
        got_sha="${out%% *}"
        got_sz="${out#* }"
        if [[ "$got_sha" == "$SUPERSEDED_VERIFIER_PIN3CAND_SHA" ]]; then
            fail "verifier ELF matches SUPERSEDED pre-D1 V2-PIN-3 candidate verifier ELF $SUPERSEDED_VERIFIER_PIN3CAND_SHA (expected $VERIFIER_ELF_SHA)"
        elif [[ "$got_sha" == "$SUPERSEDED_VERIFIER_PIN12_SHA" ]]; then
            fail "verifier ELF matches SUPERSEDED V2-PIN-1/V2-PIN-2 verifier ELF $SUPERSEDED_VERIFIER_PIN12_SHA (expected $VERIFIER_ELF_SHA)"
        elif [[ "$got_sha" == "$SUPERSEDED_VERIFIER_REC_SHA" ]]; then
            fail "verifier ELF matches SUPERSEDED pre-rewrite verifier ELF $SUPERSEDED_VERIFIER_REC_SHA (expected $VERIFIER_ELF_SHA)"
        else
            check_eq "verifier SBF v3 ELF SHA-256" "$VERIFIER_ELF_SHA" "$got_sha"
            check_eq "verifier SBF v3 ELF bytes" "$VERIFIER_ELF_BYTES" "$got_sz"
        fi
    else
        fail "verifier ELF not found at supplied path"
    fi
fi

# 7. Optional pool SBF v3 ELF check
if [[ -n "$POOL_ELF_PATH" ]]; then
    if out=$(target_sha_size "$POOL_ELF_PATH" 2>/dev/null); then
        got_sha="${out%% *}"
        got_sz="${out#* }"
        if [[ "$got_sha" == "$SUPERSEDED_POOL_PIN3CAND_SHA" ]]; then
            fail "pool ELF matches SUPERSEDED pre-D1 V2-PIN-3 candidate Pool ELF $SUPERSEDED_POOL_PIN3CAND_SHA (expected $POOL_ELF_SHA)"
        elif [[ "$got_sha" == "$SUPERSEDED_POOL_PIN2_SHA" ]]; then
            fail "pool ELF matches SUPERSEDED V2-PIN-2 Pool ELF $SUPERSEDED_POOL_PIN2_SHA (expected $POOL_ELF_SHA)"
        elif [[ "$got_sha" == "$SUPERSEDED_POOL_PIN1_SHA" ]]; then
            fail "pool ELF matches SUPERSEDED V2-PIN-1 Pool ELF $SUPERSEDED_POOL_PIN1_SHA (expected $POOL_ELF_SHA)"
        elif [[ "$got_sha" == "$REJECTED_POOL_PIN2_SHA" ]]; then
            fail "pool ELF matches REJECTED V2-PIN-2 Pool ELF $REJECTED_POOL_PIN2_SHA (expected $POOL_ELF_SHA)"
        else
            check_eq "pool SBF v3 ELF SHA-256" "$POOL_ELF_SHA" "$got_sha"
            check_eq "pool SBF v3 ELF bytes" "$POOL_ELF_BYTES" "$got_sz"
        fi
    else
        fail "pool ELF not found at supplied path"
    fi
fi

# 8. Optional Charon/Aeneas binary hashes
if [[ -n "$TOOLS_BIN" ]]; then
    while read -r exp name; do
        if out=$(target_sha_size "$TOOLS_BIN/$name" 2>/dev/null); then
            check_eq "tool binary $name" "$exp" "${out%% *}"
        else
            fail "tool binary $name not found in tools-bin"
        fi
    done < "$V2_DIR/extract/tools.sha256"
fi

# 9. Optional Aeneas Lean library & Mathlib pin check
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
