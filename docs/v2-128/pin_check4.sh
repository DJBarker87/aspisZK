#!/usr/bin/env bash
# Fast integrity checker for Aspis V2-PIN-4 candidate (Option D1 parallel salt squeezes).
# Verifies pinned base commit, V2-PIN-1 + V2-PIN-2 + untouched V2-PIN-3 + V2-PIN-4
# manifests, all three V2-PIN-4 Aeneas extractions (AspisV2, AspisV2Prover, AspisV2Pool),
# both SBF v3 ELF records, fixtures, masking rank and right-inverse certificates, and
# (optionally, locally or on a build host via SSH) emitted Lean modules, LLBCs,
# Aeneas library/tools and compiled ELFs. Explicitly rejects V2-PIN-3, V2-PIN-2, and
# V2-PIN-1 artefacts. Does not rebuild anything.
set -euo pipefail

usage() {
    cat <<'EOF'
Usage: pin_check4.sh [WORKTREE] [USER@HOST] [options]

Positional arguments (both optional):
  WORKTREE               Repository worktree root (default: repo root of this script)
  USER@HOST              Optional SSH target for build-host artifact checks

Options:
  --worktree DIR         Repository worktree root
  --host USER@HOST       Optional SSH target (overrides env V2_PIN_HOST)
  --pool-emit DIR        Pool emission dir or parent containing emission/
  --verifier-emit DIR    Verifier emission dir or parent containing emission/
  --prover-emit DIR      Prover emission dir or parent containing emission/
  --elf PATH             V2-PIN-4 verifier SBF v3 ELF path to verify
  --pool-elf PATH        V2-PIN-4 Pool SBF v3 ELF path to verify (unchanged from V2-PIN-3)
  --tools-bin DIR        Directory containing charon, charon-driver, aeneas
  --aeneas-lean DIR      Precompiled Aeneas backends/lean directory
  -h, --help             Show this help message

Environment fallbacks (overridden by flags):
  V2_PIN_HOST, V2_PIN4_POOL_EMIT, V2_PIN4_VERIFIER_EMIT, V2_PIN4_PROVER_EMIT,
  V2_PIN4_ELF, V2_PIN4_POOL_ELF, ASPIS_TOOLS_BIN, AENEAS_LEAN
EOF
}

PIN_NAME="V2-PIN-4 (CANDIDATE)"
BASE_COMMIT="43efee80665356da7e07ca4cbb9617f7f1f01cbc"

# V2-PIN-4 compiled SBF v3 ELFs (Option D1 verifier; Pool byte-identical to V2-PIN-3)
VERIFIER_ELF_SHA="ac8ac8494451d6fe5b600a7bb4bb6d621ebc33f183c1667576cd6b981e525fc0"
VERIFIER_ELF_BYTES="1777096"
POOL_ELF_SHA="f1eb3289fa208abe5e587cad3df4109bcd1fa1959c87d2cf4f0dce578fa5db4f"
POOL_ELF_BYTES="505312"

# Superseded ELFs (explicitly rejected if passed)
SUPERSEDED_VERIFIER_PIN3_SHA="682fb573675f2e22543a1ed333bafe3a542348f226f1bd1806d8cd2155a66239"
SUPERSEDED_VERIFIER_PIN3CAND_SHA="98a4206a6bca4e872146d706db004f90ac6f00d72580e626d748b5853985957e"
SUPERSEDED_VERIFIER_PIN12_SHA="86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d"
SUPERSEDED_VERIFIER_REC_SHA="26413556643c199929b383d1a0d656436561caf43807e9408f90cc9322bf82f5"
SUPERSEDED_POOL_PIN3CAND_SHA="8b3c6b634e0adb4527eb7f2cedb37453d8497be19666be41b38224d912f6183e"
SUPERSEDED_POOL_PIN2_SHA="af42551c000e2e5a50204fdf8f72d8885a114831614e84a727cbb0968486f640"
SUPERSEDED_POOL_PIN1_SHA="a0f5175f7b1bba93b6b658e0ac274540b9b7547b323bd797ce1d415f2632e16b"
REJECTED_POOL_PIN2_SHA="b3a7ba3e7b541e03d34adcea50a4fd8b5fc7d5b88b2ad13ebff70f24ec2cfa3d"

# Superseded Lean Funs hashes (explicitly rejected if passed)
SUPERSEDED_VERIFIER_FUNS_PIN3="fe9969ccac470594c2c87d6e39ec4274f43cfd735b568d420e08c2841780ae6c"
SUPERSEDED_VERIFIER_FUNS_PIN12="d43f854784d4570d88b1735a889598d75f077e1a588055e1320e29eb0651cf6d"
SUPERSEDED_PROVER_FUNS_PIN3="54792cd604c2bf59077f3d64a9c445be07f1c8cb8d715a27163623a638894a83"
SUPERSEDED_PROVER_FUNS_PIN12="4dced9af5f47eb8fb86e46a7d8a350157a0d2f0461006c4a4183cc4cc5e1dc02"
SUPERSEDED_POOL_FUNS_PIN2="19acebaa62f4b15d68e0835df4bc646d1e8a7160c7b7e7f98d4c77f62c15d038"

# V2-PIN-4 reconstructed source trees
VERIFIER_TREE_SHA="6f16522bf9ed5cee04cefc7a1de3c964ac653f3e41ff51ba19b42073ca2e8bc7"
PROVER_TREE_SHA="fd948169240098dac9d2f19c997586bf533f9a06fd0dcc2c8e23848e8a52a19e"
POOL_TREE_SHA="6f16522bf9ed5cee04cefc7a1de3c964ac653f3e41ff51ba19b42073ca2e8bc7"

# V2-PIN-4 normalised LLBC hashes
VERIFIER_LLBC_SHA="979a4b1239f30b749a65845c74311d0581c9de5d507c16626f3804055bc773ad"
PROVER_LLBC_SHA="bf9833e912cb9274ce5dda3aff34fe18666bab0b8d8d8ebe3ff080ade5643a6f"
POOL_LLBC_SHA="39784f6faa8cc32d03c2c5ac1f59f973bdac27963088522d1c5b9a12543b41b4"

# V2-PIN-4 Aeneas emitted Lean modules
VERIFIER_FUNS_SHA="ece31aa1dabcbffbe76ab0d0c71d6b5d830b418220e7f7018aa9623fa4efc345"
VERIFIER_FUNS_EXT_SHA="55183fd49641edf1f4a36ee6ec2d7c0548d9fb0b4ceffaf8b793ae3399c96181"
VERIFIER_TYPES_SHA="b4a3a898a620c03dd0c6356477b3896eb58d5735852664dc5458c461bf81e35b"
VERIFIER_TYPES_EXT_SHA="0319aaf1b8ec5368ebb24de525da05a86fb966e625acd8eb0d9086592c6c8910"

PROVER_FUNS_SHA="24c8e54d353c2e7e00a85a01483d20f5649b6cf78c7fa3b72bf777cd3b6d8a62"
PROVER_FUNS_EXT_SHA="1a966f92c9c22d27405300a8d9ebf04f93675df4bba909cf2702f917f91cf849"
PROVER_TYPES_SHA="2be76e5d5c1471dc33688a5d6cce1b21fd8c58cf56f233456d384b2f758d8e73"
PROVER_TYPES_EXT_SHA="42943cc4254bd00249c0633ae5a207084c28c2cf24ddd699294c4f712f33633c"

POOL_FUNS_SHA="d9243c1dbb4f67a72006484001a8dbcadd8703699c7f9f5c365ab216f0993df7"
POOL_FUNS_EXT_SHA="ec2903ec8c2f5a234c9293dd86a10b345f49b9b4c280b5f6e19b15d146305717"
POOL_TYPES_SHA="a62b7fca6646c26071567ba1cc005f2f18b94a0bd6d6bdbb2e74d3a5130098f3"
POOL_TYPES_EXT_SHA="35a52c2ffa51af11791d917a487cb85fa2097fc10ac9af09e4a0d7e062b6f6f4"

# Native fixtures (v2_record_fixture, 65372 B)
FIXTURE_WD_SHA="c22a6f19235bf312bda2959573bc6eb48c255593a2fe83f201c7494d4dedf734"
FIXTURE_TR_SHA="e0d9cd607778af282426f0e37842780fdb65f682f42664d3b4f0571ec5faebad"

# Toolchain pins (unchanged from V2-PIN-1 / V2-PIN-2 / V2-PIN-3)
AENEAS_OLEAN_SHA="1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608"
AENEAS_COMMIT="0d21a9ec7bbbb110110cacc14464a47fd71c8705"
MATHLIB_COMMIT="9d581dfff2e41de989072ea63abf3daf69311520"
LEAN_COMMIT="b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a"

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
WORKTREE=""
HOST="${V2_PIN_HOST:-}"
POOL_EMIT="${V2_PIN4_POOL_EMIT:-}"
VERIFIER_EMIT="${V2_PIN4_VERIFIER_EMIT:-}"
PROVER_EMIT="${V2_PIN4_PROVER_EMIT:-}"
ELF_PATH="${V2_PIN4_ELF:-}"
POOL_ELF_PATH="${V2_PIN4_POOL_ELF:-}"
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

# 2. Inherited V2-PIN-1, V2-PIN-2, untouched V2-PIN-3 entries, and new V2-PIN-4 manifest
for mf in v2-pin1.sha256 v2-pin2.sha256 v2-pin4.sha256; do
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

if [[ -f "$V2_DIR/v2-pin3.sha256" ]]; then
    if (cd "$V2_DIR" && grep -v '  FAERIE-V2.md$' v2-pin3.sha256 | "${SHA_CMD[@]}" -c - >/dev/null 2>&1); then
        n_f=$(grep -v '  FAERIE-V2.md$' "$V2_DIR/v2-pin3.sha256" | wc -l | tr -d ' ')
        ok "untouched V2-PIN-3 artefact entries in v2-pin3.sha256 ($n_f files; FAERIE-V2.md updated for PIN-4)"
    else
        fail "v2-pin3.sha256 non-FAERIE-V2.md entry modified"
    fi
else
    fail "missing docs/v2-128/v2-pin3.sha256"
fi

# 3. Committed V2-PIN-4 ELF, tree, LLBC, Lean and fixture records
check_eq "pin4/pin4-elf.tsv verifier ELF SHA-256" "$VERIFIER_ELF_SHA" \
    "$(awk '$1=="aspis_r1_cost_probe_program.so"{print $3}' "$V2_DIR/pin4/pin4-elf.tsv")"
check_eq "pin4/pin4-elf.tsv verifier ELF bytes" "$VERIFIER_ELF_BYTES" \
    "$(awk '$1=="aspis_r1_cost_probe_program.so"{print $2}' "$V2_DIR/pin4/pin4-elf.tsv")"
check_eq "pin4/pin4-elf.tsv pool ELF SHA-256" "$POOL_ELF_SHA" \
    "$(awk '$1=="aspis_pool.so"{print $3}' "$V2_DIR/pin4/pin4-elf.tsv")"
check_eq "pin4/pin4-elf.tsv pool ELF bytes" "$POOL_ELF_BYTES" \
    "$(awk '$1=="aspis_pool.so"{print $2}' "$V2_DIR/pin4/pin4-elf.tsv")"

check_eq "pin4/pin4-trees.tsv AspisV2Pin4 tree" "$VERIFIER_TREE_SHA" \
    "$(awk '$1=="AspisV2Pin4"{print $3}' "$V2_DIR/pin4/pin4-trees.tsv")"
check_eq "pin4/pin4-trees.tsv AspisV2ProverPin4 tree" "$PROVER_TREE_SHA" \
    "$(awk '$1=="AspisV2ProverPin4"{print $3}' "$V2_DIR/pin4/pin4-trees.tsv")"
check_eq "pin4/pin4-trees.tsv AspisV2PoolPin4 tree" "$POOL_TREE_SHA" \
    "$(awk '$1=="AspisV2PoolPin4"{print $3}' "$V2_DIR/pin4/pin4-trees.tsv")"

check_eq "pin4/pin4-llbc.tsv verifier normalised LLBC" "$VERIFIER_LLBC_SHA" \
    "$(awk '$1=="pin4-verifier"{print $5}' "$V2_DIR/pin4/pin4-llbc.tsv")"
check_eq "pin4/pin4-llbc.tsv prover normalised LLBC" "$PROVER_LLBC_SHA" \
    "$(awk '$1=="pin4-prover"{print $5}' "$V2_DIR/pin4/pin4-llbc.tsv")"
check_eq "pin4/pin4-llbc.tsv pool normalised LLBC" "$POOL_LLBC_SHA" \
    "$(awk '$1=="pin4-pool"{print $5}' "$V2_DIR/pin4/pin4-llbc.tsv")"

check_eq "pin4/pin4-lean.sha256 AspisV2/Funs.lean" "$VERIFIER_FUNS_SHA" \
    "$(awk '$2=="verifier/raw/AspisV2/Funs.lean"{print $1}' "$V2_DIR/pin4/pin4-lean.sha256")"
check_eq "pin4/pin4-lean.sha256 AspisV2/FunsExternal_Template.lean" "$VERIFIER_FUNS_EXT_SHA" \
    "$(awk '$2=="verifier/raw/AspisV2/FunsExternal_Template.lean"{print $1}' "$V2_DIR/pin4/pin4-lean.sha256")"
check_eq "pin4/pin4-lean.sha256 AspisV2/Types.lean" "$VERIFIER_TYPES_SHA" \
    "$(awk '$2=="verifier/raw/AspisV2/Types.lean"{print $1}' "$V2_DIR/pin4/pin4-lean.sha256")"
check_eq "pin4/pin4-lean.sha256 AspisV2/TypesExternal_Template.lean" "$VERIFIER_TYPES_EXT_SHA" \
    "$(awk '$2=="verifier/raw/AspisV2/TypesExternal_Template.lean"{print $1}' "$V2_DIR/pin4/pin4-lean.sha256")"

check_eq "pin4/pin4-lean.sha256 AspisV2Prover/Funs.lean" "$PROVER_FUNS_SHA" \
    "$(awk '$2=="prover/raw/AspisV2Prover/Funs.lean"{print $1}' "$V2_DIR/pin4/pin4-lean.sha256")"
check_eq "pin4/pin4-lean.sha256 AspisV2Prover/FunsExternal_Template.lean" "$PROVER_FUNS_EXT_SHA" \
    "$(awk '$2=="prover/raw/AspisV2Prover/FunsExternal_Template.lean"{print $1}' "$V2_DIR/pin4/pin4-lean.sha256")"
check_eq "pin4/pin4-lean.sha256 AspisV2Prover/Types.lean" "$PROVER_TYPES_SHA" \
    "$(awk '$2=="prover/raw/AspisV2Prover/Types.lean"{print $1}' "$V2_DIR/pin4/pin4-lean.sha256")"
check_eq "pin4/pin4-lean.sha256 AspisV2Prover/TypesExternal_Template.lean" "$PROVER_TYPES_EXT_SHA" \
    "$(awk '$2=="prover/raw/AspisV2Prover/TypesExternal_Template.lean"{print $1}' "$V2_DIR/pin4/pin4-lean.sha256")"

check_eq "pin4/pin4-lean.sha256 AspisV2Pool/Funs.lean" "$POOL_FUNS_SHA" \
    "$(awk '$2=="pool/raw/AspisV2Pool/Funs.lean"{print $1}' "$V2_DIR/pin4/pin4-lean.sha256")"
check_eq "pin4/pin4-lean.sha256 AspisV2Pool/FunsExternal_Template.lean" "$POOL_FUNS_EXT_SHA" \
    "$(awk '$2=="pool/raw/AspisV2Pool/FunsExternal_Template.lean"{print $1}' "$V2_DIR/pin4/pin4-lean.sha256")"
check_eq "pin4/pin4-lean.sha256 AspisV2Pool/Types.lean" "$POOL_TYPES_SHA" \
    "$(awk '$2=="pool/raw/AspisV2Pool/Types.lean"{print $1}' "$V2_DIR/pin4/pin4-lean.sha256")"
check_eq "pin4/pin4-lean.sha256 AspisV2Pool/TypesExternal_Template.lean" "$POOL_TYPES_EXT_SHA" \
    "$(awk '$2=="pool/raw/AspisV2Pool/TypesExternal_Template.lean"{print $1}' "$V2_DIR/pin4/pin4-lean.sha256")"

check_eq "pin4/pin4-fixtures.tsv native withdrawal proof SHA-256" "$FIXTURE_WD_SHA" \
    "$(awk '$1=="v2_record_fixture" && $2=="withdrawal"{print $4}' "$V2_DIR/pin4/pin4-fixtures.tsv")"
check_eq "pin4/pin4-fixtures.tsv native transfer proof SHA-256" "$FIXTURE_TR_SHA" \
    "$(awk '$1=="v2_record_fixture" && $2=="transfer"{print $4}' "$V2_DIR/pin4/pin4-fixtures.tsv")"

if grep -q "aeneas $AENEAS_COMMIT" "$V2_DIR/pin4/versions.txt" && \
   grep -q "commit $LEAN_COMMIT" "$V2_DIR/pin4/versions.txt"; then
    ok "pin4/versions.txt records Aeneas $AENEAS_COMMIT and Lean $LEAN_COMMIT"
else
    fail "pin4/versions.txt toolchain commit mismatch"
fi

for bf in pin4/pin4-verifier-boundaries.txt pin4/pin4-prover-boundaries.txt pin4/pin4-pool-boundaries.txt; do
    if ! grep -Eq '^(sorry|axiom|opaque) [1-9]' "$V2_DIR/$bf"; then
        ok "$bf records zero sorry/axiom/opaque"
    else
        fail "$bf contains non-zero sorry/axiom/opaque"
    fi
done

# 4. Verify evidence gates (CU <= 1,299,999, 173/173 neg, 61/61 rec, 57/57 mutants, rank & right-inverse certificates, timing)
if python3 - "$V2_DIR/v2-pin4-evidence" "$VERIFIER_ELF_SHA" "$POOL_ELF_SHA" <<'PY'
import json, sys
from pathlib import Path

ev = Path(sys.argv[1])
ver_sha, pool_sha = sys.argv[2], sys.argv[3]

lm = json.loads((ev / "v2_pin4_lifecycle_matrix.json").read_text())
assert lm["verifier_elf_sha256"] == ver_sha and lm["pool_elf_sha256"] == pool_sha
assert len(lm["cases"]) == 8
assert all(c["transaction_cu"] <= 1299999 and c["proof_bytes"] == 65372 and c["replay_unchanged"] for c in lm["cases"])
assert all(v <= 1299999 for v in lm["peak_cu_by_instruction"].values())

fm = json.loads((ev / "v2_pin4_f5w24_matrix.json").read_text())
assert fm["verifier_elf_sha256"] == ver_sha and fm["pool_elf_sha256"] == pool_sha
assert len(fm["cases"]) == 8
assert all(c["transaction_cu"] <= 1299999 and c["proof_bytes"] == 65372 and c["replay_unchanged"] for c in fm["cases"])

wp = json.loads((ev / "v2_pin4_worst_lifecycle_probes.json").read_text())
assert wp["verifier_elf_sha256"] == ver_sha and wp["pool_elf_sha256"] == pool_sha
assert len(wp["worst_lifecycle_cu"]) == 10 and all(r["cu"] <= 1299999 for r in wp["worst_lifecycle_cu"])

wc = json.loads((ev / "v2_worst_cu_pin4.json").read_text())
assert wc["verifier_elf_sha256"] == ver_sha and wc["pool_elf_sha256"] == pool_sha
assert len(wc["cases"]) == 11 and all(c["strict_pass"] and c["cu"] <= 1299999 for c in wc["cases"])

rn = json.loads((ev / "v2_record_negative_pin4.json").read_text())
assert rn["verifier_elf_sha256"] == ver_sha and rn["pool_elf_sha256"] == pool_sha
assert rn["all_passed"] and rn["total_tests"] == 61

neg = json.loads((ev / "v2_pin4_negative.json").read_text())
assert neg["pool_elf_sha256"] == pool_sha and neg["total"] == 173 and neg["negative_passed"] == 155 and neg["positive_passed"] == 18

mut = json.loads((ev / "v2_pin4_mutations.json").read_text())
assert mut["total_killed"] == mut["total_mutants"] == 57 and mut["fg_killed"] == 14 and mut["d1v_killed"] == 6
assert all(r["killed"] and r["matched_expected"] for r in mut["mutants"] if r["id"].startswith("D1V"))

rk = json.loads((ev / "v2_pin4_rank_certificate.json").read_text())
assert rk["source_checks"]["links"] == 141 and rk["source_checks"]["patterns"] == 14 and rk["source_checks"]["s2_inactive_masks"] == 13
assert rk["privacy"]["active_rows"] == 215 and rk["privacy"]["inactive_rows_H"] == 809
assert rk["privacy"]["relation_free_base_draws_row_lt_1023"] == 8246
assert rk["minors"]["trace"]["rank"] == 119
assert rk["minors"]["helper"]["rank"] == 209
assert rk["minors"]["D"]["rank"] == 319

ri = json.loads((ev / "v2_pin4_rank_right_inverse_certificate.json").read_text())
rc = ri["pin3_rank_right_inverse_certificates"]
assert rc["Mask"]["rank"] == 91 and rc["Mask"]["right_inverse_verified"] and rc["Mask"]["entries_verified"] == 8281
assert rc["D"]["rank"] == 319 and rc["D"]["right_inverse_verified"] and rc["D"]["entries_verified"] == 101761
assert rc["Helper"]["rank"] == 209 and rc["Helper"]["right_inverse_verified"] and rc["Helper"]["entries_verified"] == 43681
assert rc["Trace"]["rank"] == 119 and rc["Trace"]["right_inverse_verified"] and rc["Trace"]["entries_verified"] == 14161

pt = json.loads((ev / "v2_pin4_prover_timing.json").read_text())
assert pt["medians"]["withdrawal"]["within_plus_10pct"] and pt["medians"]["transfer"]["within_plus_10pct"]
PY
then
    ok "v2-pin4-evidence JSON gates consistent (CU <= 1,299,999, 173/173 neg, 61/61 rec, 57/57 mutants, ranks 91/319/209/119, timing <= +10%)"
else
    fail "v2-pin4-evidence JSON gate check failed"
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
            got="${out%% *}"
            if [[ "$rel" == "raw/AspisV2/Funs.lean" && "$got" == "$SUPERSEDED_VERIFIER_FUNS_PIN3" ]]; then
                fail "emitted $label $rel matches SUPERSEDED V2-PIN-3 AspisV2/Funs.lean $got (expected $exp)"
            elif [[ "$rel" == "raw/AspisV2/Funs.lean" && "$got" == "$SUPERSEDED_VERIFIER_FUNS_PIN12" ]]; then
                fail "emitted $label $rel matches SUPERSEDED V2-PIN-1/2 AspisV2/Funs.lean $got (expected $exp)"
            elif [[ "$rel" == "raw/AspisV2Prover/Funs.lean" && "$got" == "$SUPERSEDED_PROVER_FUNS_PIN3" ]]; then
                fail "emitted $label $rel matches SUPERSEDED V2-PIN-3 AspisV2Prover/Funs.lean $got (expected $exp)"
            elif [[ "$rel" == "raw/AspisV2Prover/Funs.lean" && "$got" == "$SUPERSEDED_PROVER_FUNS_PIN12" ]]; then
                fail "emitted $label $rel matches SUPERSEDED V2-PIN-1/2 AspisV2Prover/Funs.lean $got (expected $exp)"
            elif [[ "$rel" == "raw/AspisV2Pool/Funs.lean" && "$got" == "$SUPERSEDED_POOL_FUNS_PIN2" ]]; then
                fail "emitted $label $rel matches SUPERSEDED V2-PIN-2 AspisV2Pool/Funs.lean $got (expected $exp)"
            else
                check_eq "emitted $label $rel" "$exp" "$got"
            fi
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
        if [[ "$got_sha" == "$SUPERSEDED_VERIFIER_PIN3_SHA" ]]; then
            fail "verifier ELF matches SUPERSEDED V2-PIN-3 verifier ELF $SUPERSEDED_VERIFIER_PIN3_SHA (expected $VERIFIER_ELF_SHA)"
        elif [[ "$got_sha" == "$SUPERSEDED_VERIFIER_PIN3CAND_SHA" ]]; then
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
