#!/usr/bin/env bash
# Fast integrity checker for Aspis V2-PIN-5 (Option B3 domain-separated pair leaf with
# explicit occupancy bit, delta = 0). Verifies pinned base commit, V2-PIN-1 + V2-PIN-2 +
# untouched V2-PIN-3 + V2-PIN-4 + V2-PIN-5 manifests, all three V2-PIN-5 Aeneas extractions
# (AspisV2, AspisV2Prover, AspisV2Pool), both SBF v3 ELF records, fixtures, masking rank
# and right-inverse certificates, evidence JSON gates (matrix, chain, worst CU <= 1,299,999,
# negatives 188/188, record negatives 61/61, mutants 70/70, REF_M 11/11, forged 3/3), and (optionally, locally or on
# a build host via SSH) emitted Lean modules, LLBCs, Aeneas library/tools and compiled ELFs.
# Explicitly rejects V2-PIN-4, V2-PIN-3, V2-PIN-2, and V2-PIN-1 artefacts. Does not rebuild anything.
set -euo pipefail

usage() {
    cat <<'EOF'
Usage: pin_check5.sh [WORKTREE] [USER@HOST] [options]

Positional arguments (both optional):
  WORKTREE               Repository worktree root (default: repo root of this script)
  USER@HOST              Optional SSH target for build-host artifact checks

Options:
  --worktree DIR         Repository worktree root
  --host USER@HOST       Optional SSH target (overrides env V2_PIN_HOST)
  --pool-emit DIR        Pool emission dir or parent containing emission/
  --verifier-emit DIR    Verifier emission dir or parent containing emission/
  --prover-emit DIR      Prover emission dir or parent containing emission/
  --elf PATH             V2-PIN-5 verifier SBF v3 ELF path to verify
  --pool-elf PATH        V2-PIN-5 Pool SBF v3 ELF path to verify
  --tools-bin DIR        Directory containing charon, charon-driver, aeneas
  --aeneas-lean DIR      Precompiled Aeneas backends/lean directory
  -h, --help             Show this help message

Environment fallbacks (overridden by flags):
  V2_PIN_HOST, V2_PIN5_POOL_EMIT, V2_PIN5_VERIFIER_EMIT, V2_PIN5_PROVER_EMIT,
  V2_PIN5_ELF, V2_PIN5_POOL_ELF, ASPIS_TOOLS_BIN, AENEAS_LEAN
EOF
}

PIN_NAME="V2-PIN-5"
BASE_COMMIT="43efee80665356da7e07ca4cbb9617f7f1f01cbc"

# V2-PIN-5 compiled SBF v3 ELFs (Option B3)
VERIFIER_ELF_SHA="722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19"
VERIFIER_ELF_BYTES="1761064"
POOL_ELF_SHA="48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765"
POOL_ELF_BYTES="505272"

# Superseded ELFs (explicitly rejected if passed)
SUPERSEDED_VERIFIER_PIN4_SHA="ac8ac8494451d6fe5b600a7bb4bb6d621ebc33f183c1667576cd6b981e525fc0"
SUPERSEDED_VERIFIER_PIN3_SHA="682fb573675f2e22543a1ed333bafe3a542348f226f1bd1806d8cd2155a66239"
SUPERSEDED_VERIFIER_PIN3CAND_SHA="98a4206a6bca4e872146d706db004f90ac6f00d72580e626d748b5853985957e"
SUPERSEDED_VERIFIER_PIN12_SHA="86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d"
SUPERSEDED_VERIFIER_REC_SHA="26413556643c199929b383d1a0d656436561caf43807e9408f90cc9322bf82f5"
SUPERSEDED_POOL_PIN34_SHA="f1eb3289fa208abe5e587cad3df4109bcd1fa1959c87d2cf4f0dce578fa5db4f"
SUPERSEDED_POOL_PIN3CAND_SHA="8b3c6b634e0adb4527eb7f2cedb37453d8497be19666be41b38224d912f6183e"
SUPERSEDED_POOL_PIN2_SHA="af42551c000e2e5a50204fdf8f72d8885a114831614e84a727cbb0968486f640"
SUPERSEDED_POOL_PIN1_SHA="a0f5175f7b1bba93b6b658e0ac274540b9b7547b323bd797ce1d415f2632e16b"
REJECTED_POOL_PIN2_SHA="b3a7ba3e7b541e03d34adcea50a4fd8b5fc7d5b88b2ad13ebff70f24ec2cfa3d"

# Superseded Lean Funs hashes (explicitly rejected if passed)
SUPERSEDED_VERIFIER_FUNS_PIN4="ece31aa1dabcbffbe76ab0d0c71d6b5d830b418220e7f7018aa9623fa4efc345"
SUPERSEDED_VERIFIER_FUNS_PIN3="fe9969ccac470594c2c87d6e39ec4274f43cfd735b568d420e08c2841780ae6c"
SUPERSEDED_VERIFIER_FUNS_PIN12="d43f854784d4570d88b1735a889598d75f077e1a588055e1320e29eb0651cf6d"
SUPERSEDED_PROVER_FUNS_PIN4="24c8e54d353c2e7e00a85a01483d20f5649b6cf78c7fa3b72bf777cd3b6d8a62"
SUPERSEDED_PROVER_FUNS_PIN3="54792cd604c2bf59077f3d64a9c445be07f1c8cb8d715a27163623a638894a83"
SUPERSEDED_PROVER_FUNS_PIN12="4dced9af5f47eb8fb86e46a7d8a350157a0d2f0461006c4a4183cc4cc5e1dc02"
SUPERSEDED_POOL_FUNS_PIN34="d9243c1dbb4f67a72006484001a8dbcadd8703699c7f9f5c365ab216f0993df7"
SUPERSEDED_POOL_FUNS_PIN2="19acebaa62f4b15d68e0835df4bc646d1e8a7160c7b7e7f98d4c77f62c15d038"

# V2-PIN-5 bindings
PROFILE_BINDING_HEX="db47c8a23d291b4f0e321af82fe566eee79868e5791355e653787952970519ef"
RELEASE_BINDING_HEX="847c81e2b6aac3b14f5058b7b977f444431462a4c2ae07c58762e85376f13b14"

# V2-PIN-5 reconstructed source trees
VERIFIER_TREE_SHA="c1e5d9f31a9d50dbe9b6a8698a6f08d8021fb4064d24a2e008410af62a20e1f5"
PROVER_TREE_SHA="2cbea34bfec1d5c079ecf9f556b80b9e1082def514fba24ad5dec53c4735a42c"
POOL_TREE_SHA="c1e5d9f31a9d50dbe9b6a8698a6f08d8021fb4064d24a2e008410af62a20e1f5"

# V2-PIN-5 normalised LLBC hashes
VERIFIER_LLBC_SHA="359128264a90b0ac5381bfa050bcae3e6d5f36da8c8c5ec5a40c6811613b7ae9"
PROVER_LLBC_SHA="3f8757167e5bee7bae35805a055c75b1d025e25f3863a36fa6af4a1a9b6f3b1e"
POOL_LLBC_SHA="53e5dec26cdcacc5ed186c446abbd4441f6223e99c93de779414ced101f36352"

# V2-PIN-5 Aeneas emitted Lean modules
VERIFIER_FUNS_SHA="323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d"
VERIFIER_FUNS_EXT_SHA="55183fd49641edf1f4a36ee6ec2d7c0548d9fb0b4ceffaf8b793ae3399c96181"
VERIFIER_TYPES_SHA="7db8c82121895934b7d630f577accd18ff6ee42b09f02d13e2b0e7b67c39fb61"
VERIFIER_TYPES_EXT_SHA="0319aaf1b8ec5368ebb24de525da05a86fb966e625acd8eb0d9086592c6c8910"

PROVER_FUNS_SHA="6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8"
PROVER_FUNS_EXT_SHA="1a966f92c9c22d27405300a8d9ebf04f93675df4bba909cf2702f917f91cf849"
PROVER_TYPES_SHA="00040b7f2cbe7e177edb67e1c04bb3f0179045e17b1316f69f7e999b8d465d38"
PROVER_TYPES_EXT_SHA="42943cc4254bd00249c0633ae5a207084c28c2cf24ddd699294c4f712f33633c"

POOL_FUNS_SHA="5b6689ead0d7c3e70e4094a5fadca643a78f9921d0e019051d190fc678056d08"
POOL_FUNS_EXT_SHA="ec2903ec8c2f5a234c9293dd86a10b345f49b9b4c280b5f6e19b15d146305717"
POOL_TYPES_SHA="7521fd8491933a9d6297f8d4f1d8d402de67b0614a8e01ca44920d418dd44178"
POOL_TYPES_EXT_SHA="35a52c2ffa51af11791d917a487cb85fa2097fc10ac9af09e4a0d7e062b6f6f4"

# Native fixtures (v2_record_fixture, 65372 B)
FIXTURE_WD_SHA="b48fa2992d9f26ca055f6f171e41a23ebc63368ad7f478f259a9440f713f07f9"
FIXTURE_TR_SHA="9f67d85f981563486676b212abd29fe06ef4878fef4a48cf320c7723b454e67b"

# Toolchain pins (unchanged from V2-PIN-1..4)
AENEAS_OLEAN_SHA="1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608"
AENEAS_COMMIT="0d21a9ec7bbbb110110cacc14464a47fd71c8705"
MATHLIB_COMMIT="9d581dfff2e41de989072ea63abf3daf69311520"
LEAN_COMMIT="b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a"

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
WORKTREE=""
HOST="${V2_PIN_HOST:-}"
POOL_EMIT="${V2_PIN5_POOL_EMIT:-}"
VERIFIER_EMIT="${V2_PIN5_VERIFIER_EMIT:-}"
PROVER_EMIT="${V2_PIN5_PROVER_EMIT:-}"
ELF_PATH="${V2_PIN5_ELF:-}"
POOL_ELF_PATH="${V2_PIN5_POOL_ELF:-}"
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

# Note: the recorded hashes of FAERIE-V2.md, SENTINEL.md and V2-PIN-5-CANDIDATE.md (v2-pin4.sha256, v2-pin5.sha256) were
# refreshed after commit 8db48764a46, which only removed a status sentence from those three documents.
# 2. Inherited V2-PIN-1, V2-PIN-2, untouched V2-PIN-3 entries, V2-PIN-4, and new V2-PIN-5 manifest
for mf in v2-pin1.sha256 v2-pin2.sha256 v2-pin4.sha256 v2-pin5.sha256; do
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

# 3. Committed V2-PIN-5 ELF, overlay source, tree, LLBC, Lean and fixture records
check_eq "pin5/pin5-elf.tsv verifier ELF SHA-256" "$VERIFIER_ELF_SHA" \
    "$(awk '$1=="aspis_r1_cost_probe_program.so"{print $3}' "$V2_DIR/pin5/pin5-elf.tsv")"
check_eq "pin5/pin5-elf.tsv verifier ELF bytes" "$VERIFIER_ELF_BYTES" \
    "$(awk '$1=="aspis_r1_cost_probe_program.so"{print $2}' "$V2_DIR/pin5/pin5-elf.tsv")"
check_eq "pin5/pin5-elf.tsv pool ELF SHA-256" "$POOL_ELF_SHA" \
    "$(awk '$1=="aspis_pool.so"{print $3}' "$V2_DIR/pin5/pin5-elf.tsv")"
check_eq "pin5/pin5-elf.tsv pool ELF bytes" "$POOL_ELF_BYTES" \
    "$(awk '$1=="aspis_pool.so"{print $2}' "$V2_DIR/pin5/pin5-elf.tsv")"

for sm in pin5-sources.sha256 pin5-prover-sources.sha256; do
    if [[ -f "$V2_DIR/pin5/$sm" && -s "$V2_DIR/pin5/$sm" ]]; then
        ok "pin5/$sm present ($(wc -l < "$V2_DIR/pin5/$sm" | tr -d ' ') entries)"
    else
        fail "missing or empty pin5/$sm"
    fi
done

check_eq "pin5/pin5-trees.tsv AspisV2Pin5 tree" "$VERIFIER_TREE_SHA" \
    "$(awk '$1=="AspisV2Pin5"{print $3}' "$V2_DIR/pin5/pin5-trees.tsv")"
check_eq "pin5/pin5-trees.tsv AspisV2ProverPin5 tree" "$PROVER_TREE_SHA" \
    "$(awk '$1=="AspisV2ProverPin5"{print $3}' "$V2_DIR/pin5/pin5-trees.tsv")"
check_eq "pin5/pin5-trees.tsv AspisV2PoolPin5 tree" "$POOL_TREE_SHA" \
    "$(awk '$1=="AspisV2PoolPin5"{print $3}' "$V2_DIR/pin5/pin5-trees.tsv")"

check_eq "pin5/pin5-llbc.tsv verifier normalised LLBC" "$VERIFIER_LLBC_SHA" \
    "$(awk '$1=="pin5-verifier"{print $5}' "$V2_DIR/pin5/pin5-llbc.tsv")"
check_eq "pin5/pin5-llbc.tsv prover normalised LLBC" "$PROVER_LLBC_SHA" \
    "$(awk '$1=="pin5-prover"{print $5}' "$V2_DIR/pin5/pin5-llbc.tsv")"
check_eq "pin5/pin5-llbc.tsv pool normalised LLBC" "$POOL_LLBC_SHA" \
    "$(awk '$1=="pin5-pool"{print $5}' "$V2_DIR/pin5/pin5-llbc.tsv")"

check_eq "pin5/pin5-lean.sha256 AspisV2/Funs.lean" "$VERIFIER_FUNS_SHA" \
    "$(awk '$2=="verifier/raw/AspisV2/Funs.lean"{print $1}' "$V2_DIR/pin5/pin5-lean.sha256")"
check_eq "pin5/pin5-lean.sha256 AspisV2/FunsExternal_Template.lean" "$VERIFIER_FUNS_EXT_SHA" \
    "$(awk '$2=="verifier/raw/AspisV2/FunsExternal_Template.lean"{print $1}' "$V2_DIR/pin5/pin5-lean.sha256")"
check_eq "pin5/pin5-lean.sha256 AspisV2/Types.lean" "$VERIFIER_TYPES_SHA" \
    "$(awk '$2=="verifier/raw/AspisV2/Types.lean"{print $1}' "$V2_DIR/pin5/pin5-lean.sha256")"
check_eq "pin5/pin5-lean.sha256 AspisV2/TypesExternal_Template.lean" "$VERIFIER_TYPES_EXT_SHA" \
    "$(awk '$2=="verifier/raw/AspisV2/TypesExternal_Template.lean"{print $1}' "$V2_DIR/pin5/pin5-lean.sha256")"

check_eq "pin5/pin5-lean.sha256 AspisV2Prover/Funs.lean" "$PROVER_FUNS_SHA" \
    "$(awk '$2=="prover/raw/AspisV2Prover/Funs.lean"{print $1}' "$V2_DIR/pin5/pin5-lean.sha256")"
check_eq "pin5/pin5-lean.sha256 AspisV2Prover/FunsExternal_Template.lean" "$PROVER_FUNS_EXT_SHA" \
    "$(awk '$2=="prover/raw/AspisV2Prover/FunsExternal_Template.lean"{print $1}' "$V2_DIR/pin5/pin5-lean.sha256")"
check_eq "pin5/pin5-lean.sha256 AspisV2Prover/Types.lean" "$PROVER_TYPES_SHA" \
    "$(awk '$2=="prover/raw/AspisV2Prover/Types.lean"{print $1}' "$V2_DIR/pin5/pin5-lean.sha256")"
check_eq "pin5/pin5-lean.sha256 AspisV2Prover/TypesExternal_Template.lean" "$PROVER_TYPES_EXT_SHA" \
    "$(awk '$2=="prover/raw/AspisV2Prover/TypesExternal_Template.lean"{print $1}' "$V2_DIR/pin5/pin5-lean.sha256")"

check_eq "pin5/pin5-lean.sha256 AspisV2Pool/Funs.lean" "$POOL_FUNS_SHA" \
    "$(awk '$2=="pool/raw/AspisV2Pool/Funs.lean"{print $1}' "$V2_DIR/pin5/pin5-lean.sha256")"
check_eq "pin5/pin5-lean.sha256 AspisV2Pool/FunsExternal_Template.lean" "$POOL_FUNS_EXT_SHA" \
    "$(awk '$2=="pool/raw/AspisV2Pool/FunsExternal_Template.lean"{print $1}' "$V2_DIR/pin5/pin5-lean.sha256")"
check_eq "pin5/pin5-lean.sha256 AspisV2Pool/Types.lean" "$POOL_TYPES_SHA" \
    "$(awk '$2=="pool/raw/AspisV2Pool/Types.lean"{print $1}' "$V2_DIR/pin5/pin5-lean.sha256")"
check_eq "pin5/pin5-lean.sha256 AspisV2Pool/TypesExternal_Template.lean" "$POOL_TYPES_EXT_SHA" \
    "$(awk '$2=="pool/raw/AspisV2Pool/TypesExternal_Template.lean"{print $1}' "$V2_DIR/pin5/pin5-lean.sha256")"

check_eq "pin5/pin5-fixtures.tsv native withdrawal proof SHA-256" "$FIXTURE_WD_SHA" \
    "$(awk '$1=="v2_record_fixture" && $2=="withdrawal"{print $4}' "$V2_DIR/pin5/pin5-fixtures.tsv")"
check_eq "pin5/pin5-fixtures.tsv native transfer proof SHA-256" "$FIXTURE_TR_SHA" \
    "$(awk '$1=="v2_record_fixture" && $2=="transfer"{print $4}' "$V2_DIR/pin5/pin5-fixtures.tsv")"

if grep -q "aeneas $AENEAS_COMMIT" "$V2_DIR/pin5/versions.txt" && \
   grep -q "commit $LEAN_COMMIT" "$V2_DIR/pin5/versions.txt"; then
    ok "pin5/versions.txt records Aeneas $AENEAS_COMMIT and Lean $LEAN_COMMIT"
else
    fail "pin5/versions.txt toolchain commit mismatch"
fi

for bf in pin5/pin5-verifier-boundaries.txt pin5/pin5-prover-boundaries.txt pin5/pin5-pool-boundaries.txt; do
    if ! grep -Eq '^(sorry|axiom|opaque) [1-9]' "$V2_DIR/$bf"; then
        ok "$bf records zero sorry/axiom/opaque"
    else
        fail "$bf contains non-zero sorry/axiom/opaque"
    fi
done

# 4. Verify evidence gates (CU <= 1,299,999, chain, 188/188 neg, 61/61 rec, 70/70 mutants, 11/11 REF_M, 3/3 forged, rank & right-inverse certificates)
if python3 - "$V2_DIR/v2-pin5-evidence" "$VERIFIER_ELF_SHA" "$POOL_ELF_SHA" "$PROFILE_BINDING_HEX" "$RELEASE_BINDING_HEX" <<'PY'
import json, sys
from pathlib import Path

ev = Path(sys.argv[1])
ver_sha, pool_sha, prof_hex, rel_hex = sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5]

lm = json.loads((ev / "v2_pin5_lifecycle_matrix.json").read_text())
assert lm["verifier_elf_sha256"] == ver_sha and lm["pool_elf_sha256"] == pool_sha
assert len(lm["cases"]) == 8
assert all(c["transaction_cu"] <= 1299999 and c["proof_bytes"] == 65372 and c["replay_unchanged"] for c in lm["cases"])
assert all(v <= 1299999 for v in lm["peak_cu_by_instruction"].values())

fm = json.loads((ev / "v2_pin5_f5w24_matrix.json").read_text())
assert fm["verifier_elf_sha256"] == ver_sha and fm["pool_elf_sha256"] == pool_sha
assert len(fm["cases"]) == 8
assert all(c["transaction_cu"] <= 1299999 and c["proof_bytes"] == 65372 and c["replay_unchanged"] for c in fm["cases"])

ch = json.loads((ev / "v2_pin5_chain_summary.json").read_text())
assert ch["verifier_elf_sha256"] == ver_sha and ch["pool_elf_sha256"] == pool_sha
assert ch["profile_binding_hex"] == prof_hex and ch["release_binding_hex"] == rel_hex
assert ch["signed_cu_limit"] == 1299999 and ch["cu_summary"]["peak_asq2"] <= 1299999
assert ch["chain_checks"]["step2_spend_selected_second"] is False
assert ch["chain_checks"]["step3_spend_selected_second"] is True
assert ch["chain_checks"]["transfer_and_withdrawal_both_settled_in_same_pool"] is True
assert ch["chain_checks"]["value_conservation"]["check_sum_equals_A"] is True
assert ch["proof_digests"]["step2_transfer"]["bytes"] == 65372
assert ch["proof_digests"]["step3_withdrawal"]["bytes"] == 65372

wp = json.loads((ev / "v2_pin5_worst_lifecycle_probes.json").read_text())
assert wp["verifier_elf_sha256"] == ver_sha and wp["pool_elf_sha256"] == pool_sha
assert len(wp["worst_lifecycle_cu"]) == 10 and all(r["cu"] <= 1299999 for r in wp["worst_lifecycle_cu"])

wc = json.loads((ev / "v2_worst_cu_pin5.json").read_text())
assert wc["verifier_elf_sha256"] == ver_sha and wc["pool_elf_sha256"] == pool_sha
assert len(wc["cases"]) == 11 and all(c["strict_pass"] and c["cu"] <= 1299999 for c in wc["cases"])

rn = json.loads((ev / "v2_record_negative_pin5.json").read_text())
assert rn["verifier_elf_sha256"] == ver_sha and rn["pool_elf_sha256"] == pool_sha
assert rn["all_passed"] and rn["total_tests"] == 61

neg = json.loads((ev / "v2_pin5_negative.json").read_text())
assert neg["pool_elf_sha256"] == pool_sha and neg["total"] == 188 and neg["negative_passed"] == 167 and neg["positive_passed"] == 21

mut = json.loads((ev / "v2_pin5_mutations.json").read_text())
assert mut["total_killed"] == mut["total_mutants"] == 70
assert mut["fg_killed"] == 11 and mut["b3p_killed"] == 6 and mut["b3v_killed"] == 7
assert mut["ref_m_killed"] == 11 and mut["forged_proofs_killed"] == 3
assert all(r["killed"] for r in mut["mutants"] if r["id"].startswith(("B3P", "B3V")) or "REF_M" in r["id"])

zk = json.loads((ev / "v2_pin5_zk128.json").read_text())
assert zk["source_checks"]["links"] == 138 and zk["source_checks"]["endpoints"] == 276
assert zk["source_checks"]["patterns"] == 12 and zk["source_checks"]["s2_inactive_masks"] == 12
assert zk["privacy"]["active_rows"] == 213 and zk["privacy"]["inactive_rows_H"] == 811
assert zk["privacy"]["relation_free_base_draws_row_lt_1023"] == 8246
assert zk["minors"]["trace"]["rank"] == 119
assert zk["minors"]["helper"]["rank"] == 209
assert zk["minors"]["D"]["rank"] == 319

ri = json.loads((ev / "v2_pin5_rank_right_inverse_certificate.json").read_text())
rc = ri["pin5_rank_right_inverse_certificates"]
assert rc["Mask"]["rank"] == 91 and rc["Mask"]["right_inverse_verified"] and rc["Mask"]["entries_verified"] == 8281
assert rc["D"]["rank"] == 319 and rc["D"]["right_inverse_verified"] and rc["D"]["entries_verified"] == 101761
assert rc["Helper"]["rank"] == 209 and rc["Helper"]["right_inverse_verified"] and rc["Helper"]["entries_verified"] == 43681
assert rc["Trace"]["rank"] == 119 and rc["Trace"]["right_inverse_verified"] and rc["Trace"]["entries_verified"] == 14161
assert ri["campaign_privacy"]["sentinel_refusal_delta"] == "0"
assert ri["campaign_privacy"]["fraction_sha256"] == "9c08a45f5ad48fec5534ad40c6c75afbe2b0fd07e68cf3d9a5aefcf7a0ebd201"
PY
then
    ok "v2-pin5-evidence JSON gates consistent (CU <= 1,299,999, matrix, chain, 188/188 neg, 61/61 rec, 70/70 mutants, 11/11 REF_M, 3/3 forged, ranks 91/319/209/119, delta=0)"
else
    fail "v2-pin5-evidence JSON gate check failed"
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
            if [[ "$rel" == "raw/AspisV2/Funs.lean" && ( "$got" == "$SUPERSEDED_VERIFIER_FUNS_PIN4" || "$got" == "$SUPERSEDED_VERIFIER_FUNS_PIN3" || "$got" == "$SUPERSEDED_VERIFIER_FUNS_PIN12" ) ]]; then
                fail "emitted $label $rel matches SUPERSEDED AspisV2/Funs.lean $got (expected $exp)"
            elif [[ "$rel" == "raw/AspisV2Prover/Funs.lean" && ( "$got" == "$SUPERSEDED_PROVER_FUNS_PIN4" || "$got" == "$SUPERSEDED_PROVER_FUNS_PIN3" || "$got" == "$SUPERSEDED_PROVER_FUNS_PIN12" ) ]]; then
                fail "emitted $label $rel matches SUPERSEDED AspisV2Prover/Funs.lean $got (expected $exp)"
            elif [[ "$rel" == "raw/AspisV2Pool/Funs.lean" && ( "$got" == "$SUPERSEDED_POOL_FUNS_PIN34" || "$got" == "$SUPERSEDED_POOL_FUNS_PIN2" ) ]]; then
                fail "emitted $label $rel matches SUPERSEDED AspisV2Pool/Funs.lean $got (expected $exp)"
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
        case "$got_sha" in
            "$SUPERSEDED_VERIFIER_PIN4_SHA"|"$SUPERSEDED_VERIFIER_PIN3_SHA"|"$SUPERSEDED_VERIFIER_PIN3CAND_SHA"|"$SUPERSEDED_VERIFIER_PIN12_SHA"|"$SUPERSEDED_VERIFIER_REC_SHA")
                fail "verifier ELF matches SUPERSEDED verifier ELF $got_sha (expected $VERIFIER_ELF_SHA)"
                ;;
            *)
                check_eq "verifier SBF v3 ELF SHA-256" "$VERIFIER_ELF_SHA" "$got_sha"
                check_eq "verifier SBF v3 ELF bytes" "$VERIFIER_ELF_BYTES" "$got_sz"
                ;;
        esac
    else
        fail "verifier ELF not found at supplied path"
    fi
fi

# 7. Optional pool SBF v3 ELF check
if [[ -n "$POOL_ELF_PATH" ]]; then
    if out=$(target_sha_size "$POOL_ELF_PATH" 2>/dev/null); then
        got_sha="${out%% *}"
        got_sz="${out#* }"
        case "$got_sha" in
            "$SUPERSEDED_POOL_PIN34_SHA"|"$SUPERSEDED_POOL_PIN3CAND_SHA"|"$SUPERSEDED_POOL_PIN2_SHA"|"$SUPERSEDED_POOL_PIN1_SHA"|"$REJECTED_POOL_PIN2_SHA")
                fail "pool ELF matches SUPERSEDED pool ELF $got_sha (expected $POOL_ELF_SHA)"
                ;;
            *)
                check_eq "pool SBF v3 ELF SHA-256" "$POOL_ELF_SHA" "$got_sha"
                check_eq "pool SBF v3 ELF bytes" "$POOL_ELF_BYTES" "$got_sz"
                ;;
        esac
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
