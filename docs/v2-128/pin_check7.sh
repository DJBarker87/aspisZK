#!/usr/bin/env bash
# Fast integrity checker for Aspis V2-PIN-5R2 (unified client workspace + H1-H5 hardening).
# Verifies that the historical V2-PIN-5 record stays intact (via pin_check5.sh),
# verifies all 138 unchanged on-chain/prover/core/statement/wallet entries from pin6,
# verifies root workspace unification and H1-H5 hardening integration,
# verifies all 167 entries in pin7/pin7-sources.sha256,
# checks the pinned SBF v3 ELFs, LLBC records, 12 emitted Lean module hashes,
# built wallet/service/WASM records, and retained pin6 LiteSVM evidence JSONs,
# and explicitly rejects superseded V2-PIN-1..4 ELFs and Funs.lean hashes.
# Optionally verifies build-host ELFs, emissions, tools, and Aeneas.olean via SSH.
set -euo pipefail

usage() {
    cat <<'EOF'
Usage: pin_check7.sh [WORKTREE] [USER@HOST] [options]

Options:
  --worktree DIR         Repository worktree root (default: repo root of this script)
  --host USER@HOST       Optional SSH target for build-host artefact checks
  --pool-emit DIR        Pool emission dir or parent containing emission/
  --verifier-emit DIR    Verifier emission dir or parent containing emission/
  --prover-emit DIR      Prover emission dir or parent containing emission/
  --elf PATH             V2-PIN-5R2 verifier SBF v3 ELF path to verify
  --pool-elf PATH        V2-PIN-5R2 Pool SBF v3 ELF path to verify
  --tools-bin DIR        Directory containing charon, charon-driver, aeneas
  --aeneas-lean DIR      Precompiled Aeneas backends/lean directory
  -h, --help             Show this help message
EOF
}

PIN_NAME="V2-PIN-5R2"

VERIFIER_ELF_SHA="722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19"
VERIFIER_ELF_BYTES="1761064"
POOL_ELF_SHA="48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765"
POOL_ELF_BYTES="505272"

# Superseded ELFs (explicitly rejected if passed)
SUPERSEDED_VERIFIER_PIN4_SHA="ac8ac8494451d6fe5b600a7bb4bb6d621ebc33f183c1667576cd6b981e525fc0"
SUPERSEDED_VERIFIER_PIN3_SHA="682fb573675f2e22543a1ed333bafe3a542348f226f1bd1806d8cd2155a66239"
SUPERSEDED_VERIFIER_PIN3CAND_SHA="98a4206a6bca4e872146d706db004f90ac6f00d72580e626d748b5853985957e"
SUPERSEDED_VERIFIER_PIN12_SHA="86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d"
SUPERSEDED_POOL_PIN34_SHA="f1eb3289fa208abe5e587cad3df4109bcd1fa1959c87d2cf4f0dce578fa5db4f"
SUPERSEDED_POOL_PIN3CAND_SHA="8b3c6b634e0adb4527eb7f2cedb37453d8497be19666be41b38224d912f6183e"
SUPERSEDED_POOL_PIN2_SHA="af42551c000e2e5a50204fdf8f72d8885a114831614e84a727cbb0968486f640"
SUPERSEDED_POOL_PIN1_SHA="a0f5175f7b1bba93b6b658e0ac274540b9b7547b323bd797ce1d415f2632e16b"
SUPERSEDED_POOL_PATCHED_SHA="53270f6210980b384364e0c52e0ae5646b8f2cca952445fa51cc2690380cabb8"

# Superseded Funs.lean hashes (explicitly rejected if passed)
SUPERSEDED_VERIFIER_FUNS_PIN4="ece31aa1dabcbffbe76ab0d0c71d6b5d830b418220e7f7018aa9623fa4efc345"
SUPERSEDED_VERIFIER_FUNS_PIN3="fe9969ccac470594c2c87d6e39ec4274f43cfd735b568d420e08c2841780ae6c"
SUPERSEDED_VERIFIER_FUNS_PIN12="d43f854784d4570d88b1735a889598d75f077e1a588055e1320e29eb0651cf6d"
SUPERSEDED_PROVER_FUNS_PIN4="24c8e54d353c2e7e00a85a01483d20f5649b6cf78c7fa3b72bf777cd3b6d8a62"
SUPERSEDED_PROVER_FUNS_PIN3="54792cd604c2bf59077f3d64a9c445be07f1c8cb8d715a27163623a638894a83"
SUPERSEDED_PROVER_FUNS_PIN12="4dced9af5f47eb8fb86e46a7d8a350157a0d2f0461006c4a4183cc4cc5e1dc02"
SUPERSEDED_POOL_FUNS_PIN34="d9243c1dbb4f67a72006484001a8dbcadd8703699c7f9f5c365ab216f0993df7"
SUPERSEDED_POOL_FUNS_PIN2="19acebaa62f4b15d68e0835df4bc646d1e8a7160c7b7e7f98d4c77f62c15d038"

# Expected V2-PIN-5R2 LLBC hashes (identical to V2-PIN-5R)
VERIFIER_LLBC_SHA="359128264a90b0ac5381bfa050bcae3e6d5f36da8c8c5ec5a40c6811613b7ae9"
PROVER_LLBC_SHA="1b55d446242dbb9280e053455d699126138a78c538e1dee7b2bc1a5f2c755dc5"
POOL_LLBC_SHA="53e5dec26cdcacc5ed186c446abbd4441f6223e99c93de779414ced101f36352"

# Expected Lean module hashes (all 12 byte-identical to V2-PIN-5 and V2-PIN-5R)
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

AENEAS_OLEAN_SHA="1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608"
AENEAS_COMMIT="0d21a9ec7bbbb110110cacc14464a47fd71c8705"
MATHLIB_COMMIT="9d581dfff2e41de989072ea63abf3daf69311520"

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
WORKTREE=""
HOST="${V2_PIN_HOST:-}"
POOL_EMIT="${V2_PIN5R2_POOL_EMIT:-}"
VERIFIER_EMIT="${V2_PIN5R2_VERIFIER_EMIT:-}"
PROVER_EMIT="${V2_PIN5R2_PROVER_EMIT:-}"
ELF_PATH="${V2_PIN5R2_ELF:-}"
POOL_ELF_PATH="${V2_PIN5R2_POOL_ELF:-}"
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
PIN6_DIR="$V2_DIR/pin6"
PIN7_DIR="$V2_DIR/pin7"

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

# 1. Historical V2-PIN-5 record remains intact
if bash "$V2_DIR/pin_check5.sh" "$WORKTREE" >/dev/null 2>&1; then
    ok "historical V2-PIN-5 gate (pin_check5.sh)"
else
    fail "historical V2-PIN-5 gate (pin_check5.sh) failed"
fi

# 2. Relocated and unified workspace layout checks
for d in crates/aspis-core crates/aspis-statement crates/aspis-r1-cost-probe crates/aspis-pq-notes crates/aspis-wallet programs/aspis-pool programs/r1-cost-probe v2-browser-wallet v2-wallet-service docs/v2-128/hardening docs/v2-128/indexer; do
    if [[ -d "$WORKTREE/$d" ]]; then
        ok "directory $d present"
    else
        fail "missing directory $d"
    fi
done

if python3 - "$WORKTREE" <<'PY'
import sys, tomllib
from pathlib import Path
root = Path(sys.argv[1])
doc = tomllib.loads((root / "Cargo.toml").read_text())
members = set(doc["workspace"]["members"])
excludes = set(doc["workspace"]["exclude"])
for req in ("crates/aspis-pq-notes", "crates/aspis-wallet", "v2-browser-wallet", "v2-wallet-service"):
    assert req in members, f"{req} missing from members"
    assert req not in excludes, f"{req} still in exclude"
assert "patch" not in doc, "root Cargo.toml must not contain [patch.crates-io] (preserves Pool ELF 48502802)"
for child in ("crates/aspis-pq-notes/Cargo.toml", "crates/aspis-wallet/Cargo.toml", "v2-browser-wallet/Cargo.toml", "v2-wallet-service/Cargo.toml"):
    cdoc = tomllib.loads((root / child).read_text())
    assert "workspace" not in cdoc, f"{child} still declares [workspace]"
    assert "patch" not in cdoc, f"{child} still declares [patch.crates-io]"
svc = (root / "v2-wallet-service/Cargo.toml").read_text()
assert 'aspis-v2-hardening = { path = "../docs/v2-128/hardening" }' in svc
lib = (root / "v2-wallet-service/src/lib.rs").read_text()
assert "pub use aspis_v2_hardening as hardening;" in lib
assert "validate_service_rpc_url" in (root / "v2-wallet-service/src/bin/relayer_v2.rs").read_text()
assert "validate_service_rpc_url" in (root / "v2-wallet-service/src/bin/cosigner_v2.rs").read_text()
PY
then
    ok "root workspace unification and H1-H5 integration verified (no root [patch.crates-io])"
else
    fail "root workspace unification or H1-H5 integration check failed"
fi

if [[ ! -e "$WORKTREE/programs/r1-cost-probe/src/lib.rs.bak" && ! -e "$WORKTREE/crates/aspis-r1-cost-probe/src/lib.rs.bak" ]]; then
    ok "no stray lib.rs.bak files in relocated crates"
else
    fail "stray lib.rs.bak found in relocated crates"
fi

# 3. Unchanged pin6 on-chain/prover/core/statement/wallet files (138 of 144)
if python3 - "$WORKTREE" "$PIN6_DIR/pin6-sources.sha256" <<'PY'
import hashlib, sys
from pathlib import Path
root = Path(sys.argv[1])
changed_in_pin7 = {
    "Cargo.toml",
    "v2-browser-wallet/Cargo.toml",
    "v2-wallet-service/Cargo.toml",
    "v2-wallet-service/src/bin/cosigner_v2.rs",
    "v2-wallet-service/src/bin/relayer_v2.rs",
    "v2-wallet-service/src/lib.rs",
}
checked = 0
for line in Path(sys.argv[2]).read_text().splitlines():
    if not line.strip():
        continue
    exp, rel = line.split(None, 1)
    rel = rel.strip()
    if rel in changed_in_pin7:
        continue
    got = hashlib.sha256((root / rel).read_bytes()).hexdigest()
    assert got == exp, f"{rel}: expected {exp}, got {got}"
    checked += 1
assert checked == 138, f"expected 138 unchanged pin6 files, checked {checked}"
PY
then
    ok "all 138 unchanged pin6 files byte-identical (on-chain, core, statement, prover, wallet)"
else
    fail "unchanged pin6 file verification failed"
fi

# 4. Complete pin7 source manifest (167 files)
if [[ -f "$PIN7_DIR/pin7-sources.sha256" ]]; then
    if (cd "$WORKTREE" && "${SHA_CMD[@]}" -c "$PIN7_DIR/pin7-sources.sha256" >/dev/null 2>&1); then
        n_f=$(wc -l < "$PIN7_DIR/pin7-sources.sha256" | tr -d ' ')
        ok "pin7/pin7-sources.sha256 ($n_f files)"
    else
        fail "pin7/pin7-sources.sha256 checksum mismatch"
        (cd "$WORKTREE" && "${SHA_CMD[@]}" -c "$PIN7_DIR/pin7-sources.sha256" 2>&1 | grep -v ': OK$' >&2 || true)
    fi
else
    fail "missing docs/v2-128/pin7/pin7-sources.sha256"
fi

# 5. Pinned ELF, LLBC, Lean, and wallet artefact records
check_eq "pin7/pin7-elf.tsv verifier ELF SHA-256" "$VERIFIER_ELF_SHA" \
    "$(awk '$1=="aspis_r1_cost_probe_program.so"{print $3}' "$PIN7_DIR/pin7-elf.tsv")"
check_eq "pin7/pin7-elf.tsv verifier ELF bytes" "$VERIFIER_ELF_BYTES" \
    "$(awk '$1=="aspis_r1_cost_probe_program.so"{print $2}' "$PIN7_DIR/pin7-elf.tsv")"
check_eq "pin7/pin7-elf.tsv pool ELF SHA-256" "$POOL_ELF_SHA" \
    "$(awk '$1=="aspis_pool.so"{print $3}' "$PIN7_DIR/pin7-elf.tsv")"
check_eq "pin7/pin7-elf.tsv pool ELF bytes" "$POOL_ELF_BYTES" \
    "$(awk '$1=="aspis_pool.so"{print $2}' "$PIN7_DIR/pin7-elf.tsv")"

check_eq "pin7/pin7-llbc.tsv verifier normalised LLBC" "$VERIFIER_LLBC_SHA" \
    "$(awk '$1=="pin5r2-verifier"{print $5}' "$PIN7_DIR/pin7-llbc.tsv")"
check_eq "pin7/pin7-llbc.tsv prover normalised LLBC" "$PROVER_LLBC_SHA" \
    "$(awk '$1=="pin5r2-prover"{print $5}' "$PIN7_DIR/pin7-llbc.tsv")"
check_eq "pin7/pin7-llbc.tsv pool normalised LLBC" "$POOL_LLBC_SHA" \
    "$(awk '$1=="pin5r2-pool"{print $5}' "$PIN7_DIR/pin7-llbc.tsv")"

if cmp -s "$V2_DIR/pin5/pin5-lean.sha256" "$PIN7_DIR/pin7-lean.sha256"; then
    ok "pin7/pin7-lean.sha256 byte-identical to pin5/pin5-lean.sha256 (12 modules)"
else
    fail "pin7/pin7-lean.sha256 differs from pin5/pin5-lean.sha256"
fi

# 6. Retained pin6 wallet/keeper LiteSVM evidence JSON gates (same ELFs)
if python3 - "$PIN6_DIR" "$VERIFIER_ELF_SHA" "$POOL_ELF_SHA" <<'PY'
import json, sys
from pathlib import Path
pin6, ver_sha, pool_sha = Path(sys.argv[1]), sys.argv[2], sys.argv[3]
kp = json.loads((pin6 / "v2-keeper-evidence.json").read_text())
assert kp["status"] == "PASS"
assert kp["pool_elf_sha256"] == pool_sha and kp["verifier_elf_sha256"] == ver_sha
assert kp["sol"]["secret_and_url_leaks"] == 0 and kp["spl"]["secret_and_url_leaks"] == 0
assert kp["relayer_submit_window_persistence"]["persisted_rate_limit_status"] == 429
assert kp["relayer_submit_window_persistence"]["corrupt_state_exit_nonzero"] is True

e2e = json.loads((pin6 / "v2-wallet-e2e-evidence.json").read_text())
assert e2e["status"] == "PASS"
assert e2e["pool_elf_sha256"] == pool_sha and e2e["verifier_elf_sha256"] == ver_sha
assert e2e["audits"]["receipt_secret_leaks"] == 0 and e2e["audits"]["user_pubkey_leaks"] == 0
assert e2e["audits"]["opfs_isolation"]["hasV1"] is False
assert all(op["verify_cu"] <= 1299999 for op in e2e["sol"]["operations"] + e2e["spl"]["operations"] if "verify_cu" in op)
assert e2e["audits"]["sol_outstanding_units"] == 4084 and e2e["audits"]["spl_outstanding_units"] == 634
PY
then
    ok "retained pin6 wallet and keeper LiteSVM evidence gates (CU <= 1,299,999, 0 leaks, reconciled)"
else
    fail "retained pin6 wallet and keeper evidence gate check failed"
fi

if awk 'NR>1{if($4!=0||$5!=0||$6!=0) exit 1}' "$PIN7_DIR/pin7-wallet.tsv" && \
   [[ "$(awk 'NR>1' "$PIN7_DIR/pin7-wallet.tsv" | wc -l | tr -d ' ')" == "6" ]]; then
    ok "pin7/pin7-wallet.tsv records 6 artefacts with 0 host/user/workspace leaks"
else
    fail "pin7/pin7-wallet.tsv leak or entry-count check failed"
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

check_emit_dir() {
    local label=$1 dir=$2 ns=$3 llbc_exp=$4 funs_exp=$5 funs_ext_exp=$6 types_exp=$7 types_ext_exp=$8
    local base
    base=$(run_target "if [ -d $(printf '%q' "$dir/emission") ]; then echo $(printf '%q' "$dir/emission"); else echo $(printf '%q' "$dir"); fi")
    for pair in \
        "raw/$ns/Funs.lean:$funs_exp" \
        "raw/$ns/FunsExternal_Template.lean:$funs_ext_exp" \
        "raw/$ns/Types.lean:$types_exp" \
        "raw/$ns/TypesExternal_Template.lean:$types_ext_exp"; do
        rel="${pair%%:*}"; exp="${pair#*:}"
        if out=$(target_sha_size "$base/$rel" 2>/dev/null); then
            got="${out%% *}"
            if [[ "$rel" == "raw/AspisV2/Funs.lean" && ( "$got" == "$SUPERSEDED_VERIFIER_FUNS_PIN4" || "$got" == "$SUPERSEDED_VERIFIER_FUNS_PIN3" || "$got" == "$SUPERSEDED_VERIFIER_FUNS_PIN12" ) ]]; then
                fail "emitted $label $rel matches SUPERSEDED hash $got"
            elif [[ "$rel" == "raw/AspisV2Prover/Funs.lean" && ( "$got" == "$SUPERSEDED_PROVER_FUNS_PIN4" || "$got" == "$SUPERSEDED_PROVER_FUNS_PIN3" || "$got" == "$SUPERSEDED_PROVER_FUNS_PIN12" ) ]]; then
                fail "emitted $label $rel matches SUPERSEDED hash $got"
            elif [[ "$rel" == "raw/AspisV2Pool/Funs.lean" && ( "$got" == "$SUPERSEDED_POOL_FUNS_PIN34" || "$got" == "$SUPERSEDED_POOL_FUNS_PIN2" ) ]]; then
                fail "emitted $label $rel matches SUPERSEDED hash $got"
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

if [[ -n "$ELF_PATH" ]]; then
    if out=$(target_sha_size "$ELF_PATH" 2>/dev/null); then
        got_sha="${out%% *}"; got_sz="${out#* }"
        case "$got_sha" in
            "$SUPERSEDED_VERIFIER_PIN4_SHA"|"$SUPERSEDED_VERIFIER_PIN3_SHA"|"$SUPERSEDED_VERIFIER_PIN3CAND_SHA"|"$SUPERSEDED_VERIFIER_PIN12_SHA")
                fail "verifier ELF matches SUPERSEDED hash $got_sha" ;;
            *) check_eq "verifier SBF v3 ELF SHA-256" "$VERIFIER_ELF_SHA" "$got_sha"
               check_eq "verifier SBF v3 ELF bytes" "$VERIFIER_ELF_BYTES" "$got_sz" ;;
        esac
    else
        fail "verifier ELF not found at supplied path"
    fi
fi

if [[ -n "$POOL_ELF_PATH" ]]; then
    if out=$(target_sha_size "$POOL_ELF_PATH" 2>/dev/null); then
        got_sha="${out%% *}"; got_sz="${out#* }"
        case "$got_sha" in
            "$SUPERSEDED_POOL_PIN34_SHA"|"$SUPERSEDED_POOL_PIN3CAND_SHA"|"$SUPERSEDED_POOL_PIN2_SHA"|"$SUPERSEDED_POOL_PIN1_SHA"|"$SUPERSEDED_POOL_PATCHED_SHA")
                fail "pool ELF matches SUPERSEDED/PATCHED hash $got_sha" ;;
            *) check_eq "pool SBF v3 ELF SHA-256" "$POOL_ELF_SHA" "$got_sha"
               check_eq "pool SBF v3 ELF bytes" "$POOL_ELF_BYTES" "$got_sz" ;;
        esac
    else
        fail "pool ELF not found at supplied path"
    fi
fi

if [[ -n "$TOOLS_BIN" ]]; then
    while read -r exp name; do
        if out=$(target_sha_size "$TOOLS_BIN/$name" 2>/dev/null); then
            check_eq "tool binary $name" "$exp" "${out%% *}"
        else
            fail "tool binary $name not found in tools-bin"
        fi
    done < "$V2_DIR/extract/tools.sha256"
fi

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
