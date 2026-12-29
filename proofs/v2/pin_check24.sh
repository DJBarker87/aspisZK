#!/usr/bin/env bash
# Integrity and reproduction checker for V2-PIN-8 (split nullifier key + Client R16).
# Usage: pin_check24.sh [REPO_ROOT] [--elf-dir DIR] [--emission-dir DIR] [--wasm-dir DIR]
set -uo pipefail

ROOT=$(cd "${1:-$(dirname "$0")/../..}" && pwd)
if [[ $# -gt 0 && ! $1 =~ ^-- ]]; then shift; fi

ELF_DIR=""
EMIT_DIR=""
WASM_DIR=""
while [[ $# -gt 0 ]]; do
    case "$1" in
        --elf-dir) ELF_DIR=$(realpath "$2"); shift 2 ;;
        --emission-dir) EMIT_DIR=$(realpath "$2"); shift 2 ;;
        --wasm-dir) WASM_DIR=$(realpath "$2"); shift 2 ;;
        *) echo "unknown option: $1" >&2; exit 2 ;;
    esac
done

V="$ROOT/docs/v2-128"
P="$V/pin24"
pass=0
failn=0
ok() { echo "PASS $*"; pass=$((pass+1)); }
fail() { echo "FAIL $*"; failn=$((failn+1)); }

SRI_R15="sha256-txfvMEmew0faQuxxs4T7m4ppXLzwyHhIb8C2rVtpUS8="
SRI_R16="sha256-nGoSvFeL1+H0sCdaQY6h/x+LOlapYuMbOEvkkBmAEjE="

T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT

if [[ -L "$ROOT/docs/v2-128" && -d "$ROOT/proofs/v2" && -d "$ROOT/cli-wallet" ]]; then
    # Relocated main layout: overlays are already applied and cli-wallet sits at repo root.
    CHECK_TREE="$ROOT"
    python3 -B - "$ROOT" "$P/pin24-sources.sha256" <<'PY' && ok "pin24-sources.sha256: all 38 V2-PIN-8 source files match SHA-256 (main layout)" || fail "pin24-sources.sha256 mismatch (main layout)"
import hashlib, sys
from pathlib import Path
root, manifest = Path(sys.argv[1]), Path(sys.argv[2])
for line in manifest.read_text().splitlines():
    if not line.strip():
        continue
    want, rel = line.split(maxsplit=1)
    if rel.startswith("docs/v2-128/cli-wallet/"):
        rel = "cli-wallet/" + rel[len("docs/v2-128/cli-wallet/"):]
    p = root / rel
    assert p.is_file(), f"missing {rel}"
    got = hashlib.sha256(p.read_bytes()).hexdigest()
    assert got == want, f"{rel}: {got} != {want}"
PY
else
    # 1. Reconstruct R12 -> R13 -> R14 -> PIN-7 -> R15 -> R16 (PIN-8) on a disposable tree
    #    and verify all 38 modified source files against pin24-sources.sha256, plus untouched
    #    PIN-7 Pool and R15 orchestration files.
    CHECK_TREE="$T"
    python3 -B - "$ROOT" "$T" <<'PY' && ok "scratch tree copied from pinned base" || fail "scratch copy"
import shutil, sys
from pathlib import Path
root, dst = Path(sys.argv[1]), Path(sys.argv[2])
ign = shutil.ignore_patterns("target", "__pycache__", "node_modules")
for name in ("Cargo.toml", "Cargo.lock"):
    shutil.copy2(root / name, dst / name)
for sub in ("crates", "programs", "v2-browser-wallet", "v2-wallet-service", "docs/v2-128/cli-wallet", "docs/v2-128/wallet/litesvm-rpc"):
    (dst / sub).parent.mkdir(parents=True, exist_ok=True)
    shutil.copytree(root / sub, dst / sub, ignore=ign)
PY

    if python3 -B "$V/pin18/v2_pin6.py" "$T" --mode client --wasm-integrity "$SRI_R15" >/dev/null 2>&1 \
       && python3 -B "$V/pin20/v2_wallet13.py" "$T" >/dev/null 2>&1 \
       && python3 -B "$V/pin22/v2_wallet14.py" "$T" >/dev/null 2>&1 \
       && python3 -B "$V/vaultbump/client.py" "$T" >/dev/null 2>&1 \
       && python3 -B "$V/pin23/v2_wallet15.py" "$T" >/dev/null 2>&1 \
       && python3 -B "$P/v2_wallet16.py" "$T" >/dev/null 2>&1; then
        ok "R12 -> R13 -> R14 -> PIN-7 -> R15 -> PIN-8 (R16) overlays applied cleanly"
    else
        fail "overlay stack"
    fi

    if (cd "$T" && shasum -a 256 -c "$P/pin24-sources.sha256" >/dev/null 2>&1); then
        ok "pin24-sources.sha256: all 38 V2-PIN-8 source files match SHA-256"
    else
        fail "pin24-sources.sha256 mismatch"
    fi
fi

if grep -q "WASM_INTEGRITY='$SRI_R16'" "$CHECK_TREE/v2-browser-wallet/web/flow-worker.js"; then
    ok "flow-worker.js embeds pinned V2-PIN-8 WASM_INTEGRITY SRI"
else
    fail "flow-worker.js WASM_INTEGRITY mismatch"
fi

# 2. Verify PIN-8 schedule, weights, active masks, four numerical ranks, and arithmetic bounds.
if python3 -B "$P/check_pin8.py" "$CHECK_TREE" >"$T/check_pin8.out" 2>&1; then
    ok "check_pin8.py: copy schedule (139 links, 215 active rows), 4 ranks, and bounds verified"
else
    fail "check_pin8.py: $(tail -n 5 "$T/check_pin8.out")"
fi

# 3. Verify all committed receipts and cross-check ELF, WASM, browser, FUZZ8, negative, and wallet receipts.
python3 -B - "$P" <<'PY' && ok "committed receipts: matrices, browser 8T/1T, FUZZ8, negatives, worst-CU, wallet16, LLBC, raw Lean" || fail "receipt verification"
import csv, json, statistics, sys
from pathlib import Path

p = Path(sys.argv[1])
r = p / "receipts"

with (r / "pin24-elf.tsv").open() as f:
    elfs = {row["artifact"]: row["sha256"] for row in csv.DictReader(f, delimiter="\t")}
assert len(elfs) == 4
pool_sha = elfs["aspis_pool.so"]
ver_sha = elfs["aspis_r1_cost_probe_program.so"]

for name in ("matrix-241-1.json", "matrix-241-2.json", "matrix-254-1.json", "matrix-254-2.json"):
    d = json.loads((r / name).read_text())
    assert d["pool_elf_sha256"] == pool_sha and d["verifier_elf_sha256"] == ver_sha
    assert len(d["cases"]) == 8
    assert d["peak_cu_by_instruction"]["ASQ2"] < 1_300_000
    for c in d["cases"]:
        assert c["proof_bytes"] == 65372 and c["replay_unchanged"] is True

for tag in ("8t", "1t"):
    rows = [json.loads(l) for l in (r / f"browser-{tag}.jsonl").read_text().splitlines() if l.strip().startswith("{")]
    mat = json.loads((r / f"browser-matrix-{tag}.json").read_text())
    assert len(rows) == 8 and len(mat["cases"]) == 8
    assert mat["pool_elf_sha256"] == pool_sha and mat["verifier_elf_sha256"] == ver_sha
    assert mat["peak_cu_by_instruction"]["ASQ2"] < 1_300_000
    cu_map = {c["case"]: c for c in mat["cases"]}
    for row in rows:
        c = cu_map[row["case"]]
        assert c["proof_sha256"] == row["sha256"] and c["proof_bytes"] == 65372 and c["replay_unchanged"] is True

nk = [l for l in (r / "nk-rejections.txt").read_text().splitlines() if l.strip()]
assert len(nk) == 22 and all("rejected by verifier, unchanged" in l for l in nk)

neg = json.loads((r / "negative.json").read_text())
assert neg["pool_elf_sha256"] == pool_sha and neg["negative_passed"] == 177 and neg["positive_passed"] == 22

rec = json.loads((r / "record-negative.json").read_text())
assert rec["pool_elf_sha256"] == pool_sha and rec["verifier_elf_sha256"] == ver_sha and rec["all_passed"] is True and rec["total_tests"] == 95

fz = json.loads((r / "fuzz8.json").read_text())
assert fz["totals"]["total_cases"] == 3056 and fz["totals"]["accepted"] == 82 and fz["totals"]["rejected"] == 2974
assert fz["totals"]["anomalies"] == 0 and fz["totals"]["cu_budget_hits_on_neg"] == 0
assert fz["totals"]["max_cu_overall"] < 1_300_000

wc = json.loads((r / "worst-cu.json").read_text())
assert wc["pool_elf_sha256"] == pool_sha and wc["verifier_elf_sha256"] == ver_sha
assert wc["max_trials_per_case"] == 1_500_000
assert all(c["strict_pass"] is True and c["cu"] < 1_300_000 for c in wc["cases"])

w16 = json.loads((r / "wallet16-litesvm.json").read_text())
assert w16["passed"] is True and w16["fvk_unspent"] == w16["alice_unspent"] == 226
assert w16["fvk_spent_notes"] == w16["alice_spent_notes"] == 2
assert w16["fvk_spent_status"] == "tracked by nullifier (full viewing key)"
assert w16["phrase_restore_match"] is True and w16["solflare_password_restore_match"] is True
assert w16["transfer_bob_overlapped_prepare"] is True and w16["transfer_bob_local_update"] is True

llbc_rows = list(csv.DictReader((p / "pin24-llbc.tsv").open(), delimiter="\t"))
assert [row["program"] for row in llbc_rows] == ["pool", "verifier", "prover", "client"]
raw_lines = [l for l in (p / "pin24-raw-lean.sha256").read_text().splitlines() if l.strip()]
assert len(raw_lines) == 16
PY

# 4. Optional artefact comparisons (--elf-dir, --emission-dir, --wasm-dir)
if [[ -n "$ELF_DIR" ]]; then
    python3 -B - "$P/receipts/pin24-elf.tsv" "$ELF_DIR" <<'PY' && ok "ELF directory matches pin24-elf.tsv (4 binaries)" || fail "ELF directory mismatch"
import csv, hashlib, sys
from pathlib import Path
with Path(sys.argv[1]).open() as f:
    for row in csv.DictReader(f, delimiter="\t"):
        d = Path(sys.argv[2]) / row["artifact"]
        assert d.is_file(), f"missing {d}"
        assert d.stat().st_size == int(row["bytes"]), f"size mismatch {row['artifact']}"
        assert hashlib.sha256(d.read_bytes()).hexdigest() == row["sha256"], f"hash mismatch {row['artifact']}"
PY
fi

if [[ -n "$EMIT_DIR" ]]; then
    python3 -B - "$P/pin24-raw-lean.sha256" "$EMIT_DIR" <<'PY' && ok "emission directory matches pin24-raw-lean.sha256 (verifier, prover, client)" || fail "emission directory mismatch"
import hashlib, sys
from pathlib import Path
emit = Path(sys.argv[2])
for line in Path(sys.argv[1]).read_text().splitlines():
    if not line.strip():
        continue
    want, rel = line.split(maxsplit=1)
    ns, rest = rel.split("/", 1)
    if ns == "pool":
        continue
    cand1 = emit / ns / "emission" / rest
    cand2 = emit / ns / rest
    target = cand1 if cand1.is_file() else cand2
    assert target.is_file(), f"missing {target}"
    got = hashlib.sha256(target.read_bytes()).hexdigest()
    assert got == want, f"{rel}: {got} != {want}"
PY
fi

if [[ -n "$WASM_DIR" ]]; then
    python3 -B - "$P/receipts/wasm-prod.tsv" "$WASM_DIR" <<'PY' && ok "WASM directory matches wasm-prod.tsv" || fail "WASM directory mismatch"
import hashlib, sys
from pathlib import Path
name, nbytes, want, _sri = Path(sys.argv[1]).read_text().strip().split("\t")
target = Path(sys.argv[2]) / name
assert target.is_file() and target.stat().st_size == int(nbytes)
assert hashlib.sha256(target.read_bytes()).hexdigest() == want
PY
fi

echo "pin_check24: $pass passed, $failn failed"
[[ $failn -eq 0 ]]
