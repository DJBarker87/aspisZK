#!/usr/bin/env bash
# Integrity and reproduction checker for V2-PIN-9 (V2-PIN-8 + REDBL mod_both).
# Usage: pin_check9.sh [REPO_ROOT] [--elf-dir DIR] [--emission-dir DIR] [--wasm-dir DIR]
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
        -h|--help)
            echo "Usage: pin_check9.sh [REPO_ROOT] [--elf-dir DIR] [--emission-dir DIR] [--wasm-dir DIR]"
            exit 0
            ;;
        *) echo "unknown option: $1" >&2; exit 2 ;;
    esac
done

V="$ROOT/docs/v2-128"
P8="$V/pin24"
P9="$V/pin9"
pass=0
failn=0
ok() { echo "PASS $*"; pass=$((pass+1)); }
fail() { echo "FAIL $*"; failn=$((failn+1)); }

# 1. Verify all 39 V2-PIN-9 source files against pin9-sources.sha256 (directly in the relocated
#    main layout, or by reconstructing the overlay stack on a disposable tree in dev layout).
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT

SRI_R15="sha256-txfvMEmew0faQuxxs4T7m4ppXLzwyHhIb8C2rVtpUS8="
SRI_PIN9="sha256-5T6DuFNRK1nFaF2X22n04ZJ32EVxsTEgvOofSOBToLM="
SRI_R17="sha256-9eIE1w1dlO6ax51sg5KsnSsSHYaeYK4ze9q3NeR0fy0="
SRI_R19="sha256-G3ntWp+99yp01CR2SnaRBE7J/iKURZLVxokA5Wov8XE="
WANT_SRI="$SRI_PIN9"

if [[ -L "$ROOT/docs/v2-128" && -d "$ROOT/proofs/v2" && -d "$ROOT/cli-wallet" ]]; then
    # Relocated main layout: overlays are already applied and cli-wallet sits at repo root.
    CHECK_TREE="$ROOT"
    if [[ -f "$V/r19/r19-sources.sha256" ]]; then
        WANT_SRI="$SRI_R19"
    elif [[ -f "$V/r17/r17-sources.sha256" ]]; then
        WANT_SRI="$SRI_R17"
    fi
    python3 -B - "$ROOT" "$P9/pin9-sources.sha256" "$V/r17/r17-sources.sha256" "$V/r18/r18-sources.sha256" "$V/r18/r18-removed.txt" "$V/r19/r19-sources.sha256" <<'PY' && ok "pin9-sources.sha256: all V2-PIN-9 source files (and Client R17/R18/R19 client changes) match SHA-256 (main layout)" || fail "pin9-sources.sha256 mismatch (main layout)"
import hashlib, sys
from pathlib import Path
root, manifest, r17_manifest = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
r18_manifest, r18_removed, r19_manifest = Path(sys.argv[4]), Path(sys.argv[5]), Path(sys.argv[6])
def norm(rel: str) -> str:
    return "cli-wallet/" + rel[len("docs/v2-128/cli-wallet/"):] if rel.startswith("docs/v2-128/cli-wallet/") else rel
r17 = {}
if r17_manifest.is_file():
    for line in r17_manifest.read_text().splitlines():
        if line.strip():
            h, rel = line.split(maxsplit=1)
            assert not rel.startswith(("crates/", "programs/")), f"R17 must not touch on-chain/core path {rel}"
            r17[norm(rel)] = h
# Client R18 (docs/ASPIS-PAY-R18.md): CLI wallet logic moved into crates/aspis-pay; no on-chain or core path.
removed = set()
if r18_manifest.is_file():
    for line in r18_manifest.read_text().splitlines():
        if line.strip():
            h, rel = line.split(maxsplit=1)
            assert not rel.startswith(("crates/", "programs/")) or rel.startswith("crates/aspis-pay/"), f"R18 must not touch on-chain/core path {rel}"
            r17[rel] = h
    removed = {l.strip() for l in r18_removed.read_text().splitlines() if l.strip()}
# Client R19 (docs/CLIENT-R19.md): unified deposit-limits, client parity, JS SDK + demo; no on-chain or proved crate path.
if r19_manifest.is_file():
    for line in r19_manifest.read_text().splitlines():
        if line.strip():
            h, rel = line.split(maxsplit=1)
            assert not rel.startswith(("crates/", "programs/")) or rel.startswith("crates/aspis-pay/"), f"R19 must not touch on-chain/core path {rel}"
            r17[rel] = h
for line in manifest.read_text().splitlines():
    if not line.strip():
        continue
    want, rel = line.split(maxsplit=1)
    rel = norm(rel)
    if rel in removed:
        assert not (root / rel).exists(), f"{rel} was removed in R18"
        continue
    if rel in r17:
        want = r17[rel]
    p = root / rel
    assert p.is_file(), f"missing {rel}"
    got = hashlib.sha256(p.read_bytes()).hexdigest()
    assert got == want, f"{rel}: {got} != {want}"
PY
else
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
       && python3 -B "$P8/v2_wallet16.py" "$T" >/dev/null 2>&1 \
       && python3 -B "$P9/overlay_pin9.py" "$T" client --wasm-integrity "$SRI_PIN9" >/dev/null 2>&1; then
        ok "R12 -> R13 -> R14 -> PIN-7 -> R15 -> PIN-8 -> PIN-9 overlays applied cleanly"
    else
        fail "overlay stack"
    fi

    if (cd "$T" && shasum -a 256 -c "$P9/pin9-sources.sha256" >/dev/null 2>&1); then
        ok "pin9-sources.sha256: all 39 V2-PIN-9 source files match SHA-256"
    else
        fail "pin9-sources.sha256 mismatch"
    fi
fi

if grep -q "WASM_INTEGRITY='$WANT_SRI'" "$CHECK_TREE/v2-browser-wallet/web/flow-worker.js"; then
    ok "flow-worker.js embeds pinned WASM_INTEGRITY SRI ($WANT_SRI)"
else
    fail "flow-worker.js WASM_INTEGRITY mismatch"
fi

if grep -q "(x % P_U64) as u32" "$CHECK_TREE/crates/aspis-core/src/field/quintic.rs"; then
    ok "quintic.rs uses (x % P_U64) as u32 for red1 and red_u64"
else
    fail "quintic.rs mod_both missing"
fi

# 2. Verify split-key schedule, weights, active masks, four numerical ranks, and arithmetic bounds.
if python3 -B "$P8/check_pin8.py" "$CHECK_TREE" >"$T/check_pin8.out" 2>&1; then
    ok "check_pin8.py: copy schedule (139 links, 215 active rows), 4 ranks, and bounds verified"
else
    fail "check_pin8.py: $(tail -n 5 "$T/check_pin8.out")"
fi

# 3. Verify all committed PIN-9 receipts and cross-check ELFs, CUCEIL9, negatives, wallet9,
#    LLBC/raw Lean emissions, and focused Lean compiles/axioms.
python3 -B - "$P8" "$P9" "$V" <<'PY' && ok "committed receipts: ELFs, CUCEIL9, negatives, wallet9, WASM, LLBC, raw Lean, Lean focused checks" || fail "receipt verification"
import csv, json, sys
from pathlib import Path

p8 = Path(sys.argv[1])
p9 = Path(sys.argv[2])
v = Path(sys.argv[3])
r8 = p8 / "receipts"
r9 = p9 / "receipts"

with (r8 / "pin24-elf.tsv").open() as f:
    elfs8 = {row["artifact"]: (int(row["bytes"]), row["sha256"]) for row in csv.DictReader(f, delimiter="\t")}
with (r9 / "pin9-elf.tsv").open() as f:
    elfs9 = {row["artifact"]: (int(row["bytes"]), row["sha256"], int(row["frame_diags"])) for row in csv.DictReader(f, delimiter="\t")}

assert len(elfs9) == 5
for unchanged in ("aspis_pool.so", "aspis_registry.so", "aspis_upload.so"):
    assert elfs9[unchanged][:2] == elfs8[unchanged], f"{unchanged} changed vs PIN-8"

pool_sha = elfs9["aspis_pool.so"][1]
ver_sha = elfs9["aspis_r1_cost_probe_program.so"][1]
ver_id_sha = elfs9["aspis_r1_cost_probe_program_idbound.so"][1]
assert elfs9["aspis_r1_cost_probe_program.so"][0] == 857224
assert elfs9["aspis_r1_cost_probe_program.so"][2] == 0
assert elfs9["aspis_r1_cost_probe_program_idbound.so"][0] == 857224
assert elfs9["aspis_r1_cost_probe_program_idbound.so"][2] == 0
assert ver_sha != ver_id_sha

# CUCEIL9 28-case + static ELF ceiling
s = json.loads((r9 / "summary.json").read_text())
assert s["verifier_elf_sha256"] == ver_sha
assert s["verifier_elf_bytes"] == 857224
assert s["reconciled_cases"] == 28 and s["all_strict_pass"] is True
assert s["ood_cfg"]["ood_max_attempts"] == 16
assert s["ceilings"]["measured_adversarial_peak"] == 1194118 < 1_300_000
assert s["ceilings"]["analytical_unconditional_poset"] == 1225810 < 1_300_000
assert s["ceilings"]["analytical_unconditional_naive_sort"] == 1226674 < 1_300_000

# Negative suite
neg = json.loads((r9 / "negative.json").read_text())
assert neg["pool_elf_sha256"] == pool_sha
assert neg["negative_passed"] == 177 and neg["positive_passed"] == 22 and neg["total"] == 199

# Live LiteSVM wallet9 lifecycle
w9 = json.loads((r9 / "wallet9-litesvm.json").read_text())
assert w9["passed"] is True
assert w9["elfs"]["aspis_pool.so"] == pool_sha
assert w9["elfs"]["aspis_r1_cost_probe_program.so"] == ver_sha
assert w9["fvk_unspent"] == w9["alice_unspent"] == 226
assert w9["fvk_spent_notes"] == w9["alice_spent_notes"] == 2
assert w9["transfer_bob_verify_cu"] < 1_300_000
assert w9["transfer_issued_verify_cu"] < 1_300_000
assert w9["withdrawal_bob_verify_cu"] < 1_300_000
assert w9["phrase_restore_match"] is True and w9["solflare_password_restore_match"] is True

# Native bins, prover, WASM
nb = list(csv.DictReader((r9 / "native-bins.tsv").open(), delimiter="\t"))
assert {row["artifact"] for row in nb} == {"cli_wallet_v2", "relayer_v2", "setup_v2", "keeper_v2", "cosigner_v2"}
wasm_parts = (r9 / "wasm-prod.tsv").read_text().strip().split("\t")
assert wasm_parts[0] == "v2_browser_wallet_bg.wasm" and int(wasm_parts[1]) == 2305599
assert wasm_parts[3] == "sha256-5T6DuFNRK1nFaF2X22n04ZJ32EVxsTEgvOofSOBToLM="

# LLBC & raw Lean emissions
llbc_rows = list(csv.DictReader((p9 / "pin9-llbc.tsv").open(), delimiter="\t"))
assert [row["program"] for row in llbc_rows] == ["pool", "verifier", "prover", "client"]
raw_lines = [l for l in (p9 / "pin9-raw-lean.sha256").read_text().splitlines() if l.strip()]
assert len(raw_lines) == 16
raw_map = dict(l.split(maxsplit=1)[::-1] for l in raw_lines)
raw8_map = dict(l.split(maxsplit=1)[::-1] for l in (p8 / "pin24-raw-lean.sha256").read_text().splitlines() if l.strip())
for k in raw_map:
    if k.startswith("pool/") or k.endswith("_Template.lean"):
        assert raw_map[k] == raw8_map[k], f"{k} changed unexpectedly vs PIN-8"

# Run logs: zero non-zero exits, zero swaps
for name in ("runs.tsv", "emission.tsv", "lean-pin9-runs.tsv"):
    rows = list(csv.DictReader((r9 / name).open(), delimiter="\t"))
    assert len(rows) > 0
    for row in rows:
        assert int(row["exit"]) == 0, f"{name}: non-zero exit in {row}"
        assert int(row["swaps"]) == 0, f"{name}: swaps > 0 in {row}"

# Focused Lean axiom audit: zero sorryAx/ofReduceBool/trustCompiler, subset of 86-name baseline
allowed = {
    "Classical.choice", "Quot.sound", "propext",
    "alloc.collections.TryReserveError", "alloc.vec.Vec.try_reserve_exact",
    "aspis_prover.host_hashv", "solana_hash.Hash", "solana_hash.Hash.to_bytes",
    "solana_sha256_hasher.hashv", "speed_kernels.sha256_fast.sha256",
}
ax_rows = list(csv.DictReader((r9 / "lean-pin9-axioms.tsv").open(), delimiter="\t"))
assert len(ax_rows) >= 240
seen_thms = set()
for row in ax_rows:
    seen_thms.add(row["theorem"])
    axs = {a.strip() for a in row["axioms"].split(",") if a.strip()}
    assert axs.issubset(allowed), f"unexpected axiom in {row}: {axs - allowed}"
for must in (
    "V2.NKRefine.Pin9VerifierArith.eq_pin9_red_u64",
    "V2.NKRefine.Pin9VerifierArith.red1_eq_of_lt",
    "V2.NKRefine.Verifier.verifier_pin8_accepts_implies_acceptsNK",
    "V2.NKRefine.Verifier.verifier_pin8_extracts_nk",
    "V2.NKWallet.Arith.Pin9ProverArith.eq_pin9_red_u64",
    "V2.NKWallet.Arith.ProverCopy.terminal_f5w24_nk_refines",
    "V2.ProverRefine3.NK.f_mul",
):
    assert must in seen_thms, f"missing headline axiom check: {must}"
PY

# 4. Optional artefact comparisons (--elf-dir, --emission-dir, --wasm-dir)
if [[ -n "$ELF_DIR" ]]; then
    python3 -B - "$P9/receipts/pin9-elf.tsv" "$ELF_DIR" <<'PY' && ok "ELF directory matches pin9-elf.tsv (5 binaries)" || fail "ELF directory mismatch"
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
    python3 -B - "$P9/pin9-raw-lean.sha256" "$EMIT_DIR" <<'PY' && ok "emission directory matches pin9-raw-lean.sha256 (verifier, prover, client)" || fail "emission directory mismatch"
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
    WASM_TSV="$P9/receipts/wasm-prod.tsv"
    if [[ "$WANT_SRI" == "$SRI_R17" && -f "$V/r17/evidence/wasm-prod-r17.tsv" ]]; then
        WASM_TSV="$V/r17/evidence/wasm-prod-r17.tsv"
    fi
    python3 -B - "$WASM_TSV" "$WASM_DIR" <<'PY' && ok "WASM directory matches $(basename "$WASM_TSV")" || fail "WASM directory mismatch"
import hashlib, sys
from pathlib import Path
name, nbytes, want, _sri = Path(sys.argv[1]).read_text().strip().split("\t")
target = Path(sys.argv[2]) / name
assert target.is_file() and target.stat().st_size == int(nbytes)
assert hashlib.sha256(target.read_bytes()).hexdigest() == want
PY
fi

echo "pin_check9: $pass passed, $failn failed"
[[ $failn -eq 0 ]]
