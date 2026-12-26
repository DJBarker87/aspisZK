#!/usr/bin/env bash
# Direct-source integrity checker for client-only pin Aspis V2-PIN-5R9 (no overlay step).
# Extends V2-PIN-5R8 by routing the remaining non-worker wasm init calls in page.js and
# provider-test.js through getWasmModule() so both workers and the page enforce W3C
# Subresource Integrity, updating the Rel2RelBrowserV4 docstring (recompiled, byte-identical
# axioms.txt), and re-verifying Node, CLI, 1/8-thread Chromium LiteSVM, and parity suites
# against all four pinned V2-PIN-5 on-chain ELFs (72256713 / 48502802 / c0327271 / aea11f3e).
set -euo pipefail
unset PYTHONOPTIMIZE

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
WORKTREE=""
while [[ $# -gt 0 ]]; do
    case "$1" in
        --worktree) WORKTREE="$2"; shift 2 ;;
        -h|--help)
            echo "Usage: pin_check15.sh [WORKTREE | --worktree DIR]"
            exit 0
            ;;
        -*) echo "Unknown option: $1" >&2; exit 2 ;;
        *) WORKTREE="${WORKTREE:-$1}"; shift ;;
    esac
done
if [[ -z "$WORKTREE" ]]; then
    WORKTREE=$(git -C "$SCRIPT_DIR" rev-parse --show-toplevel)
fi
WORKTREE=$(cd "$WORKTREE" && pwd)

V2="$WORKTREE/docs/v2-128"
PIN5="$V2/pin5"
PIN7="$V2/pin7"
PIN14="$V2/pin14"
PIN15="$V2/pin15"
WRAP2="$V2/wrap2"
WRAP3="$V2/wrap3"
WRAP4="$V2/wrap4"

if command -v sha256sum >/dev/null 2>&1; then
    SHA_CMD=(sha256sum)
else
    SHA_CMD=(shasum -a 256)
fi

PASS_COUNT=0
FAIL_COUNT=0
ok()   { PASS_COUNT=$((PASS_COUNT + 1)); printf 'PASS  %s\n' "$1"; }
fail() { FAIL_COUNT=$((FAIL_COUNT + 1)); printf 'FAIL  %s\n' "$1" >&2; }

echo "=== V2-PIN-5R9 direct verification ==="
echo "Worktree: $WORKTREE"

# 1. Historical V2-PIN-5 gate intact
if bash "$V2/pin_check5.sh" "$WORKTREE" >/dev/null 2>&1; then
    ok "historical V2-PIN-5 gate (pin_check5.sh)"
else
    fail "historical V2-PIN-5 gate (pin_check5.sh) failed"
fi

# 2. Workspace layout, H1-H5 integration, and serde_json = "=1.0.150" lockfile restoration
if python3 -B - "$WORKTREE" <<'PY'
import sys, tomllib
from pathlib import Path
root = Path(sys.argv[1])
for d in (
    "crates/aspis-core", "crates/aspis-statement", "crates/aspis-r1-cost-probe",
    "crates/aspis-pq-notes", "crates/aspis-wallet", "programs/aspis-pool",
    "programs/r1-cost-probe", "v2-browser-wallet", "v2-wallet-service",
    "docs/v2-128/hardening", "docs/v2-128/indexer",
):
    assert (root / d).is_dir(), f"missing directory {d}"
doc = tomllib.loads((root / "Cargo.toml").read_text())
members = set(doc["workspace"]["members"])
excludes = set(doc["workspace"]["exclude"])
for req in ("crates/aspis-pq-notes", "crates/aspis-wallet", "v2-browser-wallet", "v2-wallet-service"):
    assert req in members and req not in excludes, f"bad member state: {req}"
assert "patch" not in doc, "root Cargo.toml must not contain [patch.crates-io]"
for child in ("crates/aspis-pq-notes/Cargo.toml", "crates/aspis-wallet/Cargo.toml",
              "v2-browser-wallet/Cargo.toml", "v2-wallet-service/Cargo.toml"):
    cdoc = tomllib.loads((root / child).read_text())
    assert "workspace" not in cdoc and "patch" not in cdoc, f"bad child manifest: {child}"
wallet_toml = tomllib.loads((root / "crates/aspis-wallet/Cargo.toml").read_text())
assert wallet_toml["dependencies"]["serde_json"] == "=1.0.150"
lock_pkgs = tomllib.loads((root / "Cargo.lock").read_text())["package"]
sj = [p["version"] for p in lock_pkgs if p["name"] == "serde_json"]
assert sj == ["1.0.150"], f"Cargo.lock serde_json versions: {sj}"
PY
then
    ok "workspace layout, H1-H5 integration, and serde_json = \"=1.0.150\" lockfile restoration"
else
    fail "workspace layout, H1-H5 integration, or serde_json pin check failed"
fi

# 3. Unchanged 44/47 files of pin14/folded-client.sha256
if python3 -B - "$WORKTREE" "$PIN14/folded-client.sha256" <<'PY'
import hashlib, sys
from pathlib import Path
root, pf14 = (Path(a) for a in sys.argv[1:3])
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
r9_changed = {
    "v2-browser-wallet/test/wasm-sri-v2.test.mjs",
    "v2-browser-wallet/web/page.js",
    "v2-browser-wallet/web/provider-test.js",
}
p14_ok = 0
for line in pf14.read_text().splitlines():
    if not line.strip():
        continue
    exp, rel = line.split()
    if rel in r9_changed:
        continue
    got = sha(root / rel)
    assert got == exp, f"pin14 folded {rel}: {got} != {exp}"
    p14_ok += 1
assert p14_ok == 44, f"expected 44 unchanged pin14/folded-client.sha256 files, got {p14_ok}"
PY
then
    ok "unchanged pin14 client sources match (44/47 pin14/folded-client)"
else
    fail "unchanged pin14 client source check failed"
fi

# 4. Direct source match against pin15/folded-client.sha256 (47 files)
if (cd "$WORKTREE" && "${SHA_CMD[@]}" -c "$PIN15/folded-client.sha256" >/dev/null 2>&1); then
    n_folded=$(wc -l < "$PIN15/folded-client.sha256" | tr -d ' ')
    ok "folded client sources match pin15/folded-client.sha256 directly ($n_folded files)"
else
    fail "folded client sources mismatch pin15/folded-client.sha256"
    (cd "$WORKTREE" && "${SHA_CMD[@]}" -c "$PIN15/folded-client.sha256" 2>&1 | grep -v ': OK$' >&2 || true)
fi

# 5. Unchanged non-client pin7 files (122 of 167) and 7 unchanged Aeneas prover inputs
if python3 -B - "$WORKTREE" "$PIN7/pin7-sources.sha256" "$PIN15/folded-client.sha256" "$PIN5/pin5-prover-sources.sha256" <<'PY'
import hashlib, sys
from pathlib import Path
root, p7, pf, pp = (Path(a) for a in sys.argv[1:5])
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
changed_or_client = {l.split()[1] for l in pf.read_text().splitlines() if l.strip()}
changed_shared = {
    "crates/aspis-statement/src/poseidon24.rs",
    "crates/aspis-statement/src/pool_v1/f5w24_trace.rs",
}
changed_lockfile_restore = {
    "Cargo.lock",
    "crates/aspis-wallet/Cargo.toml",
}
changed_or_client |= changed_shared | changed_lockfile_restore
unchanged = 0
for line in p7.read_text().splitlines():
    if not line.strip():
        continue
    exp, rel = line.split()
    if rel in changed_or_client:
        continue
    got = sha(root / rel)
    assert got == exp, f"{rel}: {got} != {exp}"
    unchanged += 1
assert unchanged == 122, f"expected 122 unchanged non-client pin7 files, got {unchanged}"
unchanged_prover = 0
for line in pp.read_text().splitlines():
    if not line.strip():
        continue
    exp, rel = line.split()
    if rel in changed_shared:
        continue
    got = sha(root / rel)
    assert got == exp, f"prover source {rel}: {got} != {exp}"
    unchanged_prover += 1
assert unchanged_prover == 7, f"expected 7 unchanged prover inputs, got {unchanged_prover}"
PY
then
    ok "122 unchanged non-client pin7 files (plus Cargo.lock/aspis-wallet serde_json 1.0.150) and 7 unchanged Aeneas prover inputs match"
else
    fail "unchanged pin7 or Aeneas prover source check failed"
fi

# 6. W3C Subresource Integrity across all worker and non-worker scripts
if python3 -B - "$WORKTREE" <<'PY'
import base64, re, sys
from pathlib import Path
root = Path(sys.argv[1])
fw = (root / "v2-browser-wallet/web/flow-worker.js").read_text()
m = re.search(r"export const WASM_INTEGRITY='(sha256-[A-Za-z0-9+/=]+)';", fw)
assert m, "missing WASM_INTEGRITY export in flow-worker.js"
sri_val = m.group(1)
assert "integrity:WASM_INTEGRITY" in fw, "flow-worker.js fetch missing integrity:WASM_INTEGRITY"
assert "await init()" not in fw, "flow-worker.js has bare init()"
for js, expected_count in (
    ("v2-browser-wallet/web/worker.js", 1),
    ("v2-browser-wallet/web/guards-worker.js", 1),
    ("v2-browser-wallet/web/page.js", 3),
    ("v2-browser-wallet/web/provider-test.js", 1),
):
    src = (root / js).read_text()
    assert "await init()" not in src, f"{js} has bare init() bypassing SRI"
    got_count = src.count("await init({module_or_path:await getWasmModule()});")
    assert got_count == expected_count, f"{js}: expected {expected_count} getWasmModule() init calls, got {got_count}"
assert (root / "v2-browser-wallet/test/wasm-sri-v2.test.mjs").is_file()

arts15 = {
    l.split()[0]: (l.split()[1], l.split()[2])
    for l in (root / "docs/v2-128/pin15/artifacts.tsv").read_text().splitlines()[1:]
}
wasm_hex = arts15["v2_browser_wallet_bg.wasm"][1]
expected_sri = "sha256-" + base64.b64encode(bytes.fromhex(wasm_hex)).decode("ascii")
assert sri_val == expected_sri, f"WASM_INTEGRITY {sri_val} != {expected_sri}"
PY
then
    ok "W3C SRI enforced on all worker and page wasm init calls (flow-worker, worker, guards-worker, page x3, provider-test)"
else
    fail "W3C SRI source check failed"
fi

# 7. Historical pin8/9/10/11, wrap2, and wrap3 manifests remain intact
if (cd "$V2" && "${SHA_CMD[@]}" -c pin8/inputs.sha256 >/dev/null 2>&1 && \
    "${SHA_CMD[@]}" -c pin9/inputs.sha256 >/dev/null 2>&1 && \
    cmp -s pin10/folded-client.sha256 pin9/client.sha256 && \
    cmp -s xclient/raw.sha256 pin11/raw.sha256 && \
    cmp -s xclient/boundaries.txt pin11/boundaries.txt) && \
   (cd "$WRAP2" && "${SHA_CMD[@]}" -c receipts/raw.sha256 >/dev/null 2>&1) && \
   LC_ALL=C sort -c -k2 "$WRAP2/receipts/raw.sha256" && \
   (cd "$WRAP3" && "${SHA_CMD[@]}" -c receipts/raw.sha256 >/dev/null 2>&1) && \
   LC_ALL=C sort -c -k2 "$WRAP3/receipts/raw.sha256"; then
    ok "historical pin8/9/10/11, wrap2, and wrap3 receipts intact"
else
    fail "historical pin8/9/10/11, wrap2, or wrap3 receipt check failed"
fi

# 8. Bench delta reproduces pin15/bench.sha256 on a disposable copy
if python3 -B - "$WORKTREE" <<'PY'
import shutil, subprocess, sys, tempfile
from pathlib import Path
root = Path(sys.argv[1])
with tempfile.TemporaryDirectory() as tmp:
    copy = Path(tmp)
    for line in (root / "docs/v2-128/pin15/folded-client.sha256").read_text().splitlines():
        _, rel = line.split()
        dst = copy / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / rel, dst)
    subprocess.run(
        [sys.executable, "-B", str(root / "docs/v2-128/pin15/bench_delta.py"), str(copy)],
        check=True,
        stdout=subprocess.DEVNULL,
    )
PY
then
    ok "pin15/bench_delta.py reproduces pin15/bench.sha256 (47 files)"
else
    fail "pin15/bench_delta.py failed to reproduce pin15/bench.sha256"
fi

# 9. Pinned V2-PIN-5 Lean hashes and AspisV2Wrap4 receipts (updated Rel2RelBrowserV4 docstring, byte-identical axioms.txt)
if cmp -s "$PIN5/pin5-lean.sha256" "$PIN7/pin7-lean.sha256" && \
   (cd "$WRAP4" && "${SHA_CMD[@]}" -c receipts/raw.sha256 >/dev/null 2>&1) && \
   LC_ALL=C sort -c -k2 "$WRAP4/receipts/raw.sha256" && \
   python3 -B - "$WRAP4" <<'PY'
import hashlib, sys
from pathlib import Path
w = Path(sys.argv[1])
runs = (w / "receipts/runs.tsv").read_text().splitlines()
assert runs[0] == "target\texit\twall_s\tpeak_rss_kib\tswaps\tsha256"
targets = []
for row in runs[1:]:
    t, code, wall, rss, swaps, sha = row.split("\t")
    assert code == "0" and swaps == "0", f"bad wrap4 Lean row: {row}"
    targets.append(t)
    if t.startswith("AspisV2Wrap4/") and t.endswith("External"):
        src = w / f"{t}.lean"
    elif t.startswith("AspisV2Wrap4/"):
        src = w / f"raw/{t}.lean"
    else:
        src = w / f"{t}.lean"
    assert hashlib.sha256(src.read_bytes()).hexdigest() == sha, f"Lean source hash mismatch for {t}"
assert len(targets) == 10
ax = (w / "receipts/axioms.txt").read_text()
assert "sorryAx" not in ax
assert sum(1 for l in ax.splitlines() if "depends on axioms:" in l) == 87
for forbidden in ("AspisV2Wrap.", "AspisV2Wrap2.", "AspisV2Wrap3.", "AspisV2Wrap4."):
    assert forbidden not in ax
PY
then
    ok "V2-PIN-5 Lean hashes, AspisV2Wrap4 receipts (10 targets, 0 swaps, Rel2RelBrowserV4 ece8a307), and axiom audit (87 theorems)"
else
    fail "V2-PIN-5 or AspisV2Wrap4 Lean receipt / axiom audit failed"
fi

# 10. pin15 artefacts (all 4 V2-PIN-5 ELFs + wasm/JS), parity, signed LiteSVM suites, and runs.tsv
if python3 -B - "$WORKTREE" <<'PY'
import json, sys
from pathlib import Path
root = Path(sys.argv[1])
pin14 = root / "docs/v2-128/pin14"
pin15 = root / "docs/v2-128/pin15"
pin5_elf = {
    l.split()[0]: (l.split()[1], l.split()[2])
    for l in (root / "docs/v2-128/pin7/pin7-elf.tsv").read_text().splitlines()[1:]
}
pin5_aux_elf = {
    "aspis_registry.so": ("182736", "c032727193ee26424699825bb58fed11d8effa20329a7e8d4ceda112c5f9d9a3"),
    "aspis_upload.so": ("22152", "aea11f3ed74f50e4047b650ae880266ccd316df31057a4edcbb67a9e8b23f08c"),
}
arts14 = {
    l.split()[0]: (l.split()[1], l.split()[2])
    for l in (pin14 / "artifacts.tsv").read_text().splitlines()[1:]
}
arts15 = {
    l.split()[0]: (l.split()[1], l.split()[2])
    for l in (pin15 / "artifacts.tsv").read_text().splitlines()[1:]
}
for name in ("aspis_r1_cost_probe_program.so", "aspis_pool.so"):
    assert arts15[name] == pin5_elf[name], f"{name}: {arts15[name]} != {pin5_elf[name]}"
for name, exp in pin5_aux_elf.items():
    assert arts15[name] == exp, f"{name}: {arts15.get(name)} != {exp}"
assert arts15["v2_browser_wallet_bg.wasm"] == arts14["v2_browser_wallet_bg.wasm"]
assert arts15["v2_browser_wallet.js"] == arts14["v2_browser_wallet.js"]
assert arts15["bench_browser_wallet_bg.wasm"] == arts14["bench_browser_wallet_bg.wasm"]

p = json.loads((pin15 / "parity.json").read_text())
r8_p = json.loads((pin14 / "parity.json").read_text())
assert p["proof_bytes"] == 65372 and set(p["chromium_ms"]) == {"1", "2", "4", "8"}
assert p["sha256"] == r8_p["sha256"], "parity proof SHA-256 diverged from R8"

for name in ("cli.json", "single.json", "parallel.json"):
    d = json.loads((pin15 / name).read_text())
    assert d["status"] == "PASS", f"{name} did not PASS"
    assert d["pool_elf_sha256"] == pin5_elf["aspis_pool.so"][1]
    assert d["verifier_elf_sha256"] == pin5_elf["aspis_r1_cost_probe_program.so"][1]
    assert d["registry_elf_sha256"] == pin5_aux_elf["aspis_registry.so"][1]
    assert d["upload_elf_sha256"] == pin5_aux_elf["aspis_upload.so"][1]
    if name == "cli.json":
        peak = max(
            d["sol"]["transfer_fee37_cu"], d["sol"]["withdraw_fee37_cu"],
            d["spl"]["transfer_fee37_cu"], d["spl"]["withdraw_fee37_cu"],
        )
        assert peak <= 1299999
        assert all(d["negative_checks"].values())
    else:
        ops = d["sol"]["operations"] + d["spl"]["operations"]
        peak = max(o["verify_cu"] for o in ops if "verify_cu" in o)
        assert peak <= 1299999
        assert d["audits"]["receipt_secret_leaks"] == 0
        assert d["audits"]["user_pubkey_leaks"] == 0
        assert d["audits"]["receipts_audited"] == 40
        assert d["audits"]["relayer_txs_audited"] == 176

rows = (pin15 / "runs.tsv").read_text().splitlines()[1:]
assert len(rows) == 12, f"expected 12 rows in runs.tsv, got {len(rows)}"
for line in rows:
    cols = line.split("\t")
    assert len(cols) == 5 and cols[1] == "0" and cols[4] == "0", f"bad row in runs.tsv: {line}"
PY
then
    ok "pin15 artefacts (4 ELFs 72256713/48502802/c0327271/aea11f3e, wasm 939c083d, JS 2717c071), parity (0c0b9676...), suites (CU <= 1,299,999, 0 leaks), and runs.tsv (12 rows, exit 0, 0 swaps)"
else
    fail "pin15 artefacts, parity, suite, or runs verification failed"
fi

# 11. AUDITFIX F11: the translated client closure (the 44 functions of xclient/functions.tsv and every
#     declaration of xclient/raw/AspisV2Client) was emitted from the sources of the four crates
#     aspis-core, aspis-statement, aspis-prover, aspis-r1-cost-probe and the root Cargo.toml; those 419
#     files are byte-identical in client R9 (xclient/closure-sources.sha256). Cargo.lock and
#     v2-browser-wallet are not part of the emitted build (see closure_check.py).
if python3 -B "$V2/xclient/closure_check.py" "$WORKTREE" >/dev/null; then
    n_closure=$(wc -l < "$V2/xclient/closure-sources.sha256" | tr -d ' ')
    ok "emitted AspisV2Client closure sources are byte-identical in R9 ($n_closure files of aspis-core, aspis-statement, aspis-prover, aspis-r1-cost-probe, Cargo.toml)"
else
    fail "emitted AspisV2Client closure sources differ from client R9 (xclient/closure_check.py)"
fi

echo "=== Summary: $PASS_COUNT passed, $FAIL_COUNT failed ==="
[[ "$FAIL_COUNT" -eq 0 ]]
