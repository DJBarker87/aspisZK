#!/usr/bin/env bash
# Direct-source integrity checker for client-only pin candidate Aspis V2-PIN-5R11 (withdrawal-destination
# reads through the relayer, docs/v2-128/RELAYDEST.md). It extends V2-PIN-5R10 (pin_check16.sh): the
# relayer gains POST /account-facts, both wallets read the destination through it, and the browser
# wasm, both CLI binaries and the demo/e2e harness change. No on-chain program, verifier, AIR or
# proof-format input changes, so the Lean receipts and the four pinned ELFs are checked for being
# untouched rather than rebuilt. Evidence files in pin17/ come from the suites listed in
# pin17/runs.tsv (peak RSS there is the Python driver; every suite ran in a cgroup scope with swap off).
set -euo pipefail
unset PYTHONOPTIMIZE

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
WORKTREE=""
while [[ $# -gt 0 ]]; do
    case "$1" in
        --worktree) WORKTREE="$2"; shift 2 ;;
        -h|--help)
            echo "Usage: pin_check17.sh [WORKTREE | --worktree DIR]"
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
PIN16="$V2/pin16"
PIN17="$V2/pin17"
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

echo "=== V2-PIN-5R11 candidate verification ==="
echo "Worktree: $WORKTREE"

# 1. Historical V2-PIN-5 gate intact
if bash "$V2/pin_check5.sh" "$WORKTREE" >/dev/null 2>&1; then
    ok "historical V2-PIN-5 gate (pin_check5.sh)"
else
    fail "historical V2-PIN-5 gate (pin_check5.sh) failed"
fi

# 2. Workspace layout, dependency pins of the new crates, lockfile
if python3 -B - "$WORKTREE" <<'PY'
import sys, tomllib
from pathlib import Path
root = Path(sys.argv[1])
doc = tomllib.loads((root / "Cargo.toml").read_text())
members = set(doc["workspace"]["members"])
for req in ("crates/aspis-pq-notes", "crates/aspis-wallet", "v2-browser-wallet", "v2-wallet-service"):
    assert req in members, f"missing member {req}"
assert "patch" not in doc, "root Cargo.toml must not contain [patch.crates-io]"
w = tomllib.loads((root / "v2-browser-wallet/Cargo.toml").read_text())["dependencies"]
assert w["argon2"]["version"] == "=0.5.3" and w["argon2"]["default-features"] is False, w["argon2"]
assert w["unicode-normalization"]["version"] == "=0.1.24", w["unicode-normalization"]
for lock in ("Cargo.lock", "docs/v2-128/cli-wallet/Cargo.lock"):
    pk = tomllib.loads((root / lock).read_text())["package"]
    by = {}
    for p in pk:
        by.setdefault(p["name"], []).append(p["version"])
    assert by["argon2"] == ["0.5.3"], (lock, by["argon2"])
    assert by["unicode-normalization"] == ["0.1.24"], (lock, by["unicode-normalization"])
    assert by["blake2"] == ["0.10.6"] and by["password-hash"] == ["0.5.0"], lock
root_lock = tomllib.loads((root / "Cargo.lock").read_text())["package"]
assert [p["version"] for p in root_lock if p["name"] == "serde_json"] == ["1.0.150"]
PY
then
    ok "workspace layout, argon2 =0.5.3 / unicode-normalization =0.1.24 pins, both lockfiles carry exactly the added packages"
else
    fail "workspace layout or R11 dependency pins failed"
fi

# 3. pin16 folded client: exactly the 11 known files changed, the other 55 are byte-identical
if python3 -B - "$WORKTREE" "$PIN16/folded-client.sha256" "$PIN17/folded-client.sha256" <<'PY'
import hashlib, sys
from pathlib import Path
root, pf16, pf17 = (Path(a) for a in sys.argv[1:4])
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
changed = {
    "docs/v2-128/cli-wallet/src/main.rs", "docs/v2-128/cli-wallet/test_cli_wallet_matrix.py",
    "v2-browser-wallet/demo_server_v2.py", "v2-browser-wallet/src/bin/wallet_v2.rs",
    "v2-browser-wallet/src/local_payment_v2.rs", "v2-browser-wallet/src/rpc_bridge.rs",
    "v2-browser-wallet/v2_wallet_e2e.py", "v2-browser-wallet/web/flow-worker.js",
    "v2-browser-wallet/web/index.html", "v2-browser-wallet/web/page.js", "v2-browser-wallet/web/rpc_bridge.js",
}
added = {"v2-browser-wallet/web/dest-facts.js", "v2-browser-wallet/test/dest-facts-v2.test.mjs"}
rows16 = [l.split() for l in pf16.read_text().splitlines() if l.strip()]
rows17 = {l.split()[1]: l.split()[0] for l in pf17.read_text().splitlines() if l.strip()}
same = 0
for exp, rel in rows16:
    got = sha(root / rel)
    if rel in changed:
        assert got != exp, f"{rel} expected to differ from pin16"
        assert rows17[rel] == got
    else:
        assert got == exp, f"pin16 file changed unexpectedly: {rel}"
        same += 1
assert same == len(rows16) - len(changed) == 55 and len(changed) == 11
assert set(rows17) == {r for _, r in rows16} | added
for rel in added:
    assert rows17[rel] == sha(root / rel)
# The note, address, flow and prover sources, and the three Aeneas-translated crate sources, are among the unchanged files.
cand = {l.split()[1]: l.split()[0] for l in (root / "docs/v2-128/xclient/candidate.sha256").read_text().splitlines() if l.strip()}
for rel in ("crates/aspis-statement/src/poseidon24.rs", "crates/aspis-statement/src/pool_v1/f5w24_trace.rs",
            "crates/aspis-r1-cost-probe/src/f5w24_prover.rs"):
    assert sha(root / rel) == cand[rel], f"translated source changed: {rel}"
for rel in ("v2-browser-wallet/src/note_format_v2.rs", "v2-browser-wallet/src/browser_flow_v2.rs",
            "v2-browser-wallet/src/received_v2.rs", "v2-browser-wallet/src/pq_address_v2.rs"):
    assert rel not in changed, rel
PY
then
    ok "55 of 66 pin16 client files unchanged (11 changed as listed, 2 added); the three Aeneas-translated crate sources byte-identical"
else
    fail "pin16 client-file comparison failed"
fi

# 4. Direct source match against pin16/folded-client.sha256
if (cd "$WORKTREE" && "${SHA_CMD[@]}" -c "$PIN17/folded-client.sha256" >/dev/null 2>&1); then
    n_folded=$(wc -l < "$PIN17/folded-client.sha256" | tr -d ' ')
    ok "client sources match pin17/folded-client.sha256 directly ($n_folded files)"
else
    fail "client sources mismatch pin17/folded-client.sha256"
    (cd "$WORKTREE" && "${SHA_CMD[@]}" -c "$PIN17/folded-client.sha256" 2>&1 | grep -v ': OK$' >&2 || true)
fi

# 5. Non-client pin7 files and Aeneas prover inputs untouched; the two changed relayer sources match pin17/service.sha256
if python3 -B - "$WORKTREE" "$PIN7/pin7-sources.sha256" "$PIN15/folded-client.sha256" "$PIN16/folded-client.sha256" "$PIN5/pin5-prover-sources.sha256" "$PIN17/service.sha256" <<'PY'
import hashlib, sys
from pathlib import Path
root, p7, pf15, pf16, pp, psvc = (Path(a) for a in sys.argv[1:7])
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
svc = {l.split()[1]: l.split()[0] for l in psvc.read_text().splitlines() if l.strip()}
assert set(svc) == {"v2-wallet-service/src/lib.rs", "v2-wallet-service/src/bin/relayer_v2.rs"}
pin7_rows = {l.split()[1]: l.split()[0] for l in p7.read_text().splitlines() if l.strip()}
for rel, h in svc.items():
    assert pin7_rows[rel] != h, f"{rel} expected to differ from pin7"
    assert sha(root / rel) == h, f"{rel} does not match pin17/service.sha256"
skip = {l.split()[1] for f in (pf15, pf16) for l in f.read_text().splitlines() if l.strip()} | set(svc)
skip |= {"crates/aspis-statement/src/poseidon24.rs", "crates/aspis-statement/src/pool_v1/f5w24_trace.rs", "Cargo.lock", "crates/aspis-wallet/Cargo.toml"}
n = 0
for line in p7.read_text().splitlines():
    if not line.strip():
        continue
    exp, rel = line.split()
    if rel in skip:
        continue
    assert sha(root / rel) == exp, f"{rel} changed"
    n += 1
assert n == 120, n
shared = {"crates/aspis-statement/src/poseidon24.rs", "crates/aspis-statement/src/pool_v1/f5w24_trace.rs"}
m = 0
for line in pp.read_text().splitlines():
    if not line.strip():
        continue
    exp, rel = line.split()
    if rel in shared:
        continue
    assert sha(root / rel) == exp, f"prover source {rel} changed"
    m += 1
assert m == 7, m
PY
then
    ok "120 non-client pin7 files and 7 Aeneas prover inputs unchanged; relayer lib.rs and relayer_v2.rs match pin17/service.sha256"
else
    fail "non-client pin7 or Aeneas prover source check failed"
fi

# 6. Subresource integrity: the pinned constant equals the recorded wasm hash; every init goes through getWasmModule()
if python3 -B - "$WORKTREE" <<'PY'
import base64, re, sys
from pathlib import Path
root = Path(sys.argv[1])
web = root / "v2-browser-wallet/web"
fw = (web / "flow-worker.js").read_text()
m = re.search(r"export const WASM_INTEGRITY='(sha256-[A-Za-z0-9+/=]+)';", fw)
assert m and "integrity:WASM_INTEGRITY" in fw and "await init()" not in fw
arts = {l.split("\t")[0]: l.split("\t")[1:] for l in (root / "docs/v2-128/pin17/artifacts.tsv").read_text().splitlines()[1:]}
expected = "sha256-" + base64.b64encode(bytes.fromhex(arts["v2_browser_wallet_bg.wasm"][1])).decode()
assert m.group(1) == expected, (m.group(1), expected)
call = "await init({module_or_path:await getWasmModule()});"
for js, n in (("worker.js", 1), ("guards-worker.js", 1), ("page.js", 3), ("provider-test.js", 1), ("flow-worker.js", 1), ("modes.js", 5), ("keys-worker.js", 1)):
    src = (web / js).read_text()
    assert "await init()" not in src and src.count(call) == n, (js, src.count(call))
assert (root / "v2-browser-wallet/test/wasm-sri-v2.test.mjs").is_file()
PY
then
    ok "WASM_INTEGRITY equals base64(sha256) of the recorded wasm; all wasm init calls enforce it (page x3, workers, modes x5, keys-worker)"
else
    fail "W3C SRI source check failed"
fi

# 7. Historical pin8/9/10/11, wrap2/3/4 receipts and Lean hashes intact
if (cd "$V2" && "${SHA_CMD[@]}" -c pin8/inputs.sha256 >/dev/null 2>&1 && \
    "${SHA_CMD[@]}" -c pin9/inputs.sha256 >/dev/null 2>&1 && \
    cmp -s pin10/folded-client.sha256 pin9/client.sha256 && \
    cmp -s xclient/raw.sha256 pin11/raw.sha256 && \
    cmp -s xclient/boundaries.txt pin11/boundaries.txt) && \
   (cd "$WRAP2" && "${SHA_CMD[@]}" -c receipts/raw.sha256 >/dev/null 2>&1) && \
   (cd "$WRAP3" && "${SHA_CMD[@]}" -c receipts/raw.sha256 >/dev/null 2>&1) && \
   (cd "$WRAP4" && "${SHA_CMD[@]}" -c receipts/raw.sha256 >/dev/null 2>&1) && \
   cmp -s "$PIN5/pin5-lean.sha256" "$PIN7/pin7-lean.sha256"; then
    ok "historical pin8/9/10/11, wrap2/3/4 receipts and the pinned Lean hashes intact"
else
    fail "historical receipt or Lean hash check failed"
fi

# 8. Artefacts, evidence suites, vectors, timings
if python3 -B - "$WORKTREE" <<'PY'
import hashlib, json, sys
from pathlib import Path
root = Path(sys.argv[1])
p16 = root / "docs/v2-128/pin17"
p15 = root / "docs/v2-128/pin16"
tsv = lambda p: {l.split("\t")[0]: (l.split("\t")[1], l.split("\t")[2]) for l in p.read_text().splitlines()[1:]}
a15, a16 = tsv(p15 / "artifacts.tsv"), tsv(p16 / "artifacts.tsv")
for name in ("aspis_r1_cost_probe_program.so", "aspis_pool.so", "aspis_registry.so", "aspis_upload.so"):
    assert a16[name] == a15[name], name
for name in ("v2_browser_wallet_bg.wasm", "v2_browser_wallet.js", "cli_wallet_v2", "cli_wallet_v2-test-crash-hooks", "wallet_v2"):
    assert name in a16 and len(a16[name][1]) == 64
assert a16["v2_browser_wallet_bg.wasm"] != a15["v2_browser_wallet_bg.wasm"]
elf = {"pool_elf_sha256": a16["aspis_pool.so"][1], "verifier_elf_sha256": a16["aspis_r1_cost_probe_program.so"][1],
       "registry_elf_sha256": a16["aspis_registry.so"][1], "upload_elf_sha256": a16["aspis_upload.so"][1]}
CAP = 1299999
for name in ("e2e-signature", "e2e-phrase", "e2e-password", "e2e-migrate"):
    d = json.loads((p16 / f"{name}.json").read_text())
    assert d["status"] == "PASS", name
    for k, v in elf.items():
        assert d[k] == v, (name, k)
    if name != "e2e-migrate":
        ops = d["sol"]["operations"] + d["spl"]["operations"]
        assert max(o["verify_cu"] for o in ops if "verify_cu" in o) <= CAP
        assert all(o["proof_bytes"] == 65372 for o in ops if "proof_bytes" in o)
        assert d["audits"]["receipt_secret_leaks"] == 0 and d["audits"]["user_pubkey_leaks"] == 0
        x = d["audits"]["destination_rpc_exposure"]
        assert x["withdrawals"] == 5 and x["requests_naming_a_destination"] == 0 and x["rpc_requests_traced"] > 0, x
        assert d["audits"]["relayer_txs_audited"] == 176 and d["audits"]["receipts_audited"] in (18, 19, 20)
        assert d["audits"]["fresh_device_rescan"]["main_unspent_notes"] == [800, 763, 650, 563]
        if name in ("e2e-phrase", "e2e-password"):
            w = d["audits"]["watch_only"]
            assert w["spend_refused"] and w["contains_all_unspent_main_notes"]
            assert d["audits"]["full_viewing_key"]["balance_equals_spending_wallet"]
            assert not d["audits"]["full_viewing_key"]["payees_visible"]
            o = d["audits"]["outgoing_recovery_and_disclosure"]
            assert o["restored_history_matches"] and o["tamper_rejected"] and o["disclosure_value"] == 400
    else:
        m = d["audits"]["migrate_signature_to_phrase"]
        assert m["payments"] == 2 and m["new_balance"] == "1.926 SOL" and m["old_balance"] == "0.000 SOL"
k = json.loads((p16 / "cli-keys.json").read_text())
assert k["status"] == "PASS" and k["max_verify_cu"] <= CAP and all(bool(v) for v in k["checks"].values())
c = json.loads((p16 / "cli-matrix.json").read_text())
assert c["status"] == "PASS" and c["max_verify_cu"] <= CAP
for tag in ("sol", "spl"):
    q = c["destination_privacy"][tag]
    assert q["relayer_read_requests_naming_destination"] == 0 and q["relayer_read_rpc_requests_traced"] > 0, q
    assert q["stub_relayer_without_facts_refused_without_flag"] and q["opt_in_read_reached_rpc"], q
for key, v in elf.items():
    assert c[key] == v
t = json.loads((p16 / "argon2-timing-final.json").read_text())["rows"]
row = [r for r in t if r["m_kib"] == 65536 and r["t"] == 20 and r["p"] == 1][0]
assert 700 <= row["min_ms"] <= 1200, row
vec = json.loads((root / "v2-browser-wallet/test/keys-vectors.json").read_text())
assert vec["wordlist_sha256"] == "2f5eed53a4727b4bf8880d8f3f199efc90e58503646d9ff8eff3a2ed3b24dbda"
assert hashlib.sha256((root / "v2-browser-wallet/src/bip39_english.txt").read_bytes()).hexdigest() == vec["wordlist_sha256"]
assert vec["mnemonic"]["zeros"].endswith("abandon art") and vec["mnemonic"]["ff"].endswith("zoo vote")
assert vec["password_mode"]["argon2"] == {"m_kib": 65536, "t": 20, "p": 1}
rows = (p16 / "runs.tsv").read_text().splitlines()[1:]
assert len(rows) == 15
for line in rows:
    cols = line.split("\t")
    assert len(cols) == 5 and cols[1] == "0" and cols[4] == "0", line
PY
then
    ok "pin17 artefacts (ELFs unchanged, new wasm/js/cli/relayer hashes), 4 browser suites (0 destination requests to the RPC), CLI key suite and matrix (CU <= 1,299,999, 0 leaks, 0 destination requests to the RPC), vectors, Argon2 timing, runs.tsv (15 rows, exit 0, 0 swaps)"
else
    fail "pin17 artefact, evidence, vector or timing verification failed"
fi

echo "=== Summary: $PASS_COUNT passed, $FAIL_COUNT failed ==="
[[ "$FAIL_COUNT" -eq 0 ]]
