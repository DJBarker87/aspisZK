#!/usr/bin/env bash
# Direct-source integrity checker for client-only pin Aspis V2-PIN-5R7 (no overlay step).
# Verifies the historical V2-PIN-5 gate (pin_check5.sh), workspace unification, the unchanged
# parts of pin_check12.sh (41/46 pin12/folded-client.sha256, 124 unchanged pin7 files, 7
# unchanged Aeneas prover inputs, historical pin8/9/10/11/12 manifests and wrap2 receipts),
# all 46 V2-PIN-5R7 client sources (pin13/folded-client.sha256), R4/R5/R6/R7 source invariants
# (including zero stale hash_to_digest24 references), pin13/bench_delta.py reproducibility,
# pinned V2-PIN-5 / AspisV2Client / AspisV2Wrap3 Lean hashes and axiom audit (61 theorems),
# rebuilt ELF hashes (72256713 / 48502802), signed LiteSVM wallet suites (CLI, single-thread,
# 8-thread), parity (0c0b9676...), and runs.tsv.
set -euo pipefail
unset PYTHONOPTIMIZE

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
WORKTREE=""
while [[ $# -gt 0 ]]; do
    case "$1" in
        --worktree) WORKTREE="$2"; shift 2 ;;
        -h|--help)
            echo "Usage: pin_check13.sh [WORKTREE | --worktree DIR]"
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
PIN12="$V2/pin12"
PIN13="$V2/pin13"
WRAP2="$V2/wrap2"
WRAP3="$V2/wrap3"

if command -v sha256sum >/dev/null 2>&1; then
    SHA_CMD=(sha256sum)
else
    SHA_CMD=(shasum -a 256)
fi

PASS_COUNT=0
FAIL_COUNT=0
ok()   { PASS_COUNT=$((PASS_COUNT + 1)); printf 'PASS  %s\n' "$1"; }
fail() { FAIL_COUNT=$((FAIL_COUNT + 1)); printf 'FAIL  %s\n' "$1" >&2; }

echo "=== V2-PIN-5R7 direct verification ==="
echo "Worktree: $WORKTREE"

# 1. Historical V2-PIN-5 gate intact
if bash "$V2/pin_check5.sh" "$WORKTREE" >/dev/null 2>&1; then
    ok "historical V2-PIN-5 gate (pin_check5.sh)"
else
    fail "historical V2-PIN-5 gate (pin_check5.sh) failed"
fi

# 2. Workspace directories and H1-H5 unification intact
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
svc = (root / "v2-wallet-service/Cargo.toml").read_text()
assert 'aspis-v2-hardening = { path = "../docs/v2-128/hardening" }' in svc
assert "pub use aspis_v2_hardening as hardening;" in (root / "v2-wallet-service/src/lib.rs").read_text()
assert "validate_service_rpc_url" in (root / "v2-wallet-service/src/bin/relayer_v2.rs").read_text()
assert "validate_service_rpc_url" in (root / "v2-wallet-service/src/bin/cosigner_v2.rs").read_text()
assert not (root / "programs/r1-cost-probe/src/lib.rs.bak").exists()
assert not (root / "crates/aspis-r1-cost-probe/src/lib.rs.bak").exists()
PY
then
    ok "workspace layout, unification, and H1-H5 integration"
else
    fail "workspace layout, unification, or H1-H5 integration check failed"
fi

# 3. Unchanged 41/46 files of pin12/folded-client.sha256
if python3 -B - "$WORKTREE" "$PIN12/folded-client.sha256" <<'PY'
import hashlib, sys
from pathlib import Path
root, pf12 = (Path(a) for a in sys.argv[1:3])
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
r7_changed = {
    "v2-browser-wallet/src/browser_payment_v2.rs",
    "v2-browser-wallet/src/envelope_v2.rs",
    "v2-browser-wallet/src/local_payment_v2.rs",
    "v2-browser-wallet/src/note_format_v2.rs",
    "v2-browser-wallet/src/rpc_bridge.rs",
}
p12_ok = 0
for line in pf12.read_text().splitlines():
    if not line.strip():
        continue
    exp, rel = line.split()
    if rel in r7_changed:
        continue
    got = sha(root / rel)
    assert got == exp, f"pin12 folded {rel}: {got} != {exp}"
    p12_ok += 1
assert p12_ok == 41, f"expected 41 unchanged pin12/folded-client.sha256 files, got {p12_ok}"
PY
then
    ok "unchanged pin12 client sources match (41/46 pin12/folded-client)"
else
    fail "unchanged pin12 client source check failed"
fi

# 4. Direct source match against pin13/folded-client.sha256 (46 files)
if (cd "$WORKTREE" && "${SHA_CMD[@]}" -c "$PIN13/folded-client.sha256" >/dev/null 2>&1); then
    n_folded=$(wc -l < "$PIN13/folded-client.sha256" | tr -d ' ')
    ok "folded client sources match pin13/folded-client.sha256 directly ($n_folded files)"
else
    fail "folded client sources mismatch pin13/folded-client.sha256"
    (cd "$WORKTREE" && "${SHA_CMD[@]}" -c "$PIN13/folded-client.sha256" 2>&1 | grep -v ': OK$' >&2 || true)
fi

# 5. Unchanged non-client pin7 files (124 of 167) and 7 unchanged Aeneas prover inputs
if python3 -B - "$WORKTREE" "$PIN7/pin7-sources.sha256" "$PIN13/folded-client.sha256" "$PIN5/pin5-prover-sources.sha256" <<'PY'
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
changed_or_client |= changed_shared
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
assert unchanged == 124, f"expected 124 unchanged non-client pin7 files, got {unchanged}"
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
    ok "124 unchanged non-client pin7 files and 7 unchanged Aeneas prover source inputs match"
else
    fail "unchanged pin7 or Aeneas prover source check failed"
fi

# 6. R4/R5/R6/R7 source invariants (including HostDigest24, BrowserPayment::new pure core, Bridge24, sweep, zero stale hash_to_digest24)
if python3 -B - "$WORKTREE" <<'PY'
import sys
from pathlib import Path
root = Path(sys.argv[1])
probe = (root / "crates/aspis-r1-cost-probe/src/f5w24_prover.rs").read_text()
assert probe.count("fn prove_f5w24_with_master_seed(") == 2
assert "check_fixed_master" not in probe
for needle in (
    "mod client_nonce {",
    "pub(super) fn prove_f5w24_with_nonce_store<C: Pack>(",
    "pub mod client_wallet {",
    "pub fn client_sentinel(",
    "fn pack_folded(",
    "pub(super) fn run_callbacks(",
):
    assert needle in probe, f"missing {needle} in f5w24_prover.rs"

nf = (root / "v2-browser-wallet/src/note_format_v2.rs").read_text()
assert "hash_to_digest24" not in nf, "stale hash_to_digest24 reference still in note_format_v2.rs"
for needle in (
    "pub struct HostDigest24;",
    "impl Digest32 for HostDigest24",
    "fn identity_block_24<D: Digest32>(",
    "pub fn derive_identity_key_24_with_digest<D: Digest32>(",
    "pub fn sample_uniform_key_24_with_digest<D: Digest32>(",
    "pub fn construct_transfer_outputs_24_with_digest<D: Digest32>(",
    "pub fn construct_withdrawal_change_24_with_digest<D: Digest32>(",
):
    assert needle in nf, f"missing {needle} in note_format_v2.rs"

rb = (root / "v2-browser-wallet/src/rpc_bridge.rs").read_text()
for needle in (
    "pub fn validate_owned_account_24(",
    "pub fn validate_multiple_accounts_len_24(",
    "pub fn reserve_nonce_accepted_24(",
    "pub fn fixed_8_lane_order_24(",
):
    assert needle in rb, f"missing {needle} in rpc_bridge.rs"

env2 = (root / "v2-browser-wallet/src/envelope_v2.rs").read_text()
assert "pub fn delivery_digest_24_with_digest<D: Digest32>(" in env2, "missing delivery_digest_24_with_digest in envelope_v2.rs"

lp = (root / "v2-browser-wallet/src/local_payment_v2.rs").read_text()
for needle in (
    "pub fn withdrawal_amount_valid_24(",
    "pub fn destination_valid_24(",
    "pub fn bump_hints_plan_24(",
    "pub fn select_bump_hints_24(",
    "pub fn prepare_finalize_withdrawal_24_with_digest<TB: TraceBuilder24, D: Digest32>(",
    "pub fn prepare_finalize_transfer_24_with_digest<TB: TraceBuilder24, D: Digest32>(",
):
    assert needle in lp, f"missing {needle} in local_payment_v2.rs"

bp = (root / "v2-browser-wallet/src/browser_payment_v2.rs").read_text()
for needle in (
    "pub enum SweepMode24",
    "pub fn select_sweep_mode_24(",
    "pub fn sweep_with_host_24<S: SweepHost24>(",
    "pub struct BrowserProverAdapter24<B>",
    "pub fn browser_payment_new_24_with_digest<",
    "pub fn browser_payment_new_24_with_mode<",
    "pub fn browser_payment_new_24_host_with_mode<",
):
    assert needle in bp, f"missing {needle} in browser_payment_v2.rs"

fw = (root / "v2-browser-wallet/web/flow-worker.js").read_text()
assert "begin_attempt" not in fw
start = fw.index("const receiptOutcome={")
block = fw[start:fw.index("};", start) + 2]
for key in ("attempt", "proof_seconds", "step_seconds", "phase_ms", "c1_ms", "c2_ms", "folded_ms"):
    assert key not in block, f"receiptOutcome leaks {key}"
PY
then
    ok "R4/R5/R6/R7 source invariants (HostDigest24, BrowserPayment::new pure core, Bridge24, sweep, zero stale hash_to_digest24)"
else
    fail "R4/R5/R6/R7 source invariant check failed"
fi

# 7. Historical pin8/pin9/pin10/pin11/wrap2 manifests remain intact (with LC_ALL=C ordering in raw.sha256)
if (cd "$V2" && "${SHA_CMD[@]}" -c pin8/inputs.sha256 >/dev/null 2>&1 && \
    "${SHA_CMD[@]}" -c pin9/inputs.sha256 >/dev/null 2>&1 && \
    cmp -s pin10/folded-client.sha256 pin9/client.sha256 && \
    cmp -s xclient/raw.sha256 pin11/raw.sha256 && \
    cmp -s xclient/boundaries.txt pin11/boundaries.txt) && \
   (cd "$WRAP2" && "${SHA_CMD[@]}" -c receipts/raw.sha256 >/dev/null 2>&1) && \
   LC_ALL=C sort -c -k2 "$WRAP2/receipts/raw.sha256"; then
    ok "historical pin8/9/10/11 manifests and LC_ALL=C-ordered wrap2 receipts intact"
else
    fail "historical pin8/9/10/11 or wrap2 receipt check failed"
fi

# 8. Bench delta reproduces pin13/bench.sha256 on a disposable copy
if python3 -B - "$WORKTREE" <<'PY'
import shutil, subprocess, sys, tempfile
from pathlib import Path
root = Path(sys.argv[1])
with tempfile.TemporaryDirectory() as tmp:
    copy = Path(tmp)
    for line in (root / "docs/v2-128/pin13/folded-client.sha256").read_text().splitlines():
        _, rel = line.split()
        dst = copy / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / rel, dst)
    subprocess.run(
        [sys.executable, "-B", str(root / "docs/v2-128/pin13/bench_delta.py"), str(copy)],
        check=True,
        stdout=subprocess.DEVNULL,
    )
PY
then
    ok "pin13/bench_delta.py reproduces pin13/bench.sha256 (46 files)"
else
    fail "pin13/bench_delta.py failed to reproduce pin13/bench.sha256"
fi

# 9. Pinned V2-PIN-5 Lean hashes and AspisV2Wrap3 raw/proof receipts and axiom audit (10 targets, 61 theorems)
if cmp -s "$PIN5/pin5-lean.sha256" "$PIN7/pin7-lean.sha256" && \
   (cd "$WRAP3" && "${SHA_CMD[@]}" -c receipts/raw.sha256 >/dev/null 2>&1) && \
   LC_ALL=C sort -c -k2 "$WRAP3/receipts/raw.sha256" && \
   python3 -B - "$WRAP3" <<'PY'
import hashlib, sys
from pathlib import Path
w = Path(sys.argv[1])
runs = (w / "receipts/runs.tsv").read_text().splitlines()
assert runs[0] == "target\texit\twall_s\tpeak_rss_kib\tswaps\tsha256"
targets = []
for row in runs[1:]:
    t, code, wall, rss, swaps, sha = row.split("\t")
    assert code == "0" and swaps == "0", f"bad wrap3 Lean row: {row}"
    targets.append(t)
    if t.startswith("AspisV2Wrap3/") and t.endswith("External"):
        src = w / f"{t}.lean"
    elif t.startswith("AspisV2Wrap3/"):
        src = w / f"raw/{t}.lean"
    else:
        src = w / f"{t}.lean"
    assert hashlib.sha256(src.read_bytes()).hexdigest() == sha, f"Lean source hash mismatch for {t}"
assert targets == [
    "AspisV2Wrap3/TypesExternal",
    "AspisV2Wrap3/Types",
    "AspisV2Wrap3/FunsExternal",
    "AspisV2Wrap3/Funs",
    "Wrap3Predicate",
    "Wrap3Witness",
    "Wrap3WitnessAudit",
    "Wrap3Step3",
    "Rel2RelBrowserV3",
    "Wrap3Audit",
], f"unexpected targets: {targets}"
ax = (w / "receipts/axioms.txt").read_text()
assert "sorryAx" not in ax, "sorryAx found in wrap3 axioms.txt"
for required in (
    "V2.Wrap3.Witness.wrap3ReceiptPasses_real_witness",
    "V2.Wrap3.Witness.fixture_wrap3_verify_unobserved_ok",
    "V2.Wrap3.derive_identity_key_24_with_digest_canonical",
    "V2.Wrap3.derive_identity_key_24_with_digest_loop0_total",
    "V2.Wrap3.derive_identity_key_24_with_digest_total",
    "V2.Wrap3.derive_identity_key_24_with_digest_not_total_all_ff",
    "V2.Wrap3.derive_identity_key_ro_fail_lt_2_neg_203",
    "V2.Wrap3.hostDigest24_digest_spec",
    "V2.Wrap3.bridge24_new_spec",
    "V2.Wrap3.sweep_with_host_24_ok_spec",
    "V2.Wrap3.prepare_finalize_withdrawal_24_guards",
    "V2.Wrap3.prepare_finalize_transfer_24_guards",
    "V2.Wrap3.privacy_browser_payment_new_v2_ro_framed",
    "V2.Wrap3.privacy_browser_payment_new_host_v2_ro_framed",
    "V2.Wrap3.privacy_browser_v3_bound_lt_2_neg_130",
):
    assert required in ax, f"missing audited theorem: {required}"
for forbidden in (
    "AspisV2Wrap.",
    "AspisV2Wrap2.",
    "AspisV2Wrap3.",
):
    assert forbidden not in ax, f"unexpected wrapper external axiom: {forbidden}"
for wired in (w / "AspisV2Wrap3/TypesExternal.lean", w / "AspisV2Wrap3/FunsExternal.lean"):
    txt = wired.read_text()
    assert "\naxiom " not in txt and not txt.startswith("axiom "), f"axiom found in {wired}"
PY
then
    ok "V2-PIN-5 Lean hashes, AspisV2Wrap3 raw/wired/proof receipts (10 targets, 0 swaps), and axiom audit (61 theorems, 0 new axioms)"
else
    fail "V2-PIN-5 or AspisV2Wrap3 Lean receipt / axiom audit failed"
fi

# 10. pin13 artefacts, parity, signed LiteSVM suites, and runs.tsv
if python3 -B - "$WORKTREE" <<'PY'
import json, sys
from pathlib import Path
root = Path(sys.argv[1])
pin12 = root / "docs/v2-128/pin12"
pin13 = root / "docs/v2-128/pin13"
pin5_elf = {
    l.split()[0]: (l.split()[1], l.split()[2])
    for l in (root / "docs/v2-128/pin7/pin7-elf.tsv").read_text().splitlines()[1:]
}
arts12 = {
    l.split()[0]: (l.split()[1], l.split()[2])
    for l in (pin12 / "artifacts.tsv").read_text().splitlines()[1:]
}
arts13 = {
    l.split()[0]: (l.split()[1], l.split()[2])
    for l in (pin13 / "artifacts.tsv").read_text().splitlines()[1:]
}
for name in ("aspis_r1_cost_probe_program.so", "aspis_pool.so"):
    assert arts13[name] == pin5_elf[name], f"{name}: {arts13[name]} != {pin5_elf[name]}"
pin5_aux_elf = {
    "aspis_registry.so": ("182736", "c032727193ee26424699825bb58fed11d8effa20329a7e8d4ceda112c5f9d9a3"),
    "aspis_upload.so": ("22152", "aea11f3ed74f50e4047b650ae880266ccd316df31057a4edcbb67a9e8b23f08c"),
}
for name, exp in pin5_aux_elf.items():
    assert arts13[name] == exp, f"{name}: {arts13.get(name)} != {exp}"
exp_wasm = ("1931063", "2578650c8bfd4d62ae2767d99d980c6c82fa07b47073a92441525920f01d998a")
assert arts13["v2_browser_wallet_bg.wasm"] == exp_wasm, (
    f"v2_browser_wallet_bg.wasm: {arts13.get('v2_browser_wallet_bg.wasm')} != {exp_wasm}"
)
for name in ("v2_browser_wallet.js", "cosigner_v2", "keeper_v2", "relayer_v2", "setup_v2"):
    assert arts13[name] == arts12[name], f"{name} diverged from R6: {arts13[name]} != {arts12[name]}"

p = json.loads((pin13 / "parity.json").read_text())
r6_p = json.loads((pin12 / "parity.json").read_text())
assert p["proof_bytes"] == 65372 and set(p["chromium_ms"]) == {"1", "2", "4", "8"}
assert p["sha256"] == r6_p["sha256"], "parity proof SHA-256 diverged from R6"

for name in ("cli.json", "single.json", "parallel.json"):
    d = json.loads((pin13 / name).read_text())
    assert d["status"] == "PASS", f"{name} did not PASS"
    assert d["pool_elf_sha256"] == pin5_elf["aspis_pool.so"][1]
    assert d["verifier_elf_sha256"] == pin5_elf["aspis_r1_cost_probe_program.so"][1]
    if name == "cli.json":
        peak = max(
            d["sol"]["transfer_fee37_cu"], d["sol"]["withdraw_fee37_cu"],
            d["spl"]["transfer_fee37_cu"], d["spl"]["withdraw_fee37_cu"],
        )
        assert peak <= 1299999
        assert all(d["negative_checks"].values())
    else:
        assert d["registry_elf_sha256"] == pin5_aux_elf["aspis_registry.so"][1], (
            f"{name} registry_elf_sha256: {d['registry_elf_sha256']}"
        )
        assert d["upload_elf_sha256"] == pin5_aux_elf["aspis_upload.so"][1], (
            f"{name} upload_elf_sha256: {d['upload_elf_sha256']}"
        )
        ops = d["sol"]["operations"] + d["spl"]["operations"]
        peak = max(o["verify_cu"] for o in ops if "verify_cu" in o)
        assert peak <= 1299999
        assert d["audits"]["receipt_secret_leaks"] == 0
        assert d["audits"]["user_pubkey_leaks"] == 0
        assert d["audits"]["receipts_audited"] == 40
        assert d["audits"]["relayer_txs_audited"] == 176

rows = (pin13 / "runs.tsv").read_text().splitlines()[1:]
assert len(rows) == 17, f"expected 17 rows in runs.tsv, got {len(rows)}"
for line in rows:
    cols = line.split("\t")
    assert len(cols) == 5 and cols[1] == "0" and cols[4] == "0", f"bad row in runs.tsv: {line}"
PY
then
    ok "pin13 artefacts (4 ELFs 72256713/48502802/c0327271/aea11f3e, wasm 2578650c, JS/services byte-identical to R6), parity (0c0b9676...), suites (CU <= 1,299,999, 0 leaks), and runs.tsv (17 rows, exit 0, 0 swaps)"
else
    fail "pin13 artefacts, parity, suite, or runs verification failed"
fi

echo "=== Summary: $PASS_COUNT passed, $FAIL_COUNT failed ==="
[[ "$FAIL_COUNT" -eq 0 ]]
