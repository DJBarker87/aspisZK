#!/usr/bin/env bash
# Direct-source integrity checker for client-only pin Aspis V2-PIN-5R8 (no overlay step).
# Verifies the historical V2-PIN-5 gate (pin_check5.sh), workspace unification, the
# serde_json = "=1.0.150" lockfile restoration (restoring byte-identical workspace rebuilds
# of all four V2-PIN-5 sBPF v3 ELFs), the unchanged 38/46 pin13/folded-client.sha256 files,
# all 47 V2-PIN-5R8 client sources (pin14/folded-client.sha256), 122 unchanged non-client
# pin7 files + 7 unchanged Aeneas prover inputs, R4/R5/R6/R7/R8 source invariants (including
# W3C Subresource Integrity on worker wasm fetches and the extended Wrap4 pure cores),
# historical pin8/9/10/11/wrap2/wrap3 receipts, pin14/bench_delta.py reproducibility,
# pinned V2-PIN-5 / AspisV2Wrap4 Lean hashes and axiom audit (87 theorems, 0 new axioms),
# all four rebuilt ELF hashes (72256713 / 48502802 / c0327271 / aea11f3e), wasm hash + SRI
# digest, signed LiteSVM wallet suites (CLI, single-thread, 8-thread), parity (0c0b9676...),
# and runs.tsv.
set -euo pipefail
unset PYTHONOPTIMIZE

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
WORKTREE=""
while [[ $# -gt 0 ]]; do
    case "$1" in
        --worktree) WORKTREE="$2"; shift 2 ;;
        -h|--help)
            echo "Usage: pin_check14.sh [WORKTREE | --worktree DIR]"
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
PIN13="$V2/pin13"
PIN14="$V2/pin14"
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

echo "=== V2-PIN-5R8 direct verification ==="
echo "Worktree: $WORKTREE"

# 1. Historical V2-PIN-5 gate intact
if bash "$V2/pin_check5.sh" "$WORKTREE" >/dev/null 2>&1; then
    ok "historical V2-PIN-5 gate (pin_check5.sh)"
else
    fail "historical V2-PIN-5 gate (pin_check5.sh) failed"
fi

# 2. Workspace directories, H1-H5 unification, and serde_json = "=1.0.150" lockfile restoration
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
assert wallet_toml["dependencies"]["serde_json"] == "=1.0.150", (
    f"crates/aspis-wallet/Cargo.toml serde_json pin: {wallet_toml['dependencies'].get('serde_json')}"
)
lock_pkgs = tomllib.loads((root / "Cargo.lock").read_text())["package"]
sj = [p["version"] for p in lock_pkgs if p["name"] == "serde_json"]
assert sj == ["1.0.150"], f"Cargo.lock serde_json versions: {sj}"
svc = (root / "v2-wallet-service/Cargo.toml").read_text()
assert 'aspis-v2-hardening = { path = "../docs/v2-128/hardening" }' in svc
assert "pub use aspis_v2_hardening as hardening;" in (root / "v2-wallet-service/src/lib.rs").read_text()
assert "validate_service_rpc_url" in (root / "v2-wallet-service/src/bin/relayer_v2.rs").read_text()
assert "validate_service_rpc_url" in (root / "v2-wallet-service/src/bin/cosigner_v2.rs").read_text()
assert not (root / "programs/r1-cost-probe/src/lib.rs.bak").exists()
assert not (root / "crates/aspis-r1-cost-probe/src/lib.rs.bak").exists()
PY
then
    ok "workspace layout, H1-H5 integration, and serde_json = \"=1.0.150\" lockfile restoration"
else
    fail "workspace layout, H1-H5 integration, or serde_json pin check failed"
fi

# 3. Unchanged 38/46 files of pin13/folded-client.sha256
if python3 -B - "$WORKTREE" "$PIN13/folded-client.sha256" <<'PY'
import hashlib, sys
from pathlib import Path
root, pf13 = (Path(a) for a in sys.argv[1:3])
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
r8_changed = {
    "v2-browser-wallet/src/browser_payment_v2.rs",
    "v2-browser-wallet/src/local_payment_v2.rs",
    "v2-browser-wallet/src/rpc_bridge.rs",
    "v2-browser-wallet/test_cli_wallet_v2.py",
    "v2-browser-wallet/v2_wallet_e2e.py",
    "v2-browser-wallet/web/flow-worker.js",
    "v2-browser-wallet/web/guards-worker.js",
    "v2-browser-wallet/web/worker.js",
}
p13_ok = 0
for line in pf13.read_text().splitlines():
    if not line.strip():
        continue
    exp, rel = line.split()
    if rel in r8_changed:
        continue
    got = sha(root / rel)
    assert got == exp, f"pin13 folded {rel}: {got} != {exp}"
    p13_ok += 1
assert p13_ok == 38, f"expected 38 unchanged pin13/folded-client.sha256 files, got {p13_ok}"
PY
then
    ok "unchanged pin13 client sources match (38/46 pin13/folded-client)"
else
    fail "unchanged pin13 client source check failed"
fi

# 4. Direct source match against pin14/folded-client.sha256 (47 files)
if (cd "$WORKTREE" && "${SHA_CMD[@]}" -c "$PIN14/folded-client.sha256" >/dev/null 2>&1); then
    n_folded=$(wc -l < "$PIN14/folded-client.sha256" | tr -d ' ')
    ok "folded client sources match pin14/folded-client.sha256 directly ($n_folded files)"
else
    fail "folded client sources mismatch pin14/folded-client.sha256"
    (cd "$WORKTREE" && "${SHA_CMD[@]}" -c "$PIN14/folded-client.sha256" 2>&1 | grep -v ': OK$' >&2 || true)
fi

# 5. Unchanged non-client pin7 files (122 of 167; Cargo.lock and crates/aspis-wallet/Cargo.toml restored to serde_json 1.0.150) and 7 unchanged Aeneas prover inputs
if python3 -B - "$WORKTREE" "$PIN7/pin7-sources.sha256" "$PIN14/folded-client.sha256" "$PIN5/pin5-prover-sources.sha256" <<'PY'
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
    ok "122 unchanged non-client pin7 files (plus Cargo.lock/aspis-wallet serde_json 1.0.150 restoration) and 7 unchanged Aeneas prover source inputs match"
else
    fail "unchanged pin7 or Aeneas prover source check failed"
fi

# 6. R4/R5/R6/R7/R8 source invariants (Wrap4 pure cores + BrowserPayment::new routing + W3C SRI)
if python3 -B - "$WORKTREE" <<'PY'
import base64, re, sys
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
assert "hash_to_digest24" not in nf
for needle in (
    "pub struct HostDigest24;",
    "impl Digest32 for HostDigest24",
    "pub fn derive_identity_key_24_with_digest<D: Digest32>(",
):
    assert needle in nf, f"missing {needle} in note_format_v2.rs"

rb = (root / "v2-browser-wallet/src/rpc_bridge.rs").read_text()
for needle in (
    "pub use crate::local_payment_v2::{",
    "validate_owned_account_24",
    "validate_multiple_accounts_len_24",
    "reserve_nonce_accepted_24",
    "fixed_8_lane_order_24",
    "decode_owned_response_24(",
    "bridge_reserve_nonce_24(",
):
    assert needle in rb, f"missing {needle} in rpc_bridge.rs"

lp = (root / "v2-browser-wallet/src/local_payment_v2.rs").read_text()
for needle in (
    "pub fn validate_owned_account_24(",
    "pub fn validate_multiple_accounts_len_24(",
    "pub fn reserve_nonce_accepted_24(",
    "pub fn fixed_8_lane_order_24(",
    "pub struct RpcOwnedAccountResponse24",
    "pub trait RpcBridgeTransport24",
    "pub fn decode_owned_response_24(",
    "pub fn bridge_read_owned_24<T: RpcBridgeTransport24>(",
    "pub fn bridge_select_lane_from_8_24<T: RpcBridgeTransport24>(",
    "pub fn bridge_reserve_nonce_24<T: RpcBridgeTransport24>(",
    "pub enum CanonicalCheckError24",
    "pub fn check_m31_canonical_24(",
    "pub fn check_output_lane_matches_24(",
    "pub trait RawTraceBuilder24",
    "pub struct CanonicalTraceBuilderCore24<R>",
    "pub enum PaymentIntent24",
    "pub struct PrepareInput24",
    "pub trait PrepareHost24",
    "pub fn prepare_payment_core_24_with_digest<",
    "pub fn prepare_payment_core_24_host<",
):
    assert needle in lp, f"missing {needle} in local_payment_v2.rs"

bp = (root / "v2-browser-wallet/src/browser_payment_v2.rs").read_text()
for needle in (
    "pub fn sweep_phase_dispatch_24<S: SweepHost24>(",
    "pub trait NonceStoreDriver24",
    "pub struct NonceProverBackendCore24<N, S>",
    "pub struct ReadyPreparer24",
    "pub fn browser_payment_execute_24_with_mode<",
    "pub fn browser_payment_execute_24_host_with_mode<",
):
    assert needle in bp, f"missing {needle} in browser_payment_v2.rs"
assert "browser_payment_execute_24_host_with_mode(" in bp, "BrowserPayment::new must call browser_payment_execute_24_host_with_mode"

# W3C Subresource Integrity checks across workers and pin14/artifacts.tsv
fw = (root / "v2-browser-wallet/web/flow-worker.js").read_text()
assert "begin_attempt" not in fw
start = fw.index("const receiptOutcome={")
block = fw[start:fw.index("};", start) + 2]
for key in ("attempt", "proof_seconds", "step_seconds", "phase_ms", "c1_ms", "c2_ms", "folded_ms"):
    assert key not in block, f"receiptOutcome leaks {key}"
m = re.search(r"export const WASM_INTEGRITY='(sha256-[A-Za-z0-9+/=]+)';", fw)
assert m, "missing WASM_INTEGRITY export in flow-worker.js"
sri_val = m.group(1)
assert "integrity:WASM_INTEGRITY" in fw, "flow-worker.js fetch missing integrity:WASM_INTEGRITY"
for js in ("v2-browser-wallet/web/worker.js", "v2-browser-wallet/web/guards-worker.js"):
    src = (root / js).read_text()
    assert "getWasmModule" in src and "module_or_path:await getWasmModule()" in src, f"{js} missing SRI getWasmModule() init"
    assert "await init()" not in src, f"{js} has bare init() bypassing SRI"
assert (root / "v2-browser-wallet/test/wasm-sri-v2.test.mjs").is_file()

arts14 = {
    l.split()[0]: (l.split()[1], l.split()[2])
    for l in (root / "docs/v2-128/pin14/artifacts.tsv").read_text().splitlines()[1:]
}
wasm_hex = arts14["v2_browser_wallet_bg.wasm"][1]
expected_sri = "sha256-" + base64.b64encode(bytes.fromhex(wasm_hex)).decode("ascii")
assert sri_val == expected_sri, f"WASM_INTEGRITY {sri_val} != {expected_sri}"
PY
then
    ok "R4/R5/R6/R7/R8 source invariants (Wrap4 pure cores, BrowserPayment::new -> browser_payment_execute_24_host_with_mode, W3C SRI digest matches wasm)"
else
    fail "R4/R5/R6/R7/R8 source invariant or SRI check failed"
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

# 8. Bench delta reproduces pin14/bench.sha256 on a disposable copy
if python3 -B - "$WORKTREE" <<'PY'
import shutil, subprocess, sys, tempfile
from pathlib import Path
root = Path(sys.argv[1])
with tempfile.TemporaryDirectory() as tmp:
    copy = Path(tmp)
    for line in (root / "docs/v2-128/pin14/folded-client.sha256").read_text().splitlines():
        _, rel = line.split()
        dst = copy / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / rel, dst)
    subprocess.run(
        [sys.executable, "-B", str(root / "docs/v2-128/pin14/bench_delta.py"), str(copy)],
        check=True,
        stdout=subprocess.DEVNULL,
    )
PY
then
    ok "pin14/bench_delta.py reproduces pin14/bench.sha256 (47 files)"
else
    fail "pin14/bench_delta.py failed to reproduce pin14/bench.sha256"
fi

# 9. Pinned V2-PIN-5 Lean hashes and AspisV2Wrap4 raw/proof receipts and axiom audit (10 targets, 87 theorems)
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
assert targets == [
    "AspisV2Wrap4/TypesExternal",
    "AspisV2Wrap4/Types",
    "AspisV2Wrap4/FunsExternal",
    "AspisV2Wrap4/Funs",
    "Wrap4Predicate",
    "Wrap4Witness",
    "Wrap4WitnessAudit",
    "Wrap4Step4",
    "Rel2RelBrowserV4",
    "Wrap4Audit",
], f"unexpected targets: {targets}"
ax = (w / "receipts/axioms.txt").read_text()
assert "sorryAx" not in ax, "sorryAx found in wrap4 axioms.txt"
n_audited = sum(1 for l in ax.splitlines() if "depends on axioms:" in l)
assert n_audited == 87, f"expected 87 audited theorems in wrap4/receipts/axioms.txt, got {n_audited}"
for required in (
    "V2.Wrap4.Witness.wrap4ReceiptPasses_real_witness",
    "V2.Wrap4.Witness.fixture_wrap4_verify_unobserved_ok",
    "V2.Wrap4.derive_identity_key_24_with_digest_canonical",
    "V2.Wrap4.derive_identity_key_24_with_digest_total",
    "V2.Wrap4.derive_identity_key_ro_fail_lt_2_neg_203",
    "V2.Wrap4.decode_owned_response_24_spec",
    "V2.Wrap4.bridge_read_owned_24_ok_spec",
    "V2.Wrap4.bridge_select_lane_from_8_24_bad_lane",
    "V2.Wrap4.bridge_reserve_nonce_24_ok_spec",
    "V2.Wrap4.check_m31_canonical_24_spec",
    "V2.Wrap4.canonical_trace_builder_withdrawal_ok_spec",
    "V2.Wrap4.canonical_trace_builder_transfer_ok_spec",
    "V2.Wrap4.prepare_payment_core_24_owner_mismatch",
    "V2.Wrap4.prepare_payment_core_24_input_not_found",
    "V2.Wrap4.sweep_phase_dispatch_24_valid_phase",
    "V2.Wrap4.nonce_prover_backend_core_24_seq_spec",
    "V2.Wrap4.nonce_prover_backend_core_24_par_spec",
    "V2.Wrap4.ready_preparer_24_some_spec",
    "V2.Wrap4.browser_payment_execute_24_prep_ok",
    "V2.Wrap4.observeBrowserExecuteFramed_eq_observeBrowserNewFramed",
    "V2.Wrap4.emittedBrowserExecuteFramedDrive_eq_new",
    "V2.Wrap4.emittedBrowserExecuteHostFramedDrive_eq_ro",
    "V2.Wrap4.privacy_browser_payment_execute_v2_ro_framed",
    "V2.Wrap4.privacy_browser_payment_execute_host_v2_ro_framed",
    "V2.Wrap4.privacy_browser_v4_bound_lt_2_neg_130",
):
    assert required in ax, f"missing audited theorem: {required}"
for forbidden in (
    "AspisV2Wrap.",
    "AspisV2Wrap2.",
    "AspisV2Wrap3.",
    "AspisV2Wrap4.",
):
    assert forbidden not in ax, f"unexpected wrapper external axiom: {forbidden}"
for wired in (w / "AspisV2Wrap4/TypesExternal.lean", w / "AspisV2Wrap4/FunsExternal.lean"):
    txt = wired.read_text()
    assert "\naxiom " not in txt and not txt.startswith("axiom "), f"axiom found in {wired}"
PY
then
    ok "V2-PIN-5 Lean hashes, AspisV2Wrap4 raw/wired/proof receipts (10 targets, 0 swaps), and axiom audit (87 theorems, 0 new axioms)"
else
    fail "V2-PIN-5 or AspisV2Wrap4 Lean receipt / axiom audit failed"
fi

# 10. pin14 artefacts (all 4 V2-PIN-5 ELFs + wasm), parity, signed LiteSVM suites, and runs.tsv
if python3 -B - "$WORKTREE" <<'PY'
import json, sys
from pathlib import Path
root = Path(sys.argv[1])
pin13 = root / "docs/v2-128/pin13"
pin14 = root / "docs/v2-128/pin14"
pin5_elf = {
    l.split()[0]: (l.split()[1], l.split()[2])
    for l in (root / "docs/v2-128/pin7/pin7-elf.tsv").read_text().splitlines()[1:]
}
arts13 = {
    l.split()[0]: (l.split()[1], l.split()[2])
    for l in (pin13 / "artifacts.tsv").read_text().splitlines()[1:]
}
arts14 = {
    l.split()[0]: (l.split()[1], l.split()[2])
    for l in (pin14 / "artifacts.tsv").read_text().splitlines()[1:]
}
for name in ("aspis_r1_cost_probe_program.so", "aspis_pool.so"):
    assert arts14[name] == pin5_elf[name], f"{name}: {arts14[name]} != {pin5_elf[name]}"
pin5_aux_elf = {
    "aspis_registry.so": ("182736", "c032727193ee26424699825bb58fed11d8effa20329a7e8d4ceda112c5f9d9a3"),
    "aspis_upload.so": ("22152", "aea11f3ed74f50e4047b650ae880266ccd316df31057a4edcbb67a9e8b23f08c"),
}
for name, exp in pin5_aux_elf.items():
    assert arts14[name] == exp, f"{name}: {arts14.get(name)} != {exp}"
exp_wasm = ("1934949", "939c083d1af305d3c60260a74636d59f54e9e94b1ef83066fa539a005bfce115")
assert arts14["v2_browser_wallet_bg.wasm"] == exp_wasm, (
    f"v2_browser_wallet_bg.wasm: {arts14.get('v2_browser_wallet_bg.wasm')} != {exp_wasm}"
)
assert arts14["v2_browser_wallet.js"] == arts13["v2_browser_wallet.js"], (
    f"v2_browser_wallet.js diverged from R7: {arts14['v2_browser_wallet.js']} != {arts13['v2_browser_wallet.js']}"
)

p = json.loads((pin14 / "parity.json").read_text())
r7_p = json.loads((pin13 / "parity.json").read_text())
assert p["proof_bytes"] == 65372 and set(p["chromium_ms"]) == {"1", "2", "4", "8"}
assert p["sha256"] == r7_p["sha256"], "parity proof SHA-256 diverged from R7"

for name in ("cli.json", "single.json", "parallel.json"):
    d = json.loads((pin14 / name).read_text())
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

rows = (pin14 / "runs.tsv").read_text().splitlines()[1:]
assert len(rows) == 17, f"expected 17 rows in runs.tsv, got {len(rows)}"
for line in rows:
    cols = line.split("\t")
    assert len(cols) == 5 and cols[1] == "0" and cols[4] == "0", f"bad row in runs.tsv: {line}"
PY
then
    ok "pin14 artefacts (4 ELFs 72256713/48502802/c0327271/aea11f3e, wasm 939c083d, JS unchanged from R7), parity (0c0b9676...), suites (CU <= 1,299,999, 0 leaks), and runs.tsv (17 rows, exit 0, 0 swaps)"
else
    fail "pin14 artefacts, parity, suite, or runs verification failed"
fi

echo "=== Summary: $PASS_COUNT passed, $FAIL_COUNT failed ==="
[[ "$FAIL_COUNT" -eq 0 ]]
