#!/usr/bin/env bash
# Direct-source integrity checker for client-only pin Aspis V2-PIN-5R6 (no overlay step).
# Verifies the historical V2-PIN-5 gate (pin_check5.sh), workspace unification, the unchanged
# parts of pin_check11.sh (5/6 xclient/candidate.sha256, 43/46 pin11/folded-client.sha256,
# 124 unchanged pin7 files, 7 unchanged Aeneas prover inputs, historical pin8/9/10/11 receipts),
# all 46 V2-PIN-5R6 client sources (pin12/folded-client.sha256), R4/R5/R6 source invariants,
# pin12/bench_delta.py reproducibility, pinned V2-PIN-5 / AspisV2Client / AspisV2Wrap2 Lean
# hashes and axiom audit, rebuilt ELF hashes (72256713 / 48502802), signed LiteSVM wallet
# suites (CLI, single-thread, 8-thread), parity (0c0b9676...), and runs.tsv.
set -euo pipefail
unset PYTHONOPTIMIZE

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
WORKTREE=""
while [[ $# -gt 0 ]]; do
    case "$1" in
        --worktree) WORKTREE="$2"; shift 2 ;;
        -h|--help)
            echo "Usage: pin_check12.sh [WORKTREE | --worktree DIR]"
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
PIN8="$V2/pin8"
PIN9="$V2/pin9"
PIN10="$V2/pin10"
PIN11="$V2/pin11"
PIN12="$V2/pin12"
XCLIENT="$V2/xclient"
WRAP2="$V2/wrap2"

if command -v sha256sum >/dev/null 2>&1; then
    SHA_CMD=(sha256sum)
else
    SHA_CMD=(shasum -a 256)
fi

PASS_COUNT=0
FAIL_COUNT=0
ok()   { PASS_COUNT=$((PASS_COUNT + 1)); printf 'PASS  %s\n' "$1"; }
fail() { FAIL_COUNT=$((FAIL_COUNT + 1)); printf 'FAIL  %s\n' "$1" >&2; }

echo "=== V2-PIN-5R6 direct verification ==="
echo "Worktree: $WORKTREE"

# 1. Historical V2-PIN-5 gate intact
if bash "$V2/pin_check5.sh" "$WORKTREE" >/dev/null 2>&1; then
    ok "historical V2-PIN-5 gate (pin_check5.sh)"
else
    fail "historical V2-PIN-5 gate (pin_check5.sh) failed"
fi

# 2. Workspace directories and H1-H5 unification intact (unchanged from pin_check11.sh)
if python3 - "$WORKTREE" <<'PY'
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

# 3. Unchanged parts of pin_check11.sh: 5/6 xclient/candidate.sha256 and 43/46 pin11/folded-client.sha256
if python3 - "$WORKTREE" "$XCLIENT/candidate.sha256" "$PIN11/folded-client.sha256" <<'PY'
import hashlib, sys
from pathlib import Path
root, pc, pf11 = (Path(a) for a in sys.argv[1:4])
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
r6_changed = {
    "v2-browser-wallet/src/browser_payment_v2.rs",
    "v2-browser-wallet/src/local_payment_v2.rs",
    "v2-browser-wallet/src/note_format_v2.rs",
}
cand_ok = 0
for line in pc.read_text().splitlines():
    if not line.strip():
        continue
    exp, rel = line.split()
    if rel in r6_changed:
        continue
    got = sha(root / rel)
    assert got == exp, f"xclient candidate {rel}: {got} != {exp}"
    cand_ok += 1
assert cand_ok == 5, f"expected 5 unchanged xclient/candidate.sha256 files, got {cand_ok}"

p11_ok = 0
for line in pf11.read_text().splitlines():
    if not line.strip():
        continue
    exp, rel = line.split()
    if rel in r6_changed:
        continue
    got = sha(root / rel)
    assert got == exp, f"pin11 folded {rel}: {got} != {exp}"
    p11_ok += 1
assert p11_ok == 43, f"expected 43 unchanged pin11/folded-client.sha256 files, got {p11_ok}"
PY
then
    ok "unchanged pin_check11 client sources match (5/6 xclient/candidate, 43/46 pin11/folded-client)"
else
    fail "unchanged pin_check11 client source check failed"
fi

# 4. Direct source match against pin12/folded-client.sha256 (46 files)
if (cd "$WORKTREE" && "${SHA_CMD[@]}" -c "$PIN12/folded-client.sha256" >/dev/null 2>&1); then
    n_folded=$(wc -l < "$PIN12/folded-client.sha256" | tr -d ' ')
    ok "folded client sources match pin12/folded-client.sha256 directly ($n_folded files)"
else
    fail "folded client sources mismatch pin12/folded-client.sha256"
    (cd "$WORKTREE" && "${SHA_CMD[@]}" -c "$PIN12/folded-client.sha256" 2>&1 | grep -v ': OK$' >&2 || true)
fi

# 5. Unchanged non-client pin7 files (124 of 167) and 7 unchanged Aeneas prover inputs
if python3 - "$WORKTREE" "$PIN7/pin7-sources.sha256" "$PIN12/folded-client.sha256" "$PIN5/pin5-prover-sources.sha256" <<'PY'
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

# 6. Folded R5 helpers, R4 canonicality/receipt guards, and R6 pure Digest32/Prover24 wrapper boundaries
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

trace = (root / "crates/aspis-statement/src/pool_v1/f5w24_trace.rs").read_text()
assert "pub fn write_sentinels_24(" in trace

nf = (root / "v2-browser-wallet/src/note_format_v2.rs").read_text()
for needle in (
    "fn identity_block_24<D: Digest32>(",
    "pub fn derive_identity_key_24_with_digest<D: Digest32>(",
    "pub fn sample_uniform_key_24_with_digest<D: Digest32>(",
    "pub fn construct_transfer_outputs_24_with_digest<D: Digest32>(",
    "pub fn construct_withdrawal_change_24_with_digest<D: Digest32>(",
):
    assert needle in nf, f"missing {needle} in note_format_v2.rs"

lp = (root / "v2-browser-wallet/src/local_payment_v2.rs").read_text()
for needle in (
    "use aspis_r1_cost_probe::f5w24_prover::client_wallet as pure;",
    "build_transfer_trace_24_canonical(",
    "build_withdrawal_trace_24_canonical(",
    "check_trace_canonical(&trace)?;",
    "parse_u32_field(",
    "parse_u32_value(",
    "pub fn assemble_withdrawal_public_24(",
    "pub fn assemble_transfer_public_24(",
    "pub fn assemble_and_hash_request_24_with_digest<D: Digest32>(",
    "pub fn check_carrier_digest_24(",
):
    assert needle in lp, f"missing {needle} in local_payment_v2.rs"

bp = (root / "v2-browser-wallet/src/browser_payment_v2.rs").read_text()
for needle in (
    "pub enum PublicationError24",
    "pub struct Publication24",
    "pub trait Prover24",
    "pub fn prove_payment_for_publication_24_with_digest<P: Prover24, D: Digest32>(",
):
    assert needle in bp, f"missing {needle} in browser_payment_v2.rs"

bf = (root / "v2-browser-wallet/src/browser_flow_v2.rs").read_text()
assert "validate_deposit_amount_u64" in bf and "validate_browser_note_args" in bf

fw = (root / "v2-browser-wallet/web/flow-worker.js").read_text()
assert "begin_attempt" not in fw
start = fw.index("const receiptOutcome={")
block = fw[start:fw.index("};", start) + 2]
for key in ("attempt", "proof_seconds", "step_seconds", "phase_ms", "c1_ms", "c2_ms", "folded_ms"):
    assert key not in block, f"receiptOutcome leaks {key}"
PY
then
    ok "R4 canonicality/receipt guards, R5 folded helpers, and R6 pure Digest32/Prover24 wrappers"
else
    fail "R4/R5/R6 source invariant check failed"
fi

# 7. Historical pin8/pin9/pin10/pin11 manifests remain intact
if (cd "$V2" && "${SHA_CMD[@]}" -c pin8/inputs.sha256 >/dev/null 2>&1 && \
    "${SHA_CMD[@]}" -c pin9/inputs.sha256 >/dev/null 2>&1 && \
    cmp -s pin10/folded-client.sha256 pin9/client.sha256 && \
    cmp -s xclient/raw.sha256 pin11/raw.sha256 && \
    cmp -s xclient/boundaries.txt pin11/boundaries.txt); then
    ok "historical pin8/pin9/pin10/pin11 manifests and AspisV2Client receipts intact"
else
    fail "historical pin8/pin9/pin10/pin11 manifest check failed"
fi

# 8. Bench delta reproduces pin12/bench.sha256 on a disposable copy
if python3 -B - "$WORKTREE" <<'PY'
import shutil, subprocess, sys, tempfile
from pathlib import Path
root = Path(sys.argv[1])
with tempfile.TemporaryDirectory() as tmp:
    copy = Path(tmp)
    for line in (root / "docs/v2-128/pin12/folded-client.sha256").read_text().splitlines():
        _, rel = line.split()
        dst = copy / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / rel, dst)
    subprocess.run(
        [sys.executable, "-B", str(root / "docs/v2-128/pin12/bench_delta.py"), str(copy)],
        check=True,
        stdout=subprocess.DEVNULL,
    )
PY
then
    ok "pin12/bench_delta.py reproduces pin12/bench.sha256 (46 files)"
else
    fail "pin12/bench_delta.py failed to reproduce pin12/bench.sha256"
fi

# 9. Pinned V2-PIN-5 Lean hashes, AspisV2Client, and AspisV2Wrap2 raw/proof receipts and axiom audit
if cmp -s "$PIN5/pin5-lean.sha256" "$PIN7/pin7-lean.sha256" && \
   (cd "$WRAP2" && "${SHA_CMD[@]}" -c receipts/raw.sha256 >/dev/null 2>&1) && \
   python3 -B - "$WRAP2" <<'PY'
import hashlib, sys
from pathlib import Path
w = Path(sys.argv[1])
runs = (w / "receipts/runs.tsv").read_text().splitlines()
assert runs[0] == "target\texit\twall_s\tpeak_rss_kib\tswaps\tsha256"
targets = []
for row in runs[1:]:
    t, code, wall, rss, swaps, sha = row.split("\t")
    assert code == "0" and swaps == "0", f"bad wrap2 Lean row: {row}"
    targets.append(t)
    if t.startswith("AspisV2Wrap2/") and t.endswith("External"):
        src = w / f"{t}.lean"
    elif t.startswith("AspisV2Wrap2/"):
        src = w / f"raw/{t}.lean"
    else:
        src = w / f"{t}.lean"
    assert hashlib.sha256(src.read_bytes()).hexdigest() == sha, f"Lean source hash mismatch for {t}"
assert targets == [
    "AspisV2Wrap2/TypesExternal",
    "AspisV2Wrap2/Types",
    "AspisV2Wrap2/FunsExternal",
    "AspisV2Wrap2/Funs",
    "Wrap2Step3",
    "Rel2RelBrowserV2",
    "Wrap2Audit",
], f"unexpected targets: {targets}"
ax = (w / "receipts/axioms.txt").read_text()
assert "sorryAx" not in ax, "sorryAx found in wrap2 axioms.txt"
assert "V2.Wrap2.privacy_browser_v2_rel2" in ax
assert "V2.Wrap2.privacy_browser_v2_rel2_ro" in ax
assert "V2.Wrap2.privacy_browser_v2_rel2_framed" in ax
assert "V2.Wrap2.observeWrap2Framed_eq_publicPublish24" in ax
assert "V2.Wrap2.wrap2ReceiptPasses_satisfiable" in ax
assert "V2.Wrap2.derive_identity_key_24_with_digest_canonical" in ax
for old_ax in (
    "AspisV2Wrap.",
    "AspisV2Wrap2.aspis_statement.poseidon24.",
    "AspisV2Wrap2.note_format_v2.hash_to_digest24",
):
    assert old_ax not in ax, f"old external axiom still present: {old_ax}"
for wired in (w / "AspisV2Wrap2/TypesExternal.lean", w / "AspisV2Wrap2/FunsExternal.lean"):
    txt = wired.read_text()
    assert "\naxiom " not in txt and not txt.startswith("axiom "), f"axiom found in {wired}"
PY
then
    ok "V2-PIN-5 Lean hashes, AspisV2Wrap2 raw/wired/proof receipts (7 targets, 0 swaps), and axiom audit (0 new axioms)"
else
    fail "V2-PIN-5 or AspisV2Wrap2 Lean receipt / axiom audit failed"
fi

# 10. pin12 artefacts, parity, signed LiteSVM suites, and runs.tsv
if python3 -B - "$WORKTREE" <<'PY'
import json, sys
from pathlib import Path
root = Path(sys.argv[1])
pin11 = root / "docs/v2-128/pin11"
pin12 = root / "docs/v2-128/pin12"
pin5_elf = {
    l.split()[0]: (l.split()[1], l.split()[2])
    for l in (root / "docs/v2-128/pin7/pin7-elf.tsv").read_text().splitlines()[1:]
}
arts11 = {
    l.split()[0]: (l.split()[1], l.split()[2])
    for l in (pin11 / "artifacts.tsv").read_text().splitlines()[1:]
}
arts12 = {
    l.split()[0]: (l.split()[1], l.split()[2])
    for l in (pin12 / "artifacts.tsv").read_text().splitlines()[1:]
}
for name in ("aspis_r1_cost_probe_program.so", "aspis_pool.so"):
    assert arts12[name] == pin5_elf[name], f"{name}: {arts12[name]} != {pin5_elf[name]}"
for name in ("v2_browser_wallet.js", "cosigner_v2", "keeper_v2", "relayer_v2", "setup_v2"):
    assert arts12[name] == arts11[name], f"{name} diverged from R5: {arts12[name]} != {arts11[name]}"

p = json.loads((pin12 / "parity.json").read_text())
r5_p = json.loads((pin11 / "parity.json").read_text())
assert p["proof_bytes"] == 65372 and set(p["chromium_ms"]) == {"1", "2", "4", "8"}
assert p["sha256"] == r5_p["sha256"], "parity proof SHA-256 diverged from R5"

for name in ("cli.json", "single.json", "parallel.json"):
    d = json.loads((pin12 / name).read_text())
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
        ops = d["sol"]["operations"] + d["spl"]["operations"]
        peak = max(o["verify_cu"] for o in ops if "verify_cu" in o)
        assert peak <= 1299999
        assert d["audits"]["receipt_secret_leaks"] == 0
        assert d["audits"]["user_pubkey_leaks"] == 0
        assert d["audits"]["receipts_audited"] == 40
        assert d["audits"]["relayer_txs_audited"] == 176

rows = (pin12 / "runs.tsv").read_text().splitlines()[1:]
assert len(rows) == 15, f"expected 15 rows in runs.tsv, got {len(rows)}"
for line in rows:
    cols = line.split("\t")
    assert len(cols) == 5 and cols[1] == "0" and cols[4] == "0", f"bad row in runs.tsv: {line}"
PY
then
    ok "pin12 artefacts (ELFs 72256713/48502802, JS/services byte-identical to R5), parity (0c0b9676...), suites (CU <= 1,299,999, 0 leaks), and runs.tsv (15 rows, exit 0, 0 swaps)"
else
    fail "pin12 artefacts, parity, suite, or runs verification failed"
fi

echo "=== Summary: $PASS_COUNT passed, $FAIL_COUNT failed ==="
[[ "$FAIL_COUNT" -eq 0 ]]
