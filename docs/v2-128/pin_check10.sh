#!/usr/bin/env bash
# Direct-source integrity checker for folded Aspis V2-PIN-5R4 (no overlay step).
# Verifies the historical V2-PIN-5 gate, all 126 unchanged non-client pin7 files,
# all 46 folded client files directly against pin10/folded-client.sha256
# (matching pin10/overlay-client.sha256 and pin9/client.sha256 byte-for-byte),
# the unchanged prover prefix and R4 invariants, historical pin8/pin9 inputs,
# the 4-file bench delta reproducibility, and the fold build/parity records.
set -euo pipefail
unset PYTHONOPTIMIZE

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
WORKTREE=""
while [[ $# -gt 0 ]]; do
    case "$1" in
        --worktree) WORKTREE="$2"; shift 2 ;;
        -h|--help)
            echo "Usage: pin_check10.sh [WORKTREE | --worktree DIR]"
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

if command -v sha256sum >/dev/null 2>&1; then
    SHA_CMD=(sha256sum)
else
    SHA_CMD=(shasum -a 256)
fi

PASS_COUNT=0
FAIL_COUNT=0
ok()   { PASS_COUNT=$((PASS_COUNT + 1)); printf 'PASS  %s\n' "$1"; }
fail() { FAIL_COUNT=$((FAIL_COUNT + 1)); printf 'FAIL  %s\n' "$1" >&2; }

echo "=== V2-PIN-5R4 folded verification ==="
echo "Worktree: $WORKTREE"

# 1. Historical V2-PIN-5 gate intact
if bash "$V2/pin_check5.sh" "$WORKTREE" >/dev/null 2>&1; then
    ok "historical V2-PIN-5 gate (pin_check5.sh)"
else
    fail "historical V2-PIN-5 gate (pin_check5.sh) failed"
fi

# 2. Workspace directories and H1-H5 unification intact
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

# 3. Direct verification of folded client files (no overlay applied)
if cmp -s "$PIN10/folded-client.sha256" "$PIN10/overlay-client.sha256" && \
   cmp -s "$PIN10/folded-client.sha256" "$PIN9/client.sha256"; then
    ok "folded-client.sha256 == overlay-client.sha256 == pin9/client.sha256"
else
    fail "hash list mismatch between folded, overlay, and pin9 client manifests"
fi

if (cd "$WORKTREE" && "${SHA_CMD[@]}" -c "$PIN10/folded-client.sha256" >/dev/null 2>&1); then
    n_folded=$(wc -l < "$PIN10/folded-client.sha256" | tr -d ' ')
    ok "folded client sources match pin10/folded-client.sha256 directly ($n_folded files)"
else
    fail "folded client sources mismatch pin10/folded-client.sha256"
    (cd "$WORKTREE" && "${SHA_CMD[@]}" -c "$PIN10/folded-client.sha256" 2>&1 | grep -v ': OK$' >&2 || true)
fi

# 4. Unchanged non-client pin7 files (126 of 167) and Aeneas prover source inputs (9)
if python3 - "$WORKTREE" "$PIN7/pin7-sources.sha256" "$PIN10/folded-client.sha256" "$PIN5/pin5-prover-sources.sha256" <<'PY'
import hashlib, sys
from pathlib import Path
root, p7, pf, pp = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4])
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
folded_names = {l.split()[1] for l in pf.read_text().splitlines() if l.strip()}
unchanged = 0
for line in p7.read_text().splitlines():
    if not line.strip():
        continue
    exp, rel = line.split()
    if rel in folded_names:
        continue
    got = sha(root / rel)
    assert got == exp, f"{rel}: {got} != {exp}"
    unchanged += 1
assert unchanged == 126, f"expected 126 unchanged non-client pin7 files, got {unchanged}"
for line in pp.read_text().splitlines():
    if not line.strip():
        continue
    exp, rel = line.split()
    got = sha(root / rel)
    assert got == exp, f"prover source {rel}: {got} != {exp}"
PY
then
    ok "126 unchanged non-client pin7 files and 9 Aeneas prover source inputs match"
else
    fail "unchanged pin7 or Aeneas prover source check failed"
fi

# 5. Folded prover prefix and R4 source invariants checked directly
if python3 -B - "$WORKTREE" <<'PY'
import hashlib, sys
from pathlib import Path
root = Path(sys.argv[1])
probe_rel = "crates/aspis-r1-cost-probe/src/f5w24_prover.rs"
probe = (root / probe_rel).read_bytes()
prefix_exp = (root / "docs/v2-128/pin10/prover-prefix.sha256").read_text().split()[0]
prefix = probe[:74425]
assert hashlib.sha256(prefix).hexdigest() == prefix_exp, "prover prefix SHA-256 mismatch"
driver = prefix[prefix.index(b"fn prove_f5w24_with_master_seed("):prefix.index(b"\n/// Production native/wasm32")]
assert probe.count(driver) == 2, f"expected 2 driver copies, got {probe.count(driver)}"
assert probe.count(b"getrandom::fill(") == prefix.count(b"getrandom::fill(") + 1
assert b"check_fixed_master" not in probe, "production prover must omit check_fixed_master"

lp = (root / "v2-browser-wallet/src/local_payment_v2.rs").read_text()
for needle in (
    "build_transfer_trace_24_canonical(",
    "build_withdrawal_trace_24_canonical(",
    "check_trace_canonical(&trace)?;",
    "parse_u32_field(",
    "parse_u32_value(",
):
    assert needle in lp, f"missing {needle} in local_payment_v2.rs"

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
    ok "folded prover prefix (74,425 B), driver invariants, and R4 canonicality/receipt guards"
else
    fail "folded prover prefix or R4 source invariant check failed"
fi

# 6. Historical overlay scripts and manifests remain intact
if (cd "$V2" && "${SHA_CMD[@]}" -c pin8/inputs.sha256 >/dev/null 2>&1 && "${SHA_CMD[@]}" -c pin9/inputs.sha256 >/dev/null 2>&1); then
    ok "historical pin8/inputs.sha256 and pin9/inputs.sha256 intact"
else
    fail "historical pin8/pin9 inputs manifest check failed"
fi

# 7. Bench delta reproduces pin9/bench.sha256 on a disposable copy
if python3 -B - "$WORKTREE" <<'PY'
import shutil, subprocess, sys, tempfile
from pathlib import Path
root = Path(sys.argv[1])
with tempfile.TemporaryDirectory() as tmp:
    copy = Path(tmp)
    for line in (root / "docs/v2-128/pin10/folded-client.sha256").read_text().splitlines():
        _, rel = line.split()
        dst = copy / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / rel, dst)
    subprocess.run(
        [sys.executable, "-B", str(root / "docs/v2-128/pin10/bench_delta.py"), str(copy)],
        check=True,
        stdout=subprocess.DEVNULL,
    )
PY
then
    ok "pin10/bench_delta.py reproduces pin9/bench.sha256 (46 files)"
else
    fail "pin10/bench_delta.py failed to reproduce pin9/bench.sha256"
fi

# 8. Pinned Lean module hashes and fold build/parity records
if cmp -s "$PIN5/pin5-lean.sha256" "$PIN7/pin7-lean.sha256"; then
    ok "pin7/pin7-lean.sha256 byte-identical to pin5/pin5-lean.sha256 (12 modules)"
else
    fail "pin7-lean.sha256 differs from pin5-lean.sha256"
fi

if [[ -f "$PIN10/artifacts.tsv" && -f "$PIN10/parity.json" && -f "$PIN10/runs.tsv" ]]; then
    if python3 -B - "$WORKTREE" <<'PY'
import json, sys
from pathlib import Path
root = Path(sys.argv[1])
pin10 = root / "docs/v2-128/pin10"
pin7_elf = {
    l.split()[0]: (l.split()[1], l.split()[2])
    for l in (root / "docs/v2-128/pin7/pin7-elf.tsv").read_text().splitlines()[1:]
}
arts = {
    l.split()[0]: (l.split()[1], l.split()[2])
    for l in (pin10 / "artifacts.tsv").read_text().splitlines()[1:]
}
for name in ("aspis_r1_cost_probe_program.so", "aspis_pool.so"):
    assert arts[name] == pin7_elf[name], f"{name}: {arts[name]} != {pin7_elf[name]}"
p = json.loads((pin10 / "parity.json").read_text())
r4_p = json.loads((root / "docs/v2-128/pin9/parity.json").read_text())
assert p["proof_bytes"] == 65372 and set(p["chromium_ms"]) == {"1", "2", "4", "8"}
assert p["sha256"] == r4_p["sha256"], "parity proof SHA-256 diverged from pin9"
for line in (pin10 / "runs.tsv").read_text().splitlines()[1:]:
    cols = line.split("\t")
    assert cols[1] == "0" and cols[4] == "0", f"nonzero exit or swap in runs.tsv: {line}"
PY
    then
        ok "pin10 artifacts (ELFs 72256713/48502802), parity (0c0b9676...), and runs.tsv (exit 0, 0 swaps)"
    else
        fail "pin10 artifacts/parity/runs verification failed"
    fi
else
    fail "missing pin10/artifacts.tsv, pin10/parity.json, or pin10/runs.tsv"
fi

echo "=== Summary: $PASS_COUNT passed, $FAIL_COUNT failed ==="
[[ "$FAIL_COUNT" -eq 0 ]]
