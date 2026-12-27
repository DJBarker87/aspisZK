#!/usr/bin/env bash
# Integrity checker for Client R15 (end-to-end payment latency optimisations, FASTPAY.md).
# R15 changes only seven orchestration files (v2-wallet-service/src/{lib.rs,bin/relayer_v2.rs},
# docs/v2-128/cli-wallet/src/main.rs, and v2-browser-wallet/{demo_server_v2.py,
# web/flow-worker.js,web/relayer-poll.js,web/rpc_bridge.js}). No on-chain program, no ELF,
# no wallet Rust/WASM source, no WASM_INTEGRITY digest, and no file of the 419-file
# client-proof closure changes.
# Usage: pin_check23.sh [REPO_ROOT]
set -uo pipefail
ROOT=$(cd "${1:-$(dirname "$0")/../../..}" && pwd); shift || true
V=$ROOT/docs/v2-128
P=$V/pin23
pass=0; failn=0
ok() { echo "PASS $*"; pass=$((pass+1)); }
fail() { echo "FAIL $*"; failn=$((failn+1)); }
SRI=sha256-txfvMEmew0faQuxxs4T7m4ppXLzwyHhIb8C2rVtpUS8=

# 1. Client R14 (pin_check22 -> pin_check20 -> pin_check18) passes unchanged.
if bash "$V/pin22/pin_check22.sh" "$ROOT" "$@" >/tmp/pin_check23.$$.log 2>&1; then
    ok "pin_check22: $(tail -n 1 /tmp/pin_check23.$$.log)"
else
    fail "pin_check22: $(tail -n 1 /tmp/pin_check23.$$.log)"
fi
rm -f /tmp/pin_check23.$$.log

# 2. PIN-7 on-chain programs check (pin_check21) if present.
if [[ -f "$V/pin_check21.sh" ]]; then
    if bash "$V/pin_check21.sh" "$ROOT" >/tmp/pin_check23_21.$$.log 2>&1; then
        ok "pin_check21: $(tail -n 1 /tmp/pin_check23_21.$$.log)"
    else
        fail "pin_check21: $(tail -n 1 /tmp/pin_check23_21.$$.log)"
    fi
    rm -f /tmp/pin_check23_21.$$.log
fi

# 3. Recorded files and manifests exist and match, and WASM_INTEGRITY is unchanged.
python3 -B - "$P" "$SRI" <<'PY' && ok "pin23 manifests: R15 (7 files) and harden7 (2 files) match SHA-256; WASM_INTEGRITY intact" || fail "pin23 manifests"
import hashlib, sys
from pathlib import Path
p, sri = Path(sys.argv[1]), sys.argv[2]
for manifest, subdir, expected_n in (("pin23-client-r15.sha256", "files", 7), ("pin23-harden7-post.sha256", "files-harden7", 2)):
    rows = [l.split() for l in (p / manifest).read_text().splitlines() if l.strip()]
    assert len(rows) == expected_n and all(len(r[0]) == 64 for r in rows)
    for d, f in rows:
        assert hashlib.sha256((p / subdir / f).read_bytes()).hexdigest() == d, (manifest, f)
fw = (p / "files/v2-browser-wallet/web/flow-worker.js").read_text()
assert f"WASM_INTEGRITY='{sri}'" in fw, "WASM_INTEGRITY changed"
PY

# 4. Apply R12 -> R13 -> R14 -> PIN-7 -> R15 on a fresh disposable tree; verify closure,
#    programs/, crates/, v2-browser-wallet/src/, and Cargo.* are byte-identical.
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
python3 - "$ROOT" "$T" <<'PY'
import shutil, sys
from pathlib import Path
root, dst = Path(sys.argv[1]), Path(sys.argv[2])
ign = shutil.ignore_patterns("target", "__pycache__", "node_modules")
shutil.copy2(root / "Cargo.toml", dst / "Cargo.toml")
shutil.copy2(root / "Cargo.lock", dst / "Cargo.lock")
for sub in ("crates", "programs", "v2-browser-wallet", "v2-wallet-service", "docs/v2-128/cli-wallet", "docs/v2-128/wallet/litesvm-rpc"):
    (dst / sub).parent.mkdir(parents=True, exist_ok=True)
    shutil.copytree(root / sub, dst / sub, ignore=ign)
PY
snap() { (cd "$T" && find programs crates v2-browser-wallet/src Cargo.toml Cargo.lock -type f | LC_ALL=C sort | xargs shasum -a 256 | shasum -a 256); }
python3 -B "$V/pin18/v2_pin6.py" "$T" --mode client --wasm-integrity "$SRI" >/dev/null 2>&1 \
  && python3 -B "$V/pin20/v2_wallet13.py" "$T" >/dev/null 2>&1 \
  && python3 -B "$V/pin22/v2_wallet14.py" "$T" >/dev/null 2>&1 \
  && ok "R12 + R13 + R14 overlays applied to scratch tree" || fail "R12..R14 overlays"
if python3 -B "$V/xclient6/closure_check6.py" "$T" --manifest-only; then
    ok "client-proof closure: R14 base equals closure-sources6.sha256 (419 files)"
else
    fail "client-proof closure (R14 base)"
fi
if python3 -B "$V/vaultbump/client.py" "$T" >/dev/null 2>&1; then
    ok "PIN-7 master v5 client delta applied to R14 base"
else
    fail "PIN-7 master v5 client delta"
fi
BEFORE=$(snap)
if python3 -B "$P/v2_wallet15.py" "$T"; then
    ok "R15 overlay: R14+PIN7 inputs match pre-hashes and R15 outputs match pin23-client-r15.sha256"
else
    fail "R15 overlay"
fi
[[ "$(snap)" == "$BEFORE" ]] \
  && ok "programs/, crates/, v2-browser-wallet/src/, and Cargo.* byte-identical before and after R15 (419 closure + PIN-7 untouched)" \
  || fail "R15 touched files outside the 7 orchestration files"

# 5. Verify harden7 + harden7_parupload + harden7_fastpay overlay on a fresh disposable tree.
TH=$(mktemp -d)
python3 - "$ROOT" "$TH" <<'PY'
import shutil, sys
from pathlib import Path
root, dst = Path(sys.argv[1]), Path(sys.argv[2])
ign = shutil.ignore_patterns("target", "__pycache__", "node_modules")
for name in ("Cargo.toml", "Cargo.lock"):
    shutil.copy2(root / name, dst / name)
for sub in ("crates", "programs", "v2-browser-wallet", "v2-wallet-service", "docs/v2-128/cli-wallet"):
    (dst / sub).parent.mkdir(parents=True, exist_ok=True)
    shutil.copytree(root / sub, dst / sub, ignore=ign)
PY
if python3 -B "$V/harden7/overlay.py" "$TH" >/dev/null 2>&1 \
   && python3 -B "$V/pin22/harden7_parupload.py" "$TH" >/dev/null 2>&1 \
   && python3 -B "$P/harden7_fastpay.py" "$TH" >/dev/null 2>&1 \
   && python3 -B "$V/xclient6/closure_check6.py" "$TH" --release-tree >/dev/null 2>&1; then
    ok "harden7 + harden7_parupload + harden7_fastpay overlay applies cleanly with 419 closure files unchanged"
else
    fail "harden7 + harden7_parupload + harden7_fastpay overlay"
fi
rm -rf "$TH"

echo "pin_check23: $pass passed, $failn failed"
[[ $failn -eq 0 ]]
