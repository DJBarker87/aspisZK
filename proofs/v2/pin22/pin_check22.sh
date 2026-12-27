#!/usr/bin/env bash
# Integrity checker for Client R14 (parallel proof staging and read-back verification in relayer_v2).
# R14 changes only v2-wallet-service/src/bin/relayer_v2.rs: no program, no ELF, no wallet WASM,
# and no file of the client-proof closure changes.
# Usage: pin_check22.sh [REPO_ROOT]
set -uo pipefail
ROOT=$(cd "${1:-$(dirname "$0")/../../..}" && pwd); shift || true
V=$ROOT/docs/v2-128
P=$V/pin22
pass=0; failn=0
ok() { echo "PASS $*"; pass=$((pass+1)); }
fail() { echo "FAIL $*"; failn=$((failn+1)); }
SRI=sha256-txfvMEmew0faQuxxs4T7m4ppXLzwyHhIb8C2rVtpUS8=

# 1. Client R13 (which checks R12 and PIN-6 chain) passes unchanged.
if bash "$V/pin20/pin_check20.sh" "$ROOT" "$@" >/tmp/pin_check22.$$.log 2>&1; then
    ok "pin_check20: $(tail -n 1 /tmp/pin_check22.$$.log)"
else
    fail "pin_check20: $(tail -n 1 /tmp/pin_check22.$$.log)"
fi
rm -f /tmp/pin_check22.$$.log

# 2. Recorded files and manifests exist and match.
python3 -B - "$P" <<'PY' && ok "pin22 manifests: R14 and harden7 files match recorded SHA-256" || fail "pin22 manifests"
import hashlib, sys
from pathlib import Path
p = Path(sys.argv[1])
for manifest, subdir, expected_n in (("pin22-client-r14.sha256", "files", 1), ("pin22-harden7-post.sha256", "files-harden7", 2)):
    rows = [l.split() for l in (p / manifest).read_text().splitlines() if l.strip()]
    assert len(rows) == expected_n and all(len(r[0]) == 64 for r in rows)
    for d, f in rows:
        assert hashlib.sha256((p / subdir / f).read_bytes()).hexdigest() == d, (manifest, f)
PY

# 3. Apply R12 -> R13 -> R14 on a fresh disposable tree; verify closure and programs/crates untouched.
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
snap() { (cd "$T" && find programs crates v2-browser-wallet docs/v2-128/cli-wallet Cargo.toml Cargo.lock -type f | LC_ALL=C sort | xargs shasum -a 256 | shasum -a 256); }
python3 -B "$V/pin18/v2_pin6.py" "$T" --mode client --wasm-integrity "$SRI" >/dev/null 2>&1 \
  && python3 -B "$V/pin20/v2_wallet13.py" "$T" >/dev/null 2>&1 \
  && ok "R12 + R13 overlays applied to scratch tree" || fail "R12 + R13 overlays"
BEFORE=$(snap)
if python3 -B "$P/v2_wallet14.py" "$T"; then
    ok "R14 overlay: R13 input matches pre-hash and R14 output matches pin22-client-r14.sha256"
else
    fail "R14 overlay"
fi
if python3 -B "$V/xclient6/closure_check6.py" "$T" --manifest-only; then
    ok "client-proof closure: R14 tree equals closure-sources6.sha256 (419 files unchanged)"
else
    fail "client-proof closure"
fi
[[ "$(snap)" == "$BEFORE" ]] \
  && ok "programs/, crates/, v2-browser-wallet/, cli-wallet/ and Cargo.* byte-identical before and after R14" \
  || fail "R14 touched files outside relayer_v2.rs"

# 4. Also verify PIN-7 master v5 client delta + R14 compose cleanly.
if python3 -B "$V/vaultbump/client.py" "$T" >/dev/null 2>&1; then
    ok "PIN-7 master v5 client delta composes cleanly with R14"
else
    fail "PIN-7 master v5 client delta"
fi

# 5. Verify harden7 + harden7_parupload overlay on a fresh disposable tree.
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
   && python3 -B "$P/harden7_parupload.py" "$TH" >/dev/null 2>&1 \
   && python3 -B "$V/xclient6/closure_check6.py" "$TH" --release-tree >/dev/null 2>&1; then
    ok "harden7 + harden7_parupload overlay applies cleanly with 419 closure files unchanged"
else
    fail "harden7 + harden7_parupload overlay"
fi
rm -rf "$TH"

echo "pin_check22: $pass passed, $failn failed"
[[ $failn -eq 0 ]]
