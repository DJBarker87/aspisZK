#!/usr/bin/env bash
# Integrity checker for client R13 (payment splitting in both wallets, 900-slot default expiry window).
# R13 changes wallet files only: no program, no ELF and no file of the client-proof closure.
# usage: pin_check20.sh [REPO_ROOT] [--elf-dir DIR] [--lean-dir DIR]
# Two layouts.  Development layout (docs/v2-128 is a directory): runs pin_check19, applies the R12 and R13 overlays to a copy
# and compares.  Main layout (proofs/v2 exists, produced by relocate/relocate.py): compares the wallet files in place with
# the recorded lists; the programs, crates and the translation closure are covered by pin_check_main.sh, which is run first.
set -uo pipefail
ROOT=$(cd "${1:-$(dirname "$0")/../../..}" && pwd); shift || true
MAIN=0; [[ -d $ROOT/proofs/v2 && -L $ROOT/docs/v2-128 ]] && MAIN=1
if [[ $MAIN == 1 ]]; then V=$ROOT/proofs/v2; else V=$ROOT/docs/v2-128; fi
P=$V/pin20
pass=0; failn=0
ok() { echo "PASS $*"; pass=$((pass+1)); }
fail() { echo "FAIL $*"; failn=$((failn+1)); }
SRI=sha256-txfvMEmew0faQuxxs4T7m4ppXLzwyHhIb8C2rVtpUS8=   # wasm sha256 b717ef30...512f, unchanged from R12

# 1. the programs and the PIN-6 chain are unchanged (pin_check19 includes pin_check18 and the R12 closure checks;
#    in the main layout pin_check_main.sh is the corresponding checker)
if [[ $MAIN == 1 ]]; then CHK=pin_check_main.sh; else CHK=pin_check19.sh; fi
if bash "$V/$CHK" "$ROOT" "$@" >/tmp/pin_check20.$$.log 2>&1; then ok "${CHK%.sh}: $(tail -n 1 /tmp/pin_check20.$$.log)"
else fail "${CHK%.sh}: $(tail -n 1 /tmp/pin_check20.$$.log)"; fi
rm -f /tmp/pin_check20.$$.log

# 2. the pinned files exist and the recorded lists are well formed
for f in v2_wallet13.py pin20-client-r12-pre.sha256 pin20-client-r13.sha256; do [[ -s $P/$f ]] || fail "missing pin20/$f"; done
python3 -B - "$P" <<'PY' && ok "pin20 lists: every R13 wallet file is present under pin20/files and matches its recorded hash" || fail "pin20 lists"
import sys,hashlib
from pathlib import Path
p=Path(sys.argv[1])
rows=[l.split() for l in (p/"pin20-client-r13.sha256").read_text().splitlines() if l.strip()]
assert len(rows)==13 and all(len(r[0])==64 for r in rows)
for d,f in rows: assert hashlib.sha256((p/"files"/f).read_bytes()).hexdigest()==d,f
PY

if [[ $MAIN == 1 ]]; then
# 3. main layout: the 13 R13 files and the R12 files that R13 does not replace are in place with their recorded hashes
python3 -B - "$ROOT" "$P" "$V/pin18/pin18-client-r12.sha256" <<'PY' && ok "client files in place: R13 and PIN-7 client files match the recorded hashes (v2-wallet-service/Cargo.toml up to its one hardening path)" || fail "client files differ from the recorded R12/R13 lists"
import hashlib, sys
from pathlib import Path
root, p, r12 = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
MOVES = (("docs/v2-128/cli-wallet/", "cli-wallet/"), ("docs/v2-128/wallet/litesvm-rpc/", "tools/litesvm-rpc/"),
         ("docs/v2-128/hardening/", "crates/aspis-v2-hardening/"), ("docs/v2-128/indexer/", "indexer/"))
def where(f):
    for a, b in MOVES:
        if f.startswith(a): return root/(b + f[len(a):])
    return root/f
def rd(q): return {l.split()[1].strip(): l.split()[0] for l in q.read_text().splitlines() if l.strip()}
r13, old = rd(p/"pin20-client-r13.sha256"), rd(r12)
assert len(r13) == 13
delta = rd(p.parent/"pin21/client-delta.sha256")
assert len(delta) == 4
for f, h in delta.items():
    assert f in r13 or f in old, f
    (r13 if f in r13 else old)[f] = h
for f, h in r13.items(): assert hashlib.sha256(where(f).read_bytes()).hexdigest() == h, f
n = 0
for f, h in old.items():
    if f in r13: continue            # replaced by R13: the R12 entry is superseded
    data = where(f).read_bytes()
    if f == "v2-wallet-service/Cargo.toml":   # the recorded manifest names the hardening crate at its development path
        a, b = b'path = "../crates/aspis-v2-hardening"', b'path = "../docs/v2-128/hardening"'
        assert data.count(a) == 1; data = data.replace(a, b)
    assert hashlib.sha256(data).hexdigest() == h, f
    n += 1
print(n, "R12 files unchanged by R13")
PY
else
# 3. R12 (overlay on the pinned base) + the R13 overlay reproduces the recorded R13 hashes, and the closure is untouched
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
python3 - "$ROOT" "$T" <<'PY'
import shutil,sys
from pathlib import Path
root,dst=Path(sys.argv[1]),Path(sys.argv[2])
ign=shutil.ignore_patterns("target","__pycache__","node_modules")
shutil.copy2(root/"Cargo.toml",dst/"Cargo.toml")
for sub in ("crates","programs","v2-browser-wallet","v2-wallet-service","docs/v2-128/cli-wallet","docs/v2-128/wallet/litesvm-rpc"):
    (dst/sub).parent.mkdir(parents=True,exist_ok=True)
    shutil.copytree(root/sub,dst/sub,ignore=ign)
PY
if python3 -B "$V/pin18/v2_pin6.py" "$T" --mode client --wasm-integrity "$SRI" >/dev/null 2>&1; then ok "client R12 overlay applied to the tree"; else fail "client R12 overlay"; fi
snap() { (cd "$T" && find programs crates Cargo.toml -type f | LC_ALL=C sort | xargs shasum -a 256 | shasum -a 256); }
BEFORE=$(snap)
if python3 -B "$P/v2_wallet13.py" "$T"; then ok "R13 overlay: R12 inputs match pin20-client-r12-pre.sha256 and outputs match pin20-client-r13.sha256"; else fail "R13 overlay"; fi
if python3 -B "$V/xclient6/closure_check6.py" "$T" --manifest-only; then ok "client-proof closure: R13 tree equals closure-sources6.sha256 (no closure file differs from R12)"; else fail "client-proof closure differs from R12"; fi
# the R13 overlay touches neither programs nor crates
[[ "$(snap)" == "$BEFORE" ]] && ok "programs/, crates/ and Cargo.toml are byte-identical before and after the R13 overlay (no on-chain change)" || fail "R13 overlay touched programs, crates or Cargo.toml"

fi

# 4. default expiry window 900 in both wallets, flag kept
if [[ $MAIN == 1 ]]; then W=$ROOT; CLI=$ROOT/cli-wallet; else W=$T; CLI=$T/docs/v2-128/cli-wallet; fi
grep -q 'unwrap_or(900)' "$CLI/src/main.rs" && grep -q 'unwrap_or(900)' "$W/v2-browser-wallet/src/bin/wallet_v2.rs" \
  && grep -q 'DEFAULT_EXPIRY_WINDOW_SLOTS=900' "$W/v2-browser-wallet/web/expiry.js" && grep -q -- '--expiry-window' "$CLI/src/main.rs" \
  && ok "default expiry window is 900 slots in the CLI, wallet_v2 and the browser; --expiry-window kept" || fail "expiry default"
grep -q "WASM_INTEGRITY='$SRI'" "$W/v2-browser-wallet/web/flow-worker.js" && ok "WASM_INTEGRITY unchanged (wasm sha256 b717ef30...)" || fail "WASM_INTEGRITY"
echo "pin_check20: $pass passed, $failn failed"
[[ $failn -eq 0 ]]
