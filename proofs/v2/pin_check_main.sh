#!/usr/bin/env bash
# Integrity checker for the V2 tree in the main layout (produced by relocate/relocate.py).
# usage: pin_check_main.sh [REPO_ROOT] [--elf-dir DIR] [--lean-dir DIR]
#   --elf-dir   directory with the four compiled ELFs (hashes from pin21/pin21-elf.tsv)
#   --lean-dir  directory with the AspisV2, AspisV2Pool and AspisV2Prover emissions (hashes from pin21/pin21-lean.sha256)
# Rebuilds no program and no translation.  The layout is: Rust workspace at the repository root (programs/,
# crates/, v2-browser-wallet/, v2-wallet-service/), cli-wallet/, indexer/, tools/litesvm-rpc/,
# crates/aspis-v2-hardening/, the Lean material, replay and pin records in proofs/v2/, and the alias
# docs/v2-128 -> ../proofs/v2 (hashed receipts and tables embed that prefix).
set -uo pipefail
ROOT=$(cd "${1:-$(dirname "$0")/../..}" && pwd); shift || true
V=$ROOT/proofs/v2; R=$V/relocate
pass=0; failn=0
ok() { echo "PASS $*"; pass=$((pass+1)); }
fail() { echo "FAIL $*"; failn=$((failn+1)); }

# 1. layout
[[ -d $V && -L $ROOT/docs/v2-128 && $(cd "$ROOT/docs/v2-128" && pwd -P) == $(cd "$V" && pwd -P) ]] \
  && ok "proofs/v2 is a directory and docs/v2-128 is an alias for it" || fail "proofs/v2 or the docs/v2-128 alias is missing"
miss=""; while IFS=$'\t' read -r id dir cmd; do
  [[ -z $id || $id == \#* ]] && continue
  for s in $(grep -oE 'release1/[A-Za-z0-9_.]+\.(sh|py)|clientproof10/check\.sh|coupling15/check\.sh' <<<"$cmd"); do [[ -f $V/$s ]] || miss="$miss $s"; done
done <"$V/release1/manifest.tsv"
for s in replay.sh common.sh collect.py build_modules.py step_env.sh step_pins.sh step_pin5_base_stage.sh step_pin5_base_build.sh step_stage_inputs.sh step_complete.sh step_keys.sh; do [[ -f $V/release1/$s ]] || miss="$miss release1/$s"; done
[[ -z $miss ]] && ok "every script named by release1/manifest.tsv exists" || fail "missing replay scripts:$miss"
grep -q 'export V2="$REPO/proofs/v2"' "$V/release1/common.sh" && grep -q pin_check_main.sh "$V/release1/step_pins.sh" \
  && ok "release1/common.sh and step_pins.sh use proofs/v2 and pin_check_main.sh" || fail "release1 entry points still use the development layout"

# 2. V1-only paths are gone, kept V1 paths are present
python3 -B - "$ROOT" "$R" <<'PY' && ok "v1-removed.txt: every path absent; v1-kept.txt: every path present" || fail "V1 path lists"
import sys
from pathlib import Path
root, r = Path(sys.argv[1]), Path(sys.argv[2])
for ln in (r/"v1-removed.txt").read_text().splitlines():
    if ln.strip() and not ln.startswith("#"): assert not (root/ln).exists(), ln
for ln in (r/"v1-kept.txt").read_text().splitlines():
    if ln.strip() and not ln.startswith("#"): assert (root/ln.split("\t")[0]).exists(), ln
PY

# 3. Rust-side files = recorded manifest; translation closure = recorded closure
python3 -B - "$ROOT" "$R" <<'PY' && ok "Rust-side tree equals relocate/main-files.sha256; translation closure equals closure-sources-main.sha256 and differs from closure-sources6.sha256 in the master codec, a test comment and Markdown files" || fail "Rust-side manifest or translation closure"
import hashlib, sys
from pathlib import Path
root, r = Path(sys.argv[1]), Path(sys.argv[2])
ROOTS = ["Cargo.toml", "Cargo.lock", "crates", "programs", "v2-browser-wallet", "v2-wallet-service", "cli-wallet",
         "tools/litesvm-rpc", "indexer", "demo-solflare-browser/vendor"]
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def files(sub):
    p = root/sub
    return [p] if p.is_file() else [q for q in p.rglob("*") if q.is_file() and not q.is_symlink() and "/target/" not in q.as_posix()]
got = {f.relative_to(root).as_posix(): sha(f) for s in ROOTS for f in files(s)}
want = {}
for ln in (r/"main-files.sha256").read_text().splitlines():
    h, f = ln.split(maxsplit=1); want[f] = h
bad = sorted(f for f in set(got)|set(want) if got.get(f) != want.get(f))
assert not bad, bad[:10]
cl = {"Cargo.toml": sha(root/"Cargo.toml")}
for c in ("crates/aspis-core", "crates/aspis-statement", "crates/aspis-prover", "crates/aspis-r1-cost-probe"):
    for f in files(c): cl[f.relative_to(root).as_posix()] = sha(f)
def rd(p):
    d = {}
    for ln in p.read_text().splitlines():
        if ln.strip(): h, f = ln.split(maxsplit=1); d[f.strip()] = h
    return d
m = rd(r/"closure-sources-main.sha256"); o = rd(r.parent/"xclient6/closure-sources6.sha256")
assert cl == m, sorted(f for f in set(cl)|set(m) if cl.get(f) != m.get(f))[:5]
assert {f for f in set(m)|set(o) if m.get(f) != o.get(f) and not f.endswith(".md")} == {"crates/aspis-statement/src/pool_v1/pair_forest_accounts.rs", "crates/aspis-r1-cost-probe/tests/aspis_one_tx_statement_binding.rs"}
PY

# Compare the relocated sources and optional artefacts against the program pin.
if python3 -I "$V/pin21/check.py" "$ROOT" "$@" && python3 -I "$V/pin21/audit.py"; then
  ok "PIN-7 sources and requested artefacts"
else
  fail "PIN-7 sources or artefacts"
fi
echo "pin_check_main: $pass passed, $failn failed"
[[ $failn -eq 0 ]]
