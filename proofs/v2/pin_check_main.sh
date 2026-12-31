#!/usr/bin/env bash
# Integrity checker for the V2-PIN-9 tree in the main layout (produced by relocate/relocate.py).
# usage: pin_check_main.sh [REPO_ROOT] [--elf-dir DIR] [--emission-dir DIR] [--wasm-dir DIR]
#   --elf-dir      directory with the five compiled ELFs (hashes from pin9/receipts/pin9-elf.tsv)
#   --emission-dir directory with the PIN-9 verifier, prover and client raw Lean emissions (pin9/pin9-raw-lean.sha256)
#   --wasm-dir     directory with the compiled production WebAssembly binary (r17/evidence/wasm-prod-r17.tsv)
# Rebuilds no program and no translation.  The layout is: Rust workspace at the repository root (programs/,
# crates/, v2-browser-wallet/, v2-wallet-service/), cli-wallet/, indexer/, tools/litesvm-rpc/,
# crates/aspis-v2-hardening/, the Lean material, replay and pin records in proofs/v2/, and the alias
# docs/v2-128 -> ../proofs/v2 (hashed receipts and tables embed that prefix).
set -uo pipefail
ROOT=$(cd "${1:-$(dirname "$0")/../..}" && pwd); if [[ $# -gt 0 && ! $1 =~ ^-- ]]; then shift; fi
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
for s in replay/replay_pin9.py replay/collect_pin9.py replay/build_manifest.py replay/SELECTION-PIN9.tsv replay/HEADLINES-PIN9.tsv replay/AuditPin9.lean replay/runs-pin9.tsv replay/axioms-pin9.tsv; do [[ -f $V/$s ]] || miss="$miss $s"; done
[[ -z $miss ]] && ok "every script and manifest named by release1 and REPLAY9 exists" || fail "missing replay files:$miss"
grep -q 'export V2="$REPO/proofs/v2"' "$V/release1/common.sh" && grep -q pin_check_main.sh "$V/release1/step_pins.sh" \
  && ok "release1/common.sh and step_pins.sh use proofs/v2 and pin_check_main.sh" || fail "release1 entry points still use the development layout"

# 2. V1-only paths and excluded notes are gone; kept V1 paths are present
python3 -B - "$ROOT" "$R" <<'PY' && ok "v1-removed.txt and private exclusions absent; v1-kept.txt present" || fail "V1 or private path lists"
import sys
from pathlib import Path
root, r = Path(sys.argv[1]), Path(sys.argv[2])
for ln in (r/"v1-removed.txt").read_text().splitlines():
    if ln.strip() and not ln.startswith("#"): assert not (root/ln).exists(), ln
assert not (root/"proofs/v2/PQZCASH-GOALS.md").exists(), "PQZCASH-GOALS.md must be excluded"
for ln in (r/"v1-kept.txt").read_text().splitlines():
    if ln.strip() and not ln.startswith("#"): assert (root/ln.split("\t")[0]).exists(), ln
PY

# 3. Rust-side files = recorded manifest; translation closure = recorded closure; PIN-7 Pool files untouched
python3 -B - "$ROOT" "$R" <<'PY' && ok "Rust-side tree equals relocate/main-files.sha256; translation closure and untouched PIN-7 Pool sources verified" || fail "Rust-side manifest or translation closure"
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
p9 = rd(r.parent/"pin9/pin9-sources.sha256")
expected_diff = {f for f in p9 if f.startswith(("crates/aspis-core/", "crates/aspis-statement/", "crates/aspis-prover/", "crates/aspis-r1-cost-probe/"))} | {
    "crates/aspis-statement/src/pool_v1/pair_forest_accounts.rs",
    "crates/aspis-r1-cost-probe/tests/aspis_one_tx_statement_binding.rs",
}
assert {f for f in set(m)|set(o) if m.get(f) != o.get(f) and not f.endswith(".md")} == expected_diff
for f, h in rd(r.parent/"vaultbump/src6.sha256").items():
    assert sha(root/f) == h, f"PIN-7 Pool file mismatch: {f}"
PY

# 4. V2-PIN-9 sources, check_pin8.py, receipts, Client R17 sources/receipts, and optional rebuilt artefacts
if bash "$V/pin_check9.sh" "$ROOT" "$@"; then
  ok "PIN-9 sources, schedule/ranks, committed receipts and requested artefacts"
else
  fail "PIN-9 sources or artefacts"
fi

R17_ARGS=()
for ((i=1; i<=$#; i++)); do
  if [[ "${!i}" == "--wasm-dir" ]]; then
    j=$((i+1))
    R17_ARGS+=("--wasm-dir" "${!j}")
  fi
done
if bash "$V/pin_check_r17.sh" "$ROOT" ${R17_ARGS[@]+"${R17_ARGS[@]}"}; then
  ok "Client R17 sources, endpoint policy, JS tests and committed receipts"
else
  fail "Client R17 sources or receipts"
fi

# 5. REPLAY9 manifest and relocated Lean source hash map
if python3 -B "$V/replay/build_manifest.py" --check >/dev/null; then
  ok "REPLAY9 manifest (3,251 modules, 46 headlines, 291 repo SHA-256) verified"
else
  fail "REPLAY9 manifest check"
fi

python3 -B - "$ROOT" "$R/replay9-lean-hashmap.tsv" <<'PY' && ok "REPLAY9 Lean hash map: all 292 relocated Lean sources byte-identical (0 import changes)" || fail "REPLAY9 Lean hash map"
import csv, hashlib, sys
from pathlib import Path
root, path = Path(sys.argv[1]), Path(sys.argv[2])
rows = list(csv.DictReader(path.open(), delimiter="\t"))
assert len(rows) == 292, len(rows)
for r in rows:
    assert r["status"] == "identical" and r["replay9_sha256"] == r["relocated_sha256"], r["relocated_path"]
    p = root / r["relocated_path"]
    assert hashlib.sha256(p.read_bytes()).hexdigest() == r["relocated_sha256"], r["relocated_path"]
PY

echo "pin_check_main: $pass passed, $failn failed"
[[ $failn -eq 0 ]]
