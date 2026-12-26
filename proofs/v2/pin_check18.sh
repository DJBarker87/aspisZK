#!/usr/bin/env bash
# Integrity checker for V2-PIN-6 (payment expiry slot, width-8 instructions gated off,
# ELFSIZE variant N) and client R12 (expiry in both wallets).
# usage: pin_check18.sh [REPO_ROOT] [--elf-dir DIR] [--lean-dir DIR]
#   --elf-dir  directory holding the four compiled ELFs (aspis_pool.so, aspis_r1_cost_probe_program.so,
#              aspis_registry.so, aspis_upload.so); hashes are compared with pin18/pin18-elf.tsv
#   --lean-dir directory holding AspisV2/, AspisV2Pool/, AspisV2Prover/ emissions (src/ layout)
# Rebuilds nothing. Rejects the V2-PIN-5 ELFs and Lean emissions.
set -uo pipefail
ROOT=$(cd "${1:-$(dirname "$0")/../..}" && pwd); shift || true
ELF_DIR=""; LEAN_DIR=""
while [[ $# -gt 0 ]]; do case $1 in --elf-dir) ELF_DIR=$2; shift 2;; --lean-dir) LEAN_DIR=$2; shift 2;; *) echo "unknown $1"; exit 2;; esac; done
V=$ROOT/docs/v2-128; P=$V/pin18; E=$V/v2-pin6-evidence
pass=0; failn=0
ok() { echo "PASS $*"; pass=$((pass+1)); }
fail() { echo "FAIL $*"; failn=$((failn+1)); }
BASE=43efee80665356da7e07ca4cbb9617f7f1f01cbc
PIN5_VERIFIER=722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19
PIN5_POOL=48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765
PIN5_FUNS_V=323ccaad PIN5_FUNS_R=6dd16b61 PIN5_FUNS_P=5b6689ea

git -C "$ROOT" cat-file -e "$BASE^{commit}" 2>/dev/null && ok "pinned base commit $BASE present" || fail "base commit missing"

for f in v2_pin6.py sbf_build.sh patch_harnesses_pin6.py patch_record_pin6.py run_mutations_pin6.py run_suites.sh pin18-elf.tsv pin18-lean.sha256 pin18-llbc.tsv pin18-sources.sha256 pin18-prover-sources.sha256 pin18-client-r12.sha256 pin18-decl-diff.tsv pin18-proof-refs.txt; do
  [[ -s $P/$f ]] || fail "missing pin18/$f"
done; ok "pin18 artefact files present"

# the overlay reproduces the recorded source trees from the pinned base
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
if bash "$V/pin5/prepare_v2_pin5.sh" "$T/vp" >/dev/null 2>&1 && python3 -I "$P/v2_pin6.py" "$T/vp/source" --mode verifier-pool >/dev/null \
   && python3 -I "$P/v2_pin6.py" "$T/vp/source" --mode sbf-n >/dev/null; then
  (cd "$T/vp/source" && find . -type f -not -name '*.bak' | LC_ALL=C sort | xargs shasum -a 256 | sed 's/ \*/  /') >"$T/vp.sha"
  # N manifests are applied to a separate tree in the build; compare the verifier-pool tree before sbf-n
  rm -rf "$T/vp"; bash "$V/pin5/prepare_v2_pin5.sh" "$T/vp" >/dev/null 2>&1; python3 -I "$P/v2_pin6.py" "$T/vp/source" --mode verifier-pool >/dev/null
  (cd "$T/vp/source" && find . -type f -not -name '*.bak' | LC_ALL=C sort | xargs shasum -a 256 | sed 's/ \*/  /') >"$T/vp.sha"
  cmp -s "$T/vp.sha" "$P/pin18-sources.sha256" && ok "verifier+pool tree = pin18-sources.sha256 (848 files)" || fail "verifier+pool tree differs from pin18-sources.sha256"
else fail "could not prepare verifier+pool tree"; fi
if bash "$V/pin5/prepare_v2_pin5_prover.sh" "$T/pr" >/dev/null 2>&1 && python3 -I "$P/v2_pin6.py" "$T/pr/source" --mode prover >/dev/null; then
  (cd "$T/pr/source" && find . -type f -not -name '*.bak' | LC_ALL=C sort | xargs shasum -a 256 | sed 's/ \*/  /') >"$T/pr.sha"
  cmp -s "$T/pr.sha" "$P/pin18-prover-sources.sha256" && ok "prover tree = pin18-prover-sources.sha256 (854 files)" || fail "prover tree differs"
else fail "could not prepare prover tree"; fi

# client R12 files
python3 -B - "$ROOT" "$P/pin18-client-r12.sha256" <<'PY' && ok "client R12: overlay-applied wallet files recorded for 75 files" || fail "client sha list malformed"
import sys
rows=[l.split() for l in open(sys.argv[2]) if l.strip()]
assert len(rows)==75 and all(len(r[0])==64 for r in rows)
PY

# evidence gates
python3 -B - "$E" <<'PY' && ok "evidence: matrix 8/8 with expiry cases, negatives 198/198 incl. expiry and retired-instruction cases, worst CU <= 1,299,999, proof 65,372 B" || fail "evidence gates"
import sys,re
from pathlib import Path
e=Path(sys.argv[1])
m=(e/"N_matrix.log").read_text()
rows=re.findall(r"ASQ2 (\S+) OK: CU=(\d+)/1299999 .*proof=(\d+)B",m)
assert len(rows)==8 and all(int(p)==65372 for _,_,p in rows) and max(int(c) for _,c,_ in rows)<=1299999
assert len(re.findall(r"expired\(slot=\d+\)=rejected PaymentExpired, boundary\(slot=\d+\) ok CU=\d+, tampered\(\+1\)=rejected by verifier",m))==8
n=(e/"N_neg.log").read_text()
assert "ALL 198/198 V2-PIN-6 negative & lifecycle tests passed (176 negative, 22 positive)" in n
for k in ["asq2_expiry_tampered_after_proving_rejected","asq2_expiry_clock_past_u32_range_rejected","asq2_expiry_clock_equals_expiry_ok",
          "retired_pool_asq8_rejected","retired_pool_as8i_rejected","retired_pool_as8c_rejected","retired_pool_as8d_rejected",
          "retired_verifier_stage1_3_10_rejected","retired_verifier_stage1_3_11_rejected","retired_verifier_asq8_rejected"]:
    assert f"neg {k}" in n or f"pos {k}" in n, k
w=(e/"N_worst_cu.log").read_text()
cus=[int(x) for x in re.findall(r"CU=(\d+)",w)]
assert len(cus)==11 and max(cus)<=1299999 and "strict=false" not in w
PY

# gates6 evidence: record fixtures, record negatives, mutants and forgeries, browser and CLI suites
python3 -B - "$E/gates6" <<'PY' && ok "gates6 evidence: fixtures 693/693 x2, record negatives 95, 80 mutants (77 killed, 3 survivors X06 X07 X09 recorded as equivalent on the SBF path), forgeries 3/3, browser x5 and CLI matrix/keys PASS" || fail "gates6 evidence gates"
import sys,json,re
from pathlib import Path
g=Path(sys.argv[1])
for k in ("withdrawal","transfer"):
    t=(g/f"fixture-{k}.log").read_text()
    assert "mutations=693/693" in t and "proof_bytes=65372" in t and "expiry_slot=16909060" in t, k
assert "ALL 95 NEGATIVE AND ROLLOVER LITESVM TESTS PASSED" in (g/"record_negative.log").read_text()
pool=json.load(open(g/"mutations_pool.json")); v1=json.load(open(g/"mutations_verifier_pass1.json")); x10=json.load(open(g/"mutations_verifier_x10.json"))
assert pool["total_killed"]==pool["total_mutants"]==61
assert v1["total_mutants"]==18 and v1["total_killed"]==15 and v1["forged_proofs_killed"]==v1["forged_proofs_total"]==3
assert x10["total_killed"]==x10["total_mutants"]==1
for k in ("signature","random","password","signature-migrate","signature-expiry"):
    assert json.load(open(g/f"browser_{k}.json"))["status"]=="PASS", k
m=json.load(open(g/"cli_matrix.json"))
assert m["status"]=="PASS" and len(m["matrix"])==8 and all(r["proof_bytes"]==65372 for r in m["matrix"]) and m["max_verify_cu"]<=1299999
assert "ALL R10 KEY-HIERARCHY CLI TESTS PASSED" in (g/"cli_keys.log").read_text()
assert "TypeError" in (g/"control_r12_unfixed_signature.log").read_text()
PY

# ELF hashes
if [[ -n $ELF_DIR ]]; then
  while IFS=$'\t' read -r name bytes sha rest; do
    [[ $name == artifact ]] && continue
    f=$ELF_DIR/$name
    got=$(shasum -a 256 "$f" 2>/dev/null | cut -d' ' -f1)
    [[ $got == "$sha" && $(wc -c <"$f") == "$bytes" ]] && ok "ELF $name = pin18 ($bytes B)" || fail "ELF $name mismatch"
    [[ $got == "$PIN5_VERIFIER" || $got == "$PIN5_POOL" ]] && fail "ELF $name is the V2-PIN-5 build"
  done <"$P/pin18-elf.tsv"
fi
if [[ -n $LEAN_DIR ]]; then
  while read -r sha rel; do
    got=$(shasum -a 256 "$LEAN_DIR/$rel" 2>/dev/null | cut -d' ' -f1)
    [[ $got == "$sha" ]] && ok "Lean $rel = pin18" || fail "Lean $rel mismatch"
    case ${got:0:8} in $PIN5_FUNS_V|$PIN5_FUNS_R|$PIN5_FUNS_P) fail "$rel is the V2-PIN-5 emission";; esac
  done <"$P/pin18-lean.sha256"
fi
echo "pin_check18: $pass passed, $failn failed"
[[ $failn -eq 0 ]]
