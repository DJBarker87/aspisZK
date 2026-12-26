#!/usr/bin/env bash
# Integrity checker for the V2-PIN-6 proof chain (REDO6): it runs pin_check18 (PIN-6 sources, ELF hashes,
# evidence gates, client R12 file list) and then checks that the Lean side is retargeted from PIN-5 to PIN-6
# in the same way: the compiled-module manifest differs from the PIN-5 manifest in exactly the five emitted
# files, the client closure (R12) matches the recorded list in every mode, and no chain script still carries a
# PIN-5 translation hash.
# usage: pin_check19.sh [REPO_ROOT] [--elf-dir DIR] [--lean-dir DIR]
set -uo pipefail
ROOT=$(cd "${1:-$(dirname "$0")/../..}" && pwd); shift || true
V=$ROOT/docs/v2-128
pass=0; failn=0
ok() { echo "PASS $*"; pass=$((pass+1)); }
fail() { echo "FAIL $*"; failn=$((failn+1)); }

if bash "$V/pin_check18.sh" "$ROOT" "$@" >/tmp/pin_check19.$$.log 2>&1; then ok "pin_check18: $(tail -n 1 /tmp/pin_check19.$$.log)"
else fail "pin_check18: $(tail -n 1 /tmp/pin_check19.$$.log)"; fi
rm -f /tmp/pin_check19.$$.log

# compiled-module manifest: PIN-6 differs from PIN-5 in exactly the five emitted files
python3 -B - "$V/port5b/compiled.sha256" "$V/port5b/compiled6.sha256" <<'PY' && ok "compiled6.sha256 differs from compiled.sha256 in exactly the five PIN-6 emitted files and the four model files (P10/Public.lean, Priv/P15/NonVacuity.lean, d1inst/TClient.lean, d1inst/WClient.lean) that carry the expiry field" || fail "compiled6.sha256 differences"
import sys
def rd(p):
    d={}
    for l in open(p):
        if l.strip():
            h,f=l.split(None,1); d[f.strip()]=h
    return d
a,b=rd(sys.argv[1]),rd(sys.argv[2])
assert set(a)==set(b),(set(a)^set(b))
diff=sorted(k for k in a if a[k]!=b[k])
want=sorted(["AspisV2/Funs.lean","AspisV2/Types.lean","AspisV2/FunsExternal.lean","AspisV2Prover/Funs.lean","AspisV2Prover/Types.lean",
             "P10/Public.lean","Priv/P15/NonVacuity.lean","d1inst/TClient.lean","d1inst/WClient.lean"])
assert diff==sorted(want),(diff,want)
PY

# the chain scripts carry no PIN-5 translation hash
CHAIN="funds10 funds11 funds12 complete compose compose4 compose5 compose6 couple12 coupling12 clientproof10 link10 keysproof unify10 expiry6 release1 replay"
bad=""; for d in $CHAIN; do [[ -d $V/$d ]] || continue
  bad="$bad $(grep -rlE '323ccaad|6dd16b61|5b6689ea|ba86a34a' "$V/$d" --include='*.py' --include='*.sh' --include='*.lean' 2>/dev/null | grep -v '/release1/results/')"; done
bad=$(echo $bad)
[[ -z $bad ]] && ok "no PIN-5 translation hash in the PIN-6 chain scripts" || fail "PIN-5 hash literal in: $bad"

# client R12 closure
for m in "" "--release-tree" "--client-apply"; do
  if python3 -B "$V/xclient6/closure_check6.py" "$ROOT" $m >/dev/null 2>&1; then ok "closure_check6 ${m:-(prover overlay)}"; else fail "closure_check6 $m"; fi
done
echo "pin_check19: $pass passed, $failn failed"
[[ $failn -eq 0 ]]
