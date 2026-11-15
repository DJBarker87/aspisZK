#!/bin/bash
# X7 gate (x), deposit lane decoder (round 2g): lane F3's fv_emit_gate_deposit_decoder.py (tools/aspis-emission-gates/ at
# aspis-next 80a44547ef4d5dfbd64f563be2a316db0502f61b, copied unchanged; record r2g-deposit/ part 2), run three ways:
# on this run's Pool Funs.lean with --self-test (the gate must pass and each of its four text plants must fire), and on
# a real emission of the planted source (F3's R2G-fu-plantemit-1, W/f3/r2g/runs/pe1, read only; the gate must FAIL).
# The inner outputs go to gates/x/ (not read into gates.txt); the last line is this wrapper's verdict. Reads only.
# Usage: fv_emit_gate_x_deposit.sh <run dir> <Pool raw dir>
set -u
B=$(cd $(dirname $0) && pwd); O=$1; R=$2
PLANT=${DEPOSIT_PLANT_FUNS:-/home/dombarker/project-offloads/future-version-20261111/f3/r2g/runs/pe1/pool/aeneas/raw/AspisX2/Funs.lean}
PLANT_SHA=77809a1ccb339e394ba7367cedb4fe40180488da78c4a07f7db1b4deb2e1c9f8
mkdir -p $O/gates/x; bad=0
python3 -I $B/fv_emit_gate_deposit_decoder.py $R/Funs.lean --self-test > $O/gates/x/deposit-decoder-pool.txt 2>&1; rc1=$?
echo "== on the Pool emission ($R/Funs.lean), with the self-test: exit $rc1"
grep -E '^  (ok|FAIL|fires|DOES NOT FIRE|PLANT NOT APPLIED)|^gate|^self-test|^definitions' $O/gates/x/deposit-decoder-pool.txt | sed 's/^gate (x)/inner: gate (x)/'
[ $rc1 = 0 ] && grep -q '^gate (x) deposit lane decoder: pass' $O/gates/x/deposit-decoder-pool.txt && grep -q '^self-test: pass' $O/gates/x/deposit-decoder-pool.txt || bad=1
got=$(sha256sum < $PLANT 2>/dev/null | cut -d' ' -f1)
echo "== on the planted emission $PLANT (sha256 $got, expected $PLANT_SHA): must FAIL"
if [ "$got" != "$PLANT_SHA" ]; then echo "   planted emission missing or changed"; bad=1
else
  python3 -I $B/fv_emit_gate_deposit_decoder.py $PLANT > $O/gates/x/deposit-decoder-planted-emission.txt 2>&1; rc2=$?
  grep -E '^  FAIL|^gate' $O/gates/x/deposit-decoder-planted-emission.txt | sed 's/^gate (x)/inner: gate (x)/'
  echo "   exit $rc2"
  [ $rc2 = 1 ] && grep -q '^gate (x) deposit lane decoder: FAIL' $O/gates/x/deposit-decoder-planted-emission.txt || bad=1
fi
echo "gate (x) deposit lane decoder, with its self-test and the planted emission: $([ $bad = 0 ] && echo pass || echo FAIL)"
exit $bad
