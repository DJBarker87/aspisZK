#!/bin/bash
# X7 gate (v) teeth (lane Y3's emission mutants, run by the consolidated driver every run): y3_plant.py (Y3's record,
# y3-writeorder/, unchanged) makes text mutants of the 4dceeaab48e raw emissions (read only): Pool M1-M5 (two
# reorderings, two dropped writes, a write to another account) must FAIL gate (v)'s sequence form, N1 (a local renamed)
# must pass; verifier V1-V5 must FAIL, NV1 must pass. The gate is this directory's fv_emit_gate_writeorder_seq.py with
# the frozen references. Outputs under <run>/gates/v-teeth/ (not read into gates.txt); mutant .lean copies deleted.
# Usage: fv_emit_gate_v_teeth.sh <run dir>
set -u
export PYTHONDONTWRITEBYTECODE=1
B=$(cd $(dirname $0) && pwd); O=$1; T=$O/gates/v-teeth
H=${V_TEETH_BASE:-/home/dombarker/project-offloads/future-version-20261111/x7/runs/4dceeaab48e}
rm -rf $T; mkdir -p $T; n=0; k=0
for P in pool verifier; do
  NS=$(python3 -c "import json,sys;print(json.load(open(sys.argv[1]))['ns'])" $B/fv_emit_cfg_$P.json)
  sha256sum $H/$P/aeneas/raw/$NS/Funs.lean >> $T/inputs.sha256
  python3 -I $B/y3_plant.py $H/$P/aeneas/raw/$NS $T/plant-$P $P > $T/plant-make-$P.txt 2>&1 || echo "plant-make-$P failed"
  for m in $T/plant-$P/*/; do c=$(basename $m)
    python3 -I $B/fv_emit_gate_writeorder_seq.py $B/fv_emit_cfg_$P.json $m $B/fv_emit_writeorder_ref_${P}_3d700effcab.json > $T/$c.txt 2>&1
    v=$(grep '^gate (v)' $T/$c.txt | tail -1); n=$((n+1))
    case $c in N1*|NV1*) want=pass;; *) want=FAIL;; esac
    if echo "$v" | grep -q ": $want"; then k=$((k+1)); r="as expected"; else r="NOT AS EXPECTED"; fi
    printf '%-6s %-40s expected %-4s  %s  %s\n' $P $c $want "$r" "$v"
  done
done
rm -f $T/plant-*/*/*.lean
echo "gate (v-teeth) Y3 emission mutants M1-M5, N1, V1-V5, NV1: $([ $n = 12 ] && [ $k = 12 ] && echo pass || echo FAIL) ($k of $n cases as expected)"
