#!/bin/bash
# Lane R2F chain D, fix of round 2f (093bd37aef4): the X7 emission driver (lane copy W/r2f/x7/bin with the Pool config
# naming the five CPI read boundaries; the copy as used for 17ac974ab2e is kept in W/r2f/x7/bin-17ac974ab2e) on the
# fix's tree: emission of both programs, native compile, every gate, tables, SBF builds; then the stack comparison
# against X7's frozen SBF run (read only). The gates are run again later in a --post phase, after the lane's gate
# scripts for the fix are in place.
set -u
W=/home/dombarker/project-offloads/future-version-20261111
cd $W
T=r2f/src-093bd37aef4; L=r2f-093bd37aef4
bash r2f/x7/bin/fv_emit_candidate.sh $T $L
echo "driver exit $?"
O=$W/r2f/x7/runs/$L
python3 -I $W/r2f/x7/bin/fv_emit_stack.py $W/x7/runs/frz-3d700effcabe/sbf $O/sbf $O > $O/stack-compare.tsv 2> $O/stack-compare.err
echo "stack compare exit $?"
cat $O/gates.txt
echo R2F-CHAIN-D-DONE
