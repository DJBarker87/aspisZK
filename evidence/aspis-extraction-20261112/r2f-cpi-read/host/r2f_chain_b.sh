#!/bin/bash
# Lane R2F chain B: the X7 emission driver (lane copy W/r2f/x7/bin, outputs under W/r2f/x7/runs) on the round 2f tree:
# emission of both programs, native compile, every gate, tables, SBF builds; then the stack comparison against X7's
# frozen SBF run (read only; the driver's --ref reads only below W/r2f/x7/runs, and no symlink is made).
set -u
W=/home/dombarker/project-offloads/future-version-20261111
cd $W
T=r2f/src-17ac974ab2e; L=r2f-17ac974ab2e
bash r2f/x7/bin/fv_emit_candidate.sh $T $L
echo "driver exit $?"
O=$W/r2f/x7/runs/$L
python3 -I $W/r2f/x7/bin/fv_emit_stack.py $W/x7/runs/frz-3d700effcabe/sbf $O/sbf $O > $O/stack-compare.tsv 2> $O/stack-compare.err
echo "stack compare exit $?"
cat $O/gates.txt
echo R2F-CHAIN-B-DONE
