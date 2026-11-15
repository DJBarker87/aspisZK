#!/bin/bash
set -u
W=/home/dombarker/project-offloads/future-version-20261111; B=$W/x7/bin.calls-try; O=$W/y1/final/runs/pin-677d4b17d78; OUT=$W/lead/g5calls
rc=0
for P in verifier pool; do
  CF=$B/fv_emit_cfg_$P.json; NS=$(python3 -c "import json,sys;print(json.load(open(sys.argv[1]))[\"ns\"])" $CF); R=$O/$P/aeneas/raw/$NS
  python3 -I $B/fv_emit_gate_writeorder_seq.py $CF $R $B/fv_emit_writeorder_ref_${P}_3d700effcab.json > $OUT/v-writeorder-seq-calls-$P.txt 2>&1; r=$?; echo "$P exit $r"; [ $r -ne 0 ] && rc=1
done
exit $rc
