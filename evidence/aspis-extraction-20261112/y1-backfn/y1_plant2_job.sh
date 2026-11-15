#!/bin/bash
# Y1 second plant batch (lead, 15 November): emit the m* functions of y1_plant/ (entries-2.txt) with y1_plant.sh, then
# on every planted LLBC run the X7 scans unchanged from W/x7/bin (gate iii's name scan fv_x1b_mutiter.py, gates iii'
# and iv' fv_emit_gate_types.py iter/state), and gate (ix) with --llbc through y1_plant_table.py. Runs INSIDE one
# fv_slot.sh scope; writes only under <out dir>. Usage: y1_plant2_job.sh <out dir> <libtypes.tsv>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
B=$(cd $(dirname $0) && pwd); O=$1; LIB=$2; X=$W/x7/bin
test ! -e $O || { echo "exists: $O"; exit 2; }
bash $B/y1_plant.sh $B/y1_plant $O/plant entries-2.txt > $O.plant.log 2>&1; echo "plant exit $?"
mkdir -p $O/scans
sha256sum $X/fv_x1b_mutiter.py $X/fv_emit_gate_types.py $X/fv_x1b_llbc.py $B/fv_emit_gate_backfn.py $B/y1_plant_table.py > $O/scans/tools.sha256
for L in $O/plant/*/*/out.llbc; do
  t=$(echo $L | sed "s|$O/plant/||; s|/out.llbc||; s|/|-|")
  python3 -I $X/fv_x1b_mutiter.py $L y1_plant > $O/scans/$t.mutiter.tsv 2>&1
  python3 -I $X/fv_emit_gate_types.py iter $L y1_plant > $O/scans/$t.types-iter.tsv 2>&1
  python3 -I $X/fv_emit_gate_types.py state $L y1_plant > $O/scans/$t.types-state.tsv 2>&1
done
python3 -I $B/y1_plant_table.py $O/plant $LIB $O/gate-ix > $O/plant-table.tsv 2> $O/plant-table.err; echo "table exit $?"
cat $O/plant-table.tsv
