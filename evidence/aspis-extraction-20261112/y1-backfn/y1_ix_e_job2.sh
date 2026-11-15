#!/bin/bash
# Y1, rule E2's mechanical shared-only exemption and provisional keeps (lead, 15 November). Emits the third plant batch
# (m9-m11: generic helpers of a crate Charon never includes, instantiated with T = &mut u32), runs
# fv_emit_gate_iterwalk.py with y1_keeps.txt on every planted LLBC of the three batches, and on the verifier and Pool
# LLBCs of the head 0e08c52c3ca with and without the keeps file. Runs INSIDE one fv_slot.sh scope; writes only under
# <out dir>. Usage: y1_ix_e_job2.sh <out dir> <plant-1 dir> <plant2-1 dir> <libtypes.tsv>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
B=$(cd $(dirname $0) && pwd); O=$1; P1=$2; P2=$3; LIB=$4
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O/plants $O/head
bash $B/y1_plant.sh $B/y1_plant $O/plant3 entries-3.txt > $O/plant3.log 2>&1; echo "plant3 exit $?"
python3 -I $B/y1_plant_table.py $O/plant3 $LIB $O/plant3-gate-ix > $O/plant3-table.tsv 2> $O/plant3-table.err
printf '# empty\n' > $O/nokeeps.txt
sha256sum $B/fv_emit_gate_iterwalk.py $B/y1_keeps.txt $B/y1_plant.sh $B/y1_plant/opaque/src/lib.rs > $O/inputs.sha256
for L in $P1/*/*/out.llbc $P2/plant/*/*/out.llbc $O/plant3/*/*/out.llbc; do
  [ -f $L ] || continue
  d=$(dirname $L); t=$(basename $(dirname $d))-$(basename $d)
  python3 -I $B/fv_emit_gate_iterwalk.py $L y1_plant --keeps $B/y1_keeps.txt --label $t > $O/plants/$t.tsv 2>&1
done
H=$W/sc-x7gates/x7/runs/0e08c52c3ca
for P in verifier pool; do
  L=$H/$P/charon/out.llbc; sha256sum $L >> $O/head/llbc.sha256
  python3 -I $B/fv_emit_gate_iterwalk.py $L aspis_ --keeps $B/y1_keeps.txt --label 0e08c52c3ca-$P > $O/head/$P.keeps.tsv 2>&1
  python3 -I $B/fv_emit_gate_iterwalk.py $L aspis_ --keeps $O/nokeeps.txt --label 0e08c52c3ca-$P-nokeeps > $O/head/$P.nokeeps.tsv 2>&1
  tail -1 $O/head/$P.keeps.tsv; tail -1 $O/head/$P.nokeeps.tsv
done
