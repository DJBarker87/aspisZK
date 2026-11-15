#!/bin/bash
# Y1, rules E1-E3 (fv_emit_gate_iterwalk.py) on the planted LLBCs of both batches (teeth), then on the verifier and
# Pool LLBCs of the head 0e08c52c3ca (Stream C's emission); and the privacy lead's typegate_llbc.py (copied unchanged
# from codex/pv-aspis-rev2b-20261112 d56f70c663e) on the same two LLBCs. E2 runs twice: strict (no --keeps) and with
# y1_keeps.txt. Runs INSIDE one fv_slot.sh scope; writes only under <out dir>.
# Usage: y1_ix_e_job.sh <out dir> <plant-1 dir> <plant2-1 dir>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
B=$(cd $(dirname $0) && pwd); O=$1; P1=$2; P2=$3
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O/plants $O/head
sha256sum $B/fv_emit_gate_iterwalk.py $B/y1_keeps.txt $B/pvtypegate/typegate_llbc.py > $O/inputs.sha256
for L in $P1/plant/*/*/out.llbc $P1/*/*/out.llbc $P2/plant/*/*/out.llbc; do
  [ -f $L ] || continue
  d=$(dirname $L); t=$(basename $(dirname $d))-$(basename $d)
  python3 -I $B/fv_emit_gate_iterwalk.py $L y1_plant --label $t > $O/plants/$t.strict.tsv 2>&1
  python3 -I $B/fv_emit_gate_iterwalk.py $L y1_plant --keeps $B/y1_keeps.txt --label $t > $O/plants/$t.keeps.tsv 2>&1
done
H=$W/sc-x7gates/x7/runs/0e08c52c3ca
for P in verifier pool; do
  L=$H/$P/charon/out.llbc; sha256sum $L >> $O/head/llbc.sha256
  /usr/bin/time -v -o $O/head/$P.iterwalk.time python3 -I $B/fv_emit_gate_iterwalk.py $L aspis_ --label 0e08c52c3ca-$P-strict > $O/head/$P.iterwalk-strict.tsv 2>&1
  python3 -I $B/fv_emit_gate_iterwalk.py $L aspis_ --keeps $B/y1_keeps.txt --label 0e08c52c3ca-$P-keeps > $O/head/$P.iterwalk-keeps.tsv 2>&1
  tail -1 $O/head/$P.iterwalk-strict.tsv; tail -1 $O/head/$P.iterwalk-keeps.tsv
  /usr/bin/time -v -o $O/head/$P.typegate.time python3 -I $B/pvtypegate/typegate_llbc.py $L --json $O/head/$P.typegate.json > $O/head/$P.typegate.tsv 2> $O/head/$P.typegate.err
  echo "typegate $P exit $?: $(grep -c HIT $O/head/$P.typegate.tsv) HIT lines"
done
