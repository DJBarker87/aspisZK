#!/bin/bash
# Lane R2G (runs INSIDE fv_slot.sh): the round 2g Pool against the round 2f Pool, every run in LiteSVM 0.16.0
# (agave 4.2.1) with F3's tools (unchanged) and R2F's LiteSVM comparison (W/r2f/bin, read only):
#   sbf     f3_pool_sbf: recorded Aspis and PIN2 initialize/deposits/checkpoints/settlements, constructed deposits into
#           lanes holding 1, 3, 254, 255 (rollover) leaves and the negative; 2f in the "deployed" slot, 2g in the third
#   heap    the same runs with the heap-probe builds in the "deployed" slot (2f, then 2g)
#   seq     f3_pool_seq: initialize, 256 deposits into lane 2 (0..255 leaves), checkpoint; 19 accounts after every step
#   worst   one_tx_worst (trace build, fixture proofs, the given verifier): settlements at 0, 1, 3, 254, 255 leaves
#   litesvm R2F's r2f_litesvm.sh (F2's replay and specs): 24 initialize/deposit/checkpoint cases, compute side by side
# Usage: r2g_cmp2.sh <label> <base pool.so> <round pool.so> <base heap pool.so> <round heap pool.so> <source revision> <verifier.so>
# (r2g_cmp.sh with the verifier ELF as a parameter: the head verifier after round 2h is 02ce4424..., not 33d66a28...)
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; L=$1; PF=$2; PG=$3; HF=$4; HG=$5; REV=$6
R=$F/r2g/runs/$L; mkdir -p $R/steps; ST=$R/steps.txt
step() { local n=$1; shift; local t0=$(date +%s); /usr/bin/time -v -o $R/steps/$n.time "$@" > $R/steps/$n.out 2> $R/steps/$n.err; local rc=$?
  echo "$n exit $rc; wall $(( $(date +%s) - t0 )) s; peak rss kB $(grep 'Maximum resident' $R/steps/$n.time | awk '{print $NF}')" >> $ST; return $rc; }
VER=$7
INS=$F/out/F3-d7-hd-f3/artifacts/aspis_pool.so
PIN2=$W/devnet/PIN2_TRANSACTIONS.json
SBF=$F/out/F3-d7-tools/f3_pool_sbf; SEQ=$F/out/F3-d7-tools2/f3_pool_seq; WORST=$F/out/F3-d7-worst/one_tx_worst
sha256sum $PF $PG $HF $HG $VER $INS $PIN2 $F/inputs/aspis/*.json $SBF $SEQ $WORST $F/bin/f3_pool_variant.py $F/bin/f3_seq_worst_summary.py $F/r2g/bin/r2g_heap.py $W/r2f/bin/r2f_litesvm.sh $W/r2f/bin/r2f_fixtures.py $W/f2/bin/f2_pool_replay > $R/inputs.sha256
step sbf env ASPIS_SOURCE_REVISION=$REV $SBF $F/inputs/aspis $PIN2 $INS $PF $PG $VER $R/sbf
step variant python3 -I $F/bin/f3_pool_variant.py $R/sbf/runs.json r2g $R/variant-r2g.tsv
step heap-r2f env ASPIS_SOURCE_REVISION=$REV $SBF $F/inputs/aspis $PIN2 $INS $HF $HG $VER $R/heap-r2f
step heap-r2g env ASPIS_SOURCE_REVISION=$REV $SBF $F/inputs/aspis $PIN2 $INS $HG $HF $VER $R/heap-r2g
step heap-tab-r2f python3 -I $F/r2g/bin/r2g_heap.py $R/heap-r2f/runs.json r2f $R/heap-r2f.tsv
step heap-tab-r2g python3 -I $F/r2g/bin/r2g_heap.py $R/heap-r2g/runs.json r2g $R/heap-r2g.tsv
step heap-variant python3 -I $F/bin/f3_pool_variant.py $R/heap-r2f/runs.json r2gheap $R/variant-heap.tsv
step seq env ASPIS_SOURCE_REVISION=$REV $SEQ $F/inputs/aspis $R/seq.json r2f=$PF r2g=$PG
SPECS=withdrawal:0:1:basic,transfer:1:1:basic,withdrawal:3:1:basic,transfer:254:1:basic,withdrawal:255:1:basic
step worst-r2f env ASPIS_SOURCE_REVISION=$REV taskset --cpu-list 0-3 $WORST $PIN2 $PF $R/worst-r2f.json $SPECS ROUND=$VER
step worst-r2g env ASPIS_SOURCE_REVISION=$REV taskset --cpu-list 0-3 $WORST $PIN2 $PG $R/worst-r2g.json $SPECS ROUND=$VER
step summary python3 -I $F/bin/f3_seq_worst_summary.py $R/seq.json $R/seq-worst-summary.json r2f=$R/worst-r2f.json r2g=$R/worst-r2g.json
step litesvm bash $W/r2f/bin/r2f_litesvm.sh $R/litesvm $PF $PG
sha256sum $R/sbf/runs.json $R/heap-*/runs.json $R/*.tsv $R/seq.json $R/worst-*.json $R/seq-worst-summary.json $R/litesvm/compare.tsv > $R/outputs.sha256 2>/dev/null
echo done >> $ST
