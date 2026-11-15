#!/bin/bash
# Y1: one run of the consolidated X7 driver from a fresh emission, phase by phase, each in its own fv_slot.sh scope:
#   emit (tools, tree, Charon and Aeneas) FV_CAP_G=6; native (zero-edit native Lean compile) default cap 8; post (gates,
#   tables, comparison, constants, manifest; includes lane Y2's native Lean compiles of its cases) default cap 8; SBF
#   builds FV_CAP_G=6; then the stack-offset comparison against the frozen build's SBF run. Runs on the host, not itself
#   in a scope. Writes only under W/y1/final. Usage: y1_final_run.sh <tree name under W> <label> <bin dir> <ref sbf dir>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
T=$1; L=$2; B=$3; REF=$4; X=$W/y1/final; O=$X/runs/$L; A=Y1-final-$L
test ! -e $O || { echo "exists: $O"; exit 2; }
f=$(df -BG --output=avail $W | tail -1 | tr -dc 0-9); [ $f -ge 35 ] || { echo "disk below 35 GiB"; exit 4; }
log() { echo "$(date -u +%FT%TZ) $*" >> $X/runs/$L.chain.log; }
log "start $T $L bin $B ref $REF"
FV_CAP_G=6 bash $W/fv_slot.sh $A-emit 10800 env FV_X7_ROOT=$X PHASE=emit bash $B/fv_emit_job.sh $T $L > $X/runs/$L.launch-emit.log 2>&1; r1=$?; log "emit exit $r1"
cp -r $W/receipts/$A-emit $O/receipt-emit 2>/dev/null
bash $W/fv_slot.sh $A-native 7200 env FV_X7_ROOT=$X PHASE=native bash $B/fv_emit_job.sh $T $L > $X/runs/$L.launch-native.log 2>&1; r2=$?; log "native exit $r2"
cp -r $W/receipts/$A-native $O/receipt-native 2>/dev/null
bash $W/fv_slot.sh $A-post 7200 env FV_X7_ROOT=$X KEEP_TARGET=0 PHASE=post bash $B/fv_emit_job.sh $T $L > $X/runs/$L.launch-post.log 2>&1; r3=$?; log "post exit $r3"
cp -r $W/receipts/$A-post $O/receipt-post 2>/dev/null
FV_CAP_G=6 bash $W/fv_slot.sh $A-sbf 5400 env FV_X7_ROOT=$X bash $B/fv_emit_sbf.sh $T $L > $X/runs/$L.launch-sbf.log 2>&1; r4=$?; log "sbf exit $r4"
cp -r $W/receipts/$A-sbf $O/receipt-sbf 2>/dev/null
python3 -I $B/fv_emit_stack.py $REF $O/sbf $O > $O/stack-compare.tsv 2> $O/stack-compare.err; r5=$?; log "stack-compare exit $r5"
echo "$r1 $r2 $r3 $r4 $r5" > $O.status
log done
