#!/bin/bash
# Lane R2G follow-up (runs INSIDE fv_slot.sh, FV_CAP_G=6): the Pool emission of the A-out planted tree with R2F's
# emission runner and Pool config (W/r2f/x7/bin, read only), then gate (x) on the planted Funs.lean, which must fire.
# Usage: r2g_plant_emit.sh <label> <planted tree under W/f3>
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; L=$1; TP=$2
B=$W/r2f/x7/bin; R=$F/r2g/runs/$L; mkdir -p $R/steps; ST=$R/steps.txt
step() { local n=$1; shift; local t0=$(date +%s); /usr/bin/time -v -o $R/steps/$n.time "$@" > $R/steps/$n.out 2> $R/steps/$n.err; local rc=$?
  echo "$n exit $rc; wall $(( $(date +%s) - t0 )) s; peak rss kB $(grep 'Maximum resident' $R/steps/$n.time | awk '{print $NF}')" >> $ST; return $rc; }
sha256sum $B/fv_emit_run.py $B/fv_emit_cfg_pool.json $F/r2g/bin/fv_emit_gate_deposit_decoder.py > $R/inputs.sha256
step emit-pool python3 -I $B/fv_emit_run.py $B/fv_emit_cfg_pool.json $F/$TP $R/pool $F/r2g/target/charon-$L
FL=$(find $R/pool/aeneas/raw -name Funs.lean | head -1)
echo "planted Funs.lean $FL $(sha256sum < $FL | cut -d' ' -f1)" >> $ST
step gate-x python3 -I $F/r2g/bin/fv_emit_gate_deposit_decoder.py $FL
cat $R/steps/gate-x.out | grep -E "FAIL|gate \(x\)" >> $ST
rm -rf $F/r2g/target/charon-$L
echo done >> $ST
