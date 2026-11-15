#!/bin/bash
# Y1, lane Y3's frozen-source plants of gate (v), run once with the consolidated driver's gate (W/y1/final-bin):
#   control  the unpatched frozen tree (W/src-frz-a, read only) derives references equal to the driver's
#            fv_emit_writeorder_ref_{pool,verifier}_3d700effcab.json (except the source label);
#   F1 (Pool, marker written before the lane) and F4 (verifier, the two lamports writes swapped) derive a changed
#            reference, and gate (v) with it on the real emission <run>/<P>/aeneas/raw must FAIL;
#   F2 (Pool, an extra mutable borrow) and F3 (verifier, tag 4 admitted) must stop the derivation.
# y3_frozen_writes.py and its configs are Y3's (y3-writeorder/, unchanged). Each plant tree is a copy of W/src-frz-a
# under W/y1/final/plants/frz-<case>, patched with patch -p2, deleted after. Runs INSIDE one fv_slot.sh scope.
# Usage: y1_v_frozen_plants.sh <emission run dir> <out dir>
set -u
export PYTHONDONTWRITEBYTECODE=1
W=/home/dombarker/project-offloads/future-version-20261111; B=$W/y1/final-bin; Y=$(cd $(dirname $0) && pwd)
E=$1; O=$2; test ! -e $O || { echo "exists: $O"; exit 2; }; mkdir -p $O
sha256sum $Y/* $B/fv_emit_gate_writeorder_seq.py $B/fv_emit_writeseq.py $B/fv_emit_writeorder_ref_*.json $E/*/aeneas/raw/*/Funs.lean > $O/inputs.sha256
ok=0; n=0
python3 -I $Y/y3_frozen_writes.py $Y/y3_frozen_cfg_pool.json $W/src-frz-a $O/control-pool.json "src-frz-a" > $O/control-pool.txt 2>&1
python3 -I $Y/y3_frozen_writes.py $Y/y3_frozen_cfg_verifier.json $W/src-frz-a $O/control-verifier.json "src-frz-a" > $O/control-verifier.txt 2>&1
for P in pool verifier; do n=$((n+1))
  python3 -I -c "
import json,sys
a=json.load(open('$B/fv_emit_writeorder_ref_${P}_3d700effcab.json')); b=json.load(open('$O/control-$P.json'))
a.pop('source',None); b.pop('source',None); sys.exit(0 if a==b else 1)" && { echo "control $P: derived reference equals the driver's"; ok=$((ok+1)); } || echo "control $P: DIFFERS"
done
for c in F1-marker-first:pool:gate F2-extra-borrow:pool:stop F3-admit-tag4:verifier:stop F4-lamports-swapped:verifier:gate; do
  IFS=: read F P want <<< "$c"; n=$((n+1)); T=$W/y1/final/plants/frz-$F
  rm -rf $T; cp -a $W/src-frz-a $T; (cd $T && patch -p2 < $Y/$F.patch) > $O/$F.patch.txt 2>&1 || echo "$F: patch failed"
  python3 -I $Y/y3_frozen_writes.py $Y/y3_frozen_cfg_$P.json $T $O/$F.json "$F" > $O/$F.derivation.txt 2>&1; rc=$?
  if [ $want = stop ]; then
    grep -q '^STOP' $O/$F.derivation.txt && { echo "$F: derivation stops, as expected: $(grep '^STOP' $O/$F.derivation.txt)"; ok=$((ok+1)); } || echo "$F: derivation did NOT stop (exit $rc)"
  else
    NS=$(python3 -c "import json,sys;print(json.load(open(sys.argv[1]))['ns'])" $B/fv_emit_cfg_$P.json)
    python3 -I $B/fv_emit_gate_writeorder_seq.py $B/fv_emit_cfg_$P.json $E/$P/aeneas/raw/$NS $O/$F.json > $O/$F.gate.txt 2>&1
    v=$(grep '^gate (v)' $O/$F.gate.txt | tail -1)
    echo "$v" | grep -q ': FAIL' && { echo "$F: gate (v) with the planted reference on the real $P emission: $v (as expected)"; ok=$((ok+1)); } || echo "$F: NOT AS EXPECTED: $v"
  fi
  rm -rf $T
done
echo "Y3 frozen-source plants and controls: $ok of $n as expected"
