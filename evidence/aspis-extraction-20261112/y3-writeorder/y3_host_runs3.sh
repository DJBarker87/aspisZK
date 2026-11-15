#!/bin/bash
# Y3 call-step host run, inside ONE fv_slot.sh scope. Python and patch only (no Lean, no cargo, no emission). Reads
# outside W/y3; writes only W/y3/r2f-bin-calls (a new copy of W/y3/r2f-bin with g5-calls-on-g5.patch) and
# W/y3/runs/<label>. A tool record; nothing here is a proof.
#  1 W/y3/r2f-bin-calls: W/y3/r2f-bin (R2F's bin with the two g5 patches) plus g5-calls-on-g5.patch (patch -p1)
#  2 the call-step references of both programs derived again from W/src-frz-a and compared with the committed ones
#  3 the patched step g5 (text form to info/, sequence form with calls to gates/) of both programs on the existing
#    emissions of the final head 80a44547ef4 (lane F3's X7 run), R2F 43f80fd9d67, 4dceeaab48e, d78cbfaa403 and the
#    head 0e08c52c3ca (Stream C's run); X2c c9 (Pool) through the gate directly
#  4 planted: the call-move mutants of the final head's Pool emission; the earlier Pool (4dceeaab48e) and verifier
#    mutants, all through the patched sequence form
# Usage: y3_host_runs3.sh <label>        (scripts and patches in W/y3/bin3)
set -u
export PYTHONDONTWRITEBYTECODE=1
W=/home/dombarker/project-offloads/future-version-20261111
Y=$W/y3/bin3; L=$1; O=$W/y3/runs/$L; RB=$W/y3/r2f-bin-calls
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O
step() { local n=$1; shift; "$@" > $O/$n.txt 2>&1; local rc=$?; printf '%s\t%s\n' $n $rc >> $O/exits.tsv; return 0; }
# 1
if [ ! -e $RB ]; then
  cp -r $W/y3/r2f-bin $RB.tmp && rm -rf $RB.tmp/__pycache__ \
    && (cd $RB.tmp && patch -p1 < $Y/g5-calls-on-g5.patch) > $O/patch.txt 2>&1 && mv $RB.tmp $RB
fi
printf 'patch\t%s\n' $([ -d $RB ] && echo 0 || echo 1) >> $O/exits.tsv
{ sha256sum $Y/* $RB/fv_emit_job.sh $RB/fv_emit_gate_writeorder_seq.py $RB/fv_emit_writeseq.py $RB/fv_emit_writeorder_ref_*.json \
    $RB/fv_emit_cfg_pool.json $RB/fv_emit_cfg_verifier.json $RB/fv_emit_gate_writeorder.py $RB/fv_emit_read_after_write.py \
    $RB/fv_emit_lean.py; } > $O/inputs.sha256 2>&1
# 2
for P in pool verifier; do
  step frozen-ref-$P python3 -I $Y/y3_frozen_writes.py $Y/y3_frozen_cfg_$P.json $W/src-frz-a $O/ref-$P-host.json "host src-frz-a"
  step frozen-ref-compare-$P python3 -I -c "
import json,sys
a=json.load(open('$Y/reference-frozen-$P-calls-3d700effcab.json')); b=json.load(open('$O/ref-$P-host.json'))
a.pop('source'); b.pop('source')
print('$P: same as the committed reference except the source label:', a==b); sys.exit(0 if a==b else 1)"
done
# 3
declare -A RUN=( [final-80a44547ef4]=$W/f3/r2g/x7c/runs/r2g-80a44547ef4 [r2f-43f80fd9d67]=$W/r2f/x7/runs/r2f-43f80fd9d67
                 [4dceeaab48e]=$W/x7/runs/4dceeaab48e [d78cbfaa403]=$W/x7/runs/d78cbfaa403
                 [head-0e08c52c3ca]=$W/sc-x7gates/x7/runs/0e08c52c3ca )
st() { local n=$1; shift; "$@"; printf '%s\t%s\n' $n $? >> $O/exits.tsv; }
for k in final-80a44547ef4 r2f-43f80fd9d67 4dceeaab48e d78cbfaa403 head-0e08c52c3ca; do
  for P in verifier pool; do
    B=$RB; CF=$B/fv_emit_cfg_$P.json; NS=$(python3 -c "import json,sys;print(json.load(open(sys.argv[1]))['ns'])" $CF)
    R=${RUN[$k]}/$P/aeneas/raw/$NS; OO=$O/$k; mkdir -p $OO/gates
    sha256sum $R/*.lean >> $O/inputs.sha256
    eval "$(sed -n '/^  mkdir -p \$O\/info$/,/v-writeorder-seq-\$P.txt"$/p' $B/fv_emit_job.sh | sed 's/\$O\//$OO\//g; s/st g5/st '$k'-g5/')"
  done
done
R=$W/x2c/pool-c9/runs/A-release/raw/AspisX2
step x2c-c9-seq-pool python3 -I $RB/fv_emit_gate_writeorder_seq.py $RB/fv_emit_cfg_pool.json $R $RB/fv_emit_writeorder_ref_pool_3d700effcab.json
# 4
step plant-make-pool-final python3 -I $Y/y3_plant.py $W/f3/r2g/x7c/runs/r2g-80a44547ef4/pool/aeneas/raw/AspisX2 $O/plant-pool-final pool-final
step plant-make-pool python3 -I $Y/y3_plant.py $W/x7/runs/4dceeaab48e/pool/aeneas/raw/AspisX2 $O/plant-pool pool
step plant-make-verifier python3 -I $Y/y3_plant.py $W/x7/runs/4dceeaab48e/verifier/aeneas/raw/AspisX1 $O/plant-verifier verifier
for P in pool-final pool verifier; do
  PP=${P%-final}
  for m in $O/plant-$P/*/; do n=$(basename $m)
    step plant-$n-seq python3 -I $RB/fv_emit_gate_writeorder_seq.py $RB/fv_emit_cfg_$PP.json $m $RB/fv_emit_writeorder_ref_${PP}_3d700effcab.json
  done
done
rm -f $O/plant-*/*/*.lean
cat $O/exits.tsv
grep -h '^gate ' $O/*.txt $O/*/gates/*.txt $O/*/info/*.txt 2>/dev/null | sort | uniq -c > $O/summary.txt
