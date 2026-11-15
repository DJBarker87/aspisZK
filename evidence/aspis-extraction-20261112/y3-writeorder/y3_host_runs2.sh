#!/bin/bash
# Y3 follow-up host run, inside ONE fv_slot.sh scope. Python and patch only (no Lean, no cargo, no emission). Reads
# outside W/y3; writes only W/y3/r2f-bin (a new patched copy of R2F's bin) and W/y3/runs/<label>. A tool record.
#  1 W/y3/r2f-bin: a copy of W/r2f/x7/bin with g5-pool-on-r2f.patch, then g5-verifier-on-r2f.patch (patch -p1)
#  2 the frozen references of both programs derived again from W/src-frz-a and compared with the committed ones
#  3 the patched step g5 (text form to info/, sequence form to gates/) of both programs on the existing emissions of
#    R2F 43f80fd9d67 (post mode: no emission), 4dceeaab48e, d78cbfaa403, the head 0e08c52c3ca (Stream C's run), X2c c9
#  4 planted: the Pool mutants (4dceeaab48e emission) and the verifier mutants, through the patched sequence form
# Usage: y3_host_runs2.sh <label>        (scripts and patches in W/y3/bin2)
set -u
export PYTHONDONTWRITEBYTECODE=1
W=/home/dombarker/project-offloads/future-version-20261111
Y=$W/y3/bin2; L=$1; O=$W/y3/runs/$L; RB=$W/y3/r2f-bin
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O
step() { local n=$1; shift; "$@" > $O/$n.txt 2>&1; local rc=$?; printf '%s\t%s\n' $n $rc >> $O/exits.tsv; return 0; }
# 1
if [ ! -e $RB ]; then
  cp -r $W/r2f/x7/bin $RB.tmp && rm -rf $RB.tmp/__pycache__ \
    && (cd $RB.tmp && patch -p1 < $Y/g5-pool-on-r2f.patch && patch -p1 < $Y/g5-verifier-on-r2f.patch) > $O/patch.txt 2>&1 \
    && mv $RB.tmp $RB
fi
printf 'patch\t%s\n' $([ -d $RB ] && echo 0 || echo 1) >> $O/exits.tsv
{ sha256sum $Y/* $RB/fv_emit_job.sh $RB/fv_emit_gate_writeorder_seq.py $RB/fv_emit_writeseq.py $RB/fv_emit_writeorder_ref_*.json \
    $RB/fv_emit_cfg_pool.json $RB/fv_emit_cfg_verifier.json $RB/fv_emit_gate_writeorder.py
  for f in $W/r2f/x7/bin/*; do [ -f $f ] && sha256sum $f; done; } > $O/inputs.sha256 2>&1
# 2
for P in pool verifier; do
  step frozen-ref-$P python3 -I $Y/y3_frozen_writes.py $Y/y3_frozen_cfg_$P.json $W/src-frz-a $O/ref-$P-host.json "host src-frz-a"
  step frozen-ref-compare-$P python3 -I -c "
import json,sys
a=json.load(open('$Y/reference-frozen-$P-3d700effcab.json')); b=json.load(open('$O/ref-$P-host.json'))
a.pop('source'); b.pop('source')
print('$P: same as the committed reference except the source label:', a==b); sys.exit(0 if a==b else 1)"
done
# 3
declare -A RUN=( [r2f-43f80fd9d67]=$W/r2f/x7/runs/r2f-43f80fd9d67 [4dceeaab48e]=$W/x7/runs/4dceeaab48e
                 [d78cbfaa403]=$W/x7/runs/d78cbfaa403 [head-0e08c52c3ca]=$W/sc-x7gates/x7/runs/0e08c52c3ca )
st() { local n=$1; shift; "$@"; printf '%s\t%s\n' $n $? >> $O/exits.tsv; }
for k in "${!RUN[@]}"; do
  for P in verifier pool; do
    B=$RB; CF=$B/fv_emit_cfg_$P.json; NS=$(python3 -c "import json,sys;print(json.load(open(sys.argv[1]))['ns'])" $CF)
    R=${RUN[$k]}/$P/aeneas/raw/$NS; OO=$O/$k; mkdir -p $OO/gates
    sha256sum $R/*.lean >> $O/inputs.sha256
    # the patched driver's step g5, as written in $RB/fv_emit_job.sh, with the outputs under $OO
    eval "$(sed -n '/^  mkdir -p \$O\/info$/,/v-writeorder-seq-\$P.txt"$/p' $B/fv_emit_job.sh | sed 's/\$O\//$OO\//g; s/st g5/st '$k'-g5/')"
  done
done
R=$W/x2c/pool-c9/runs/A-release/raw/AspisX2
step x2c-c9-seq-pool python3 -I $RB/fv_emit_gate_writeorder_seq.py $RB/fv_emit_cfg_pool.json $R $RB/fv_emit_writeorder_ref_pool_3d700effcab.json
# 4
step plant-make-pool python3 -I $Y/y3_plant.py $W/x7/runs/4dceeaab48e/pool/aeneas/raw/AspisX2 $O/plant-pool pool
step plant-make-verifier python3 -I $Y/y3_plant.py $W/x7/runs/4dceeaab48e/verifier/aeneas/raw/AspisX1 $O/plant-verifier verifier
for P in pool verifier; do
  for m in $O/plant-$P/*/; do n=$(basename $m)
    step plant-$n-seq python3 -I $RB/fv_emit_gate_writeorder_seq.py $RB/fv_emit_cfg_$P.json $m $RB/fv_emit_writeorder_ref_${P}_3d700effcab.json
  done
done
rm -f $O/plant-*/*/*.lean
cat $O/exits.tsv
grep -h '^gate ' $O/*.txt $O/*/gates/*.txt $O/*/info/*.txt 2>/dev/null | sort | uniq -c > $O/summary.txt
