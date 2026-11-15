#!/bin/bash
# Lane F3, deposit analysis, job C (runs INSIDE fv_slot.sh): the runs and the analysis.
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; L=$1
R=$F/runs/d$L; mkdir -p $R/steps-c; ST=$R/steps-c.txt
O=$F/out/F3-d$L
step() { local n=$1; shift; local t0=$(date +%s); /usr/bin/time -v -o $R/steps-c/$n.time "$@" > $R/steps-c/$n.out 2> $R/steps-c/$n.err; local rc=$?
  echo "$n exit $rc; wall $(( $(date +%s) - t0 )) s; peak rss kB $(grep 'Maximum resident' $R/steps-c/$n.time | awk '{print $NF}')" >> $ST; return $rc; }
so() { echo $O-$1/artifacts/aspis_pool.so; }
VER=$F/out/F3-vdep-6/artifacts/aspis_r1_cost_probe_program.so
FRZ=$W/out/PL-frz-a/artifacts/aspis_pool.so
PIN2=$W/devnet/PIN2_TRANSACTIONS.json
SBF=$O-tools/f3_pool_sbf; SEQ=$O-tools/f3_pool_seq; WORST=$O-worst/one_tx_worst
REV=cfcb11d3f2a752bddd83d28fc5c0fe77f2b52d8d
sha256sum $(so hd-dep) $(so hd-f3) $(so hd-inv) $(so p1-dep) $(so p1-f3) $(so p2-dep) $(so p2-f3) $(so fz-dep) $(so fz-inv) $FRZ $VER $PIN2 $F/inputs/aspis/*.json $SBF $SEQ $WORST $O-tr-*/f3_pool_trace > $R/inputs.sha256 2>&1
step sbf-base env ASPIS_SOURCE_REVISION=$REV $SBF $F/inputs/aspis $PIN2 $(so hd-f3) $(so hd-dep) $FRZ $VER $R/sbf-base
step sbf-p1 env ASPIS_SOURCE_REVISION=$REV $SBF $F/inputs/aspis $PIN2 $(so p1-f3) $(so hd-dep) $(so p1-dep) $VER $R/sbf-p1
step sbf-p2 env ASPIS_SOURCE_REVISION=$REV $SBF $F/inputs/aspis $PIN2 $(so p2-f3) $(so hd-dep) $(so p2-dep) $VER $R/sbf-p2
step sbf-inv env ASPIS_SOURCE_REVISION=$REV $SBF $F/inputs/aspis $PIN2 $(so hd-f3) $(so hd-dep) $(so hd-inv) $VER $R/sbf-inv
step sbf-fzinv env ASPIS_SOURCE_REVISION=$REV $SBF $F/inputs/aspis $PIN2 $(so hd-f3) $(so hd-dep) $(so fz-inv) $VER $R/sbf-fzinv
for t in hd hdinv fz fzinv; do
  step trace-$t bash -c "$O-tr-$t/f3_pool_trace $R/sbf-base/inputs.txt > $R/trace-$t.txt"
  step account-$t python3 $F/bin/f3_pool_account.py $R/trace-$t.txt $t $R
done
for v in p1 p2 inv fzinv; do step variant-$v python3 $F/bin/f3_pool_variant.py $R/sbf-$v/runs.json $v $R/variant-$v.tsv; done
step variant-frozen python3 $F/bin/f3_pool_variant.py $R/sbf-base/runs.json frozen $R/variant-frozen.tsv
step seq env ASPIS_SOURCE_REVISION=$REV $SEQ $F/inputs/aspis $R/seq.json head=$(so hd-dep) p1=$(so p1-dep) p2=$(so p2-dep) inv=$(so hd-inv) frozen=$FRZ fzinv=$(so fz-inv)
SPECS=withdrawal:0:1:basic,transfer:1:1:basic,withdrawal:3:1:basic,transfer:254:1:basic,withdrawal:255:1:basic
for p in hd p1 p2; do
  step worst-$p env ASPIS_SOURCE_REVISION=$REV taskset --cpu-list 0-3 $WORST $PIN2 $(so $p-dep) $R/worst-$p.json $SPECS ROUND=$VER
done
step summary python3 $F/bin/f3_seq_worst_summary.py $R/seq.json $R/seq-worst-summary.json head=$R/worst-hd.json p1=$R/worst-p1.json p2=$R/worst-p2.json
sha256sum $R/sbf-*/runs.json $R/sbf-*/inputs.txt $R/trace-*.txt $R/*-nodes.tsv $R/*-summary.json $R/variant-*.tsv $R/seq.json $R/worst-*.json $R/seq-worst-summary.json > $R/outputs.sha256 2>/dev/null
echo done >> $ST
