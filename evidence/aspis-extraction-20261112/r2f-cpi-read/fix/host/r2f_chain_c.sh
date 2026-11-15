#!/bin/bash
# Lane R2F chain C, fix of round 2f (093bd37aef4); not itself in a scope, every heavy step is one fv_slot.sh scope.
# Builds: the Pool with the deployed recipe from the fix's tree, from the same tree with the heap measurement code
# removed (r2f_heap_patch.py remove: the deployed ELF must not change), and the heap measurement builds of the frozen
# tree, 17ac974ab2e and the fix. Then, in parallel: LiteSVM (frozen, head, 17ac974ab2e, fix, and the three heap
# builds), X2c's recorder on the fix's tree (compared with X2c's frozen dumps), and the round gate.
set -u
W=/home/dombarker/project-offloads/future-version-20261111
cd $W
T=r2f/src-093bd37aef4; N=r2f-093bd37aef4
df -h ~ | tail -1
bash fv_slot.sh R2F-fix-builds-1 3600 bash -c "cd $W && bash r2f/bin/r2f_pool_build_feat.sh r2f-fix-pool-1 $T; echo pool-exit \$?; bash r2f/bin/r2f_pool_build_feat.sh r2f-fix-noheap-1 r2f/src-093-noheap; echo noheap-exit \$?" &
bash fv_slot.sh R2F-fix-heapbuilds-1 3600 bash -c "cd $W && bash r2f/bin/r2f_pool_build_feat.sh r2f-fix-heap-1 $T ,pool-heap-measure-audit; echo fixheap-exit \$?; bash r2f/bin/r2f_pool_build_feat.sh r2f-frz-heap-1 r2f/src-frz-heap ,pool-heap-measure-audit; echo frzheap-exit \$?; bash r2f/bin/r2f_pool_build_feat.sh r2f-17ac-heap-1 r2f/src-17ac-heap ,pool-heap-measure-audit; echo r17heap-exit \$?" &
wait
O=$W/r2f/out
P=$O/r2f-fix-pool-1/artifacts/aspis_pool.so
sha256sum $P $O/r2f-fix-noheap-1/artifacts/aspis_pool.so $O/r2f-fix-heap-1/artifacts/aspis_pool.so $O/r2f-frz-heap-1/artifacts/aspis_pool.so $O/r2f-17ac-heap-1/artifacts/aspis_pool.so
cmp $P $O/r2f-fix-noheap-1/artifacts/aspis_pool.so && echo "deployed ELF with and without the heap measurement code: IDENTICAL" || echo "deployed ELF with and without the heap measurement code: DIFFERENT"
V=$W/out/frz-a-dev/artifacts/aspis_r1_cost_probe_program.so
bash fv_slot.sh R2F-fix-litesvm-1 3600 bash r2f/bin/r2f_litesvm_fix.sh $W/r2f/litesvm-fix-1 $V \
  frozen=$W/out/PL-frz-a/artifacts/aspis_pool.so head=$W/out/PL-nx8/artifacts/aspis_pool.so \
  r17=$O/r2f-pool-1/artifacts/aspis_pool.so fix=$P frozen-heap=$O/r2f-frz-heap-1/artifacts/aspis_pool.so \
  r17-heap=$O/r2f-17ac-heap-1/artifacts/aspis_pool.so fix-heap=$O/r2f-fix-heap-1/artifacts/aspis_pool.so &
bash fv_slot.sh R2F-fix-dump-1 3600 bash r2f/bin/r2f_state_dump.sh $W/$T $W/r2f/target-fix $W/r2f/dump-fix-1 &
bash fv_slot.sh R2F-fix-gate-1 10800 bash fv_round_checks.sh $N $T $W/r2f/out/r2f-meas-1/artifacts/aspis_r1_cost_probe_program.so $P &
wait
echo "litesvm exit $(cat receipts/R2F-fix-litesvm-1/exit) dump exit $(cat receipts/R2F-fix-dump-1/exit) gate exit $(cat receipts/R2F-fix-gate-1/exit)"
python3 -I $W/x2c/bin/fv_x2c_compare_dumps.py $W/x2c/dump-frz-c5 $W/r2f/dump-fix-1 > $W/r2f/compare-fix-1.txt; echo "dump compare exit $?"
tail -3 $W/r2f/compare-fix-1.txt
tail -1 rounds/$N/steps.txt
df -h ~ | tail -1
echo R2F-CHAIN-C-DONE
