#!/bin/bash
# Lane R2F chain F (chain E with the lead's memory caps, FV_CAP_G, and the heap sequence run), fix of round 2f,
# final commit <commit> (trees made beforehand with fv_frz_tree.sh: r2f/src-<short>,
# r2f/src-<short>-blank (heap measurement code replaced by blank lines), r2f/src-<short>-racplant (two planted
# violations for gate (viii') account-sensitive)). Not itself in a scope; every heavy step is one fv_slot.sh scope.
#  1. builds: the Pool (deployed recipe), the blank-line variant (must give the same ELF), the heap measurement build
#  2. the planted tree emitted (Charon, Aeneas) to W/r2f/racplant-fix, the LLBC that gate (viii') uses as teeth
#  3. in parallel: the X7 driver (lane copy, gates with the lane's gate scripts), the round gate, LiteSVM with the heap
#     builds (frozen, head, 17ac974ab2e, fix), X2c's recorder on the fix's tree
# Usage: r2f_chain_f.sh <short> <full commit>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
cd $W
S=$1; C=$2; T=r2f/src-$S; N=r2f-$S
O=$W/r2f/out
df -h ~ | tail -1
FV_CAP_G=4 bash fv_slot.sh R2F-$S-builds-1 3600 bash -c "cd $W && bash r2f/bin/r2f_pool_build_feat.sh r2f-$S-pool-1 $T; echo pool-exit \$?; bash r2f/bin/r2f_pool_build_feat.sh r2f-$S-blank-1 $T-blank; echo blank-exit \$?; bash r2f/bin/r2f_pool_build_feat.sh r2f-$S-heap-1 $T ,pool-heap-measure-audit; echo heap-exit \$?" &
test ! -e $W/r2f/racplant-fix || mv $W/r2f/racplant-fix $W/r2f/racplant-fix.old-$(date +%s)
FV_CAP_G=6 bash fv_slot.sh R2F-$S-racplant-1 3600 python3 -I r2f/x7/bin/fv_emit_run.py r2f/x7/bin/fv_emit_cfg_pool.json $W/$T-racplant $W/r2f/racplant-fix $W/r2f/target-racplant-$S/charon &
wait
P=$O/r2f-$S-pool-1/artifacts/aspis_pool.so
sha256sum $P $O/r2f-$S-blank-1/artifacts/aspis_pool.so $O/r2f-$S-heap-1/artifacts/aspis_pool.so
cmp $P $O/r2f-$S-blank-1/artifacts/aspis_pool.so && echo "deployed ELF and the ELF with the measurement code replaced by blank lines: IDENTICAL" || echo "deployed ELF and the blank-line variant: DIFFERENT"
ls -la $W/r2f/racplant-fix/charon/out.llbc
V=$W/out/frz-a-dev/artifacts/aspis_r1_cost_probe_program.so
( FV_CAP_G=6 bash r2f/x7/bin/fv_emit_candidate.sh $T $N; echo "driver exit $?"; python3 -I $W/r2f/x7/bin/fv_emit_stack.py $W/x7/runs/frz-3d700effcabe/sbf $W/r2f/x7/runs/$N/sbf $W/r2f/x7/runs/$N > $W/r2f/x7/runs/$N/stack-compare.tsv 2> $W/r2f/x7/runs/$N/stack-compare.err; echo "stack compare exit $?" ) &
FV_CAP_G=6 bash fv_slot.sh R2F-$S-gate-1 10800 bash fv_round_checks.sh $N $T $W/r2f/out/r2f-meas-1/artifacts/aspis_r1_cost_probe_program.so $P &
FV_CAP_G=2 bash fv_slot.sh R2F-$S-litesvm-1 3600 bash r2f/bin/r2f_litesvm_fix.sh $W/r2f/litesvm-$S-1 $V \
  frozen=$W/out/PL-frz-a/artifacts/aspis_pool.so head=$W/out/PL-nx8/artifacts/aspis_pool.so \
  r17=$O/r2f-pool-1/artifacts/aspis_pool.so fix=$P frozen-heap=$O/r2f-frz-heap-1/artifacts/aspis_pool.so \
  r17-heap=$O/r2f-17ac-heap-1/artifacts/aspis_pool.so fix-heap=$O/r2f-$S-heap-1/artifacts/aspis_pool.so &
FV_CAP_G=4 bash fv_slot.sh R2F-$S-dump-1 3600 bash r2f/bin/r2f_state_dump.sh $W/$T $W/r2f/target-$S $W/r2f/dump-$S-1 &
FV_CAP_G=2 bash fv_slot.sh R2F-$S-seqheap-1 1500 env ASPIS_SOURCE_REVISION=$C $W/r2f/bin/r2f_pool_seq_heap \
  $W/f2/inputs/aspis-freeze-20261112/devnet/receipts/ASPIS_spend $W/r2f/seqheap-$S-1.json \
  frozen=$W/out/PL-frz-a/artifacts/aspis_pool.so head=$W/out/PL-nx8/artifacts/aspis_pool.so \
  r17=$O/r2f-pool-1/artifacts/aspis_pool.so fix=$P frozen-heap=$O/r2f-frz-heap-1/artifacts/aspis_pool.so \
  r17-heap=$O/r2f-17ac-heap-1/artifacts/aspis_pool.so fix-heap=$O/r2f-$S-heap-1/artifacts/aspis_pool.so &
wait
echo "gate exit $(cat receipts/R2F-$S-gate-1/exit) litesvm exit $(cat receipts/R2F-$S-litesvm-1/exit) dump exit $(cat receipts/R2F-$S-dump-1/exit) seqheap exit $(cat receipts/R2F-$S-seqheap-1/exit)"
python3 -I $W/x2c/bin/fv_x2c_compare_dumps.py $W/x2c/dump-frz-c5 $W/r2f/dump-$S-1 > $W/r2f/compare-$S-1.txt; echo "dump compare exit $?"
tail -3 $W/r2f/compare-$S-1.txt
tail -1 rounds/$N/steps.txt
cat $W/r2f/x7/runs/$N/gates.txt
df -h ~ | tail -1
echo R2F-CHAIN-F-DONE
