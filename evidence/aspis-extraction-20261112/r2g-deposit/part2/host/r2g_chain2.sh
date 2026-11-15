#!/bin/bash
# Lane R2G chain 2 (not itself in a scope; every heavy step is one fv_slot.sh scope, FV_CAP_G=4 for builds and runs,
# 6 for the round gate): builds of the round and its base (aspis-next 66997aaeea6), the comparison against the base Pool
# with the head verifier, the round gate (W/fv_round_checks.sh, unchanged), then the gate's seven worst-case specs with
# the gate's own one_tx_worst on the head Pool (the base), for compute against the head.
# Usage: r2g_chain2.sh <label> <base tree under W/f3> <round tree under W/f3> <round name for W/rounds>
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; L=$1; TB=$2; TG=$3; N=$4
cd $W
o() { echo $F/out/R2G-$L-$1/artifacts/$2; }
FV_CAP_G=4 bash fv_slot.sh R2G-$L-builds 3600 bash $F/r2g/bin/r2g_final2_builds.sh $L $TB $TG; echo "R2G-$L-builds exit $?"
V=$(sha256sum $(o verifier aspis_r1_cost_probe_program.so) | cut -d' ' -f1)
[ "$V" = 02ce4424722f7232966d19cc5080a3c1908542b153cfb6723c78e2d7cb4d5a17 ] && echo "verifier ELF 02ce4424...: YES" || { echo "verifier ELF $V: NOT 02ce4424; stop"; exit 1; }
FV_CAP_G=4 bash fv_slot.sh R2G-$L-cmp 3600 bash $F/r2g/bin/r2g_cmp2.sh $L-cmp $(o basepool aspis_pool.so) $(o pool aspis_pool.so) $(o baseheap aspis_pool.so) $(o roundheap aspis_pool.so) $(cat $F/$TG/FROZEN_COMMIT) $(o verifier aspis_r1_cost_probe_program.so)
echo "R2G-$L-cmp exit $?"
df -h ~ | tail -1
FV_CAP_G=6 bash fv_slot.sh R2G-$L-gate 10800 bash fv_round_checks.sh $N f3/$TG $(o verifier aspis_r1_cost_probe_program.so) $(o pool aspis_pool.so)
echo "R2G-$L-gate exit $?"
tail -1 rounds/$N/steps.txt
SPECS=$(grep '^SPECS=' fv_round_checks.sh | cut -d= -f2)
FV_CAP_G=4 bash fv_slot.sh R2G-$L-headworst 3600 bash -c "ASPIS_SOURCE_REVISION=$(cat $F/$TB/FROZEN_COMMIT) taskset --cpu-list 0-3 $W/rounds/$N/one_tx_worst $W/devnet/PIN2_TRANSACTIONS.json $(o basepool aspis_pool.so) $F/r2g/runs/$L-headworst.json '$SPECS' ROUND=$(o verifier aspis_r1_cost_probe_program.so)"
echo "R2G-$L-headworst exit $?"
echo R2G-CHAIN-DONE
