#!/bin/bash
# Lane R2G chain (not itself in a scope; every heavy step is one fv_slot.sh scope): builds, the comparison against the
# base Pool, then the round gate (W/fv_round_checks.sh, the lead's script, unchanged). The X7 driver runs beside it.
# Usage: r2g_chain.sh <label> <base tree under W/f3> <round tree under W/f3> <round name for W/rounds>
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; L=$1; TB=$2; TG=$3; N=$4
cd $W
o() { echo $F/out/R2G-$L-$1/artifacts/$2; }
bash fv_slot.sh R2G-$L-builds 3600 bash $F/r2g/bin/r2g_final_builds.sh $L $TB $TG; echo "R2G-$L-builds exit $?"
V=$(sha256sum $(o verifier aspis_r1_cost_probe_program.so) | cut -d' ' -f1)
[ "$V" = 33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea ] && echo "verifier ELF 33d66a28...: YES" || { echo "verifier ELF $V: NOT 33d66a28; stop"; exit 1; }
bash fv_slot.sh R2G-$L-cmp 3600 bash $F/r2g/bin/r2g_cmp.sh $L-cmp $(o basepool aspis_pool.so) $(o pool aspis_pool.so) $(o baseheap aspis_pool.so) $(o roundheap aspis_pool.so) $(cat $F/$TG/FROZEN_COMMIT)
echo "R2G-$L-cmp exit $?"
df -h ~ | tail -1
bash fv_slot.sh R2G-$L-gate 10800 bash fv_round_checks.sh $N f3/$TG $(o verifier aspis_r1_cost_probe_program.so) $(o pool aspis_pool.so)
echo "R2G-$L-gate exit $?"
tail -1 rounds/$N/steps.txt
echo R2G-CHAIN-DONE
