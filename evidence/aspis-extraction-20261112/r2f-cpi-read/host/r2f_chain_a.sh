#!/bin/bash
# Lane R2F chain A (not itself in a scope; every heavy step is one fv_slot.sh scope): SBF builds of both programs from
# the round 2f tree (verifier with the measurement ids of W/nx8-chain.sh, Pool with the deployed recipe), then the round
# gate (W/fv_round_checks.sh, unchanged), then the LiteSVM state comparison frozen Pool against the round Pool.
set -u
W=/home/dombarker/project-offloads/future-version-20261111
cd $W
T=r2f/src-17ac974ab2e; N=r2f-17ac974ab2e
bash fv_slot.sh R2F-builds-1 3600 bash -c "cd $W && bash r2f/bin/r2f_frz_build.sh r2f-meas-1 $T aspis 37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt 9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q; echo meas-exit \$?; bash r2f/bin/r2f_pool_build.sh r2f-pool-1 $T; echo pool-exit \$?"
V=$(sha256sum r2f/out/r2f-meas-1/artifacts/aspis_r1_cost_probe_program.so | cut -d" " -f1)
P=$(sha256sum r2f/out/r2f-pool-1/artifacts/aspis_pool.so | cut -d" " -f1)
echo "r2f verifier (measurement ids) $V pool $P"
[ "$V" = "$(sha256sum out/nx8-meas/artifacts/aspis_r1_cost_probe_program.so | cut -d' ' -f1)" ] && echo "verifier ELF identical to the head's measurement ELF (nx8-meas): YES" || echo "verifier ELF identical to the head's measurement ELF: NO"
bash fv_slot.sh R2F-litesvm-1 1800 bash r2f/bin/r2f_litesvm.sh $W/r2f/litesvm-1 $W/out/PL-frz-a/artifacts/aspis_pool.so $W/r2f/out/r2f-pool-1/artifacts/aspis_pool.so
echo "R2F-litesvm-1 exit $?"
bash fv_slot.sh R2F-litesvm-head-1 1800 bash r2f/bin/r2f_litesvm.sh $W/r2f/litesvm-head-1 $W/out/PL-nx8/artifacts/aspis_pool.so $W/r2f/out/r2f-pool-1/artifacts/aspis_pool.so
echo "R2F-litesvm-head-1 exit $?"
df -h ~ | tail -1
bash fv_slot.sh R2F-gate-1 10800 bash fv_round_checks.sh $N $T $W/r2f/out/r2f-meas-1/artifacts/aspis_r1_cost_probe_program.so $W/r2f/out/r2f-pool-1/artifacts/aspis_pool.so
echo "R2F-gate-1 exit $?"
tail -1 rounds/$N/steps.txt
echo R2F-CHAIN-A-DONE
