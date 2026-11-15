#!/bin/bash
# F2 round 2f: S1 (one recorded transaction), then, only if S1 agrees, S2 (every other fixture, stopping at the
# first disagreement). One fv_slot.sh scope each. Usage: f2_r2f_runs.sh <suffix>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
X=$1
EXE=$W/f2/build-r2f-1/f2run
FX=$W/f2/rust-r2f-1/fx
S2=deposit-0,deposit-1,forest-checkpoint,transfer-settle,withdrawal-settle,transfer-replay,withdrawal-replay,transfer-cert-settle,transfer-node-settle,withdrawal-cert-settle,withdrawal-node-settle,pin2-pool-initialize,pin2-deposit-0,pin2-deposit-1,pin2-forest-checkpoint,pool-initialize-short-data,pool-initialize-precreated,pool-initialize-precreated-master-short,pool-initialize-precreated-lane3-short,r2f-init-master-prefunded-1,r2f-init-lane2-prefunded-rent,r2f-init-mixed,r2f-init-lane5-low-rent,r2f-init-payer-short,r2f-init-vault-uninitialized,r2f-deposit0-page-prefunded-1,r2f-deposit0-page-precreated,r2f-deposit0-page-precreated-low-rent,r2f-checkpoint-prefunded-1,r2f-checkpoint-precreated,r2f-checkpoint-precreated-low-rent,f2-deposit0-source-empty,f2-withdrawal-vault-empty
bash $W/fv_slot.sh F2-r2f-s1-$X 1800 bash $W/f2/bin/f2_run.sh $EXE $FX $W/f2/r2f-s1-$X pool-initialize
rc=$?
echo "s1 exit $rc"
if [ $rc = 0 ]; then
  F2_STOP=1 bash $W/fv_slot.sh F2-r2f-s2-$X 3600 bash $W/f2/bin/f2_run.sh $EXE $FX $W/f2/r2f-s2-$X $S2
  echo "s2 exit $?"
fi
touch $W/f2/r2f-runs-$X.done
