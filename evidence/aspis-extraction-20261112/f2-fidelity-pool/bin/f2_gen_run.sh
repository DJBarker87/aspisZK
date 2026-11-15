#!/bin/bash
# F2 (tool record, not a proof): generate the extended fixture specs with the generators of f2_gen_build.sh, then
# the Lean fixtures and Rust outcomes with f2_pool_replay, all on the round 2f Pool ELF. Runs INSIDE one fv_slot.sh
# scope. Usage: f2_gen_run.sh <out dir>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
D=$1
test ! -e $D || { echo "exists: $D"; exit 2; }
POOL=$W/r2f/out/r2f-pool-1/artifacts/aspis_pool.so
VER=$W/r2f/out/r2f-meas-1/artifacts/aspis_r1_cost_probe_program.so
mkdir -p $D/specs-worst $D/specs-seq $D/fx
sha256sum $POOL $VER $W/devnet/PIN2_TRANSACTIONS.json $W/f2/bin/*.r2f $W/f2/inputs/aspis-freeze-20261112/devnet/receipts/ASPIS_spend/*.json > $D/inputs.sha256
t0=$(date +%s)
F2_SPEC_DIR=$D/specs-worst F2_VERIFIER_ELF_PATH=$VER ASPIS_SOURCE_REVISION=17ac974ab2e1f382079a0f9e8d11938ff876a5e3 \
  taskset --cpu-list 0-3 $W/f2/bin/one_tx_worst.r2f $W/devnet/PIN2_TRANSACTIONS.json $POOL $D/worst.json \
  withdrawal:0:1:genesis,withdrawal:255:60:full,transfer:255:1:full ROUND=$VER > $D/worst.log 2>&1
echo "one_tx_worst exit $? wall $(( $(date +%s) - t0 )) s specs $(ls $D/specs-worst | wc -l)" >> $D/steps.txt
t0=$(date +%s)
F2_SPEC_DIR=$D/specs-seq ASPIS_SOURCE_REVISION=17ac974ab2e1f382079a0f9e8d11938ff876a5e3 \
  $W/f2/bin/f2_pool_seq_specs.r2f $W/f2/inputs/aspis-freeze-20261112/devnet/receipts/ASPIS_spend $D/seq.json r2f=$POOL > $D/seq.log 2>&1
echo "f2_pool_seq_specs exit $? wall $(( $(date +%s) - t0 )) s specs $(ls $D/specs-seq | wc -l)" >> $D/steps.txt
t0=$(date +%s)
$W/f2/bin/f2_pool_replay.r2f $POOL $D/fx $D/specs-worst/*.spec.json $D/specs-seq/*.spec.json > $D/replay.txt 2>&1
echo "f2_pool_replay exit $? wall $(( $(date +%s) - t0 )) s fixtures $(ls $D/fx/*.fixture | wc -l)" >> $D/steps.txt
(cd $D && sha256sum specs-worst/* specs-seq/* fx/* worst.json seq.json) > $D/outputs.sha256
cat $D/steps.txt
