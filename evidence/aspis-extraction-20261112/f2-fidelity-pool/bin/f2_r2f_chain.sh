#!/bin/bash
# F2 round 2f: the build and the Rust side, one fv_slot.sh scope per step, in order; stops at the first failing
# step. Usage: f2_r2f_chain.sh <suffix>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
X=$1
RAW=$W/r2f/x7/runs/r2f-17ac974ab2e/pool/aeneas/raw/AspisX2
POOL=$W/r2f/out/r2f-pool-1/artifacts/aspis_pool.so
VER=$W/out/frz-a-dev/artifacts/aspis_r1_cost_probe_program.so
ALL=pool-initialize,deposit-0,deposit-1,forest-checkpoint,transfer-settle,withdrawal-settle,transfer-replay,withdrawal-replay,transfer-cert-settle,transfer-node-settle,withdrawal-cert-settle,withdrawal-node-settle,pin2-pool-initialize,pin2-deposit-0,pin2-deposit-1,pin2-forest-checkpoint,pool-initialize-short-data,pool-initialize-precreated,pool-initialize-precreated-master-short,pool-initialize-precreated-lane3-short,r2f-init-master-prefunded-1,r2f-init-lane2-prefunded-rent,r2f-init-mixed,r2f-init-lane5-low-rent,r2f-init-payer-short,r2f-init-vault-uninitialized,r2f-deposit0-page-prefunded-1,r2f-deposit0-page-precreated,r2f-deposit0-page-precreated-low-rent,r2f-checkpoint-prefunded-1,r2f-checkpoint-precreated,r2f-checkpoint-precreated-low-rent,f2-deposit0-source-empty,f2-withdrawal-vault-empty
bash $W/fv_slot.sh F2-r2f-compile-$X 3600 bash $W/f2/bin/f2_compile.sh $W/f2/pkg-r2f $RAW $W/f2/build-r2f-$X || exit 1
bash $W/fv_slot.sh F2-r2f-link-$X 3600 bash $W/f2/bin/f2_link.sh $W/f2/build-r2f-$X $W/f2/obj-closure $W/f2/build-r2f-$X/f2run 2 || exit 1
bash $W/fv_slot.sh F2-r2f-tool-$X 3000 bash $W/f2/bin/f2_tool_build.sh || exit 1
bash $W/fv_slot.sh F2-r2f-rust-$X 3600 bash $W/f2/bin/f2_rust_side_r2f.sh $W/f2/rust-r2f-$X $POOL $VER $ALL
echo "rust exit $?"
touch $W/f2/r2f-chain-$X.done
