#!/usr/bin/env bash
# Status: target not yet established. Wait on the one finalize scope, perform
# final tests, then the prespecified benchmark with no concurrent lane builds.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111"
while [ ! -f "$W/receipts/WALLET2-finalize-38/exit" ]; do sleep 60; done
test "$(cat "$W/receipts/WALLET2-finalize-38/exit")" = 0
FV_CAP_G=4 bash "$W/fv_slot.sh" WALLET2-final-tests-40 600 taskset --cpu-list 0-3 bash "$W/wallet-2/host-final-tests.sh"
FV_CAP_G=4 RAYON_NUM_THREADS=2 SOLANA_RAYON_THREADS=2 bash "$W/fv_slot.sh" WALLET2-size-39 2400 taskset --cpu-list 0-3 bash "$W/wallet-2/host-benchmark.sh"
