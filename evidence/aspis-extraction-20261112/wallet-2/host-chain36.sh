#!/usr/bin/env bash
# Status: target not yet established. Separate capped dependency/build, guard
# plants, then finalize the already-settled local payments and audit transcripts.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111"
FV_CAP_G=4 bash "$W/fv_slot.sh" WALLET2-crypto-34 600 taskset --cpu-list 0-3 bash "$W/wallet-2/host-crypto.sh"
FV_CAP_G=4 bash "$W/fv_slot.sh" WALLET2-guards-35 900 taskset --cpu-list 0-3 bash "$W/wallet-2/host-guards.sh"
FV_CAP_G=4 RAYON_NUM_THREADS=2 SOLANA_RAYON_THREADS=2 bash "$W/fv_slot.sh" WALLET2-finalize-36 900 taskset --cpu-list 0-3 bash "$W/wallet-2/host-finalize.sh"
