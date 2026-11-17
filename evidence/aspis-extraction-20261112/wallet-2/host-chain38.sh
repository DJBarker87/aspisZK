#!/usr/bin/env bash
# Status: target not yet established. Build corrected examples, finalize only.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111"
FV_CAP_G=4 bash "$W/fv_slot.sh" WALLET2-build-37 600 taskset --cpu-list 0-3 bash "$W/wallet-2/host-examples.sh"
FV_CAP_G=4 RAYON_NUM_THREADS=2 SOLANA_RAYON_THREADS=2 bash "$W/fv_slot.sh" WALLET2-finalize-38 900 taskset --cpu-list 0-3 bash "$W/wallet-2/host-finalize.sh"
