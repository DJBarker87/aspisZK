#!/usr/bin/env bash
# Status: target not yet established. Two authorized gates, once on changed dependencies.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-4"
FV_CAP_G=4 bash "$W/fv_slot-wallet4.sh" WALLET4-build-03 1800 bash "$W/host-build.sh"
FV_CAP_G=8 RAYON_NUM_THREADS=2 SOLANA_RAYON_THREADS=2 bash "$W/fv_slot-wallet4.sh" WALLET4-local-02 5400 taskset --cpu-list 0-3 bash "$W/host-local.sh"
