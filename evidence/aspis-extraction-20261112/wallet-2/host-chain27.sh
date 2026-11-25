#!/usr/bin/env bash
# Status: target not yet established. Compile the corrected example, then run
# local validator/proof generation. Separate capped scopes, no uncapped work.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111"
FV_CAP_G=4 bash "$W/fv_slot.sh" WALLET2-build-26 600 taskset --cpu-list 0-3 bash "$W/wallet-2/host-example.sh"
FV_CAP_G=8 RAYON_NUM_THREADS=2 SOLANA_RAYON_THREADS=2 bash "$W/fv_slot.sh" WALLET2-local-27 5400 taskset --cpu-list 0-3 bash "$W/wallet-2/host-resume.sh"
