#!/usr/bin/env bash
# Status: target not yet established. Registry role plant/build, local proving.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111"
FV_CAP_G=4 bash "$W/fv_slot.sh" WALLET2-registry-30 600 taskset --cpu-list 0-3 python3 "$W/wallet-2/host-registry-plant.py"
FV_CAP_G=8 RAYON_NUM_THREADS=2 SOLANA_RAYON_THREADS=2 bash "$W/fv_slot.sh" WALLET2-local-31 5400 taskset --cpu-list 0-3 bash "$W/wallet-2/host-resume.sh"
