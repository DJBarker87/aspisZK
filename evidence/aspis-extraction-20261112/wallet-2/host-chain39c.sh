#!/usr/bin/env bash
# Status: target not yet established. Fix the audit's source-derived presence
# offset/HPKE big-endian header, audit offline, final units, then the prespecified timing experiment.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111"
FV_CAP_G=4 bash "$W/fv_slot.sh" WALLET2-audit-42 180 taskset --cpu-list 0-3 bash "$W/wallet-2/host-payload-audit.sh"
FV_CAP_G=4 bash "$W/fv_slot.sh" WALLET2-final-tests-40 600 taskset --cpu-list 0-3 bash "$W/wallet-2/host-final-tests.sh"
FV_CAP_G=4 RAYON_NUM_THREADS=2 SOLANA_RAYON_THREADS=2 bash "$W/fv_slot.sh" WALLET2-size-39 2400 taskset --cpu-list 0-3 bash "$W/wallet-2/host-benchmark.sh"
