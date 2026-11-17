#!/usr/bin/env bash
# Status: target not yet established. One waiter, then one authorized timing run.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111"
while [ ! -f "$W/receipts/WALLET3-resume-23/exit" ]; do sleep 60; done
[ "$(cat "$W/receipts/WALLET3-resume-23/exit")" = 0 ] || { echo 'local gate did not complete; timing not started'; exit 1; }
FV_CAP_G=8 RAYON_NUM_THREADS=2 SOLANA_RAYON_THREADS=2 bash "$W/wallet-3/fv_slot-wallet3.sh" WALLET3-size-16 5400 taskset --cpu-list 0-3 bash "$W/wallet-3/host-benchmark.sh"
if python3 - "$W/wallet-3/size-14/public/size-result.json" <<'PY'
import json,sys
r=json.load(open(sys.argv[1]));sys.exit(0 if any(not p['within_10_percent'] for p in r['pairs']) else 1)
PY
then
  FV_CAP_G=8 bash "$W/wallet-3/fv_slot-wallet3.sh" WALLET3-overhead-19 600 taskset --cpu-list 0-3 bash "$W/wallet-3/host-overhead.sh"
fi
