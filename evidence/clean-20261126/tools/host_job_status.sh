#!/bin/bash
set -eu
unit=${1:?}
[[ "$unit" =~ ^run-r[0-9a-f]+.scope$ ]] || exit 96
export STREAMB_CAP_G=2
"$HOME/streamb-slots/turn.sh"
systemd-run --user --scope --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 systemctl --user show "$unit" -p ActiveState -p MemoryCurrent -p MemoryPeak -p MemorySwapCurrent -p CPUUsageNSec -p ActiveEnterTimestamp
