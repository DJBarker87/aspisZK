#!/bin/bash
# Print the full Lean output of one finished receipt (home prefix masked).
set -eu
: "${BUILD_SSH:?live destination required}"
label=${1:?}
[[ "$label" =~ ^j[0-9]+$ ]] || exit 96
timeout 300 ssh -o ConnectTimeout=15 -o ServerAliveInterval=15 -o ServerAliveCountMax=4 "$BUILD_SSH" "export STREAMB_CAP_G=2; \"\$HOME/streamb-slots/turn.sh\" >/dev/null; systemd-run --user --scope --quiet --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 python3 -c \"import pathlib;h=pathlib.Path.home();print((h/'project-offloads/satisfier-20261127/receipts/$label/output').read_text().replace(str(h),'\$BUILD_HOME'),end='')\""
