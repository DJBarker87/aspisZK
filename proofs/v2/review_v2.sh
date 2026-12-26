#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c domain17.sha256
sha256sum -c fixtures17/SHA256SUMS
exec systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    cargo +1.94.1 run --locked --release -j2 -p aspis-r1-cost-probe \
    --features r1p-check,aspis --example review_v2 -- fixtures17
