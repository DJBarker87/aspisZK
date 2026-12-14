#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c point.sha256
sha256sum -c fixtures-copy/SHA256SUMS
exec systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    bash -euc '
    cargo +1.94.1 build --locked --release -j2 -p aspis-r1-cost-probe \
        --features r1p-check,aspis --example point_weights --example point_rounds
    target/release/examples/point_weights fixtures-copy/withdrawal.bin
    target/release/examples/point_rounds
'
