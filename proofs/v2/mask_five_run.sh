#!/usr/bin/env bash
set -euo pipefail
# Run from an isolated prepared opening tree after mask_five_guard.py.
exec systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  bash -c 'export PATH="$HOME/.cargo/bin:$PATH"; /usr/bin/time -v cargo +1.94.1 build --offline --locked --release -j2 -p aspis-r1-cost-probe --features r1p-check,aspis --example mask_five_probe --example opening_fixture >mask-five-build.log 2>&1 && /usr/bin/time -v target/release/examples/mask_five_probe >mask-five.csv 2>mask-five-time.txt'
