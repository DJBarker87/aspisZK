#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c f5w24-sources.sha256
export PATH="$HOME/.cargo/bin:$PATH" CARGO_NET_OFFLINE=true
exec systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    bash -c 'set -euo pipefail
    cargo +1.94.1 build --release --locked -j3 -p aspis-r1-cost-probe --features r1p-check,aspis --example f5w24_diff --example f5w24_fixture
    target/release/examples/f5w24_diff
    target/release/examples/f5w24_fixture withdrawal
    target/release/examples/f5w24_fixture transfer'
