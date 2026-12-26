#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c opening-sources.sha256
export PATH="$HOME/.cargo/bin:$PATH" CARGO_NET_OFFLINE=true
# Time is expected in compilation on a cold cache, then two proof generations.
exec systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    bash -c 'set -euo pipefail; cargo +1.94.1 build --release --locked -j2 -p aspis-r1-cost-probe --features r1p-check,aspis --example opening_fixture --example opening_arithmetic; target/release/examples/opening_arithmetic; target/release/examples/opening_fixture withdrawal; target/release/examples/opening_fixture transfer'
