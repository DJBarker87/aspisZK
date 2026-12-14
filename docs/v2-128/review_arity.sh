#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [ -f arity-sources.sha256 ]; then
    shasum -a 256 -c arity-sources.sha256
fi
export PATH="$HOME/.cargo/bin:$PATH" CARGO_NET_OFFLINE=true
exec systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    bash -c 'set -euo pipefail
    cargo +1.94.1 build --release --locked -j1 -p aspis-r1-cost-probe --features r1p-check,aspis --example arity_fixture
    target/release/examples/arity_fixture withdrawal
    target/release/examples/arity_fixture transfer'
