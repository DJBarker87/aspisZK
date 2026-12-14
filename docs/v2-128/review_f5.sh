#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c f5-sources.sha256
export PATH="$HOME/.cargo/bin:$PATH" CARGO_NET_OFFLINE=true
# Compilation is the expected heavy step when fixtures are cached; without them
# the two complete 95,659-byte native-F proofs are generated sequentially afterwards.
exec systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    bash -c 'set -euo pipefail
    cargo +1.94.1 build --release --locked -j3 -p aspis-r1-cost-probe --features r1p-check,aspis --example f5_diff --example f5_fixture
    target/release/examples/f5_diff
    target/release/examples/f5_fixture withdrawal
    target/release/examples/f5_fixture transfer'
