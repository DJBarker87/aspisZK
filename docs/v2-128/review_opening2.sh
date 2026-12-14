#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c opening2-sources.sha256
export PATH="$HOME/.cargo/bin:$PATH" CARGO_NET_OFFLINE=true
# Compilation is the expected heavy step when compact fixtures are cached.
# Without them the two complete proofs are generated sequentially afterwards.
exec systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    bash -c 'set -euo pipefail
    cargo +1.94.1 build --release --locked -j3 -p aspis-r1-cost-probe --features r1p-check,aspis --example opening_fixture --example opening2_arithmetic --example opening2_dots --example opening2_algebra
    target/release/examples/opening2_arithmetic
    target/release/examples/opening2_dots
    target/release/examples/opening2_algebra
    target/release/examples/opening_fixture withdrawal
    target/release/examples/opening_fixture transfer'
