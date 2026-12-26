#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH" CARGO_NET_OFFLINE=true
if ! test -d opening-base; then
    mkdir opening-base
    cp crates/aspis-r1-cost-probe/src/{compact,r1_wire,point_verify,host_semantic,prover,weights,verifier,one_tx}.rs opening-base/
fi
cp opening-base/*.rs crates/aspis-r1-cost-probe/src/
python3 opening_point.py
cp opening_fixture.rs crates/aspis-r1-cost-probe/examples/
cargo +1.94.1 build --locked --release -j2 -p aspis-r1-cost-probe --features r1p-check,aspis --example opening_fixture >opening.log 2>&1 || { grep -A8 '^error' opening.log | head -65; exit 1; }
target/release/examples/opening_fixture withdrawal &
pid=$!
target/release/examples/opening_fixture transfer
wait "$pid"
