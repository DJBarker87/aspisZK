#!/usr/bin/env bash
set -eu
export PATH="$HOME/.cargo/bin:$HOME/.local/share/solana/install/active_release/bin:$PATH" CARGO_NET_OFFLINE=true QUERIES=25
export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
unset LOW_CAP
python3 terminal_domain_reduce.py
mkdir -p reduce
cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$PWD/reduce" --features aspis --tools-version v1.57 --arch v3 -j 3 -- --locked >reduce/sbf.log 2>&1 || { tail -20 reduce/sbf.log; exit 1; }
cp reduce/aspis_r1_cost_probe_program.so reduce.so
for asset in spl sol; do
    for _ in {1..180}; do
        if test -s "spaced/spaced-$asset-diag.json"; then break; fi
        sleep 1
    done
    test -s "spaced/spaced-$asset-diag.json"
    cp -r spaced/stage2-fixtures reduce/
    sed "s/for asset in spl sol/for asset in $asset/;s/m=shared/m=reduce/;s/holdout/reduce/g;s/signed_runner/runner_spaced/g" holdout.sh | bash
done
