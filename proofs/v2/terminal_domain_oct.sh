#!/usr/bin/env bash
set -eu
export PATH="$HOME/.cargo/bin:$HOME/.local/share/solana/install/active_release/bin:$PATH" CARGO_NET_OFFLINE=true QUERIES=25
export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
unset LOW_CAP
python3 terminal_domain_oct.py
mkdir fixed8
cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$PWD/fixed8" --features aspis --tools-version v1.57 --arch v3 -j 3 -- --locked >fixed8/sbf.log 2>&1 || { tail -20 fixed8/sbf.log; exit 1; }
cp fixed8/aspis_r1_cost_probe_program.so fixed8.so
for asset in spl sol; do
    for _ in {1..180}; do
        if test -s "spaced/spaced-$asset-diag.json"; then break; fi
        sleep 1
    done
    test -s "spaced/spaced-$asset-diag.json"
    cp -r spaced/stage2-fixtures fixed8/
    sed "s/for asset in spl sol/for asset in $asset/;s/m=shared/m=fixed8/;s/holdout/fixed8/g;s/signed_runner/runner_spaced/g" holdout.sh | bash
done
