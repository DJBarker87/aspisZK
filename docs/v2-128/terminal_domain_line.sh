#!/usr/bin/env bash
set -eu
export PATH="$HOME/.cargo/bin:$HOME/.local/share/solana/install/active_release/bin:$PATH" CARGO_NET_OFFLINE=true QUERIES=25
export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
unset LOW_CAP
python3 terminal_domain_line.py
mkdir -p line
cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$PWD/line" --features aspis --tools-version v1.57 --arch v3 -j 3 -- --locked >line/sbf.log 2>&1 || { tail -20 line/sbf.log; exit 1; }
cp line/aspis_r1_cost_probe_program.so line.so
for asset in spl sol; do
    for _ in {1..180}; do
        if test -s "spaced/spaced-$asset-diag.json"; then break; fi
        sleep 1
    done
    test -s "spaced/spaced-$asset-diag.json"
    cp -r spaced/stage2-fixtures line/
    sed "s/for asset in spl sol/for asset in $asset/;s/m=shared/m=line/;s/holdout/line/g;s/signed_runner/runner_spaced/g" holdout.sh | bash
done
