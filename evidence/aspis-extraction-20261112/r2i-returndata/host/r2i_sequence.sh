#!/bin/bash
# Status: target not yet established
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/r2i/results/sequence-1
mkdir -p "$D"
export ASPIS_SOURCE_REVISION=21257e92f27a0c80791fe0d48db14b3c2d2b42da
"$W/r2i/bin/r2i_pool_sequence" "$W/f2/inputs/aspis-freeze-20261112/devnet/receipts/ASPIS_spend" "$D/sequence.json" "BASE=$W/y1/final/runs/pin-677d4b17d78/sbf/pool/artifacts/aspis_pool.so" "ROUND=$W/r2i/out/pool-21257e92f27/artifacts/aspis_pool.so" > "$D/run.log" 2>&1
sha256sum "$W/r2i/bin/r2i_pool_sequence" "$W/r2i/bin/r2i_pool_sequence.rs" "$D/sequence.json" > "$D/inputs-and-output.sha256"
python3 -I "$W/r2i/bin/r2i_compare_sequence.py" "$D/sequence.json" "$D/steps.tsv" > "$D/compare.log"
