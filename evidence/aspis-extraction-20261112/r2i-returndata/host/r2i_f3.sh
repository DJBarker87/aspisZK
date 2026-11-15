#!/bin/bash
# Status: target not yet established
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/r2i/results/f3-1
mkdir -p "$D"
export ASPIS_SOURCE_REVISION=21257e92f27a0c80791fe0d48db14b3c2d2b42da
BASE=$W/y1/final/runs/pin-677d4b17d78/sbf/pool/artifacts/aspis_pool.so
ROUND=$W/r2i/out/pool-21257e92f27/artifacts/aspis_pool.so
BASEV=$W/y1/final/runs/pin-677d4b17d78/sbf/verifier/artifacts/aspis_r1_cost_probe_program.so
ROUNDV=$W/r2i/out/meas-21257e92f27/artifacts/aspis_r1_cost_probe_program.so
for label in base round; do
 p=$BASE; v=$BASEV; [ "$label" = round ] && p=$ROUND && v=$ROUNDV
 "$W/r2i/bin/r2i_pool_f3" "$W/f3/inputs/aspis" "$W/devnet/PIN2_TRANSACTIONS.json" "$W/sc-heapclosure/elf/f3-instrumented.so" "$p" "$p" "$v" "$D/$label" > "$D/$label.log" 2>&1
done
sha256sum "$BASE" "$ROUND" "$BASEV" "$ROUNDV" "$W/r2i/bin/r2i_pool_f3" "$W/r2i/bin/r2i_pool_f3.rs" > "$D/inputs.sha256"
python3 -I "$W/r2i/bin/r2i_compare_f3.py" "$D/base/runs.json" "$D/round/runs.json" "$D/compare.tsv" > "$D/compare.log"
