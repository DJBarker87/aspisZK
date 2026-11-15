#!/bin/bash
# Status: target not yet established. Actual verifier ELFs run in LiteSVM.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/r2ib/results/litesvm-final-1
mkdir -p "$D"
python3 -I "$W/r2ib/bin/r2i_cases.py" "$W" "$D/specs" "$W/r2i/out/deploy-base/artifacts/aspis_r1_cost_probe_program.so" "$W/r2ib/out/deployable-d634ff96a62/artifacts/aspis_r1_cost_probe_program.so" > "$D/specs.log"
BASE=$W/y1/final/runs/pin-677d4b17d78/sbf/pool/artifacts/aspis_pool.so
ROUND=$W/r2ib/out/pool-d634ff96a62/artifacts/aspis_pool.so
for label in base round; do
  p=$BASE; [ "$label" = round ] && p=$ROUND
  "$W/f2/bin/f2_pool_replay" "$p" "$D/$label" "$D/specs/$label/"*.spec.json > "$D/$label.log" 2>&1
done
sha256sum "$BASE" "$ROUND" "$W/r2i/out/deploy-base/artifacts/aspis_r1_cost_probe_program.so" "$W/r2ib/out/deployable-d634ff96a62/artifacts/aspis_r1_cost_probe_program.so" "$W/f2/bin/f2_pool_replay" > "$D/inputs.sha256"
python3 -I "$W/r2ib/bin/r2i_compare_cases.py" "$D/base" "$D/round" "$D/compare.tsv" > "$D/compare.log"
