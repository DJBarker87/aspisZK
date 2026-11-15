#!/bin/bash
# Status: target not yet established. Time expected in concrete LiteSVM replay.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
B=$W/r2ib
D=$B/results/heap-replay-2
mkdir -p "$D"
python3 -I "$B/bin/heap_specs.py" "$W" "$D/specs" > "$D/specs.log"
POOL=$B/out/pool-d634ff96a62/artifacts/aspis_pool.so
sha256sum "$W/f2/bin/f2_pool_replay" "$W/r2i/bin/r2i_pool_f3" "$W/r2i/bin/r2i_pool_f3.rs" "$POOL" > "$D/inputs.sha256"
for label in base round2i current; do
 case $label in base) export ASPIS_SOURCE_REVISION=677d4b17d78;; round2i) export ASPIS_SOURCE_REVISION=f75314f3394;; current) export ASPIS_SOURCE_REVISION=d634ff96a62;; esac
 if test "$label" = base; then
  cp -a "$B/results/heap-replay/cases-base" "$D/cases-base"
 else
 "$W/f2/bin/f2_pool_replay" "$POOL" "$D/cases-$label" "$D/specs/$label/"*.spec.json > "$D/cases-$label.log" 2>&1
 fi
 "$W/r2i/bin/r2i_pool_f3" "$W/f3/inputs/aspis" "$W/devnet/PIN2_TRANSACTIONS.json" "$W/sc-heapclosure/elf/f3-instrumented.so" "$POOL" "$POOL" "$B/out/heap-$label-measurement/artifacts/aspis_r1_cost_probe_program.so" "$D/f3-$label" > "$D/f3-$label.log" 2>&1
 sha256sum "$B/out/heap-$label-deploy/artifacts/aspis_r1_cost_probe_program.so" "$B/out/heap-$label-measurement/artifacts/aspis_r1_cost_probe_program.so" >> "$D/inputs.sha256"
done
