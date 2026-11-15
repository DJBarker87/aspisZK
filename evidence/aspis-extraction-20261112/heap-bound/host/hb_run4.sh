#!/bin/bash
# Status: target not yet established. Time expected in LiteSVM replay and source-layout checking.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/hb
python3 "$D/bin/hb_more_cases.py"
"$W/f2/bin/f2_pool_replay" "$D/trace-elf/pool/aspis_pool.so" "$D/runs/more" "$D/more-specs/"*.spec.json > "$D/more.log" 2>&1
"$W/f2/bin/f2_pool_replay" "$D/elf/pool/aspis_pool.so" "$D/runs/sequence" "$D/sequence-specs/"*.spec.json > "$D/sequence.log" 2>&1
export ASPIS_SOURCE_REVISION=d634ff96a62d499a5d9553e1fef4983efbc4b9ef
"$W/r2i/bin/r2i_pool_f3" "$W/f3/inputs/aspis" "$W/devnet/PIN2_TRANSACTIONS.json" "$W/sc-heapclosure/elf/f3-instrumented.so" "$D/elf/pool/aspis_pool.so" "$D/elf/pool/aspis_pool.so" "$D/meas-elf/aspis_r1_cost_probe_program.so" "$D/f3" > "$D/f3.log" 2>&1
python3 "$D/bin/hb_trace_report.py" > "$D/layouts2.txt"
