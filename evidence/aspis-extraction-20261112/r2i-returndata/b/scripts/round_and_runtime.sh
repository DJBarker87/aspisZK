#!/bin/bash
# Status: target not yet established. Preserve check order and stop on any failure.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
B=$W/r2ib
FV_CAP_G=6 bash "$W/fv_slot.sh" R2IB-round-1 7200 bash "$B/bin/fv_round_checks.sh" d634ff96a62 r2ib/src-d634ff96a62 "$B/out/measurement-d634ff96a62/artifacts/aspis_r1_cost_probe_program.so" "$B/out/pool-d634ff96a62/artifacts/aspis_pool.so" > "$B/results/round.log" 2>&1
rm -rf "$B/target/round-d634ff96a62"
FV_CAP_G=4 bash "$W/fv_slot.sh" R2IB-compute-1 120 python3 -I "$B/bin/r2i_compute.py" "$W/rounds/r2g-80a44547ef4/worst-round-pool.json" "$B/rounds/d634ff96a62/worst-round-pool.json" "$B/results/compute.tsv" > "$B/results/compute.log" 2>&1
FV_CAP_G=4 bash "$W/fv_slot.sh" R2IB-compute-inventory-1 120 python3 -I "$B/bin/r2i_all_compute.py" "$B/rounds/d634ff96a62" "$W/rounds/r2g-80a44547ef4" "$W/frz/c1" "$B/results/all-compute.tsv" > "$B/results/all-compute.log" 2>&1
FV_CAP_G=8 bash "$W/fv_slot.sh" R2IB-litesvm-1 2400 bash "$B/bin/r2i_litesvm_final.sh" > "$B/results/litesvm.log" 2>&1
FV_CAP_G=8 bash "$W/fv_slot.sh" R2IB-f3-1 2400 bash "$B/bin/r2i_f3_final.sh" > "$B/results/f3.log" 2>&1
printf '0\n' > "$B/round-runtime.done.new"
mv "$B/round-runtime.done.new" "$B/round-runtime.done"
