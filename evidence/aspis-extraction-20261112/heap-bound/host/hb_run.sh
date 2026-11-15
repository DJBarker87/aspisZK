#!/bin/bash
# Status: target not yet established. Time expected in LiteSVM replay.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/hb
python3 "$D/bin/hb_cases.py"
"$W/f2/bin/f2_pool_replay" "$D/elf/pool/aspis_pool.so" "$D/runs/replays" "$D/specs/"*.spec.json > "$D/replays.log" 2>&1
"$W/f2/bin/f2_pool_replay" "$D/elf/verifier/aspis_r1_cost_probe_program.so" "$D/runs/native" "$D/native-specs/"*.spec.json > "$D/native.log" 2>&1
