#!/bin/bash
# Status: target not yet established. Time expected in LiteSVM settlement replay.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/hb
python3 "$D/bin/hb_packed.py"
"$W/f2/bin/f2_pool_replay" "$D/elf/pool/aspis_pool.so" "$D/runs/packed" "$D/packed-specs/"*.spec.json > "$D/packed.log" 2>&1
