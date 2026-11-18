#!/bin/bash
# Status: target not yet established. Run inside fv_slot; no network calls.
set -eu
W=$HOME/project-offloads/future-version-20261111
D=$W/f2-r3a
B=$W/f2/r2i
POOL=$W/out/LEAD-pin-25693841f3e-pool-1/artifacts/aspis_pool.so
mkdir -p "$D/full/fx" "$D/full/unit" "$D/extension/fx"
sha256sum "$POOL" "$B/bin-tools/"* > "$D/replay-inputs.sha256"
"$B/bin-tools/f2_pool_replay" "$POOL" "$D/full/fx" "$B/full/specs/"{gen,fix,extra,worst,seq}/*.spec.json > "$D/full/replay.txt" 2>&1
"$B/bin-tools/f2_boundary_unit" "$D/full/unit" "$B/full/specs/unit/"*.unit.json > "$D/full/unit-replay.txt" 2>&1
python3 -I "$D/bin/extend.py" > "$D/extension/generate.txt"
"$B/bin-tools/f2_pool_replay" "$POOL" "$D/extension/fx" "$D/extension/specs/"*.spec.json > "$D/extension/replay.txt" 2>&1
(cd "$B/full" && sha256sum specs/*/*) > "$D/specs-reused.sha256"
(cd "$D" && sha256sum full/fx/* full/unit/* extension/specs/* extension/fx/*) > "$D/replay-outputs.sha256"
