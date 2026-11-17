#!/bin/bash
set -eu
D=docs/research/future-version/refine/STATE-REKEY-X21-20261117
for f in PREFLIGHT.json RESULTS.json FINAL.json GUARD.json controller.log; do
  scp -q "dombarker@100.108.41.90:project-offloads/future-version-20261111/state-rekey/$f" "$D/$f"
done
