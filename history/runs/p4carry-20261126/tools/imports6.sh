#!/bin/bash
set -u
W=$(pwd); revision=${1:?}; label=fixr9; module=R9PoolConcreteExperiment; source=docs/research/100bit-spend-path-20261013/lean/R9PoolConcreteExperiment.lean
trap 'touch "$W/fixes/IMPORTS6-DONE"' EXIT
bash "$W/fixes/$label/tree/evidence/p4carry-20261126/tools/repair_target.sh" "$label" "$module" "$revision" "$source" "$(cat "$W/fixes/$label/hash-expected")"
