#!/bin/bash
set -u
W=$(pwd); revision=${1:?}; label=fix65ai; module=AspisPrivacyCertificate63_65ai; source=lean/AspisPrivacyCertificate63_65ai.lean
trap 'touch "$W/fixes/IMPORTS4-DONE"' EXIT
bash "$W/fixes/$label/tree/evidence/p4carry-20261126/tools/repair_target.sh" "$label" "$module" "$revision" "$source" "$(cat "$W/fixes/$label/hash-expected")"
