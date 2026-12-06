#!/bin/bash
set -u
W=$(pwd); revision=${1:?}
trap 'touch "$W/fixes/IMPORTS2-DONE"' EXIT
for spec in 'fix65y1 AspisPrivacyCertificate63_65y1 lean/AspisPrivacyCertificate63_65y1.lean' 'fix65ah AspisPrivacyCertificate63_65ah lean/AspisPrivacyCertificate63_65ah.lean'; do
 read -r label module source <<< "$spec"
 bash "$W/fixes/$label/tree/evidence/p4carry-20261126/tools/repair_target.sh" "$label" "$module" "$revision" "$source" "$(cat "$W/fixes/$label/hash-expected")"
done
