#!/bin/bash
set -u
W=$(pwd); revision=${1:?}
trap 'touch "$W/fixes/IMPORTS3-DONE"' EXIT
for spec in 'fix65z1 AspisPrivacyCertificate63_65z1 lean/AspisPrivacyCertificate63_65z1.lean' 'fix64z2 AspisPrivacyCertificate63_64z2 lean/AspisPrivacyCertificate63_64z2.lean'; do
 read -r label module source <<< "$spec"
 bash "$W/fixes/$label/tree/evidence/p4carry-20261126/tools/repair_target.sh" "$label" "$module" "$revision" "$source" "$(cat "$W/fixes/$label/hash-expected")"
done
