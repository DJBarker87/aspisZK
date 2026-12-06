#!/bin/bash
set -u
W=$(pwd); revision=${1:?}
for spec in 'fix62e AspisPrivacyCertificate62e lean/AspisPrivacyCertificate62e.lean' 'fix65d AspisPrivacyCertificate63_65d lean/AspisPrivacyCertificate63_65d.lean'; do
 read -r label module source <<< "$spec"
 bash "$W/fixes/$label/tree/evidence/p4carry-20261126/tools/repair_target.sh" "$label" "$module" "$revision" "$source"
done
printf 'finished\n' > "$W/fixes/IMPORTS-DONE"
