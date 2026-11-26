#!/bin/bash
set -u
W=$(pwd); revision=${1:?}; label=fix69aa2; module=AspisPrivacyCertificate63_69aa; source=lean/AspisPrivacyCertificate63_69aa.lean
trap 'touch "$W/fixes/IMPORTS8-DONE"' EXIT
bash "$W/fixes/$label/tree/evidence/p4carry-20261126/tools/repair_target.sh" "$label" "$module" "$revision" "$source" "$(cat "$W/fixes/$label/hash-expected")"
