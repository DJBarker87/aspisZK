#!/bin/bash
set -u
W=$(pwd); revision=${1:?}; label=fix68a; module=AspisPrivacyCertificate63_68a; source=lean/AspisPrivacyCertificate63_68a.lean
trap 'touch "$W/fixes/IMPORTS5-DONE"' EXIT
bash "$W/fixes/$label/tree/evidence/p4carry-20261126/tools/repair_target.sh" "$label" "$module" "$revision" "$source" "$(cat "$W/fixes/$label/hash-expected")"
