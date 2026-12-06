#!/bin/bash
set -u
W=$(pwd); revision=${1:?}; label=wallet69; module=AspisPrivacyCertificate63_69x; source=lean/AspisPrivacyCertificate63_69x.lean
trap 'touch "$W/fixes/WALLET-DONE"' EXIT
bash "$W/fixes/$label/tree/evidence/p4carry-20261126/tools/repair_target.sh" "$label" "$module" "$revision" "$source" "$(cat "$W/fixes/$label/hash-expected")"
