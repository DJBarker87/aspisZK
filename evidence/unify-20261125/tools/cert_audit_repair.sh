#!/bin/bash
# Audit-only source correction: focused wrapper before the joint wrapper.
set -eu
export W="$HOME/project-offloads/codex-pv-unify-cert-20261125"
export BASE_OBJECTS="$HOME/project-offloads/codex-pv-unify-20261125/objects"
export LIB_ROOT="$HOME/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean"
export AENEAS_OBJECTS="$HOME/project-offloads/future-version-20261111/x20/aeneas-objs"
[ -e "$W/DONE-cert" ]
[ ! -e "$W/DONE-cert-audit-repair" ]
for pair in UnifyCertAudit_AspisPrivacyCertificate62j:cert-audit-option-focused UnifyCertificateAudit:cert-audit-option-joint; do
 module=${pair%:*}; attempt=${pair#*:}
 bash "$W/tools/cert_target.sh" "$module" "$attempt" || exit $?
 [ -e "$W/receipts/$attempt/result.json" ] || exit 91
 while [ ! -e "$W/receipts/$attempt/ACK" ]; do sleep 1; done
done
echo complete > "$W/DONE-cert-audit-repair"
