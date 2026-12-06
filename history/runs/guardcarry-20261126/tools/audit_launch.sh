#!/bin/bash
set -u
revision=${1:?}
cd "$(dirname "$0")/../../../../.."
python3 audit/tree/evidence/guardcarry-20261126/tools/audit.py "$revision" > audit/audit.log 2>&1
status=$?
printf '%s\n' "$status" > audit/AUDIT-EXIT
: > audit/AUDIT-DONE
