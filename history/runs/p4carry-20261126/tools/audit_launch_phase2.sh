#!/bin/bash
set -u
revision=${1:?}
cd "$(dirname "$0")/../../../../.."
python3 phase2audit/tree/evidence/p4carry-20261126/tools/audits_phase2.py "$revision" phase2/STATUS.tsv > phase2audit/audit.log 2>&1
status=$?
printf '%s\n' "$status" > phase2audit/AUDIT-EXIT
: > phase2audit/AUDIT-DONE
