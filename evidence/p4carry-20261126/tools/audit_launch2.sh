#!/bin/bash
set -u
revision=${1:?}; cd "$(dirname "$0")/../../../../../.."
python3 fixes/audits2/tree/evidence/p4carry-20261126/tools/audits2.py "$revision" fixes/audits2/status.tsv > fixes/audits2/launcher 2>&1
status=$?
printf '%s\n' "$status" > fixes/audits2/AUDIT-EXIT
: > fixes/audits2/AUDIT-DONE
