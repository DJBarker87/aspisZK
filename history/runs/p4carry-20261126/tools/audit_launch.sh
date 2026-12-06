#!/bin/bash
set -u
revision=${1:?}; cd "$(dirname "$0")/../../../../../.."
python3 fixes/audits/tree/evidence/p4carry-20261126/tools/audits.py "$revision" fixes/audits/status.tsv > fixes/audits/launcher 2>&1
status=$?
printf '%s\n' "$status" > fixes/audits/AUDIT-EXIT
: > fixes/audits/AUDIT-DONE
