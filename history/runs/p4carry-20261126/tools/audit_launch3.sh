#!/bin/bash
set -u
revision=${1:?}; cd "$(dirname "$0")/../../../../../.."
python3 fixes/audits3/tree/evidence/p4carry-20261126/tools/audits3.py "$revision" fixes/audits3/status.tsv > fixes/audits3/launcher 2>&1
status=$?
printf '%s\n' "$status" > fixes/audits3/AUDIT-EXIT
: > fixes/audits3/AUDIT-DONE
