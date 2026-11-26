#!/bin/bash
set -eu
# The live destination is supplied by the caller and is never recorded here.
: "${BUILD_SSH:?live ssh destination required}"
label=${1:?}; module=${2:?}
[[ "$label" =~ ^j[0-9]+$ && "$module" =~ ^OneSpend[A-Za-z]+$ ]] || exit 96
revision=$(git rev-parse HEAD)
git archive "$revision" evidence/clean-20261126 | timeout 300 ssh -o ConnectTimeout=15 -o ServerAliveInterval=15 -o ServerAliveCountMax=4 "$BUILD_SSH" "mkdir -p project-offloads/clean-20261126/$revision/tree; tar -x -C project-offloads/clean-20261126/$revision/tree; nohup python3 project-offloads/clean-20261126/$revision/tree/evidence/clean-20261126/tools/host_target.py $revision $label $module > project-offloads/clean-20261126/$label.launch 2>&1 < /dev/null & echo launched"
