#!/bin/bash
set -eu
: "${BUILD_SSH:?live destination required}"
label=${1:?}; module=${2:?}
[[ "$label" =~ ^j[0-9]+$ && "$module" =~ ^Sat[A-Za-z0-9]+$ ]] || exit 96
revision=$(git rev-parse HEAD)
timeout 300 ssh -o ConnectTimeout=15 -o ServerAliveInterval=15 -o ServerAliveCountMax=4 "$BUILD_SSH" "if [ ! -f project-offloads/satisfier-20261127/$revision/tree/evidence/satisfier-20261127/tools/host_target.py ]; then echo source-archive-absent-deploy-first; exit 95; fi; nohup python3 project-offloads/satisfier-20261127/$revision/tree/evidence/satisfier-20261127/tools/host_target.py $revision $label $module > project-offloads/satisfier-20261127/$label.launch 2>&1 < /dev/null & echo launched"
