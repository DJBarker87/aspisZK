#!/bin/bash
set -eu
: "${BUILD_SSH:?live destination required}"
label=${1:?}; mode=${2:?}
[[ "$label" =~ ^r[0-9]+$ && "$mode" =~ ^(export|proof|check)$ ]] || exit 96
revision=$(git rev-parse HEAD)
# First build permits lockfile creation because this is a new independent
# crate. The resulting lock is retained and committed before later builds.
timeout 300 ssh -o ConnectTimeout=15 -o ServerAliveInterval=15 -o ServerAliveCountMax=4 "$BUILD_SSH" "if [ ! -f project-offloads/satisfier-20261127/$revision/tree/evidence/satisfier-20261127/tools/host_rust.py ]; then echo source-archive-absent-deploy-first; exit 95; fi; nohup python3 project-offloads/satisfier-20261127/$revision/tree/evidence/satisfier-20261127/tools/host_rust.py $revision $label $mode ${3:-} > project-offloads/satisfier-20261127/$label.launch 2>&1 < /dev/null & echo launched"
