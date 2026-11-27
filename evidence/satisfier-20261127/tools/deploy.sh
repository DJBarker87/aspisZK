#!/bin/bash
set -eu
: "${BUILD_SSH:?live destination required}"
revision=$(git rev-parse HEAD)
# The selected dependency sources already belong to revision. Each import
# remains on the predecessor's read-only object path, never copy-seeded.
git archive "$revision" evidence/satisfier-20261127 | gzip -c | timeout 300 ssh -o ConnectTimeout=15 -o ServerAliveInterval=15 -o ServerAliveCountMax=4 "$BUILD_SSH" "export STREAMB_CAP_G=2; \"\$HOME/streamb-slots/turn.sh\"; systemd-run --user --scope --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 bash -c 'mkdir -p project-offloads/satisfier-20261127/$revision/tree; tar -xz -C project-offloads/satisfier-20261127/$revision/tree'"
