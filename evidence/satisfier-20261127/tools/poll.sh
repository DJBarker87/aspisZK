#!/bin/bash
set -eu
: "${BUILD_SSH:?live destination required}"
revision=${SAT_SOURCE_REV:-$(git rev-parse HEAD)}
# No long ssh session is retained. Raw output is only displayed or retained
# in the host lane; the committed ledger is collected separately.
timeout 300 ssh -o ConnectTimeout=15 -o ServerAliveInterval=15 -o ServerAliveCountMax=4 "$BUILD_SSH" "bash project-offloads/satisfier-20261127/$revision/tree/evidence/satisfier-20261127/tools/status.sh $*"
