#!/bin/bash
set -eu
: "${BUILD_SSH:?live destination required}"
revision=$(git rev-parse HEAD)
# Export only committed source, never build artifacts. This also supplies
# root-workspace manifests required for inherited package metadata.
git archive "$revision" Cargo.toml Cargo.lock crates programs audit/poseidon-pair-probe/program xtask docs/research/v8-r0-zk-20261009/refine evidence/satisfier-20261127 | gzip -c | timeout 300 ssh -o ConnectTimeout=15 -o ServerAliveInterval=15 -o ServerAliveCountMax=4 "$BUILD_SSH" "export STREAMB_CAP_G=2; \"\$HOME/streamb-slots/turn.sh\"; systemd-run --user --scope --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 bash -c 'mkdir -p project-offloads/satisfier-20261127/$revision/tree; tar -xz -C project-offloads/satisfier-20261127/$revision/tree'"
# Remap the retained missing dependencies to their original build paths.
git archive "$revision" evidence/satisfier-20261127/gen/vendor | gzip -c | timeout 300 ssh -o ConnectTimeout=15 -o ServerAliveInterval=15 -o ServerAliveCountMax=4 "$BUILD_SSH" "export STREAMB_CAP_G=2; \"\$HOME/streamb-slots/turn.sh\"; systemd-run --user --scope --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 tar -xz --strip-components=4 -C project-offloads/satisfier-20261127/$revision/tree"
