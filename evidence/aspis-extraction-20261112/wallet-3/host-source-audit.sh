#!/usr/bin/env bash
# Status: target not yet established. Read-only exact assigned-pin source audit.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-3"
cd "$W/src"
sha256sum --check --strict "$W/PINNED-INPUTS.sha256" > "$W/pinned-input-check.log"
sha256sum "$W/PINNED-INPUTS.sha256"
echo 'Status: target not yet established. Assigned-pin source hashes match; no proving.'
