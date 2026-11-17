#!/usr/bin/env bash
# Status: target not yet established. Offline read-only confidentiality scan.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-2"
"$W/venv/bin/python" "$W/audit_exports.py"
