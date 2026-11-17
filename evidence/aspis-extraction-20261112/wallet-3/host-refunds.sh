#!/usr/bin/env bash
# Status: target not yet established. Public receipt summary and export audits.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-3"
P="$HOME/project-offloads/future-version-20261111/wallet-2/venv/bin/python"
"$P" "$W/refund_summary.py"
"$P" "$W/audit_exports.py" local-10
"$P" "$W/audit_exports.py" local-04
