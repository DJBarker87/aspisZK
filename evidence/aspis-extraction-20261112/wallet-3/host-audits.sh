#!/usr/bin/env bash
# Status: target not yet established. Expected work: independent byte/HPKE audits.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-3"
PYTHON="$HOME/project-offloads/future-version-20261111/wallet-2/venv/bin/python"
"$PYTHON" "$W/verify_payloads.py" "$W/local-10" "$W/target/release/examples/note_commitments"
"$PYTHON" "$W/audit_exports.py" local-10
