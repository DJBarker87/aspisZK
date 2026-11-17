#!/usr/bin/env bash
# Status: target not yet established. Offline wire/HPKE audit, no RPC or proving.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-2"
"$W/venv/bin/python" "$W/verify_payloads.py" "$W/local-15" "$W/target/release/examples/note_commitments"
