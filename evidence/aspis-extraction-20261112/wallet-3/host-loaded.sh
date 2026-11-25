#!/usr/bin/env bash
# Status: target not yet established. Expected work: read-only loaded ELF audit.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111"
export ASPIS_LOCAL_RPC="$(python3 -c 'import urllib.parse; print(urllib.parse.urlunsplit(("http","127.0.0.1:18899","","","")))')"
"$W/wallet-2/venv/bin/python" "$W/wallet-2/audit_loaded.py" "$W/wallet-3/local-10/public/loaded-programs.json"
