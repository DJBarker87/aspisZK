#!/usr/bin/env bash
# Status: target not yet established. Read-only local loaded ELF audit; no build.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-2"
export ASPIS_LOCAL_RPC="$(python3 -c 'import urllib.parse; print(urllib.parse.urlunsplit(("http","127.0.0.1:18899","","","")))')"
"$W/venv/bin/python" "$W/audit_loaded.py" "$W/local-15/public/loaded-programs.json"
