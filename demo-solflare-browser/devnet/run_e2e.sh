#!/usr/bin/env bash
# One devnet payment through the hosted page (headless Chromium, own scope). Expected work: one browser proof per payment
# (about 20-40 s each), RPC reads. No compilation. Usage: run_e2e.sh ATTEMPT [BASE_URL]
set -uo pipefail
C="$HOME/.config/aspis-devnet-demo-20261201"; O="$HOME/project-offloads"; A=${1:?attempt}; BASE=${2:-http://127.0.0.1:8790}
OUT="$O/devnet-demo-20261201/out-$A"; mkdir -p "$OUT"
umask 077; KEY=$(head -c 24 /dev/urandom | base64 | tr -d '/+='); printf '%s' "$KEY" > "$C/run/private/test-provider.enabled"
trap 'rm -f "$C/run/private/test-provider.enabled"' EXIT
DEMO_KEY="$KEY" RUN="$C/run" RPC_FILE="$C/rpc-url" PYTHONPATH="$HOME/.local/lib/python3.12/site-packages" \
  "$O/future-version-20261111/wallet-2/venv/bin/python" "$C/bin/devnet_e2e.py" "$BASE" "$OUT"
