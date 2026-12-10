#!/usr/bin/env bash
source "$(dirname "$0")/env.sh"; cd "$W"
case "${1:-status}" in
 up)
  "$VENV/bin/python" scripts/stack.py "$W"
  setsid systemd-run --user --scope -p MemoryMax=1G -p MemorySwapMax=0 --unit=dh-relayer env ASPIS_RELAYER_TIMING=1 "$OUT/bin/relayer" run/new/relayer.json > logs/relayer.log 2>&1 < /dev/null &
  setsid systemd-run --user --scope -p MemoryMax=500M -p MemorySwapMax=0 --unit=dh-demo env ASPIS_DEVNET_RPC_FILE="$W/run/rpc-url" "$VENV/bin/python" "$OUT/bin/demo_server.py" run/new/server.json > logs/demo.log 2>&1 < /dev/null &
  echo "stack launching" ;;
 down) for u in dh-demo dh-relayer dh-drive; do systemctl --user stop $u.scope 2>/dev/null || true; done; echo down ;;
 status) systemctl --user list-units --type=scope --no-legend | grep -E "dh-" | awk '{print $1,$3,$4}' ;;
esac
