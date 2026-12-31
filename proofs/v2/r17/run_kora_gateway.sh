#!/usr/bin/env bash
# Launch the Aspis V2 Kora gateway (and optional background orphan-staging sweeper)
# in front of a stock Solana Foundation Kora v3.1.0 node.
#
# Usage:
#   bash docs/v2-128/r17/run_kora_gateway.sh /path/to/kora-gateway.json [--with-sweeper]
set -euo pipefail

if [[ $# -lt 1 ]]; then
    echo "Usage: $0 <kora-gateway.json> [--with-sweeper]" >&2
    exit 2
fi

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
CFG=$1
shift
WITH_SWEEPER=0
for arg in "$@"; do
    case "$arg" in
        --with-sweeper) WITH_SWEEPER=1 ;;
        *) echo "unknown option: $arg" >&2; exit 2 ;;
    esac
done

PYTHON_BIN="${ASPIS_PYTHON:-python3}"

if [[ "$WITH_SWEEPER" -eq 1 ]]; then
    read -r KORA_URL UPLOAD_PROG VERIFIER_PROG TX_VER < <("$PYTHON_BIN" -c '
import json, sys
c = json.load(open(sys.argv[1]))
print(c["kora_url"], c["upload_program"], c["verifier"], c.get("tx_version", 1))
' "$CFG")
    SIGNER_PK=$("$PYTHON_BIN" -c '
import json, sys, urllib.request
body = json.dumps({"jsonrpc":"2.0","id":1,"method":"getPayerSigner","params":{}}).encode()
req = urllib.request.Request(sys.argv[1], body, {"Content-Type":"application/json"})
print(json.load(urllib.request.urlopen(req, timeout=15))["result"]["signer_address"])
' "$KORA_URL")
    "$PYTHON_BIN" "$SCRIPT_DIR/kora_orphan_sweeper.py" \
        --signer-pubkey "$SIGNER_PK" \
        --via-kora "$KORA_URL" \
        --upload-program "$UPLOAD_PROG" \
        --verifier-program "$VERIFIER_PROG" \
        --tx-version "$TX_VER" \
        --min-age-seconds 180 \
        --watch-interval 120 &
    SWEEPER_PID=$!
    trap 'kill "$SWEEPER_PID" 2>/dev/null || true' EXIT
fi

exec "$PYTHON_BIN" "$SCRIPT_DIR/kora_aspis_gateway.py" "$CFG"
