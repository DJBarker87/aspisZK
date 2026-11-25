#!/usr/bin/env bash
# Status: target not yet established. Expected heavy work: fresh validator and proof generation.
# Expected work: local validator plus real proof generation, not compilation.
# No RPC endpoint is persisted. Keys and note authority remain in private/.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-3"
export PATH="$HOME/.local/share/solana/install/active_release/bin:$PATH"
PREV="$HOME/project-offloads/future-version-20261111/wallet-2"
RUN="$W/local-10"
mkdir -p "$RUN"
cd "$W/artifacts"
cat <<'SUMS' | sha256sum --check --strict
ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9  verifier.so
ef97f4f224d8ab2c654f94b4e5718e5ab01fc6f5a8109e345809c63af72d6a3e  pool.so
9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874  upload.so
7ad46f0d4b102a7c9699149d23bf6e065b6151feeaca95977d0a3146167d01ab  registry.so
SUMS
export ASPIS_LOCAL_ARTIFACTS="$W/artifacts"
export ASPIS_LOCAL_PYTHON="$PREV/venv/bin/python"
export ASPIS_LOCAL_RPC="$(python3 -c 'import urllib.parse; print(urllib.parse.urlunsplit(("http","127.0.0.1:18899","","","")))')"
HELPER="$W/src/crates/aspis-wallet/examples/local_rpc.py"
BIN="$W/target/release/examples/local"
"$BIN" prepare "$RUN" "$HELPER"
PAYER="$(python3 -c 'import json,sys;print(json.load(open(sys.argv[1]))["keys"]["payer"])' "$RUN/public/setup-identities.json")"
RUST_LOG=warn python3 "$W/local_validator.py" "$RUN/validator.log" solana-test-validator --log --ledger "$RUN/ledger" --bind-address 127.0.0.1 \
 --rpc-port 18899 --faucet-port 18901 --gossip-port 18902 --dynamic-port-range 18910-18950 \
 --ticks-per-slot 8 --limit-ledger-size 50000 --mint "$PAYER" --account-dir "$RUN/genesis" > /dev/null 2>&1 &
VALIDATOR_PID=$!
trap 'kill "$VALIDATOR_PID" 2>/dev/null || true; wait "$VALIDATOR_PID" 2>/dev/null || true' EXIT
"$PREV/venv/bin/python" - <<'PY'
import os,json,urllib.request,time
for _ in range(60):
    try:
        req=urllib.request.Request(os.environ['ASPIS_LOCAL_RPC'],json.dumps(dict(jsonrpc='2.0',id=1,method='getHealth',params=[])).encode(),{'Content-Type':'application/json'})
        with urllib.request.urlopen(req,timeout=1) as response:
            if json.load(response).get('result')=='ok':break
    except Exception:pass
    time.sleep(1)
else:raise SystemExit('local validator did not start; retain ledger and keys')
PY
"$BIN" run "$RUN" "$HELPER"
"$PREV/venv/bin/python" "$W/audit_public.py" "$RUN"
