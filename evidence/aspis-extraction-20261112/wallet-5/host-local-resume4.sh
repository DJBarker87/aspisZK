#!/usr/bin/env bash
# Status: target not yet established. Expected heavy work: fresh validator and proof generation.
# Expected work: local validator plus real proof generation, not compilation.
# No RPC endpoint is persisted. Keys and note authority remain in private/.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-5"
export RAYON_NUM_THREADS=4 SOLANA_RAYON_THREADS=4
export PATH="$HOME/.local/share/solana/install/active_release/bin:$PATH"
PREV="$HOME/project-offloads/future-version-20261111/wallet-2"
RUN="$W/local-01"
mkdir -p "$RUN"
cd "$W/artifacts"
cat <<'SUMS' | sha256sum --check --strict
ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9  verifier.so
9bfa408ab9f819cd75ce765921fda4adc25015d7850588665235207c8728c873  pool.so
9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874  upload.so
7ad46f0d4b102a7c9699149d23bf6e065b6151feeaca95977d0a3146167d01ab  registry.so
SUMS
export ASPIS_LOCAL_ARTIFACTS="$W/artifacts"
export ASPIS_LOCAL_PYTHON="$PREV/venv/bin/python"
export ASPIS_LOCAL_RPC="$(python3 -c 'import urllib.parse; print(urllib.parse.urlunsplit(("http","127.0.0.1:20899","","","")))')"
HELPER="$W/src/crates/aspis-wallet/examples/local_rpc.py"
BIN="$W/target/release/examples/redeem"
# Preparation already retained; resume the same genesis/pool, no recorded setup sends.
PAYER="$(python3 -c 'import json,sys;print(json.load(open(sys.argv[1]))["keys"]["payer"])' "$RUN/public/setup-identities.json")"
RUST_LOG=warn python3 "$W/local_validator.py" "$RUN/validator-resume4.log" solana-test-validator --log --ledger "$RUN/ledger" --bind-address 127.0.0.1 \
 --rpc-port 20899 --faucet-port 20901 --gossip-port 20902 --dynamic-port-range 20910-20950 \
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
