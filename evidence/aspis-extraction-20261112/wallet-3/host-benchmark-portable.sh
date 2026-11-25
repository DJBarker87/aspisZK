#!/usr/bin/env bash
# Status: target not yet established. Prespecified paired wall-time benchmark; real proof generation.
# Twenty OS entry calls, same semantic inputs per pair, no funding or broadcasts.
set -euo pipefail
export ASPIS_SLOT_ROOT="$HOME/project-offloads/future-version-20261111"
export ASPIS_PAIR_CONDITIONS="$ASPIS_SLOT_ROOT/wallet-3/pair_conditions.py"
W="$HOME/project-offloads/future-version-20261111/wallet-3"
export PATH="$HOME/.local/share/solana/install/active_release/bin:$PATH"
PREV="$HOME/project-offloads/future-version-20261111/wallet-2"
RUN="$W/size-14"
# Preserve the failed copied fast-snapshot paths; restart from the portable
# snapshot archive under the lane-owned account directory, without reset.
test ! -e "$RUN/preserved-fast-snapshot-16"
mv "$RUN/ledger/snapshot" "$RUN/preserved-fast-snapshot-16"
mv "$RUN/ledger/accounts" "$RUN/preserved-account-files-16"
export ASPIS_SIZE_REFERENCE="$PREV/local-15/public/size-result.json"
export ASPIS_LOCAL_ARTIFACTS="$W/artifacts" ASPIS_LOCAL_PYTHON="$PREV/venv/bin/python"
export ASPIS_LOCAL_RPC="$(python3 -c 'import urllib.parse; print(urllib.parse.urlunsplit(("http","127.0.0.1:18899","","","")))')"
RUST_LOG=warn python3 "$W/local_validator.py" "$RUN/validator-benchmark-27.log" solana-test-validator --log --ledger "$RUN/ledger" --bind-address 127.0.0.1 --rpc-port 18899 --faucet-port 18901 --gossip-port 18902 --dynamic-port-range 18910-18950 --limit-ledger-size 50000 > /dev/null 2>&1 &
VALIDATOR_PID=$!
trap 'kill "$VALIDATOR_PID" 2>/dev/null || true; wait "$VALIDATOR_PID" 2>/dev/null || true' EXIT
"$PREV/venv/bin/python" - <<'PY'
import os,json,urllib.request,time
opener=urllib.request.build_opener(urllib.request.ProxyHandler({}))
for _ in range(60):
    try:
        req=urllib.request.Request(os.environ['ASPIS_LOCAL_RPC'],json.dumps(dict(jsonrpc='2.0',id=1,method='getHealth',params=[])).encode(),{'Content-Type':'application/json'})
        with opener.open(req,timeout=1) as response:
            if json.load(response).get('result')=='ok':break
    except Exception:pass
    time.sleep(1)
else:raise SystemExit('local validator did not restart; retain ledger and keys')
PY
echo 'Status: target not yet established. Expected work: twenty release OS proof-entry calls.'
sha256sum "$W/target/release/examples/paired" "$W/src/crates/aspis-wallet/examples/paired.rs" "$W/src/crates/aspis-wallet/Cargo.lock"
"$W/target/release/examples/paired" "$RUN" "$W/src/crates/aspis-wallet/examples/local_rpc.py"
"$PREV/venv/bin/python" "$W/audit_exports.py" size-14
