#!/usr/bin/env bash
# Status: target not yet established. No new spending proof calls. Finalize
# verifier-buffer and old lookup/base refunds, verify balances, audit wires.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-2"
export PATH="$HOME/.local/share/solana/install/active_release/bin:$PATH"
RUN="$W/local-15"
export ASPIS_LOCAL_ARTIFACTS="$W/artifacts" ASPIS_LOCAL_PYTHON="$W/venv/bin/python"
export ASPIS_LOCAL_RPC="$(python3 -c 'import urllib.parse; print(urllib.parse.urlunsplit(("http","127.0.0.1:18899","","","")))')"
python3 "$W/local_validator.py" "$RUN/validator-finalize-38.log" solana-test-validator --log --ledger "$RUN/ledger" --bind-address 127.0.0.1 --rpc-port 18899 --faucet-port 18901 --gossip-port 18902 --dynamic-port-range 18910-18950 --limit-ledger-size 50000 > /dev/null 2>&1 &
VALIDATOR_PID=$!
trap 'kill "$VALIDATOR_PID" 2>/dev/null || true; wait "$VALIDATOR_PID" 2>/dev/null || true' EXIT
"$W/venv/bin/python" - <<'PY'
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
"$W/venv/bin/python" "$W/audit_loaded.py" "$RUN/public/loaded-programs-38.json"
"$W/target/release/examples/local" finalize "$RUN" "$W/src/crates/aspis-wallet/examples/local_rpc.py"
"$W/venv/bin/python" "$W/recover_pending.py" "$RUN" finish "$W/src/crates/aspis-wallet/examples/local_rpc.py"
"$W/venv/bin/python" "$W/audit_public.py" "$RUN"
"$W/venv/bin/python" "$W/verify_payloads.py" "$RUN" "$W/target/release/examples/note_commitments"
