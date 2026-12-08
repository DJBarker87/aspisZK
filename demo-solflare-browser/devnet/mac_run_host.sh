#!/usr/bin/env bash
# Host side of a Mac run (mac_e2e.py). Fed on stdin over ssh: `ssh HOST 'bash -s begin RUN' < mac_run_host.sh`.
#   begin RUN : enable the test provider with a fresh per-run key (printed once on stdout, for the Mac driver only)
#               and record the relayer's finalized signatures before the run.
#   end RUN   : remove the test-provider key, wait for reconciliation, then audit every new relayer transaction
#               (finalized) for the demo wallet and its token account. The keyed RPC URL never leaves the host.
# Tool code, nothing proved.
set -euo pipefail
C="$HOME/.config/aspis-devnet-demo-20261201"; R="$C/run/private/relay-recovery"; S="$HOME/project-offloads/devnet-demo-20261201/mac-$2"
mkdir -p "$S"; umask 077
case "$1" in
begin)
  ls "$R" | grep '\.finalized$' | sed 's/\.finalized$//' | sort > "$S/before.txt"
  KEY=$(head -c 24 /dev/urandom | base64 | tr -d '/+='); printf '%s' "$KEY" > "$C/run/private/test-provider.enabled"; printf '%s' "$KEY" ;;
end)
  rm -f "$C/run/private/test-provider.enabled"
  for _ in $(seq 240); do ls "$R" | grep -q '\.wire$' || break; sleep 1; done
  ls "$R" | grep '\.finalized$' | sed 's/\.finalized$//' | sort > "$S/after.txt"
  comm -13 "$S/before.txt" "$S/after.txt" > "$S/new.txt"
  RPC_FILE="$C/rpc-url" DEMO="$C/run/public/demo.json" R="$R" python3 - "$S/new.txt" <<'PY'
import json, os, pathlib, sys, urllib.request
RPC = pathlib.Path(os.environ['RPC_FILE']).read_text().strip(); DEMO = json.loads(pathlib.Path(os.environ['DEMO']).read_text())
def rpc(m, p):
    r = urllib.request.Request(RPC, json.dumps(dict(jsonrpc='2.0', id=1, method=m, params=p)).encode(), {'Content-Type': 'application/json'})
    v = json.load(urllib.request.urlopen(r, timeout=60)); assert 'error' not in v; return v['result']
txs = []
for s in pathlib.Path(sys.argv[1]).read_text().split():
    t = rpc('getTransaction', [s, dict(encoding='json', commitment='finalized', maxSupportedTransactionVersion=1)])
    keys = t['transaction']['message']['accountKeys']
    txs.append(dict(sig=s, slot=t['slot'], err=t['meta']['err'], fee=t['meta']['fee'], cu=t['meta'].get('computeUnitsConsumed'),
                    user_present=DEMO['user'] in keys or DEMO['source'] in keys))
R = pathlib.Path(os.environ['R'])
print(json.dumps(dict(relayer_transactions=txs, audit=dict(count=len(txs), user_present_in=[t['sig'] for t in txs if t['user_present']],
      errors=[t['sig'] for t in txs if t['err'] is not None], unreconciled=[p.stem for p in R.glob('*.wire')], mismatch=[p.stem for p in R.glob('*.mismatch')]))))
PY
  ;;
esac
