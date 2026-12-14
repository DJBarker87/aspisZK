#!/usr/bin/env bash
set -euo pipefail
name=${1:?ELF basename}
mode=${2:-strict}
asset=${3:-spl}
export SIM_SIGNER="$PWD/../sim-keys/oct25"
test -f "$SIM_SIGNER"
unset DIAG NATIVE
if [[ $mode == diag ]]; then export DIAG=1; fi
if [[ $asset == sol ]]; then export NATIVE=1; fi
mkdir -p "$name"
O="$HOME/project-offloads"
P="$O/gm-pqpin2-20261207/v3-elf-a/aspis_pool.so"
args=()
if [[ ${MATRIX:-0} != 1 ]]; then args+=(--cpi-only); fi
./opening_runner "$P" "$P" "$PWD/$name.so" "$O/demo-relayer-20261201/artifacts/noop/spl_noop.so" "$O/gm-pqpin-20261207/out-sbf-fault/relayer_fee_fault_token.so" "$PWD/$name/$asset-$mode.json" "${args[@]}" >"$name/$asset-$mode.log" 2>&1
python3 - "$name/$asset-$mode.json" <<'PY'
import json,sys,hashlib
s=json.load(open(sys.argv[1])); rows=s['rows']
for r in rows: print(r['operation'],r['fee'],r['proof_bytes'],r['signed_cu_limit'],r['transaction_cu'],hashlib.sha256(bytes.fromhex(r['return_data_hex'])).hexdigest(),r['vault'],r['payout'],r['destination'])
assert len(rows)==(4 if __import__('os').environ.get('MATRIX')=='1' else 1)
PY
