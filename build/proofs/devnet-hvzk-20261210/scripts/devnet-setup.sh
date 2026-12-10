#!/usr/bin/env bash
# Devnet: registry v2 for the new master, entry naming the new verifier, activate, freeze; native-SOL master, vault, 8 lanes;
# first checkpoint. Keys: the live service key directory (payer, governance), passed by path only.
# The old Pool's keeper-lane notes are moved aside as *.pre-hvzk first (the old Pool is being closed).
set -uo pipefail
L=$HOME/.config/aspis-devnet-sol-20261203; W=$HOME/project-offloads/devhvzk-20261210; BIN=$W/out/bin/setup_sol
POOL=FWWkFSxs9ZnbxLaqEmvCZYRRE9SZT9SJWV2tDADYr15t; VERIFIER=ADhVUQiTAL9uYcWS2qCr7z5dYTGWSAmRasQnE3GJc2iq
RPC=http://127.0.0.1:8791/; REC=$W/devnet-record; mkdir -p "$REC"
test "$(sha256sum $BIN | cut -d" " -f1)" = a394befe2dad1d260355f4c623e6ef23f8b4ad139f43ecf2acd1c6e28227a1e4 || { echo "setup_sol hash mismatch"; exit 2; }
case "${1:?step}" in
 plan) "$BIN" setup --plan --rpc $RPC --key-dir "$L/run/private" --pool $POOL --verifier $VERIFIER ;;
 setup)
  for f in "$L"/run/private/keeper-lane*-0.json; do [ -e "$f" ] && mv -n "$f" "$f.pre-hvzk"; done
  ls "$L/run/private" | grep -c pre-hvzk
  date -u +"setup start %H:%M:%S"
  "$BIN" setup --rpc $RPC --key-dir "$L/run/private" --record-dir "$REC" --pool $POOL --verifier $VERIFIER; echo "setup exit $?"
  date -u +"checkpoint start %H:%M:%S"
  "$BIN" checkpoint --rpc $RPC --key-dir "$L/run/private" --pool $POOL --verifier $VERIFIER; echo "checkpoint exit $?"
  date -u +"done %H:%M:%S" ;;
esac
