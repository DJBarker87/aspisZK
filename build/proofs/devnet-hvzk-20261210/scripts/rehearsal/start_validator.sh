#!/usr/bin/env bash
# Fresh local validator: devnet registry, upload and noop programs (cloned accounts of 9 Dec), devnet rent (pending rent features),
# the new Pool and the new verifier loaded at their real program ids under the LOCAL test authority (no real key leaves the Mac).
set -euo pipefail
source "$(dirname "$0")/env.sh"; cd "$W"
AUTH=$(solana-keygen pubkey keys/authority.json)
SLOT=$(curl -s https://api.devnet.solana.com -H content-type:application/json -d '{"jsonrpc":"2.0","id":1,"method":"getSlot","params":[{"commitment":"finalized"}]}' | python3 -c 'import sys,json;print(json.load(sys.stdin)["result"])')
echo "devnet slot for warp: $SLOT"
rm -rf ledger; mkdir -p ledger logs
systemd-run --user --scope -p MemoryMax=3G -p MemoryHigh=2500M -p MemorySwapMax=0 --unit=dh-val \
  solana-test-validator --reset --ledger "$W/ledger" --rpc-port $RPC_PORT --faucet-port $FAUCET_PORT --gossip-port $GOSSIP_PORT \
  --bind-address 127.0.0.1 --dynamic-port-range 18010-18050 --ticks-per-slot 16 --limit-blockstore-size 3000000 \
  --account-dir "$W/state/accounts" --account-dir "$W/state/features_pending" --slots-per-epoch 64 \
  --deactivate-feature $(cat $W/state/deactivate.txt) rntCigrTppP5JdZz7K8TyN9sMzLdAcXp8SejYpVpX6D rnt8ZQpz2HYhX3DkYBDGjJS1a36mYq69oXka7JrhEdi rntD7invRBswCAdKtRsh1G4psKjrPdS3BKqtnA78C7N rntTjNZ9boq8owDxjGVFHPfWNQPDaKiM5JcjxmDGg47 \
  --upgradeable-program $POOL "$SO/aspis_pool.so" $AUTH \
  --upgradeable-program $VERIFIER "$SO/aspis_r1_cost_probe_program.so" $AUTH \
  --warp-slot "$SLOT" --quiet > logs/validator.out 2>&1 < /dev/null &
for i in $(seq 1 90); do solana -u $LOCAL cluster-version >/dev/null 2>&1 && break; sleep 1; done
solana -u $LOCAL cluster-version; solana -u $LOCAL genesis-hash
