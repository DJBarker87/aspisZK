#!/usr/bin/env bash
# Devnet HVZK deploy, 10 Dec 2026 (owner: fresh Pool id, unchanged Pool binary, new verifier; close the old Pool).
# usage: deploy-hvzk.sh programs | close-old
# Prints public keys, signatures and hashes only. Key files are passed to the CLI by path and never read here.
set -eo pipefail
BIN=$HOME/aspis-lead-infra/tools/agave-v4.4.2/solana-release/bin
D=$HOME/aspis-lead-infra/devpin-mac/hvzk-20261210
KEY=$HOME/.config/solana/aspis-deploy/devnet-payer-20261029.json
RPC=${RPC:-https://api.devnet.solana.com}
AUTH=CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t
POOL=FWWkFSxs9ZnbxLaqEmvCZYRRE9SZT9SJWV2tDADYr15t
VERIFIER=ADhVUQiTAL9uYcWS2qCr7z5dYTGWSAmRasQnE3GJc2iq
OLD_POOL=4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1
POOL_HASH=31ad377c21a8e5451a241cd288657af06d7d555c79592ebf338cb05b43529cba
VERIFIER_HASH=e3af63e4f6c93632988d99852bb1d61b6f05a1e88b8dd406ad8e877ce48e6340
S() { "$BIN/solana" -u "$RPC" "$@"; }
test "$("$BIN/solana" --version | awk '{print $2}')" = 4.4.2
test "$("$BIN/solana-keygen" pubkey "$KEY")" = "$AUTH"
test "$(curl -s $RPC -H content-type:application/json -d '{"jsonrpc":"2.0","id":1,"method":"getGenesisHash"}' | python3 -c 'import sys,json;print(json.load(sys.stdin)["result"])')" = EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG
echo "cluster devnet (genesis EtWTRABZ...) OK"
bal() { S balance "$AUTH" --lamports | cut -d' ' -f1; }
# write the ELF to a buffer whose keypair file we own (a failed write is resumed by rerunning write-buffer on the same
# buffer), then deploy from the buffer; the buffer is consumed by the deploy.
deploy_one() {
  local so=$1 pk=$2 bk=$3 len=$4
  [ -f "$D/$bk" ] || "$BIN/solana-keygen" new --no-bip39-passphrase --silent -o "$D/$bk" >/dev/null
  chmod 600 "$D/$bk"; echo "buffer $("$BIN/solana-keygen" pubkey "$D/$bk") for $so"
  local ok=0
  for t in 1 2 3 4 5; do
    if S program write-buffer "$D/$so" --buffer "$D/$bk" --keypair "$KEY" --buffer-authority "$KEY" --max-len "$len" ${WB_FLAGS:-}; then ok=1; break; fi
    echo "write-buffer attempt $t failed; retrying on the same buffer"; sleep 20
  done
  [ $ok = 1 ] || { echo "WRITE-BUFFER FAILED for $so"; exit 4; }
  S program deploy --buffer "$D/$bk" --program-id "$D/$pk" --keypair "$KEY" --upgrade-authority "$KEY" --max-len "$len"
}
case "${1:?step}" in
programs)
  test "$("$BIN/solana-keygen" pubkey "$D/pool-program-keypair.json")" = "$POOL"
  test "$("$BIN/solana-keygen" pubkey "$D/verifier-program-keypair.json")" = "$VERIFIER"
  test "$(shasum -a 256 "$D/pool_v3.so" | cut -d' ' -f1)" = "$POOL_HASH"
  test "$(shasum -a 256 "$D/verifier_v3.so" | cut -d' ' -f1)" = "$VERIFIER_HASH"
  echo "authority before: $(bal) lamports"
  date -u +"pool deploy start %H:%M:%S"
  deploy_one pool_v3.so pool-program-keypair.json buffer-pool.json 365376
  echo "authority after pool deploy: $(bal) lamports"
  date -u +"verifier deploy start %H:%M:%S"
  deploy_one verifier_v3.so verifier-program-keypair.json buffer-verifier.json 901184
  echo "authority after verifier deploy: $(bal) lamports"
  date -u +"verifier finalize %H:%M:%S"
  S program set-upgrade-authority "$VERIFIER" --final --upgrade-authority "$KEY" --keypair "$KEY"
  T=$(mktemp -d)
  S program dump "$POOL" "$T/p.so" >/dev/null; S program dump "$VERIFIER" "$T/v.so" >/dev/null
  GP=$(shasum -a 256 "$T/p.so" | cut -d' ' -f1); GV=$(shasum -a 256 "$T/v.so" | cut -d' ' -f1); rm -rf "$T"
  echo "dump pool $GP"; echo "dump verifier $GV"
  test "$GP" = "$POOL_HASH" && test "$GV" = "$VERIFIER_HASH" && echo "DUMP HASHES OK"
  S program show "$POOL"; S program show "$VERIFIER"
  echo "authority after: $(bal) lamports"
  date -u +"done %H:%M:%S" ;;
close-old)
  S program show "$OLD_POOL"
  B0=$(bal); echo "authority before close: $B0 lamports"
  date -u +"close start %H:%M:%S"
  S program close "$OLD_POOL" --bypass-warning --recipient "$AUTH" --authority "$KEY" --keypair "$KEY"
  B1=$(bal); echo "authority after close: $B1 lamports (recovered net $((B1-B0)) lamports)"
  S program show "$OLD_POOL" 2>&1 | tail -2 || true
  date -u +"done %H:%M:%S" ;;
esac
