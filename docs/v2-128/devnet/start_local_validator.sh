#!/usr/bin/env bash
# Launch a local Agave 4.4.2 solana-test-validator configured to match live devnet:
#   - sBPFv3 enabled (SIMD-0178/0189/0377), SIMD-0500 (sBPFv3 deploy only), SIMD-0385 (TxV1),
#     SIMD-0433 (Loader V3 ProgramData = ELF length), SIMD-0437-3 (2,575 lamports/byte rent).
#   - Deactivates features active locally in Agave 4.4.2 that are inactive on live devnet
#     (including rnt8ZQp... legacy 6,960 reset, rntD7in... 1,322, rntTjNZ... 696).
#   - Loads SPL Noop (noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV) for the ASC8 delivery carrier.
#   - Runs inside a capped systemd user scope with MemorySwapMax=0.
#
# Usage: start_local_validator.sh <agave_bin_dir> <spl_noop_so> <work_dir> [rpc_port]
set -euo pipefail

AGAVE_BIN=${1:?supply agave-v4.4.2/bin path}
NOOP_SO=${2:?supply spl_noop.so path}
WORK=${3:?supply work directory}
RPC_PORT=${4:-18899}
FAUCET_PORT=$((RPC_PORT + 1))
GOSSIP_PORT=$((RPC_PORT + 2))
DYN_START=$((RPC_PORT + 10))
DYN_END=$((RPC_PORT + 40))

export PATH="$AGAVE_BIN:$PATH"
mkdir -p "$WORK/logs"
rm -rf "$WORK/ledger"

# Features active by default in local Agave 4.4.2 test-validator that are INACTIVE on live devnet
# (14 Dec 2026): 27 local-only features + 3 inactive rent tiers so SIMD-0437-3 (2,575 lamports/byte)
# matches live devnet exactly.
DEACTIVATE=(
  51VCKU5eV6mcTc9q9ArfWELU2CqDoi13hdAjr6fHMdtv
  5TuppMutoyzhUSfuYdhgzD47F92GL1g89KpCZQKqedxP
  6TkHkRmP7JZy1fdM6fg5uXn76wChQBWGokHBJzrLB3mj
  7XRJcS5Ud5vxGB54JbK9N2vBZVwnwdBNeJW1ibRgD9gx
  8aXvSuopd1PUj7UhehfXJRg6619RHp8ZvwTyyJHdUYsj
  9LZdXeKGeBV6hRLdxS1rHbHoEUsKqesCC2ZAPTPKJAbK
  9onWzzvCzNC2jfhxxeqRgs5q7nFAAKpCUvkj6T6GJK9i
  Crbnc267wkJvFhYakqwWWX57sx5bkrftJLekzy6yWKLT
  DT4n6ABDqs6w4bnfwrXT9rsprcPf6cdDga1egctaPkLC
  EaQpmC6GtRssaZ3PCUM5YksGqUdMLeZ46BQXYtHYakDS
  ExtendProgCheckedWi11BeDe1eted11111111111111
  FEEXbxUuKobtrt1qNK5pjtzbPQhsppBTrNNG74xu4mai
  FastLeaderHandover11111111111111111111111111
  GvDsGDkH5gyzwpDhxNixx8vtx1kwYHH13RiNAPw27zXb
  HTW2pSyErTj4BV6KBM9NZ9VBUJVxt7sacNWcf76wtzb3
  LoaderV4WasAbandoned11111111111111111111111
  RfEcA95xnhuwooVAhUUksEJLZBF7xKCLuqrJoqk4Zph
  TestFeature11111111111111111111111111111111
  TestFeature21111111111111111111111111111111
  VoteAccount1nitia1izeV211111111111111111111
  chaie9S2zVfuxJKNRGkyTDokLwWxx6kD2ZLsqQHaDD8
  ddibiks7RHZR69QXYMCmk4EZNt6WckspTqEEWv6cS38
  depVvnQ2UysGrhwdiwU42tCadZL8GcBb1i2GYhMopQv
  expH2ppKPW2ANEdEmAjfhSEcnBQJfmoX4FjuNpe9ttg
  zk1snxsc6Fh3wsGNbbHAJNHiJoYgF29mMnTSusGx5EJ
  zkNLP7EQALfC1TYeB3biDU7akDckj8iPkvh9y2Mt2K3
  zkiTNuzBKxrCLMKehzuQeKZyLtX2yvFcEKMML8nExU8
  rnt8ZQpz2HYhX3DkYBDGjJS1a36mYq69oXka7JrhEdi
  rntD7invRBswCAdKtRsh1G4psKjrPdS3BKqtnA78C7N
  rntTjNZ9boq8owDxjGVFHPfWNQPDaKiM5JcjxmDGg47
)

DEACT_FLAGS=()
for f in "${DEACTIVATE[@]}"; do
  DEACT_FLAGS+=(--deactivate-feature "$f")
done

UNIT="v2-devnet-val-${RPC_PORT}"
systemd-run --user --scope -p MemoryHigh=3G -p MemoryMax=4G -p MemorySwapMax=0 --unit="$UNIT" \
  "$AGAVE_BIN/solana-test-validator" \
    --reset \
    --ledger "$WORK/ledger" \
    --rpc-port "$RPC_PORT" \
    --faucet-port "$FAUCET_PORT" \
    --gossip-port "$GOSSIP_PORT" \
    --bind-address 127.0.0.1 \
    --dynamic-port-range "${DYN_START}-${DYN_END}" \
    --ticks-per-slot 16 \
    --slots-per-epoch 64 \
    --limit-blockstore-size 3000000 \
    "${DEACT_FLAGS[@]}" \
    --bpf-program noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV "$NOOP_SO" \
    --quiet > "$WORK/logs/validator.out" 2>&1 < /dev/null &

VAL_PID=$!
echo "$VAL_PID" > "$WORK/validator.pid"
echo "$UNIT" > "$WORK/validator.unit"

LOCAL="http://127.0.0.1:${RPC_PORT}"
for _ in $(seq 1 90); do
  if "$AGAVE_BIN/solana" -u "$LOCAL" cluster-version >/dev/null 2>&1; then
    echo "Local validator ready on $LOCAL (pid=$VAL_PID, unit=$UNIT)"
    "$AGAVE_BIN/solana" -u "$LOCAL" cluster-version
    "$AGAVE_BIN/solana" -u "$LOCAL" genesis-hash
    "$AGAVE_BIN/solana" -u "$LOCAL" rent 0
    "$AGAVE_BIN/solana" -u "$LOCAL" rent 1000
    exit 0
  fi
  sleep 1
done

echo "Local validator failed to start; tail of log:" >&2
tail -n 40 "$WORK/logs/validator.out" >&2
exit 1
