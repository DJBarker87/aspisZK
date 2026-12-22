#!/usr/bin/env bash
# Run once in a fresh, empty build directory with the PROVER9 environment.
set -euo pipefail
v2=$(cd "$(dirname "$0")/.." && pwd)
[[ -z "$(ls -A .)" ]]
bash "$v2/coupling5/check.sh" Driver Seed Parametric Running Stopping Monitor MonitorFor \
  ClientRun Adaptive Capacity ReservationGap WalletRun WalletDriver CampaignWallet
cp "$v2/coupling6/Birthday.lean" "$v2/coupling/"{Domain,Distance}.lean \
  "$v2/coupling3/"{MaskRoute,MaskOrder}.lean "$v2/coupling2/SettlementLog.lean" \
  "$v2/coupling7/"*.lean src/
# Narrow the imports to declarations used by these two files.
sed 's/^import Join$/import Distance/' "$v2/coupling/Logged.lean" >src/Logged.lean
sed 's/^import Derivation$/import FieldValues/' "$v2/coupling/CounterBridge.lean" >src/CounterBridge.lean
bash "$v2/coupling5/check.sh" Birthday Domain Distance DuplicateGap Prefix Issued RetryLaw \
  LedgerLaw Charge Monitor7 MaskRoute MaskOrder FieldOrder FieldValues Witness7 Logged \
  SettlementLog Log7 NoiseWitness Settlement7 Lower7 CounterBridge Draw7 Context7 \
  Branch7 Failure7 Clock7 Publish7 Replay7 RankOrder Live7 ComposeCoupled
python3 -B "$v2/coupling7/audit.py"
