#!/usr/bin/env bash
# Use an empty directory on a case-sensitive filesystem with the PIN-5 environment.
set -euo pipefail
unset PYTHONOPTIMIZE
export v2
v2=$(cd "$(dirname "$0")/.." && pwd)
[[ -z "$(ls -A .)" ]]
# Keep the predecessor's imports and generated sources. Give the predecessor
# composition a distinct module name and audit both sets of objects together.
sed -e '/^v2=/d' -e 's/ Live7 ComposeCoupled$/ Live7/' -e '/coupling7\/audit.py/d' \
  "$v2/coupling7/check.sh" | bash -e
cp "$v2/coupling7/ComposeCoupled.lean" src/Source7.lean
python3 -B "$v2/coupling8/stage.py"
cp "$v2/coupling8/"*.lean src/
bash "$v2/coupling5/check.sh" Source7 Checkpoints6 CheckAudit8 CopyHelperRefine5 \
  ErrorSurface5 AttemptRefine5 Prover4Base PublicBytesRefine Loop8 Encode8 Calls8 \
  Certificate8 Both8 Lists8 Trees8 Payment8 Builder8 Weights8 Dual8 MerkleTreeRefine \
  CircleOrderAndSimd FastDomainRefine Basis8 Hints8 Claims8 Vectors8 Suffix8 Codec8 \
  Final8 Read8 Assembled8 Rank8 Guard8 Schedule8 Events8 Attempts8 ComposeCoupled
python3 -B "$v2/coupling8/audit.py"
