#!/bin/bash
# F2 round 2f (tool record, not a proof): fixture specs from the recorded devnet transactions (f2_fixtures_r2f.py:
# F2's, lane R2F's and F2's added cases) and the Rust outcome of each on the round 2f Pool ELF in LiteSVM
# (f2_pool_replay; settlements with the deployed devnet verifier ELF). Runs INSIDE one fv_slot.sh scope.
# Usage: f2_rust_side_r2f.sh <out dir> <pool.so> <verifier.so> <name>[,<name>...]
set -u
W=/home/dombarker/project-offloads/future-version-20261111
D=$1; P=$2; V=$3; NAMES=$4
test ! -e $D || { echo "exists: $D"; exit 2; }
mkdir -p $D/specs $D/fx
F2_VERIFIER_ELF=$V python3 -I $W/f2/bin/f2_fixtures_r2f.py $D/specs aspis:$W/f2/inputs/aspis-freeze-20261112/devnet/receipts/ASPIS_spend \
  pin2:$W/devnet/PIN2_TRANSACTIONS.json > $D/specs.txt || exit 1
sha256sum $W/devnet/PIN2_TRANSACTIONS.json $W/f2/inputs/aspis-freeze-20261112/devnet/receipts/ASPIS_spend/*.json \
  $W/f2/inputs/aspis-freeze-20261112/devnet/ASPIS_devnet.json $P $V $W/f2/bin/f2_pool_replay $W/f2/bin/f2_fixtures_r2f.py > $D/inputs.sha256
S=""; for n in $(echo $NAMES | tr , ' '); do S="$S $D/specs/$n.spec.json"; done
$W/f2/bin/f2_pool_replay $P $D/fx $S > $D/replay.txt 2>&1
rc=$?
cat $D/specs.txt $D/replay.txt
exit $rc
