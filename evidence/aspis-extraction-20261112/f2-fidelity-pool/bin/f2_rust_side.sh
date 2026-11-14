#!/bin/bash
# F2 (tool record, not a proof): generate the fixture specs from the recorded devnet transactions and run the
# chosen ones on the head Pool ELF in LiteSVM (f2_pool_replay), writing the Lean fixtures and the Rust outcomes.
# Runs INSIDE one fv_slot.sh scope. Usage: f2_rust_side.sh <out dir> <pool.so> <name>[,<name>...]
set -u
W=/home/dombarker/project-offloads/future-version-20261111
D=$1; P=$2; NAMES=$3
test ! -e $D || { echo "exists: $D"; exit 2; }
mkdir -p $D/specs $D/fx
python3 -I $W/f2/bin/f2_fixtures.py $D/specs aspis:$W/f2/inputs/aspis-freeze-20261112/devnet/receipts/ASPIS_spend \
  pin2:$W/devnet/PIN2_TRANSACTIONS.json > $D/specs.txt || exit 1
sha256sum $W/devnet/PIN2_TRANSACTIONS.json $W/f2/inputs/aspis-freeze-20261112/devnet/receipts/ASPIS_spend/*.json \
  $W/f2/inputs/aspis-freeze-20261112/devnet/ASPIS_devnet.json $P $W/f2/bin/f2_pool_replay $W/f2/bin/f2_fixtures.py > $D/inputs.sha256
S=""; for n in $(echo $NAMES | tr , ' '); do S="$S $D/specs/$n.spec.json"; done
$W/f2/bin/f2_pool_replay $P $D/fx $S > $D/replay.txt 2>&1
rc=$?
cat $D/specs.txt $D/replay.txt
exit $rc
