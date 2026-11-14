#!/bin/bash
# F2 (tool record, not a proof): generate the fixture specs from the recorded devnet transactions and run each
# on the head Pool ELF in LiteSVM (f2_pool_replay), writing the Lean fixtures and the Rust outcomes.
# Runs INSIDE one fv_slot.sh scope. Usage: f2_rust_side.sh <out dir> <pool.so>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
D=$1; P=$2
test ! -e $D || { echo "exists: $D"; exit 2; }
mkdir -p $D/specs $D/fx
python3 $W/f2/bin/f2_fixtures.py $W/devnet/PIN2_TRANSACTIONS.json $D/specs > $D/specs.txt || exit 1
sha256sum $W/devnet/PIN2_TRANSACTIONS.json $P $W/f2/bin/f2_pool_replay $W/f2/bin/f2_fixtures.py > $D/inputs.sha256
ASPIS_SOURCE_REVISION=none $W/f2/bin/f2_pool_replay $P $D/fx $D/specs/*.spec.json > $D/replay.txt 2>&1
rc=$?
cat $D/specs.txt $D/replay.txt
exit $rc
