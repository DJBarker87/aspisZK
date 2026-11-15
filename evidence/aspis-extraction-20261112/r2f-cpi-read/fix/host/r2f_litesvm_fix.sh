#!/bin/bash
# Lane R2F, fix of round 2f: LiteSVM runs of several Pool ELFs on the same specs, with F2's replay tool
# (W/f2/bin/f2_pool_replay, read only; settlements run the frozen devnet verifier ELF given as <verifier.so>). Specs:
# F2's generator f2_fixtures_r2f.py (read only; recorded devnet transactions and the constructed cases of F2 and of
# lane R2F's first round), lane R2F's counterexample cases (r2f_fixtures_fix.py), and four steps of F2's sequence
# specs (W/f2/gen-1/specs-seq, read only: a genesis, a same-page and a rollover deposit, and a checkpoint after 256
# deposits). Runs INSIDE one fv_slot.sh scope; writes only under <out dir>.
# Usage: r2f_litesvm_fix.sh <out dir> <verifier.so> <label>=<pool.so>...
set -u
W=/home/dombarker/project-offloads/future-version-20261111
D=$1; V=$2; shift 2
test ! -e $D || { echo "exists: $D"; exit 2; }
mkdir -p $D/gen $D/specs
F2_VERIFIER_ELF=$V python3 -I $W/f2/bin/f2_fixtures_r2f.py $D/gen aspis:$W/f2/inputs/aspis-freeze-20261112/devnet/receipts/ASPIS_spend \
  pin2:$W/devnet/PIN2_TRANSACTIONS.json > $D/specs-f2.txt || exit 1
cp $D/gen/*.spec.json $D/specs/
python3 -I $W/r2f/bin/r2f_fixtures_fix.py $D/gen $D/specs > $D/specs-fix.txt || exit 1
for n in seq-001-deposit-into-0 seq-255-deposit-into-254 seq-256-deposit-into-255 seq-257-forest-checkpoint; do
  cp $W/f2/gen-1/specs-seq/$n.spec.json $D/specs/ || exit 1
done
S=$(ls $D/specs/*.spec.json | sort)
sha256sum $V $W/f2/bin/f2_pool_replay $W/f2/bin/f2_fixtures_r2f.py $W/r2f/bin/r2f_fixtures_fix.py $S > $D/inputs.sha256
for lp in "$@"; do
  L=${lp%%=*}; P=${lp#*=}
  sha256sum $P >> $D/inputs.sha256
  mkdir -p $D/$L
  $W/f2/bin/f2_pool_replay $P $D/$L $S > $D/replay-$L.txt 2>&1
  echo "$L replay exit $?"
done
python3 -I $W/r2f/bin/r2f_compare_fix.py $D "$@"
