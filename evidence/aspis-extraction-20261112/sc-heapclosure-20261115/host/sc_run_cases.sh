#!/bin/bash
# Stream C lane sc-heapclosure (tool record, nothing proved). Runs INSIDE one fv_slot.sh scope. LiteSVM runs of the
# three Pool ELFs (frozen 0553a8bd, rejected 17ac974ab2e = 827e5020, head 43f80fd9d67 = 5527d950) and of their
# heap-measurement builds on the same specs, with F2's replay tool (copied unchanged into bin/): F2/R2F generated specs
# (recorded Aspis devnet transactions, ids Pool 4hxEyoU8, registry 9pWwAcBg, verifier 8EEVxFAX), R2F's counterexample
# specs (r2f_fixtures_fix.py, copied), and this lane's cases (sc_cases.py).
# Usage: sc_run_cases.sh <label>      writes W/sc-heapclosure/runs/<label>
set -u
W=/home/dombarker/project-offloads/future-version-20261111; D=$W/sc-heapclosure; B=$D/bin; E=$D/elf
O=$D/runs/$1
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O/gen $O/specs
export F2_VERIFIER_ELF=$E/verifier-aspis-ids.so
python3 -I $B/f2_fixtures_r2f.py $O/gen aspis:$W/f2/inputs/aspis-freeze-20261112/devnet/receipts/ASPIS_spend pin2:$W/devnet/PIN2_TRANSACTIONS.json > $O/specs-f2.txt || exit 1
cp $O/gen/*.spec.json $O/specs/
python3 -I $B/r2f_fixtures_fix.py $O/gen $O/specs > $O/specs-r2f-fix.txt || exit 1
python3 -I $B/sc_cases.py $O/gen $O/specs > $O/specs-sc.txt || exit 1
S=$(ls $O/specs/*.spec.json | sort)
( sha256sum $E/*.so $B/* ; sha256sum $S ) > $O/inputs.sha256
for l in frozen rejected head frozen-heap rejected-heap head-heap; do
  $B/f2_pool_replay $E/$l.so $O/$l $S > $O/replay-$l.txt 2>&1; echo "$l replay exit $?"
done
python3 -I $B/sc_compare.py $O $O/compare.tsv $O/specs > $O/compare.out 2>&1; echo "compare exit $?"
echo done
