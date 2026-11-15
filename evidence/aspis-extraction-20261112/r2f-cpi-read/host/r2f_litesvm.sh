#!/bin/bash
# Lane R2F: LiteSVM state comparison of two Pool ELFs (frozen 3d700effcab and round 2f) on the same specs, with F2's
# replay tool (W/f2/bin/f2_pool_replay, unchanged; read only) and the specs of r2f_fixtures.py (F2's generator plus the
# lane's constructed cases). Runs INSIDE one fv_slot.sh scope. Writes only under <out dir>.
# Usage: r2f_litesvm.sh <out dir> <frozen pool.so> <round pool.so>
# For every spec: the outcome file of each ELF (result, return data, every account's key, lamports, owner and complete
# data after the instruction, the Pool's cross-program calls, the runtime log); the comparison drops only the first line
# (ELF hash, spec path, compute units, fee) and the runtime's 'Program <id> consumed N of M compute units' log lines,
# and requires the rest to be byte-identical. Compute units are listed side by side.
set -u
W=/home/dombarker/project-offloads/future-version-20261111
D=$1; FZ=$2; RD=$3
test ! -e $D || { echo "exists: $D"; exit 2; }
mkdir -p $D/specs $D/frozen $D/round
python3 -I $W/r2f/bin/r2f_fixtures.py $D/specs aspis:$W/f2/inputs/aspis-freeze-20261112/devnet/receipts/ASPIS_spend \
  pin2:$W/devnet/PIN2_TRANSACTIONS.json > $D/specs.txt || exit 1
NAMES=$(ls $D/specs | sed 's/\.spec\.json$//' | grep -v -E 'settle|replay' | sort)
sha256sum $FZ $RD $W/f2/bin/f2_pool_replay $W/r2f/bin/r2f_fixtures.py $D/specs/*.json > $D/inputs.sha256
S=""; for n in $NAMES; do S="$S $D/specs/$n.spec.json"; done
$W/f2/bin/f2_pool_replay $FZ $D/frozen $S > $D/replay-frozen.txt 2>&1; echo "frozen replay exit $?"
$W/f2/bin/f2_pool_replay $RD $D/round $S > $D/replay-round.txt 2>&1; echo "round replay exit $?"
bad=0; n=0
printf 'case\tfrozen\tround\tcompute_frozen\tcompute_round\tidentical\n' > $D/compare.tsv
for c in $NAMES; do
  n=$((n+1))
  f=$D/frozen/$c.rust; r=$D/round/$c.rust
  if [ ! -f $f ] || [ ! -f $r ]; then echo "$c: missing outcome"; bad=1; continue; fi
  cf=$(head -1 $f | grep -o 'compute [0-9]*' | cut -d' ' -f2); cr=$(head -1 $r | grep -o 'compute [0-9]*' | cut -d' ' -f2)
  rf=$(sed -n 2p $f); rr=$(sed -n 2p $r)
  keep() { tail -n +2 $1 | grep -v -E '^# log Program [1-9A-HJ-NP-Za-km-z]+ consumed [0-9]+ of [0-9]+ compute units$'; }
  if cmp -s <(keep $f) <(keep $r); then same=yes; else same=NO; bad=1; fi
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' $c "${rf#result }" "${rr#result }" $cf $cr $same >> $D/compare.tsv
done
column -t -s $'\t' $D/compare.tsv
echo "cases $n; all identical apart from compute: $([ $bad = 0 ] && echo yes || echo NO)"
exit $bad
