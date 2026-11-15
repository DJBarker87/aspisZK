#!/bin/bash
# Y1, rule E2's shared-only exemption, third plant batch only (m9-m11), after renaming the helper crate to
# ext_y1_opaque (outside the inspected prefix y1_plant). Y1-ixe2-1 emitted the batch with the helper crate named
# y1_plant_opaque, inside the prefix, so the three calls were exempt by the body rule and did not test the shared-only
# rule; the earlier plants and the head results of Y1-ixe2-1 are unaffected and are not rerun here.
# Runs INSIDE one fv_slot.sh scope; writes only under <out dir>. Usage: y1_ix_e_job3.sh <out dir> <libtypes.tsv>
set -u
B=$(cd $(dirname $0) && pwd); O=$1; LIB=$2
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O/plants
bash $B/y1_plant.sh $B/y1_plant $O/plant3 entries-3.txt > $O/plant3.log 2>&1; echo "plant3 exit $?"
python3 -I $B/y1_plant_table.py $O/plant3 $LIB $O/plant3-gate-ix > $O/plant3-table.tsv 2> $O/plant3-table.err
sha256sum $B/fv_emit_gate_iterwalk.py $B/y1_keeps.txt $B/y1_plant.sh $B/y1_plant/opaque/src/lib.rs \
  $B/y1_plant/opaque/Cargo.toml $B/y1_plant/lib/Cargo.toml $B/y1_plant/lib/src/lib.rs > $O/inputs.sha256
for L in $O/plant3/*/*/out.llbc; do
  [ -f $L ] || continue
  d=$(dirname $L); t=$(basename $(dirname $d))-$(basename $d)
  python3 -I $B/fv_emit_gate_iterwalk.py $L y1_plant --keeps $B/y1_keeps.txt --label $t > $O/plants/$t.tsv 2>&1
  grep -E '^(E1|E2|E3|EXEMPT-SHARED|KEEP)'$'\t' $O/plants/$t.tsv; tail -1 $O/plants/$t.tsv
done
cat $O/plant3-table.tsv
