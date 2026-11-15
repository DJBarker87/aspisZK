#!/bin/bash
# X7 gate (x-lib), library writes, for the two on-chain programs (lane Y2's fv_emit_gate_libwrites.sh and its case
# files, record y2-libwrites/ on future-version, host source W/y2/src-7, in fv_emit_y2_libwrites/; the script changed
# only by two parameters, its run directory and the path of fv_emit_native.sh, defaults unchanged). The emissions table
# is this run's verifier and Pool emissions only (the lead, 15 November: the client emission belongs to the privacy
# lead). Y2's run emits its positive cases (rust/y2_pos, crate and dependency forms), its negative control (rust/y2_neg:
# iter_mut().rev() and Cell::set, the plants: their Lean result must differ from Rust) and its exploratory shapes,
# compiles them natively with zero edits and evaluates them; then the inventory of the two emissions and coverage.
# This wrapper's verdict: pass iff Y2's lines for the two whole-crate emissions, the negative control, the on-chain
# definitions (every mutable-borrow library definition the verifier and the Pool reach, with a case, is kept) and
# coverage all pass. Y2's line over every positive case, the on-chain definitions or not, is printed with the cases
# that fail, as information: c04/c05 (Vec::insert at index == len) are refused by the library, and no on-chain
# emission reaches Vec.insert (the coverage of this run says so). Outputs under <run>/gates/x-lib/ (cargo target
# directories deleted after). Runs inside the driver's scope. Usage: fv_emit_gate_x_libwrites.sh <run dir>
set -u
B=$(cd $(dirname $0) && pwd); O=$1; T=$O/gates/x-lib
rm -rf $T; mkdir -p $T; cp -r $B/fv_emit_y2_libwrites $T/src
printf 'label\tllbc\traw dir\tnamespace\tsource\n' > $T/src/emissions.tsv
for P in verifier pool; do
  NS=$(python3 -c "import json,sys;print(json.load(open(sys.argv[1]))['ns'])" $B/fv_emit_cfg_$P.json)
  printf '%s\t%s\t%s\t%s\t%s\n' $P $O/$P/charon/out.llbc $O/$P/aeneas/raw/$NS $NS "this X7 run" >> $T/src/emissions.tsv
done
Y2_RUN_DIR=$T/run Y2_NATIVE_SH=$B/fv_emit_native.sh bash $T/src/fv_emit_gate_libwrites.sh $T/src x-lib > $T/libwrites.log 2>&1
rm -rf $T/run/target-*
G=$T/run/gate.txt; bad=0
echo "== lane Y2's gate lines (emissions: this run's verifier and Pool)"
sed 's/^gate (x)/inner: gate (x)/' $G 2>/dev/null || { echo "no gate.txt"; bad=1; }
for pat in '^whole-crate emission pos-crate: .*: pass$' '^whole-crate emission pos-dep: .*: pass$' \
           '^negative control: .*: pass$' '^on-chain emissions: .*, 0 not kept;.*: pass$' '^coverage of the inventory .*: pass$'; do
  grep -qE "$pat" $G 2>/dev/null || { echo "required line missing or failing: $pat"; bad=1; }
done
echo "== positive cases that fail (information; must not be reached on-chain):"
awk -F'\t' 'NR>1 && $2=="pos" && $NF!="yes" {print "   " $1 "\t" $5 "\t" $3}' $T/run/table.tsv 2>/dev/null
for d in $(awk -F'\t' 'NR>1 && $2=="pos" && $NF!="yes" {print $5}' $T/run/table.tsv 2>/dev/null | tr ',' '\n' | sed 's/^ *//' | sort -u); do
  if awk -F'\t' -v d="$d" '($1=="verifier"||$1=="pool") && $2==d' $T/run/coverage.tsv 2>/dev/null | grep -q .; then
    echo "   $d is reached by an on-chain emission"; bad=1
  else echo "   $d: not reached by the verifier or the Pool (coverage.tsv)"; fi
done
echo "gate (x-lib) library writes (lane Y2), verifier and Pool: $([ $bad = 0 ] && echo pass || echo FAIL)"
exit $bad
