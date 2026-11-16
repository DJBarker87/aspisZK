#!/bin/bash
# Status: target not yet established. Lead (zk-73), 16 November 2026. Rerun the X7 driver's trust-map gate steps
# (ix-C rows g9c, ix-C2 g9c2, ix-C3 g9c3, ix-teeth t9; commands as in W/x7/bin/fv_emit_job.sh) on a mirror of the
# merge run's inputs, with the trust root of record (the soundness lead's committed d634ff96a62 maps). Runs INSIDE
# one fv_slot.sh scope. Writes only under W/lead/trust-recheck-d634ff96a62. Usage: trust_recheck.sh
set -u
W=/home/dombarker/project-offloads/future-version-20261111; B=$W/x7/bin; RUN=$W/x7/runs/d634ff96a62
D=$W/lead/trust-recheck-d634ff96a62; O=$D/run; TRUST=$D/trust
mkdir -p $O/gates
for P in verifier pool; do
  mkdir -p $O/$P; cp -a $RUN/$P/aeneas $O/$P/ 2>/dev/null; rm -rf $O/$P/aeneas/lean 2>/dev/null
  cp $RUN/$P/externals.tsv $O/$P/; cp $RUN/gates/ix-$P.listed.tsv $O/gates/
done
tcfg() { awk -F'\t' -v p=$1 -v c=$2 '$1==p {print $c}' $TRUST/TRUST-MAPS.tsv; }
rc=0
for P in verifier pool; do
  NS=$(python3 -c "import json,sys;print(json.load(open(sys.argv[1]))['ns'])" $B/fv_emit_cfg_$P.json); R=$O/$P/aeneas/raw/$NS
  TM=""; for m in $(tcfg $P 2); do TM="$TM --map $TRUST/$m"; done
  python3 -I $B/fv_emit_gate_rulec_rows.py --listed $O/gates/ix-$P.listed.tsv --funs-external $R/FunsExternal_Template.lean $TM --label $P > $O/gates/ix-c-rows-$P.txt || rc=1
  python3 -I $B/fv_emit_gate_extmap.py --externals $O/$P/externals.tsv $TM --label $P > $O/gates/ix-c2-$P.txt || rc=1
  C3A=""; for m in $(tcfg $P 3); do C3A="$C3A --old $TRUST/$m"; done; for m in $(tcfg $P 2); do C3A="$C3A --new $TRUST/$m"; done
  SEC=$(tcfg $P 4)
  sh -c "python3 -I $B/fv_emit_gate_changelog.py --changelog $TRUST/ASPIS-TRUST-MAP-CHANGELOG.md --program $P --externals $O/$P/externals.tsv $C3A --label $P --section '$SEC'" > $O/gates/ix-c3-$P.txt || rc=1
done
python3 -I $B/fv_emit_gate_y1_teeth.py $O $TRUST/TRUST-MAPS.tsv > $O/gates/ix-teeth.txt || rc=1
grep -h "^gate" $O/gates/ix-c-rows-*.txt $O/gates/ix-c2-*.txt $O/gates/ix-c3-*.txt $O/gates/ix-teeth.txt
exit $rc
