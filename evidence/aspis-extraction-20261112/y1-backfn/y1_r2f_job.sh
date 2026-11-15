#!/bin/bash
# Y1, round 2f emission (branch aspis/r2f-cpi-read-20261114, 17ac974ab2e; emission W/r2f/x7/runs/r2f-17ac974ab2e,
# read only): gate ix with --llbc, the E rules with the keeps file, the rule C/D row check and check C2, against the
# trust maps of research a1c9c03137c (verifier: SDK + STD maps; Pool: ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e).
# Runs INSIDE one fv_slot.sh scope; writes only under <out dir>. Usage: y1_r2f_job.sh <out dir> <libtypes.tsv>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
B=$(cd $(dirname $0) && pwd); O=$1; LIB=$2
E=$W/r2f/x7/runs/r2f-17ac974ab2e; CB=$W/r2f/x7/bin; I=$B/rulec/inventory-r2f-a1c9c03137c
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O
sha256sum $B/fv_emit_gate_backfn.py $B/fv_emit_gate_iterwalk.py $B/fv_emit_gate_rulec_rows.py $B/fv_emit_gate_extmap.py \
  $B/y1_keeps.txt $LIB $I/* $CB/fv_emit_cfg_verifier.json $CB/fv_emit_cfg_pool.json > $O/inputs.sha256
VM="--map $I/ASPIS-VERIFIER-SDK-TRUST-MAP-20261114.tsv --map $I/ASPIS-VERIFIER-STD-TRUST-MAP-20261115.tsv"
PM="--map $I/ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv"
for P in verifier pool; do
  CF=$CB/fv_emit_cfg_$P.json
  NS=$(python3 -c "import json,sys;print(json.load(open(sys.argv[1]))['ns'])" $CF)
  BD=$(python3 -c "import json,sys;print(','.join(json.load(open(sys.argv[1]))['write_boundaries']))" $CF)
  python3 -c "import json,sys;c=json.load(open(sys.argv[1]));print('cpi_read_boundaries', c.get('cpi_read_boundaries'))" $CF > $O/$P.cfg.txt
  R=$E/$P/aeneas/raw/$NS
  sha256sum $R/Funs.lean $R/FunsExternal_Template.lean $R/Types.lean $R/TypesExternal_Template.lean $E/$P/charon/out.llbc \
    $E/$P/externals.tsv >> $O/emission.sha256
  if [ $P = verifier ]; then TM=$VM; else TM=$PM; fi
  python3 -I $B/fv_emit_gate_backfn.py --funs $R/Funs.lean --funs-external $R/FunsExternal_Template.lean --types $R/Types.lean \
    --types-external $R/TypesExternal_Template.lean --lib-types $LIB --llbc $E/$P/charon/out.llbc --boundary $BD --label r2f-$P \
    --out $O/ix-$P > $O/ix-backfn-$P.txt 2>&1
  python3 -I $B/fv_emit_gate_rulec_rows.py --listed $O/ix-$P.listed.tsv --funs-external $R/FunsExternal_Template.lean $TM \
    --label r2f-$P > $O/ix-c-rows-$P.txt 2>&1
  python3 -I $B/fv_emit_gate_iterwalk.py $E/$P/charon/out.llbc aspis_ --keeps $B/y1_keeps.txt --label r2f-$P > $O/ix-e-$P.txt 2>&1
  python3 -I $B/fv_emit_gate_extmap.py --externals $E/$P/externals.tsv $TM --label r2f-$P > $O/ix-c2-$P.txt 2>&1
  for f in ix-backfn ix-c-rows ix-e ix-c2; do tail -1 $O/$f-$P.txt; done
done
