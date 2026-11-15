#!/bin/bash
# Y1, check C2 (fv_emit_gate_extmap.py: every externals.tsv row, functions and types, maps to a row of the program's
# own trust maps) and the rule C/D row check (fv_emit_gate_rulec_rows.py) against the research head 0ab843154e4
# (rulec/inventory: verifier SDK + STD maps, Pool map), at 4dceeaab48e, d78cbfaa403 and the head 0e08c52c3ca; and C2
# once against the verifier maps of research d5be496dbdf (SDK + the old r2 map), the historical case.
# Runs INSIDE one fv_slot.sh scope; writes only under <out dir>. Usage: y1_c2_job.sh <out dir> <gate-4 dir>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
B=$(cd $(dirname $0) && pwd); O=$1; G=$2; I=$B/rulec/inventory; OLD=$B/rulec/inventory-d5be496dbdf
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O
sha256sum $B/fv_emit_gate_extmap.py $B/fv_emit_gate_rulec_rows.py $I/* $OLD/* > $O/inputs.sha256
VM="--map $I/ASPIS-VERIFIER-SDK-TRUST-MAP-20261114.tsv --map $I/ASPIS-VERIFIER-STD-TRUST-MAP-20261115.tsv"
PM="--map $I/ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv"
H=$W/sc-x7gates/x7/runs/0e08c52c3ca
python3 -I $B/fv_emit_gate_extmap.py --externals $H/verifier/externals.tsv --map $OLD/ASPIS-VERIFIER-SDK-TRUST-MAP-20261114.tsv \
  --map $OLD/ASPIS-EXTERNALS-TRUST-MAP-20261112-r2.tsv --label historical-d5be496dbdf-verifier > $O/historical-d5be496dbdf-verifier.c2.tsv
echo "historical: $(tail -1 $O/historical-d5be496dbdf-verifier.c2.tsv)"
for C in 4dceeaab48e d78cbfaa403 0e08c52c3ca; do
  R=$W/x7/runs/$C; [ $C = 0e08c52c3ca ] && R=$H
  sha256sum $R/verifier/externals.tsv $R/pool/externals.tsv >> $O/externals.sha256
  python3 -I $B/fv_emit_gate_extmap.py --externals $R/verifier/externals.tsv $VM --label $C-verifier > $O/$C-verifier.c2.tsv
  python3 -I $B/fv_emit_gate_extmap.py --externals $R/pool/externals.tsv $PM --label $C-pool > $O/$C-pool.c2.tsv
  python3 -I $B/fv_emit_gate_rulec_rows.py --listed $G/programs/$C-verifier.listed.tsv \
    --funs-external $R/verifier/aeneas/raw/AspisX1/FunsExternal_Template.lean $VM --label $C-verifier > $O/$C-verifier.c-rows.tsv
  python3 -I $B/fv_emit_gate_rulec_rows.py --listed $G/programs/$C-pool.listed.tsv \
    --funs-external $R/pool/aeneas/raw/AspisX2/FunsExternal_Template.lean $PM --label $C-pool > $O/$C-pool.c-rows.tsv
  for f in $O/$C-verifier.c2.tsv $O/$C-pool.c2.tsv $O/$C-verifier.c-rows.tsv $O/$C-pool.c-rows.tsv; do tail -1 $f; done
done
