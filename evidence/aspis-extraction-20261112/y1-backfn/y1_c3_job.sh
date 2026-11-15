#!/bin/bash
# Y1, trust maps v2 (research dc146b86e44; lead, 15 November):
#  (1) check C2 and the rule C/D row check with ASPIS-VERIFIER-TRUST-MAP-4dceeaab48e-v2.tsv (verifier) and the
#      regenerated ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv (Pool), on the head emission 0e08c52c3ca and on
#      the round 2f emission r2f-17ac974ab2e (C/D listings from Y1-gate-4 and Y1-r2f-1);
#  (2) check C3 (fv_emit_gate_changelog.py) on the map history d5be496dbdf -> 0ab843154e4 -> a1c9c03137c (slipped r2f
#      Pool map) -> dc146b86e44 (v2); transitions before the changelog started run with --backfill (not counted);
#      and the two plants of y1_c3_plant/.
# Runs INSIDE one fv_slot.sh scope; writes only under <out dir>. Usage: y1_c3_job.sh <out dir>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
B=$(cd $(dirname $0) && pwd); O=$1
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O/c2 $O/c3
D5=$B/rulec/inventory-d5be496dbdf; A0=$B/rulec/inventory; A1=$B/rulec/inventory-r2f-a1c9c03137c
V2=$B/rulec/inventory-v2-dc146b86e44; PL=$B/y1_c3_plant; CL=$V2/ASPIS-TRUST-MAP-CHANGELOG.md
sha256sum $B/fv_emit_gate_extmap.py $B/fv_emit_gate_rulec_rows.py $B/fv_emit_gate_changelog.py $D5/* $A0/* $A1/* $V2/* $PL/* \
  > $O/inputs.sha256
VM="--map $V2/ASPIS-VERIFIER-TRUST-MAP-4dceeaab48e-v2.tsv"
PM="--map $V2/ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv"
H=$W/sc-x7gates/x7/runs/0e08c52c3ca; F=$W/r2f/x7/runs/r2f-17ac974ab2e
for E in head r2f; do
  if [ $E = head ]; then R=$H; LV=$W/y1/runs/gate-4/programs/0e08c52c3ca-verifier.listed.tsv; LP=$W/y1/runs/gate-4/programs/0e08c52c3ca-pool.listed.tsv
  else R=$F; LV=$W/y1/runs/r2f-1/ix-verifier.listed.tsv; LP=$W/y1/runs/r2f-1/ix-pool.listed.tsv; fi
  sha256sum $R/verifier/externals.tsv $R/pool/externals.tsv $LV $LP $R/verifier/aeneas/raw/AspisX1/FunsExternal_Template.lean \
    $R/pool/aeneas/raw/AspisX2/FunsExternal_Template.lean >> $O/c2/emission.sha256
  python3 -I $B/fv_emit_gate_extmap.py --externals $R/verifier/externals.tsv $VM --label $E-verifier > $O/c2/$E-verifier.c2.tsv
  python3 -I $B/fv_emit_gate_extmap.py --externals $R/pool/externals.tsv $PM --label $E-pool > $O/c2/$E-pool.c2.tsv
  python3 -I $B/fv_emit_gate_rulec_rows.py --listed $LV --funs-external $R/verifier/aeneas/raw/AspisX1/FunsExternal_Template.lean \
    $VM --label $E-verifier > $O/c2/$E-verifier.c-rows.tsv
  python3 -I $B/fv_emit_gate_rulec_rows.py --listed $LP --funs-external $R/pool/aeneas/raw/AspisX2/FunsExternal_Template.lean \
    $PM --label $E-pool > $O/c2/$E-pool.c-rows.tsv
  for f in $O/c2/$E-verifier.c2.tsv $O/c2/$E-pool.c2.tsv $O/c2/$E-verifier.c-rows.tsv $O/c2/$E-pool.c-rows.tsv; do tail -1 $f; done
done
VE=$H/verifier/externals.tsv; PE=$F/pool/externals.tsv   # the r2f Pool table holds the head's 69 rows and the 3 boundaries
C3="python3 -I $B/fv_emit_gate_changelog.py --changelog"
# verifier: d5be (SDK + r2) -> 0ab8 (SDK + STD) -> a1c9 (the same files) -> v2
$C3 $CL --program verifier --externals $VE --old $D5/ASPIS-VERIFIER-SDK-TRUST-MAP-20261114.tsv --old $D5/ASPIS-EXTERNALS-TRUST-MAP-20261112-r2.tsv \
  --new $A0/ASPIS-VERIFIER-SDK-TRUST-MAP-20261114.tsv --new $A0/ASPIS-VERIFIER-STD-TRUST-MAP-20261115.tsv --label verifier-d5be496dbdf-0ab843154e4 --backfill > $O/c3/verifier-1-d5be-0ab8.tsv
$C3 $CL --program verifier --externals $VE --old $A0/ASPIS-VERIFIER-SDK-TRUST-MAP-20261114.tsv --old $A0/ASPIS-VERIFIER-STD-TRUST-MAP-20261115.tsv \
  --new $A1/ASPIS-VERIFIER-SDK-TRUST-MAP-20261114.tsv --new $A1/ASPIS-VERIFIER-STD-TRUST-MAP-20261115.tsv --label verifier-0ab843154e4-a1c9c03137c --backfill > $O/c3/verifier-2-0ab8-a1c9.tsv
$C3 $CL --program verifier --externals $VE --old $A1/ASPIS-VERIFIER-SDK-TRUST-MAP-20261114.tsv --old $A1/ASPIS-VERIFIER-STD-TRUST-MAP-20261115.tsv \
  --new $V2/ASPIS-VERIFIER-TRUST-MAP-4dceeaab48e-v2.tsv --section "v2 maps" --label verifier-a1c9c03137c-v2 > $O/c3/verifier-3-a1c9-v2.tsv
# Pool: d5be (20261114) -> 0ab8 (the same blob) -> a1c9 (first r2f map, slipped) -> v2 (r2f map regenerated)
$C3 $CL --program pool --externals $PE --old $D5/ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv --new $A0/ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv \
  --label pool-d5be496dbdf-0ab843154e4 --backfill > $O/c3/pool-1-d5be-0ab8.tsv
$C3 $CL --program pool --externals $PE --old $A0/ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv --new $A1/ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv \
  --label pool-0ab843154e4-a1c9c03137c-r2f --backfill > $O/c3/pool-2-0ab8-a1c9r2f.tsv
$C3 $CL --program pool --externals $PE --old $A1/ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv --new $V2/ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv \
  --section "v2 maps" --label pool-a1c9c03137c-r2f-v2 > $O/c3/pool-3-a1c9r2f-v2.tsv
# the frozen-line Pool map file: 0ab8 -> a1c9 (three rows appended at 5e7c87609b8; unchanged at dc146b86e44)
$C3 $CL --program pool --externals $PE --old $A0/ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv --new $V2/ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv \
  --label pool-20261114-file-0ab843154e4-dc146b86e44 --backfill > $O/c3/pool-4-20261114file.tsv
# plants
$C3 $CL --program pool --externals $PE --old $A1/ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv --new $PL/PLANTED-POOL-MAP-unlisted-change.tsv \
  --section "v2 maps" --label planted-unlisted-change > $O/c3/planted-unlisted-change.tsv
$C3 $PL/PLANTED-CHANGELOG-entry-without-change.md --program pool --externals $PE --old $A1/ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv \
  --new $V2/ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv --section "v2 maps" --label planted-entry-without-change > $O/c3/planted-entry-without-change.tsv
for f in $O/c3/*.tsv; do tail -1 $f; done
