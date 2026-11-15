#!/bin/bash
# Y1, check C3 over the full map history with the backfilled changelog of research 014eb9e0101 (lead, 15 November):
# every transition now counts. Verifier: d5be496dbdf (SDK + r2) -> 0ab843154e4 (SDK + STD) -> a1c9c03137c (same files)
# -> dc146b86e44 (v2). Pool: d5be496dbdf (20261114 map) -> 0ab843154e4 (same) -> a1c9c03137c (first r2f map) ->
# dc146b86e44 (r2f map regenerated); and the 20261114 file: 0ab843154e4 -> a1c9c03137c (three rows appended) ->
# 014eb9e0101 (superseded marker line). Then the plants of y1_c3_plant/ (Y1-c3-3 adds the Rent/Clock get collision).
# Runs INSIDE one fv_slot.sh scope; writes only under <out dir>. Usage: y1_c3_job2.sh <out dir>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
B=$(cd $(dirname $0) && pwd); O=$1
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O
D5=$B/rulec/inventory-d5be496dbdf; A0=$B/rulec/inventory; A1=$B/rulec/inventory-r2f-a1c9c03137c
V2=$B/rulec/inventory-v2-dc146b86e44; N=$B/rulec/inventory-014eb9e0101; PL=$B/y1_c3_plant; CL=$N/ASPIS-TRUST-MAP-CHANGELOG.md
VE=$W/sc-x7gates/x7/runs/0e08c52c3ca/verifier/externals.tsv; PE=$W/r2f/x7/runs/r2f-17ac974ab2e/pool/externals.tsv
sha256sum $B/fv_emit_gate_changelog.py $B/fv_emit_gate_extmap.py $D5/* $A0/* $A1/* $V2/* $N/* $PL/* $VE $PE > $O/inputs.sha256
C3="python3 -I $B/fv_emit_gate_changelog.py"
VS0="--old $D5/ASPIS-VERIFIER-SDK-TRUST-MAP-20261114.tsv --old $D5/ASPIS-EXTERNALS-TRUST-MAP-20261112-r2.tsv"
VS1="$A0/ASPIS-VERIFIER-SDK-TRUST-MAP-20261114.tsv $A0/ASPIS-VERIFIER-STD-TRUST-MAP-20261115.tsv"
VS2="$A1/ASPIS-VERIFIER-SDK-TRUST-MAP-20261114.tsv $A1/ASPIS-VERIFIER-STD-TRUST-MAP-20261115.tsv"
set -- $VS1; VN1="--new $1 --new $2"; VO1="--old $1 --old $2"
set -- $VS2; VN2="--new $1 --new $2"; VO2="--old $1 --old $2"
$C3 --changelog $CL --program verifier --externals $VE $VS0 $VN1 --section Backfill --transition "r2 (d5be)" --label verifier-1-d5be496dbdf-0ab843154e4 > $O/verifier-1.tsv
$C3 --changelog $CL --program verifier --externals $VE $VO1 $VN2 --label verifier-2-0ab843154e4-a1c9c03137c > $O/verifier-2.tsv
$C3 --changelog $CL --program verifier --externals $VE $VO2 --new $V2/ASPIS-VERIFIER-TRUST-MAP-4dceeaab48e-v2.tsv --section "v2 maps" --label verifier-3-a1c9c03137c-v2 > $O/verifier-3.tsv
$C3 --changelog $CL --program verifier --externals $VE --old $V2/ASPIS-VERIFIER-TRUST-MAP-4dceeaab48e-v2.tsv --new $N/ASPIS-VERIFIER-TRUST-MAP-4dceeaab48e-v2.tsv --label verifier-4-dc146b86e44-014eb9e0101 > $O/verifier-4.tsv
$C3 --changelog $CL --program pool --externals $PE --old $D5/ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv --new $A0/ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv --label pool-1-d5be496dbdf-0ab843154e4 > $O/pool-1.tsv
$C3 --changelog $CL --program pool --externals $PE --old $A0/ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv --new $A1/ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv --section Backfill --transition "first r2f map" --label pool-2-0ab843154e4-a1c9c03137c-r2f > $O/pool-2.tsv
$C3 --changelog $CL --program pool --externals $PE --old $A1/ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv --new $V2/ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv --section "v2 maps" --label pool-3-a1c9c03137c-r2f-v2 > $O/pool-3.tsv
$C3 --changelog $CL --program pool --externals $PE --old $V2/ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv --new $N/ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv --label pool-4-r2f-dc146b86e44-014eb9e0101 > $O/pool-4.tsv
$C3 --changelog $CL --program pool --externals $PE --old $A0/ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv --new $A1/ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv --section Backfill --transition "20261114 file" --label pool-5-20261114file-0ab843154e4-a1c9c03137c > $O/pool-5.tsv
$C3 --changelog $CL --program pool --externals $PE --old $A1/ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv --new $N/ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv --label pool-6-20261114file-a1c9c03137c-014eb9e0101 > $O/pool-6.tsv
$C3 --changelog $CL --program pool --externals $PE --old $A1/ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv --new $PL/PLANTED-POOL-MAP-unlisted-change.tsv --section "v2 maps" --label planted-unlisted-change > $O/planted-unlisted-change.tsv
$C3 --changelog $PL/PLANTED-CHANGELOG-entry-without-change.md --program pool --externals $PE --old $A1/ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv --new $V2/ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv --section "v2 maps" --label planted-entry-without-change > $O/planted-entry-without-change.tsv
for f in $O/verifier-*.tsv $O/pool-*.tsv $O/planted-*.tsv; do tail -1 $f; done
$C3 --changelog $PL/PLANTED-CHANGELOG-backfill-entry-3-removed.md --program verifier --externals $VE $VS0 $VN1 --section Backfill --transition "r2 (d5be)" --label planted-backfill-entry-removed > $O/planted-backfill-entry-removed.tsv
tail -1 $O/planted-backfill-entry-removed.tsv
# collision plants (lead, 15 November)
for K in rent-only both get-only; do
  $C3 --changelog $PL/PLANTED-CHANGELOG-collision-$K.md --program pool --externals $PE --old $N/ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv \
    --new $PL/PLANTED-POOL-MAP-get-collision.tsv --section "plant collision" --label planted-collision-$K > $O/planted-collision-$K.tsv
  grep -E '::get'$'\t''|^entry' $O/planted-collision-$K.tsv | cut -f1,6; tail -1 $O/planted-collision-$K.tsv
done
