#!/bin/bash
# Y1: rules C and D trust-row check (fv_emit_gate_rulec_rows.py) on both programs at the three commits, against the
# inventory of research d5be496dbdf, each program with its own maps only. The listings are those of job Y1-gate-4
# (gate (ix) with --llbc). A planted case first: the verifier listing against its std map alone (no SDK map), which
# must FAIL. Runs INSIDE one fv_slot.sh scope; writes only under <out dir>.
# Usage: y1_crows_job.sh <out dir> <gate-4 dir>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
B=$(cd $(dirname $0) && pwd); O=$1; G=$2; I=$B/rulec/inventory
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O
sha256sum $B/fv_emit_gate_rulec_rows.py $I/* > $O/inputs.sha256
VM="--map $I/ASPIS-VERIFIER-SDK-TRUST-MAP-20261114.tsv --map $I/ASPIS-EXTERNALS-TRUST-MAP-20261112-r2.tsv"
PM="--map $I/ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv"
X=$W/x7/runs/4dceeaab48e/verifier/aeneas/raw/AspisX1/FunsExternal_Template.lean
python3 -I $B/fv_emit_gate_rulec_rows.py --listed $G/programs/4dceeaab48e-verifier.listed.tsv --funs-external $X \
  --map $I/ASPIS-EXTERNALS-TRUST-MAP-20261112-r2.tsv --label planted-verifier-without-sdk-map > $O/planted-verifier-without-sdk-map.tsv
echo "planted: $(tail -1 $O/planted-verifier-without-sdk-map.tsv)"
for C in 4dceeaab48e d78cbfaa403 0e08c52c3ca; do
  R=$W/x7/runs/$C; [ $C = 0e08c52c3ca ] && R=$W/sc-x7gates/x7/runs/$C
  python3 -I $B/fv_emit_gate_rulec_rows.py --listed $G/programs/$C-verifier.listed.tsv \
    --funs-external $R/verifier/aeneas/raw/AspisX1/FunsExternal_Template.lean $VM --label $C-verifier > $O/$C-verifier.c-rows.tsv
  python3 -I $B/fv_emit_gate_rulec_rows.py --listed $G/programs/$C-pool.listed.tsv \
    --funs-external $R/pool/aeneas/raw/AspisX2/FunsExternal_Template.lean $PM --label $C-pool > $O/$C-pool.c-rows.tsv
  tail -1 $O/$C-verifier.c-rows.tsv; tail -1 $O/$C-pool.c-rows.tsv
done
