#!/bin/bash
# Y1: gate (ix) on every input, in one fv_slot.sh scope. Reads only; writes only under <out dir>.
#   plants   y1_plant_table.py on the planted emissions of y1_plant.sh (crate and dependency form)
#   mutants  y1_mutants.py (Lean-level planted violations derived from the controls)
#   programs fv_emit_gate_backfn.py on the verifier and Pool emissions of 4dceeaab48e and d78cbfaa403 (X7) and of
#            the head 0e08c52c3ca (Stream C, sc-x7gates), and on the privacy lead's client emission p2-rb3
#   cross    y1_crosscheck.py against the elaborated-term companion (y1_meta_all.sh output), compiled emissions
#   library  y1_lib_table.py on the library dump
# Usage: y1_gate_job.sh <out dir> <plant run dir> <meta-all dir>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
B=$(cd $(dirname $0) && pwd); O=$1; PL=$2; MA=$3
LIB=$MA/lib/meta.tsv
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O/programs $O/plants $O/mutants
python3 --version > $O/python-version.txt 2>&1
sha256sum $B/fv_emit_gate_backfn.py $B/y1_plant_table.py $B/y1_mutants.py $B/y1_crosscheck.py $B/y1_lib_table.py $LIB > $O/inputs.sha256
python3 -I $B/y1_plant_table.py $PL $LIB $O/plants > $O/plant-table.tsv 2> $O/plant-table.err; echo "plants exit $?"
python3 -I $B/y1_mutants.py $PL $LIB $O/mutants > $O/mutant-table.tsv 2> $O/mutant-table.err; echo "mutants exit $?"
BV=r1_pool_adapter.write_zero_data,r1_pool_adapter.write_lamports,SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into
BP=account_write.write_account_data_v1
run() {  # run <label> <raw dir> <ns> <boundary> <funs-external> <types-external>
  local L=$1 R=$2 NS=$3 BD=$4 FE=$5 TE=$6
  python3 -I $B/fv_emit_gate_backfn.py --funs $R/Funs.lean --funs-external $R/$FE --types $R/Types.lean \
    --types-external $R/$TE --lib-types $LIB --boundary "$BD" --label $L --out $O/programs/$L > $O/programs/$L.out 2>&1
  echo "$L exit $?: $(tail -1 $O/programs/$L.out)"
}
for C in 4dceeaab48e d78cbfaa403; do
  run $C-verifier $W/x7/runs/$C/verifier/aeneas/raw/AspisX1 AspisX1 $BV FunsExternal_Template.lean TypesExternal_Template.lean
  run $C-pool $W/x7/runs/$C/pool/aeneas/raw/AspisX2 AspisX2 $BP FunsExternal_Template.lean TypesExternal_Template.lean
done
H=$W/sc-x7gates/x7/runs/0e08c52c3ca
run 0e08c52c3ca-verifier $H/verifier/aeneas/raw/AspisX1 AspisX1 $BV FunsExternal_Template.lean TypesExternal_Template.lean
run 0e08c52c3ca-pool $H/pool/aeneas/raw/AspisX2 AspisX2 $BP FunsExternal_Template.lean TypesExternal_Template.lean
run client-p2-rb3 /home/dombarker/project-offloads/codex-pv-aspis-hashfn-20261112/p2-rb3/lean/src/ProverAspis ProverAspis "" FunsExternal.lean TypesExternal.lean
for C in 4dceeaab48e d78cbfaa403; do
  python3 -I $B/y1_crosscheck.py $MA/$C-verifier/meta.tsv AspisX1 $O/programs/$C-verifier > $O/cross-$C-verifier.txt; tail -1 $O/cross-$C-verifier.txt
  python3 -I $B/y1_crosscheck.py $MA/$C-pool/meta.tsv AspisX2 $O/programs/$C-pool > $O/cross-$C-pool.txt; tail -1 $O/cross-$C-pool.txt
done
python3 -I $B/y1_lib_table.py $LIB > $O/library-giveback-table.tsv; grep '^#' $O/library-giveback-table.tsv
grep -h '^gate (ix)' $O/programs/*.out
