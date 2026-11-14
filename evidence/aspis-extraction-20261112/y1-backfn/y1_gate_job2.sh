#!/bin/bash
# Y1 follow-up: gate (ix) with exact give-backs from the LLBC (rule B), and rule C made binding (trust-row check), on
# every input, in one fv_slot.sh scope. Reads only; writes only under <out dir>.
# Usage: y1_gate_job2.sh <out dir> <plant run dir> <meta-all dir>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
B=$(cd $(dirname $0) && pwd); O=$1; PL=$2; MA=$3
LIB=$MA/lib/meta.tsv; I=$B/rulec/inventory
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O/programs $O/plants $O/mutants
python3 --version > $O/python-version.txt 2>&1
sha256sum $B/fv_emit_gate_backfn.py $B/fv_emit_gate_rulec_rows.py $B/y1_plant_table.py $B/y1_mutants.py $B/y1_crosscheck.py $LIB $I/* > $O/inputs.sha256
python3 -I $B/y1_plant_table.py $PL $LIB $O/plants > $O/plant-table.tsv 2> $O/plant-table.err; echo "plants exit $?"
python3 -I $B/y1_mutants.py $PL $LIB $O/mutants > $O/mutant-table.tsv 2> $O/mutant-table.err; echo "mutants exit $?"
BV=r1_pool_adapter.write_zero_data,r1_pool_adapter.write_lamports
BP=account_write.write_account_data_v1
run() {  # run <label> <raw dir> <llbc> <boundary> <funs-external> <types-external> <onchain: yes|no>
  local L=$1 R=$2 LL=$3 BD=$4 FE=$5 TE=$6 OC=$7
  sha256sum $R/Funs.lean $LL >> $O/programs/inputs.sha256
  /usr/bin/time -v -o $O/programs/$L.time python3 -I $B/fv_emit_gate_backfn.py --funs $R/Funs.lean --funs-external $R/$FE \
    --types $R/Types.lean --types-external $R/$TE --lib-types $LIB --llbc $LL --boundary "$BD" --label $L \
    --out $O/programs/$L > $O/programs/$L.out 2>&1
  echo "$L exit $?: $(tail -1 $O/programs/$L.out)"
  if [ $OC = yes ]; then
    python3 -I $B/fv_emit_gate_rulec_rows.py --listed $O/programs/$L.listed.tsv --funs-external $R/$FE \
      --pool-map $I/ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv --r2-map $I/ASPIS-EXTERNALS-TRUST-MAP-20261112-r2.tsv \
      --functions $I/ASPIS-TRUST-ROWS-20261112.functions.tsv --label $L > $O/programs/$L.c-rows.tsv
    tail -1 $O/programs/$L.c-rows.tsv
  fi
}
for C in 4dceeaab48e d78cbfaa403; do
  run $C-verifier $W/x7/runs/$C/verifier/aeneas/raw/AspisX1 $W/x7/runs/$C/verifier/charon/out.llbc $BV FunsExternal_Template.lean TypesExternal_Template.lean yes
  run $C-pool $W/x7/runs/$C/pool/aeneas/raw/AspisX2 $W/x7/runs/$C/pool/charon/out.llbc $BP FunsExternal_Template.lean TypesExternal_Template.lean yes
done
H=$W/sc-x7gates/x7/runs/0e08c52c3ca
run 0e08c52c3ca-verifier $H/verifier/aeneas/raw/AspisX1 $H/verifier/charon/out.llbc $BV FunsExternal_Template.lean TypesExternal_Template.lean yes
run 0e08c52c3ca-pool $H/pool/aeneas/raw/AspisX2 $H/pool/charon/out.llbc $BP FunsExternal_Template.lean TypesExternal_Template.lean yes
CL=/home/dombarker/project-offloads/codex-pv-aspis-hashfn-20261112/p2-rb3
run client-p2-rb3 $CL/lean/src/ProverAspis $CL/C/out.llbc "" FunsExternal.lean TypesExternal.lean no
for C in 4dceeaab48e d78cbfaa403; do
  for P in verifier pool; do
    NS=AspisX1; [ $P = pool ] && NS=AspisX2
    python3 -I $B/y1_crosscheck.py $MA/$C-$P/meta.tsv $NS $O/programs/$C-$P > $O/cross-$C-$P.txt; tail -1 $O/cross-$C-$P.txt
  done
done
grep -h '^gate (ix' $O/programs/*.out $O/programs/*.c-rows.tsv
