#!/bin/bash
# Y3 host runs, inside ONE fv_slot.sh scope. Python only (no Lean, no cargo). Reads outside W/y3, writes only under
# W/y3/runs/<label>. A tool record; nothing here is a proof.
#  1 inputs: sha256 of every script, the reference, the raw emissions and the frozen sources read
#  2 the frozen reference, derived again from the host's frozen tree src-frz-a, compared with the committed one
#  3 gate (v), sequence form, on the Pool emissions of 4dceeaab48e, d78cbfaa403 and X2c run c9
#  4 X7's gate (v) (text form, unchanged) on 4dceeaab48e and d78cbfaa403, for the record
#  5 planted: the six text mutants of the 4dceeaab48e emission, each through the new gate; the old text gate against
#    the unmutated emission as a text reference (a demonstration of what the text form sees, not a proposed reference)
#  6 X7 gate (iv) fv_emit_gate_writeroute.py (unchanged) on the 4dceeaab48e run, outputs here
#  7 X7 gate (viii) / X2d fv_emit_read_after_write.py (unchanged): planted positives and negatives, then the Pool and
#    the verifier program of 4dceeaab48e, outputs here
# Usage: y3_host_runs.sh <label> [extra Pool raw dir with a label, as label=dir]...
set -u
export PYTHONDONTWRITEBYTECODE=1
W=/home/dombarker/project-offloads/future-version-20261111
B=$W/y3/bin; L=$1; shift
O=$W/y3/runs/$L
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O
CP=$B/fv_emit_cfg_pool.json; CV=$B/fv_emit_cfg_verifier.json
REF=$W/y3/ref/reference-frozen-3d700effcab.json
X7=$W/x7/runs
declare -A RAW=( [4dceeaab48e]=$X7/4dceeaab48e/pool/aeneas/raw/AspisX2 [d78cbfaa403]=$X7/d78cbfaa403/pool/aeneas/raw/AspisX2
                 [x2c-c9]=$W/x2c/pool-c9/runs/A-release/raw/AspisX2 )
for kv in "$@"; do RAW[${kv%%=*}]=${kv#*=}; done
step() { local n=$1; shift; "$@" > $O/$n.txt 2>&1; local rc=$?; printf '%s\t%s\n' $n $rc >> $O/exits.tsv; return 0; }
# 1
{ sha256sum $B/*.py $B/*.sh $B/*.json $REF; for k in "${!RAW[@]}"; do sha256sum ${RAW[$k]}/*.lean; done
  sha256sum $W/src-frz-a/programs/aspis-pool/src/*.rs $W/src-frz-a/programs/aspis-pool/Cargo.toml; cat $W/src-frz-a/FROZEN_COMMIT
  sha256sum $W/x1/runs/rw2b/runs/C/out.llbc $X7/4dceeaab48e/pool/charon/out.llbc $X7/4dceeaab48e/verifier/charon/out.llbc
} > $O/inputs.sha256 2>&1
# 2
step frozen-reference-host python3 -I $B/y3_frozen_writes.py $W/src-frz-a $O/reference-frozen-host.json "host src-frz-a"
step frozen-reference-compare python3 -I -c "
import json,sys
a=json.load(open('$REF')); b=json.load(open('$O/reference-frozen-host.json'))
a.pop('source'); b.pop('source')
print('same handlers, paths, sequences and constants as the committed reference:', a==b); sys.exit(0 if a==b else 1)"
# 3
for k in "${!RAW[@]}"; do step v-seq-$k python3 -I $B/fv_emit_gate_writeorder_seq.py $CP ${RAW[$k]} $REF; done
# 4
for k in 4dceeaab48e d78cbfaa403; do step v-text-$k python3 -I $B/fv_emit_gate_writeorder.py $CP ${RAW[$k]}; done
# 5
step plant-make python3 -I $B/y3_plant.py ${RAW[4dceeaab48e]} $O/plant
python3 -I -c "
import json; c=json.load(open('$CP')); c['reference_raw']='${RAW[4dceeaab48e]}'
c['reference_label']='DEMONSTRATION ONLY: the unmutated 4dceeaab48e emission as a text reference'
json.dump(c, open('$O/plant/oldgate-demo-cfg.json','w'), indent=1)"
for m in $O/plant/*/; do n=$(basename $m)
  step plant-$n-seq python3 -I $B/fv_emit_gate_writeorder_seq.py $CP $m $REF
  step plant-$n-oldtext python3 -I $B/fv_emit_gate_writeorder.py $O/plant/oldgate-demo-cfg.json $m
done
# 6
step iv-writeroute-4dceeaab48e python3 -I $B/fv_emit_gate_writeroute.py $W/x1/runs/rw2b/runs/C/out.llbc $W/src-x7-2 \
  $X7/4dceeaab48e $O/iv $CV $CP
# 7
RD=solana_account_info.AccountInfo.try_borrow_data,solana_account_info.AccountInfo.data_len,solana_account_info.AccountInfo.data_is_empty,solana_account_info.AccountInfo.impl.lamports
P=$B/fv_emit_raw_planted
step viii-planted-positive python3 -I $B/fv_emit_read_after_write.py --funs $P/positive/Funs.lean \
  --write account_write.write_account_data_v1 --read $RD \
  --root test.p1_write_then_read,test.p2_write_then_call_reader,test.p3_write_on_one_branch_then_read,test.p4_loop,test.p5_write_then_trait_method,test.p6_match_arm_write_then_read
step viii-planted-negative python3 -I $B/fv_emit_read_after_write.py --funs $P/negative/Funs.lean \
  --write account_write.write_account_data_v1 --read $RD --root test.n1_dispatch,test.n2_instance_argument,test.n3_match_arms
for CF in $CP $CV; do
  read PR NS WB RR RT < <(python3 -c "import json,sys;c=json.load(open(sys.argv[1]));print(c['program'],c['ns'],','.join(c['write_boundaries']),','.join(c['raw_reads']),','.join(c['raw_roots']))" $CF)
  step viii-$PR-4dceeaab48e python3 -I $B/fv_emit_read_after_write.py --funs $X7/4dceeaab48e/$PR/aeneas/raw/$NS/Funs.lean \
    --write $WB --read $RR --root $RT
done
cat $O/exits.tsv
grep -h '^gate \|^overall\|^== root' $O/*.txt > $O/summary.txt
