#!/bin/bash
# X7 gate (viii): branch- and call-following read-after-write check (X2d's fv_emit_read_after_write.py, unchanged)
# over the emitted Lean. First on X2d's planted cases (copies in fv_emit_raw_planted/, from
# pool/followup/read-after-write/planted): every positive root (P1-P6) must be reported, every negative root (N1-N3)
# must pass. Then on each program's raw Funs.lean with the config's roots (Pool: the four handlers and
# process_instruction; verifier program: close_checkpoint), write boundaries and read externals. Reads only.
# Lane R2F adds gate (viii') READ AFTER CALL after X2d's check, which runs first as before: fv_emit_read_after_call.py
# (X2d's script imported unchanged, widened: every cross-program call external and every CPI read boundary counts as
# a write; every account field projection counts as a read), first on its planted cases (fv_emit_rac_planted: nine
# positive roots C1-C9 must be reported, three negative roots N4-N6 must pass), then on each program with the
# config's write boundaries, `cpi_call_externals`, `cpi_read_boundaries` and roots; then the LLBC cross-check of the
# field reads (fv_emit_account_fields_llbc.py, first on a planted copy of the Pool's Funs.lean with one field read
# hidden from the text scan, which must MISS); then the inventory of cross-program call items (fv_emit_no_cpi.py;
# the verifier program must hold none).
# Usage: fv_emit_gate_raw.sh <run dir> <program config.json>...
set -u
B=$(cd $(dirname $0) && pwd); O=$1; shift
P=$B/fv_emit_raw_planted
RD=solana_account_info.AccountInfo.try_borrow_data,solana_account_info.AccountInfo.data_len,solana_account_info.AccountInfo.data_is_empty,solana_account_info.AccountInfo.impl.lamports
bad=0
echo "== planted positive (each of the six roots must be reported)"
python3 -I $B/fv_emit_read_after_write.py --funs $P/positive/Funs.lean --write account_write.write_account_data_v1 --read $RD \
  --root test.p1_write_then_read,test.p2_write_then_call_reader,test.p3_write_on_one_branch_then_read,test.p4_loop,test.p5_write_then_trait_method,test.p6_match_arm_write_then_read > $O/gates/viii-planted-positive.txt 2>&1
n=$(grep -c '^== root .*: FAIL' $O/gates/viii-planted-positive.txt); echo "roots reported: $n of 6"; [ "$n" = 6 ] || bad=1
echo "== planted negative (each of the three roots must pass)"
python3 -I $B/fv_emit_read_after_write.py --funs $P/negative/Funs.lean --write account_write.write_account_data_v1 --read $RD \
  --root test.n1_dispatch,test.n2_instance_argument,test.n3_match_arms > $O/gates/viii-planted-negative.txt 2>&1; rc=$?
n=$(grep -c '^== root .*: PASS' $O/gates/viii-planted-negative.txt); echo "roots passing: $n of 3 (exit $rc)"; [ "$n" = 3 ] && [ $rc = 0 ] || bad=1
for CF in "$@"; do
  read PR NS W R RT < <(python3 -c "import json,sys;c=json.load(open(sys.argv[1]));print(c['program'],c['ns'],','.join(c['write_boundaries']),','.join(c['raw_reads']),','.join(c['raw_roots']))" $CF)
  python3 -I $B/fv_emit_read_after_write.py --funs $O/$PR/aeneas/raw/$NS/Funs.lean --write $W --read $R --root $RT > $O/gates/viii-$PR.txt 2>&1; rc=$?
  echo "== $PR (exit $rc)"; grep '^== root\|^overall' $O/gates/viii-$PR.txt
  [ $rc = 0 ] || bad=1
done
echo "gate (viii) read after write, branch- and call-following: $([ $bad = 0 ] && echo pass || echo FAIL)"
# ---- lane R2F: gate (viii') read after call
bad2=0
RP=$B/fv_emit_rac_planted
echo "== (viii') planted positive (each of the nine roots must be reported)"
python3 -I $B/fv_emit_read_after_call.py --funs $RP/positive/Funs.lean --write account_write.write_account_data_v1 \
  --call solana_program.program.invoke,solana_program.program.invoke_signed \
  --boundary account_write.invoke_copy_v1,account_write.invoke_copy_two_v1,account_write.invoke_signed_copy_two_v1 --read $RD \
  --root test.c1_call_then_owner,test.c2_signed_call_then_other_data_len,test.c3_call_on_branch_then_borrow,test.c4_call_then_reader,test.c5_boundary_then_lamports,test.c6_instance_call_then_read,test.c7_write_then_flag,test.c8_call_then_tuple_field,test.c9_loop > $O/gates/viii-c-planted-positive.txt 2>&1
n=$(grep -c '^== root .*: FAIL' $O/gates/viii-c-planted-positive.txt); echo "roots reported: $n of 9"; [ "$n" = 9 ] || bad2=1
echo "== (viii') planted negative (each of the three roots must pass)"
python3 -I $B/fv_emit_read_after_call.py --funs $RP/negative/Funs.lean --write account_write.write_account_data_v1 \
  --call solana_program.program.invoke,solana_program.program.invoke_signed \
  --boundary account_write.invoke_copy_v1,account_write.invoke_copy_two_v1,account_write.invoke_signed_copy_two_v1 --read $RD \
  --root test.n4_reads_then_call,test.n5_boundary_values,test.n6_exclusive_branches > $O/gates/viii-c-planted-negative.txt 2>&1; rc=$?
n=$(grep -c '^== root .*: PASS' $O/gates/viii-c-planted-negative.txt); echo "roots passing: $n of 3 (exit $rc)"; [ "$n" = 3 ] && [ $rc = 0 ] || bad2=1
for CF in "$@"; do
  read PR NS W CALLS BND R RT < <(python3 -c "import json,sys;c=json.load(open(sys.argv[1]));print(c['program'],c['ns'],','.join(c['write_boundaries']),','.join(c.get('cpi_call_externals',['solana_program.program.invoke','solana_program.program.invoke_signed'])),','.join(c.get('cpi_read_boundaries',[])) or '-',','.join(c['raw_reads']),','.join(c.get('rac_roots',c['raw_roots'])))" $CF)
  [ "$BND" = - ] && BND=""
  python3 -I $B/fv_emit_read_after_call.py --funs $O/$PR/aeneas/raw/$NS/Funs.lean --write $W --call $CALLS --boundary "$BND" --read $R --root $RT > $O/gates/viii-c-$PR.txt 2>&1; rc=$?
  echo "== (viii') $PR (exit $rc)"; grep '^== root\|^overall\|^occurrences' $O/gates/viii-c-$PR.txt
  [ $rc = 0 ] || bad2=1
  python3 -I $B/fv_emit_account_fields_llbc.py $O/$PR/charon/out.llbc $O/$PR/aeneas/raw/$NS/Funs.lean $O/$PR/aeneas/raw/$NS/Types.lean aspis_ > $O/gates/viii-c-fields-$PR.txt 2>&1; rc=$?
  echo "== (viii') field cross-check $PR (exit $rc): $(tail -1 $O/gates/viii-c-fields-$PR.txt)"; [ $rc = 0 ] || bad2=1
  if [ $PR = pool ]; then
    # teeth of the cross-check: the same Funs.lean with one field read written so that the text scan cannot see it
    mkdir -p $O/gates/viii-c-fields-plant
    cp $O/$PR/aeneas/raw/$NS/Funs.lean $O/gates/viii-c-fields-plant/Funs.lean
    python3 -I - $O/gates/viii-c-fields-plant/Funs.lean <<'PY'
import re, sys
p = sys.argv[1]; s = open(p).read()
# hide the field reads of processor.account_state_v1 (it reads owner, is_signer, is_writable, executable of an
# AccountInfo) from the text scan: `x.f` -> `(solana_account_info.AccountInfo.f x)`
a = s.index('def processor.account_state_v1'); b = s.index('\ndef ', a + 10)
body = re.sub(r"([a-z_][A-Za-z0-9_']*)\.(owner|is_signer|is_writable|executable)\b", r"(solana_account_info.AccountInfo.\2 \1)", s[a:b])
open(p, 'w').write(s[:a] + body + s[b:])
PY
    python3 -I $B/fv_emit_account_fields_llbc.py $O/$PR/charon/out.llbc $O/gates/viii-c-fields-plant/Funs.lean $O/$PR/aeneas/raw/$NS/Types.lean aspis_ > $O/gates/viii-c-fields-plant.txt 2>&1; rc=$?
    echo "== (viii') field cross-check on the planted copy (must MISS): exit $rc, $(grep -c '  MISS' $O/gates/viii-c-fields-plant.txt) miss"; [ $rc != 0 ] || bad2=1
    python3 -I $B/fv_emit_no_cpi.py $O/$PR/charon/out.llbc $O/$PR/aeneas/raw/$NS > $O/gates/viii-c-cpi-items-$PR.txt 2>&1
    echo "== cross-program call items $PR: $(tail -1 $O/gates/viii-c-cpi-items-$PR.txt)"
  else
    python3 -I $B/fv_emit_no_cpi.py $O/$PR/charon/out.llbc $O/$PR/aeneas/raw/$NS --expect-none > $O/gates/viii-c-cpi-items-$PR.txt 2>&1; rc=$?
    echo "== cross-program call items $PR (none expected): $(tail -1 $O/gates/viii-c-cpi-items-$PR.txt)"; [ $rc = 0 ] || bad2=1
  fi
done
echo "gate (viii') read after call, branch- and call-following, account fields by type: $([ $bad2 = 0 ] && echo pass || echo FAIL)"
[ $bad = 0 ] && [ $bad2 = 0 ]
