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
  read PR NS W CALLS BND R RT < <(python3 -c "import json,sys;c=json.load(open(sys.argv[1]));print(c['program'],c['ns'],','.join(c['write_boundaries']),','.join(c.get('cpi_call_externals',['solana_program.program.invoke','solana_program.program.invoke_signed'])),','.join((c.get('cpi_read_boundaries',[])+[b for b in c.get('return_data_boundaries',[]) if b.startswith('account_write.')])) or '-',','.join(c['raw_reads']),','.join(c.get('rac_roots',c['raw_roots'])))" $CF)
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
# hide the field reads of one function that reads owner, is_signer, is_writable, executable of an AccountInfo
# (processor.account_state_v1 in round 2f's 17ac974ab2e; processor.require_payer_and_system_program since the fix)
# from the text scan: `x.f` -> `(solana_account_info.AccountInfo.f x)`
name = next(n for n in ('def processor.account_state_v1', 'def processor.require_payer_and_system_program\n', 'def processor.require_payer_and_system_program') if n in s)
a = s.index(name); b = s.index('\ndef ', a + 10)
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
echo "info (viii') account-insensitive text scan (every post-call read, whatever its account; information since the fix of round 2f, which leaves non-stale post-call reads in place): $([ $bad2 = 0 ] && echo none || echo listed)"
# ---- lane R2F, fix of round 2f: gate (viii') account-sensitive (fv_emit_rac_reasons.py, on the LLBC): every read of an
# account field after a cross-program call, and every use of a value read before a call and used after it, must
# have a reason under the RuntimeCpi clause: (i) the account is not passed to the call, (ii) it is passed read-only,
# (iii) the field is key, is_signer, is_writable or executable. Roots: the four Pool handlers. Teeth, run first:
# the head's Pool emission (X7 4dceeaab48e, read only; F2's stale reads) must FAIL, and a planted copy of the fix
# (r2f_rac_plant.py: P1 a moved read of the deposit page's lamports used after the page's creation, P2 a read of the
# checkpoint's lamports after its creation; emitted to LLBC by fv_emit_run.py, W/r2f/racplant-<n>) must FAIL with
# exactly those two reads and nothing else beyond the fix's own rows.
bad3=0
SDKSYS=$(ls /home/dombarker/.cargo/registry/src/index.crates.io-*/solana-system-interface-1.0.0/src/instruction.rs | head -1)
HEADLLBC=/home/dombarker/project-offloads/future-version-20261111/x7/runs/4dceeaab48e/pool/charon/out.llbc
PLANTLLBC=${RAC_PLANT_LLBC:-/home/dombarker/project-offloads/future-version-20261111/r2f/racplant-fix/charon/out.llbc}
RR=aspis_pool::pair_forest::process_pair_forest_initialize_with_runtime_v1,aspis_pool::pair_forest::process_pair_forest_checkpoint_with_runtime_v1,aspis_pool::pair_forest::process_pair_forest_deposit_with_runtime_v1,aspis_pool::pair_forest::process_pair_forest_terminal_v1
mkdir -p $O/gates/teeth
sha256sum $SDKSYS $HEADLLBC ${PLANTLLBC:-/dev/null} $B/fv_emit_rac_reasons.py > $O/gates/viii-r-inputs.sha256
python3 -I $B/fv_emit_rac_reasons.py $O/pool/charon/out.llbc --sdk-system $SDKSYS --root $RR --keep 64 --json $O/gates/viii-r-pool.json > $O/gates/viii-r-pool.txt 2>&1 &
python3 -I $B/fv_emit_rac_reasons.py $HEADLLBC --sdk-system $SDKSYS --root $RR --keep 64 > $O/gates/teeth/viii-r-head.txt 2>&1 &
[ -f "$PLANTLLBC" ] && python3 -I $B/fv_emit_rac_reasons.py $PLANTLLBC --sdk-system $SDKSYS --root $RR --keep 64 > $O/gates/teeth/viii-r-plant.txt 2>&1 &
wait
echo "== (viii') account-sensitive, the head's emission (must FAIL, at each of F2's eight stale sites): $(tail -1 $O/gates/teeth/viii-r-head.txt)"
grep -q "account-sensitive read after call: FAIL" $O/gates/teeth/viii-r-head.txt || bad3=1
python3 -I - $O/gates/teeth/viii-r-head.txt <<'PY' || bad3=1
import sys
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1]) if l.startswith('FAIL\t')]
# F2's eight sites (lane F2's finding, round 2f record section 1a): handler, the function whose read is stale
SITES = [('initialize', ('require_initialized_empty_vault',), 'vault check after InitializeAccount3'),
         ('initialize', ('require_payer_and_system_program',), "payer re-check (owner) after an earlier creation"),
         ('initialize', ('require_program_owned_zeroed', 'require_program_account'), 'zeroed checks after the creations'),
         ('checkpoint', ('require_program_owned_zeroed', 'require_program_account'), 'zeroed check after the creation'),
         ('deposit', ('require_program_owned_zeroed', 'require_program_account'), 'page zeroed check after the creation'),
         ('deposit', ('validate_exact_deposit_delta_v1',), 'deposit delta after the transfer'),
         ('terminal', ('classify_nullifier_marker_account_v1', 'create_pair_forest_nullifier_marker_if_needed_v1'), 'marker re-check after the creation'),
         ('terminal', ('validate_exact_withdrawal_delta_v1',), 'withdrawal delta after the transfer')]
ok = True
for h, fns, what in SITES:
    hit = [r for r in rows if h in r[1] and any('(' + f + ')' in r[4] for f in fns)]
    print('   F2 site %-10s %-45s %s' % (h, what, 'reported (%d rows)' % len(hit) if hit else 'NOT REPORTED'))
    ok = ok and bool(hit)
sys.exit(0 if ok else 1)
PY
if [ -f "$PLANTLLBC" ]; then
  echo "== (viii') account-sensitive, the planted copy (must FAIL at P1 and P2 only): $(tail -1 $O/gates/teeth/viii-r-plant.txt)"
  python3 -I - $O/gates/viii-r-pool.txt $O/gates/teeth/viii-r-plant.txt <<'PY' || bad3=1
import sys
def fails(p):
    return {tuple(l.split('\t')[1:6]) for l in open(p) if l.startswith('FAIL\t')}
own, plant = fails(sys.argv[1]), fails(sys.argv[2])
extra = sorted(plant - own)
for e in extra:
    print('   planted FAIL:', ' | '.join(e))
# P1 is a moved read: one row per use of the planted value (the comparison and the branch on its result); P2 is one
# post-call read. Every planted row must be one of the two; both must be there.
is_p1 = lambda e: e[0].endswith('deposit_with_runtime_v1') and e[1] == 'accounts[2]' and e[2] == 'lamports' and 'prepare_deposit_writable_page_v1' in e[3]
is_p2 = lambda e: e[0].endswith('checkpoint_with_runtime_v1') and e[1] == 'accounts[9]' and e[2] == 'lamports' and 'process_pair_forest_checkpoint_with_runtime_v1' in e[3]
n1, n2 = sum(1 for e in extra if is_p1(e)), sum(1 for e in extra if is_p2(e))
other = len(extra) - n1 - n2
ok = n1 > 0 and n2 > 0 and other == 0 and 'FAIL' in open(sys.argv[2]).read().split('\n')[-2]
print('   P1 (moved read) rows: %d; P2 (post-call read) rows: %d; other planted rows: %d' % (n1, n2, other))
sys.exit(0 if ok else 1)
PY
else
  echo "== (viii') account-sensitive: no planted LLBC given (RAC_PLANT_LLBC); FAIL"; bad3=1
fi
echo "== (viii') account-sensitive, Pool: $(tail -1 $O/gates/viii-r-pool.txt)"
grep -q "account-sensitive read after call: pass" $O/gates/viii-r-pool.txt || bad3=1
echo "gate (viii') account-sensitive read after call, with reasons: $([ $bad3 = 0 ] && echo pass || echo FAIL)"
[ $bad = 0 ] && [ $bad3 = 0 ]
