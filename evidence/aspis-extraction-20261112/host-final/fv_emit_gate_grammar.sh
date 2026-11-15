#!/bin/bash
# X7 gate (vi): grammar of the account write boundaries (X2c's forms D, Z, L, checker unchanged) and of the hash call
# (form H, fv_emit_boundary_check.py --hash), each tool first run on its planted cases. Reads only.
# Lane R2F (round 2f): form C, the CPI read boundary (fv_emit_boundary_check.py --cpi / --module), with its own planted
# cases (fv_emit_negatives_c: a check inside, two calls, a read of an account not passed to the call, arithmetic, a
# read of another field, and more); the Pool's boundary module is checked with --module (every item: `use`,
# `extern crate alloc;`, the AccountCopyV1 struct exactly, functions of form D/Z/L or C), and the exact text of every
# boundary function, the CPI read boundaries included, is hashed. Fix of round 2f: form C's owner element (a return
# of (Pubkey, AccountCopyV1): the owner of one element and a full copy of another), with its own planted cases
# (c-neg-owner-*: lamports, key, another element, a borrow of the owner's data, one index, another slice, an
# unsigned call with seeds) and two more positives (c-positive-owner, c-positive-signed-one).
# Usage: fv_emit_gate_grammar.sh <tree dir>
set -u
B=$(cd $(dirname $0) && pwd); S=$1
  echo "== planted cases (X2c's D/Z/L cases, then X7's form-H cases), each must fail except the positives"
bad=0
  for f in $B/fv_emit_negatives/*.rs; do
    case $(basename $f) in h-*) out=$(python3 -I $B/fv_emit_boundary_check.py --hash digest_into $f 2>&1);; *) out=$(python3 -I $B/fv_emit_boundary_check.py $f 2>&1);; esac
    rc=$?; echo "$(basename $f): exit $rc: $(echo "$out" | sed -n 2p)"
    case $(basename $f) in positive-*|h-positive.rs) [ $rc -eq 0 ] || bad=1;; *) [ $rc -ne 0 ] || bad=1;; esac
  done
  echo "== form H text checked by the D/Z/L checker (must not pass)"
  python3 -I $B/fv_emit_boundary_check.py $B/fv_emit_negatives/h-positive.rs > /dev/null 2>&1; rc=$?; echo "exit $rc (non-zero expected)"; [ $rc -ne 0 ] || bad=1
  echo "== form C planted cases (lane R2F), each must fail except the positives"
  for f in $B/fv_emit_negatives_c/*.rs; do
    case $(basename $f) in
      c-positive-module.rs|c-neg-struct-field.rs|c-neg-module-extra-fn.rs) out=$(python3 -I $B/fv_emit_boundary_check.py --module $f 2>&1);;
      c-neg-crossed-copy.rs) out=$(python3 -I $B/fv_emit_boundary_check.py --cpi invoke_copy_two_v1 $f 2>&1);;
      c-positive-signed-one.rs) out=$(python3 -I $B/fv_emit_boundary_check.py --cpi invoke_signed_copy_v1 $f 2>&1);;
      c-positive-owner.rs|c-neg-owner-*.rs) out=$(python3 -I $B/fv_emit_boundary_check.py --cpi invoke_signed_copy_owner_and_account_v1 $f 2>&1);;
      *) out=$(python3 -I $B/fv_emit_boundary_check.py --cpi invoke_copy_v1 $f 2>&1);;
    esac
    rc=$?; echo "$(basename $f): exit $rc: $(echo "$out" | grep -E '^  FAIL' | head -1 | cut -c1-200)"
    case $(basename $f) in c-positive-*) [ $rc -eq 0 ] || bad=1;; *) [ $rc -ne 0 ] || bad=1;; esac
  done
  echo "== form C text checked by the D/Z/L checker and by form H (must not pass)"
  python3 -I $B/fv_emit_boundary_check.py $B/fv_emit_negatives_c/c-positive-one.rs > /dev/null 2>&1; rc=$?; echo "D/Z/L exit $rc (non-zero expected)"; [ $rc -ne 0 ] || bad=1
  python3 -I $B/fv_emit_boundary_check.py --hash invoke_copy_v1 $B/fv_emit_negatives_c/c-positive-one.rs > /dev/null 2>&1; rc=$?; echo "H exit $rc (non-zero expected)"; [ $rc -ne 0 ] || bad=1
  echo "== forms 5 and 6 planted negatives first"
  for form in 5 6; do
    [ "$form" = 5 ] && flag=--output && fn=set_return_data_v1 || { flag=--return-data; fn=invoke_for_return_data_v1; }
    python3 -I $B/fv_emit_boundary_check.py $flag $fn $B/r2i-negative-$form.rs; rc=$?
    [ $rc -ne 0 ] || bad=1
    echo "form $form plant rejected: exit $rc"
  done
  R5=$(python3 -c "import json;print(json.load(open('$B/fv_emit_cfg_verifier.json'))['return_data_boundaries'][0])")
  R6=$(python3 -c "import json;print(json.load(open('$B/fv_emit_cfg_pool.json'))['return_data_boundaries'][0].split('.')[-1])")
  python3 -I $B/fv_emit_boundary_check.py --output "$R5" $S/programs/r1-cost-probe/src/lib.rs || bad=1
  python3 -I $B/fv_emit_boundary_check.py --return-data "$R6" $S/programs/aspis-pool/src/account_write.rs || bad=1
  echo "== the boundary modules of the tree"
  python3 -I $B/fv_emit_boundary_check.py --module $S/programs/aspis-pool/src/account_write.rs || bad=1
  python3 -I $B/fv_emit_boundary_check.py --only write_zero_data,write_lamports $S/programs/r1-cost-probe/src/r1_pool_adapter.rs || bad=1
  python3 -I $B/fv_emit_boundary_check.py --hash digest_into $S/programs/r1-cost-probe/src/lib.rs || bad=1
  echo "== exact text of each boundary function (sha256 of its lines)"
  python3 -I - $S <<'PY'
import hashlib, re, sys
S = sys.argv[1]
for f, names in (('programs/aspis-pool/src/account_write.rs', ['write_account_data_v1', 'invoke_copy_v1', 'invoke_copy_two_v1', 'invoke_signed_copy_v1', 'invoke_signed_copy_owner_and_account_v1', 'invoke_signed_copy_two_v1', 'invoke_for_return_data_v1']), ('programs/r1-cost-probe/src/r1_pool_adapter.rs', ['write_zero_data', 'write_lamports']), ('programs/r1-cost-probe/src/lib.rs', ['digest_into', 'set_return_data_v1'])):
    t = open(S + '/' + f).read(); L = t.split('\n')
    for n in names:
        m = re.search(r'(?m)^[ \t]*(?:#\[inline[^\]\n]*\]\s*\n[ \t]*)?(?:pub(?:\(crate\))?[ \t]+)?fn[ \t]+' + n + r'\b', t)
        a = t.count('\n', 0, m.start()); k = t.index('{', t.index(')', m.end()) if n.startswith('invoke') else m.end())
        if n.startswith('invoke'):
            k = t.index(') -> Result<', m.end()); k = t.index('{', k)
        d = 0
        while True:
            d += {'{': 1, '}': -1}.get(t[k], 0)
            if d == 0: break
            k += 1
        b = t.count('\n', 0, k)
        txt = '\n'.join(L[a:b + 1]) + '\n'
        print('%s %s lines %d-%d (%d lines) sha256 %s' % (f, n, a + 1, b + 1, b - a + 1, hashlib.sha256(txt.encode()).hexdigest()))
    if f.endswith('account_write.rs'):
        m = re.search(r'(?m)^#\[derive\(Clone, Debug, PartialEq, Eq\)\]\npub\(crate\) struct AccountCopyV1 \{', t)
        a = t.count('\n', 0, m.start()); b = t.index('\n}', m.end()); b = t.count('\n', 0, b) + 1
        txt = '\n'.join(L[a:b + 1]) + '\n'
        print('%s AccountCopyV1 lines %d-%d (%d lines) sha256 %s' % (f, a + 1, b + 1, b - a + 1, hashlib.sha256(txt.encode()).hexdigest()))
PY
  echo "gate (vi) boundary grammar: $([ $bad -eq 0 ] && echo pass || echo FAIL)"
exit $bad
