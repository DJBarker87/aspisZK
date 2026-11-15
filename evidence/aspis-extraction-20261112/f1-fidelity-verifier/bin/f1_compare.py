#!/usr/bin/env python3
"""F1 comparator (reads only). Three comparisons; each prints one line per case and a summary, and exits 1 on any
disagreement.

  selftest <lean.txt> <rust.txt>
      the external-realisation cases, line by line (same case order and inputs on both sides).
  program <program-fixtures.json> <run dir> [svm dir]
      per program-level fixture: the deployed program's recorded outcome on devnet (result, program log lines,
      return data), the emitted Lean's (`<name>.lean.json`), and the host Rust run's (`<name>.rust.json`, log lines
      from `<name>.rust.stdout`); for a close, the account writes (Lean write events, Rust account changes, and
      the state the devnet transaction implies: checkpoint data zeroed, its lamports 0, base = their sum). With an svm
      dir, also a verifier ELF run in LiteSVM (`<name>.svm.json`, rust/f1_svm.rs) on the same fixture.
  verify <mutant-sample.tsv> <run dir>
      per verify-level fixture: the corpus verdict (deployed-feature host run of the round gate), the emitted
      Lean's `one_tx::verify_unobserved` result and the host Rust run's (digest lists are compared file by file
      with cmp, bin/f1_s3.sh).
"""
import json, os, sys


def jl(path):
    return [json.loads(l) for l in open(path) if l.strip()]


def selftest(lean, rust):
    a, b = open(lean).read().splitlines(), open(rust).read().splitlines()
    bad = 0
    kinds = {}
    for i in range(max(len(a), len(b))):
        x = a[i] if i < len(a) else '<missing>'
        y = b[i] if i < len(b) else '<missing>'
        k = (x if x != '<missing>' else y).split('\t')[0]
        kinds.setdefault(k, [0, 0])[0] += 1
        if x != y:
            bad += 1
            kinds[k][1] += 1
            print('DIFF line %d\n  lean %s\n  rust %s' % (i + 1, x, y))
    for line in a:
        if 'MISMATCH' in line:
            bad += 1
            print('FIPS MISMATCH (lean): ' + line)
    for k, (n, d) in kinds.items():
        print('%-24s %5d cases %d differ' % (k, n, d))
    print('selftest: %d lines lean, %d rust, %d differences' % (len(a), len(b), bad))
    return bad


def program(manifest, run, svmdir=None):
    m = json.load(open(manifest))
    bad = 0
    rows = []
    for f in m['fixtures']:
        n = f['name']
        dep = f['deployed']
        lean = jl(os.path.join(run, n + '.lean.json'))
        lean = lean[0] if lean else {'result': 'MISSING'}
        # the Lean run's observations: F1REC lines on its standard error (pkg/F1/Env.lean)
        recs = [l.rstrip('\n').split('\t') for l in open(os.path.join(run, n + '.lean.err')) if l.startswith('F1REC\t')] \
            if os.path.exists(os.path.join(run, n + '.lean.err')) else []
        lean['logs'] = [r[2] for r in recs if r[1] == 'log']
        rets = [r[2] for r in recs if r[1] == 'return']
        lean['return_data'] = rets[-1] if rets else None
        lean['return_data_over_1024'] = any(len(x) > 2048 for x in rets)
        lean['writes'] = [{'key': r[2], 'kind': r[3], 'value': int(r[4]), 'ok': r[5] == 'true'} for r in recs if r[1] == 'write']
        rust = jl(os.path.join(run, n + '.rust.json'))
        rust = rust[0] if rust else {'result': 'MISSING'}
        rust_logs = [l for l in open(os.path.join(run, n + '.rust.stdout')).read().splitlines() if l] \
            if os.path.exists(os.path.join(run, n + '.rust.stdout')) else ['MISSING']
        checks = {
            'result lean=deployed': lean.get('result') == dep['result'],
            'result rust=deployed': rust.get('result') == dep['result'],
            'logs lean=deployed': lean.get('logs') == dep['logs'],
            'logs rust=deployed': rust_logs == dep['logs'],
            # the runtime logs return data only when it is non-empty; set-to-empty and unset compare as none
            'return lean=deployed': (lean.get('return_data') or None) == (dep['return_data'] or None),
            'return rust=deployed': (rust.get('return_data') or None) == (dep['return_data'] or None),
            'return data within 1024 bytes (lean)': not lean['return_data_over_1024'],
        }
        svm = None
        if svmdir:
            sv = jl(os.path.join(svmdir, n + '.svm.json'))
            svm = sv[0] if sv else {'result': 'MISSING', 'logs': ['MISSING']}
            checks['result svm=deployed'] = svm.get('result') == dep['result']
            checks['logs svm=deployed'] = svm.get('logs') == dep['logs']
            checks['return svm=deployed'] = (svm.get('return_data') or None) == (dep['return_data'] or None)
        if f.get('implied_writes'):
            iw = f['implied_writes']
            B58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
            def b58hex(s):
                v = 0
                for c in s:
                    v = v * 58 + B58.index(c)
                return v.to_bytes(32, 'big').hex()
            ckh, bh = b58hex(iw['checkpoint']), b58hex(iw['base'])
            lw, rw = lean.get('writes', []), rust.get('writes', [])
            lean_state, rust_state = {}, {}
            for w in lw:
                if w['ok']:
                    lean_state[(w['key'], 'lamports' if w['kind'] == 'lamports' else 'zero')] = \
                        w['value'] if w['kind'] == 'lamports' else True
            after = {a['key']: a for a in rust.get('after', [])}
            if ckh in after and bh in after:
                rust_state = {(ckh, 'zero'): after[ckh]['zero'], (ckh, 'lamports'): after[ckh]['lamports'],
                              (bh, 'lamports'): after[bh]['lamports']}
            checks['rust changes only the two accounts'] = all(w['key'] in (ckh, bh) for w in rw)
            implied = {(ckh, 'zero'): iw['checkpoint_data_zero'], (ckh, 'lamports'): iw['checkpoint_lamports'],
                       (bh, 'lamports'): iw['base_lamports']}
            checks['writes lean=implied by devnet'] = lean_state == implied
            checks['writes rust=implied by devnet'] = rust_state == implied
            if svm is not None:
                sa = {a['key']: a for a in svm.get('after', [])}
                svm_state = {(ckh, 'zero'): sa.get(ckh, {}).get('zero'), (ckh, 'lamports'): sa.get(ckh, {}).get('lamports'),
                             (bh, 'lamports'): sa.get(bh, {}).get('lamports')}
                checks['writes svm=implied by devnet'] = svm_state == implied
            checks['write order lean: zero-data ckpt, lamports ckpt, lamports base'] = \
                [(w['kind'], w['key']) for w in lw] == [('zero-data', ckh), ('lamports', ckh), ('lamports', bh)]
        else:
            checks['no writes lean'] = lean.get('writes', []) == []
            checks['no writes rust'] = rust.get('writes', []) == []
        ok = all(checks.values())
        bad += 0 if ok else 1
        print('%-34s %-5s deployed %-30s lean %-30s rust %-30s %s ms lean %s rust %s%s' % (
            n, 'OK' if ok else 'DIFF', dep['result'] + ' ' + ','.join(dep['logs']), lean.get('result', '?') + ' ' +
            ','.join(lean.get('logs', [])), rust.get('result', '?') + ' ' + ','.join(rust_logs), '',
            lean.get('ms'), rust.get('ms'), '' if svm is None else ' svm %s cu %s' % (svm.get('result'), svm.get('cu'))))
        for k, v in checks.items():
            if not v:
                print('    FAILED: ' + k)
    print('program: %d fixtures, %d with a disagreement' % (len(m['fixtures']), bad))
    return bad


def verify(sample, run):
    exp = {}
    for line in open(sample):
        op, name, stem, verdict = line.rstrip('\n').split('\t')
        exp[stem + '.f1vx'] = (op, name, 'Ok(())' if verdict == 'Ok' else 'Err(%s)' % verdict)
    for op in ('transfer', 'withdrawal'):
        exp[op + '-none.f1vx'] = (op, 'none', 'Ok(())')
    lean = {r['fixture']: r for r in jl(os.path.join(run, 'verify-lean.jsonl'))}
    rust = {r['fixture']: r for r in jl(os.path.join(run, 'verify-rust.jsonl'))}
    bad, seen = 0, 0
    tally = {}
    for fx in sorted(set(lean) | set(rust)):
        op, name, corpus = exp.get(fx, ('?', '?', 'NOT-IN-SAMPLE'))
        lr, rr = lean.get(fx, {}).get('result', 'MISSING'), rust.get(fx, {}).get('result', 'MISSING')
        ok = lr == corpus and rr == corpus
        dg = None
        if 'digests_sha256' in lean.get(fx, {}) and 'digests_sha256' in rust.get(fx, {}):
            dg = lean.get(fx, {}).get('digests_sha256') == rust.get(fx, {}).get('digests_sha256') and \
                lean.get(fx, {}).get('digests') == rust.get(fx, {}).get('digests')
            ok = ok and dg
        seen += 1
        tally.setdefault(corpus, [0, 0])[0] += 1
        if not ok:
            bad += 1
            tally[corpus][1] += 1
            print('DIFF %s (%s %s): corpus %s lean %s rust %s digests %s' % (fx, op, name, corpus, lr, rr, dg))
    for k, (n, d) in sorted(tally.items()):
        print('%-18s %4d fixtures %d disagree' % (k, n, d))
    print('verify: %d fixtures, %d with a disagreement; sample lines without a result: %d' % (
        seen, bad, len(set(exp) - set(lean))))
    return bad


if __name__ == '__main__':
    cmd = sys.argv[1]
    n = {'selftest': selftest, 'program': program, 'verify': verify}[cmd](*sys.argv[2:])
    sys.exit(1 if n else 0)
