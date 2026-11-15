#!/usr/bin/env python3
"""Y2: the result table of gate (x). A tool record; nothing here is a proof.

usage: y2_compare.py <run dir W/y2/runs/<label>>

Reads rust.out (`Y2 <case> [..]`), the #eval output of every emission (<form>/<tag>/test.log; a Lean error at a
case's line, or a test file that does not elaborate, is that case's result), the zero-edit compile records
(<form>/<tag>/native/exit.txt), the Aeneas errors and coverage.tsv; writes table.tsv and emissions.tsv; prints the
gate lines. Pass condition of gate (x):
  - the whole-crate emissions of y2_pos (crate form, built MIR; dependency form, optimized MIR): Charon and Aeneas
    -abort-on-error exit 0 and the raw output compiles against the native library with zero edits (0 errors);
  - every positive case: the Lean result equals the Rust result in both forms;
  - the negative control fires: every `neg` case has a Lean result different from the Rust result (a different value,
    or no value because the emitted Lean does not compile or evaluate). The `negctl` cases (the same shapes without
    the write) and `negsame` (an input equal to the written value) are reported, not gated;
  - coverage.tsv has no FAIL row.
The exploratory cases are recorded and are not a pass condition."""
import re, sys
from pathlib import Path

O = Path(sys.argv[1])
S = O / 'src'
cases = [l.split('\t') for l in (S / 'y2_cases.tsv').read_text().splitlines()[1:] if l.strip()]
steps = {}
for l in (O / 'steps.tsv').read_text().splitlines()[1:]:
    p = l.split('\t')
    if len(p) >= 2: steps[p[0]] = p[1]
R = {}
if (O / 'rust.out').exists():
    for l in (O / 'rust.out').read_text().splitlines():
        m = re.match(r'^Y2 (\S+) (.*)$', l)
        if m: R[m.group(1)] = m.group(2).strip()


def native(d):
    p = d / 'native' / 'exit.txt'
    if not p.exists(): return False, 'not compiled'
    rows = [l.split() for l in p.read_text().splitlines() if l.strip()]
    ok = all(r[1] == '0' and r[3] == '0' for r in rows)
    return ok, ('0 errors' if ok else '%d errors' % sum(int(r[3]) for r in rows)) + ' (%s)' % ', '.join('%s %s' % (r[0], r[3]) for r in rows)


def emission(form, tag):
    d = O / form / tag
    ch, ae = steps.get('charon-%s-%s' % (form, tag), '-'), steps.get('aeneas-%s-%s' % (form, tag), '-')
    nok, ntxt = native(d)
    errs = (d / 'aeneas' / 'errors.txt').read_text(errors='replace') if (d / 'aeneas' / 'errors.txt').exists() else ''
    first = next((l.strip() for l in errs.splitlines() if 'Error' in l), '')
    return dict(ok=ch == '0' and ae == '0' and nok, text='charon %s, aeneas %s%s, native %s' % (ch, ae, (' [' + re.sub(r'\x1b\[[0-9;]*m', '', first)[:150] + ']') if first else '', ntxt))


def lean(form, tag, mapname):
    d = O / form / tag
    mp = {}
    mpf = O / 'lean' / (mapname + '.map')
    if mpf.exists():
        for l in mpf.read_text().splitlines():
            if l.strip(): a, b = l.split('\t'); mp[int(a)] = b
    out = {}
    log = d / 'test.log'
    em = emission(form, tag)
    if not log.exists():
        return {c: 'NOT EVALUATED: ' + em['text'] for c in mp.values()}
    txt = log.read_text(errors='replace')
    for l in txt.splitlines():
        m = re.search(r'Y2 (\S+) (.*)$', l)
        if m and m.group(1) in mp.values(): out[m.group(1)] = m.group(2).strip()
    for m in re.finditer(r'^[^\n]*?\.lean:(\d+):\d+: error(?:\([^)]*\))?: ([^\n]*)', txt, re.M):
        c = mp.get(int(m.group(1)))
        if c and c not in out: out[c] = 'LEAN ERROR: ' + m.group(2)[:160]
    head = re.search(r'\.lean:[1-3]:\d+: error(?:\([^)]*\))?: ([^\n]*)', txt)
    for c in mp.values():
        if c not in out: out[c] = 'NOT EVALUATED: ' + ((head.group(1)[:160]) if head else em['text'])
    return out


def classify(res, rust):
    """the lead's three outcomes (Y1 input): (a) kept, (b) lost silently, (c) rejected; plus the run-time refusal and
    the not-evaluable case"""
    if res == rust: return 'a kept'
    if res.startswith('['): return 'b LOST SILENTLY (compiles, evaluates to a different value)'
    if res.startswith('fail '): return "b' REFUSED AT RUN TIME (compiles; Lean fails where Rust returns)"
    if res == 'div': return 'diverges'
    if 'aeneas 1' in res or 'aeneas 2' in res or 'charon 1' in res or 'sorry' in res: return 'c rejected by the translator'
    if 'Unknown identifier' in res: return 'c rejected by the translator (function not emitted)'
    if 'object file' in res or 'errors (' in res and ' 0 errors' not in res: return 'c rejected at elaboration (zero-edit compile fails)'
    if 'noncomputable' in res or 'axiom' in res: return 'n not evaluable (depends on a bodiless external)'
    return 'other: ' + res[:60]


def results(form, crate_fns, mapform=None):
    """whole emission if it is clean, else the per-function emissions; returns (case -> result, case -> source)"""
    w = emission(form, 'whole') if (O / form / 'whole').exists() else None
    res, src = {}, {}
    if w and w['ok']:
        for c, v in lean(form, 'whole', form).items(): res[c] = v; src[c] = 'whole'
    for fn in crate_fns:
        if (O / form / ('fn-' + fn)).exists():
            for c, v in lean(form, 'fn-' + fn, (mapform or form) + '__' + fn).items():
                if c not in res: res[c] = v; src[c] = 'fn-' + fn
    return res, src, w


fn_of = lambda crate: sorted({c[2] for c in cases if c[1] == crate})
pc, pcs, pcw = results('pos-crate', fn_of('y2_pos'))
pd, pds, pdw = results('pos-dep', fn_of('y2_pos'))
ng, ngs, _ = results('neg', fn_of('y2_neg'))
nf, nfs, _ = results('negfix', fn_of('y2_neg'), 'neg')
ex, exs, _ = results('explore', fn_of('y2_explore'))
hdr = ['case', 'kind', 'outcome', 'function', 'library definitions exercised', 'Rust result', 'Lean result, crate form',
       'Lean result, dependency form (or: neg fixture build)', 'emission', 'equal?']
rows, fails, negbad = [hdr], 0, 0
for c in cases:
    cid, crate, fn, args, defs, kind = c[:6]
    r = R.get(cid, 'NO RUST RESULT')
    if kind == 'pos':
        a, b = pc.get(cid, 'NO LEAN RESULT'), pd.get(cid, 'NO LEAN RESULT')
        eq = a == r and b == r
        fails += not eq
        oc = classify(a, r) if classify(a, r) == classify(b, r) else '%s (crate form) / %s (dependency form)' % (classify(a, r), classify(b, r))
        rows.append([cid, kind, oc, crate + '::' + fn, defs, r, a, b, '%s / %s' % (pcs.get(cid, '-'), pds.get(cid, '-')), 'yes' if eq else 'NO'])
    elif kind.startswith('neg'):
        a, f = ng.get(cid, 'NO LEAN RESULT'), nf.get(cid, '-')
        use = f if f != '-' else a
        eq = use == r
        if kind == 'neg' and eq: negbad += 1
        note = {'neg': ' (negative: the check must fire, expected NO)', 'negctl': ' (same shape without the write: reported)',
                'negsame': ' (input equal to the written value: reported)'}[kind]
        rows.append([cid, kind, classify(a, r) + ('; with the fixture: ' + classify(f, r) if f != '-' else ''), crate + '::' + fn, defs, r, a, f, '%s%s' % (ngs.get(cid, '-'), ' + fixture' if f != '-' else ''), ('yes' if eq else 'NO') + note])
    else:
        a = ex.get(cid, 'NO LEAN RESULT')
        rows.append([cid, kind, classify(a, r), crate + '::' + fn, defs, r, a, '-', exs.get(cid, '-'), ('yes' if a == r else 'NO') + ' (exploratory, not a pass condition)'])
(O / 'table.tsv').write_text('\n'.join('\t'.join(x) for x in rows) + '\n')
em = ['form\temission\tresult']
for form in ('pos-crate', 'pos-dep', 'neg', 'negfix', 'explore'):
    for d in sorted((O / form).glob('*')) if (O / form).exists() else []:
        if d.is_dir(): e = emission(form, d.name); em.append('%s\t%s\t%s' % (form, d.name, e['text']))
(O / 'emissions.tsv').write_text('\n'.join(em) + '\n')
gates = []
for form, w in (('pos-crate', pcw), ('pos-dep', pdw)):
    gates.append(('whole-crate emission %s: %s' % (form, w['text'] if w else 'missing'), bool(w and w['ok'])))
npos = sum(1 for c in cases if c[5] == 'pos')
gates.append(('positive cases equal to Rust in both forms: %d of %d' % (npos - fails, npos), fails == 0))
nneg = sum(1 for c in cases if c[5] == 'neg')
gates.append(('negative control: neg cases whose Lean result differs from Rust: %d of %d' % (nneg - negbad, nneg), negbad == 0 and nneg > 0))
cov = (O / 'coverage.tsv').read_text() if (O / 'coverage.tsv').exists() else ''
# the lead's question: every mutable-borrow library definition the on-chain emissions reach is (a) kept
outc = {}
for x in rows[1:]:
    outc.setdefault(x[0].split('-')[0], set()).add(x[2])
onc, onbad, onother = set(), [], []
for l in cov.splitlines()[1:]:
    p = l.split('\t')
    if len(p) < 6 or p[0] not in ('verifier', 'pool', 'verifier-head', 'pool-head'): continue
    if p[5].startswith('covered: '):
        for k in p[5][len('covered: '):].split(', '):
            onc.add((p[1], k))
            if outc.get(k) != {'a kept'}: onbad.append('%s via %s: %s' % (p[1], k, outc.get(k)))
    else:
        onother.append('%s (%s)' % (p[1], p[5].split(':')[0]))
gates.append(('on-chain emissions: every reached mutable-borrow library definition with a case is (a) kept: %d definition-case pairs, %d not kept%s; rows without a case: %s' % (
    len(onc), len(onbad), (' ' + '; '.join(onbad)) if onbad else '', ', '.join(sorted(set(onother))) or 'none'), not onbad and bool(onc)))
cf = sum(1 for l in cov.splitlines() if '\tFAIL' in l)
gates.append(('coverage of the inventory (coverage.tsv): %s' % ('%d failing rows' % cf if cov else 'missing'), bool(cov) and cf == 0))
for t, ok in gates:
    print('%s: %s' % (t, 'pass' if ok else 'FAIL'))
allok = all(ok for _, ok in gates)
print('gate (x) library writes [%s]: %s' % (O.name, 'pass' if allok else 'FAIL'))
sys.exit(0 if allok else 1)
