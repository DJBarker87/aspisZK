#!/usr/bin/env python3
"""Y1: compare the text gate (fv_emit_gate_backfn.py) with the elaborated-term companion (y1_meta.lean) on one
compiled emission. Both must name the same dropped backward functions: Lean's unused binders of kind `back`
(a function component whose codomain is not `Result _`, unused anywhere in its scope) against the gate's rule-A
candidates that are bound to `_` or never used (hits and excused together; partial drops and applied results are
outside what the Lean walk reports). Counted per definition. A tool record; nothing here is a proof.
usage: y1_crosscheck.py <meta.tsv> <namespace> <gate out prefix>"""
import sys
from collections import Counter

meta, ns, pre = sys.argv[1], sys.argv[2], sys.argv[3]
lean = Counter()
for l in open(meta, encoding='utf-8'):
    f = l.rstrip('\n').split('\t')
    if f[0] == 'U' and f[4] == 'back':
        d = f[1][len(ns) + 1:] if f[1].startswith(ns + '.') else f[1]
        lean[d] += 1
gate = Counter()
for suf in ('.hits.tsv', '.excused.tsv'):
    for l in list(open(pre + suf, encoding='utf-8'))[1:]:
        f = l.rstrip('\n').split('\t')
        what = f[4]
        if f[0] == 'A' and ('bound to _' in what or 'never used' in what) and 'backward-function application' not in what \
                and not what.startswith('parameter'):
            gate[f[1]] += 1
names = sorted(set(lean) | set(gate))
diff = [(n, lean[n], gate[n]) for n in names if lean[n] != gate[n]]
print('definitions with dropped backward functions: Lean %d (%d binders), gate %d (%d components); differing %d' % (
    len(lean), sum(lean.values()), len(gate), sum(gate.values()), len(diff)))
for n, a, b in diff:
    print('DIFF\t%s\tlean %d\tgate %d' % (n, a, b))
print('crosscheck %s: %s' % (pre, 'agree' if not diff else 'DIFFER'))
