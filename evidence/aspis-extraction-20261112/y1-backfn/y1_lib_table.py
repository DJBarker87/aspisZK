#!/usr/bin/env python3
"""Y1: from the library dump (y1_meta.lean T lines) list (1) every library function whose result carries a backward
function (a give-back for a mutable borrow), and (2) every iterator `next` / `next_back` model and trait field whose
result has no backward function, i.e. that cannot give back a write made through a `&mut` item. Uses the type
parser of fv_emit_gate_backfn.py. A tool record; nothing here is a proof.
usage: y1_lib_table.py <libtypes.tsv>"""
import importlib.util, sys
from pathlib import Path

spec = importlib.util.spec_from_file_location('gate', Path(__file__).resolve().parent / 'fv_emit_gate_backfn.py')
g = importlib.util.module_from_spec(spec)
spec.loader.exec_module(g)

back, noback = [], []
for l in open(sys.argv[1], encoding='utf-8'):
    if not l.startswith('T\t'):
        continue
    _, name, kind, ty = l.rstrip('\n').split('\t', 3)
    try:
        t = g.parse_type_text(ty)
    except (SyntaxError, IndexError):
        continue
    sig = g.Sig(name, t, kind in ('axiom', 'opaque'), kind)
    inner, isres = g.strip_result(sig.result)
    comps = g.prod_leaves(inner) if inner is not None else []
    short = g.norm_name(name)
    if any(g.is_back(c) for c in comps):
        back.append((short, kind, ' | '.join(g.tstr(c) for c in comps if g.is_back(c))))
    elif (short.endswith('.next') or short.endswith('.next_back')) and isres and 'iter' in short.lower():
        noback.append((short, kind, g.tstr(inner)))
print('# (1) library functions whose result carries a backward function: %d' % len(back))
for r in sorted(back):
    print('BACK\t%s\t%s\t%s' % r)
print('# (2) iterator next / next_back models and trait fields with no backward function in the result: %d' % len(noback))
for r in sorted(noback):
    print('NOBACK\t%s\t%s\t%s' % r)
