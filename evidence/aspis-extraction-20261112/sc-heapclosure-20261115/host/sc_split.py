#!/usr/bin/env python3
"""lane sc-heapclosure: split compare.tsv (sc_compare.py) into the per-case-group TSVs of the record.
groups: b (the recorded Aspis one-transaction settlements and recorded rejections), c (oversized registry slot, wrong owner;
sc-c-*, and R2F's r2f-fix-*registry/entry), d (payer data over 32 KiB at creation boundaries: sc-d-*, r2f-fix-*payer-data*),
e (registry states: sc-e-*), r (the remaining recorded/constructed initialize, deposit, checkpoint cases of F2 and R2F).
usage: sc_split.py <compare.tsv> <out dir>"""
import os, sys
src, out = sys.argv[1:3]
rows = open(src).read().rstrip('\n').split('\n')
hdr, body = rows[0], rows[1:]
def group(c):
    if c.startswith('sc-c-') or (c.startswith('r2f-fix-') and ('registry' in c or 'entry' in c)): return 'c'
    if c.startswith('sc-d-') or (c.startswith('r2f-fix-') and 'payer-data' in c): return 'd'
    if c.startswith('sc-e-'): return 'e'
    if c in ('transfer-settle', 'withdrawal-settle', 'transfer-replay', 'withdrawal-replay', 'transfer-cert-settle', 'transfer-node-settle', 'withdrawal-cert-settle', 'withdrawal-node-settle'): return 'b'
    return 'r'
names = {'b': 'b-aspis-settlements', 'c': 'c-oversized-registry-slot', 'd': 'd-payer-data-creation', 'e': 'e-registry-states', 'r': 'r-recorded-initialize-deposit-checkpoint'}
os.makedirs(out, exist_ok=True)
for g, n in names.items():
    sel = [r for r in body if group(r.split('\t')[0]) == g]
    open(os.path.join(out, 'cases-%s.tsv' % n), 'w').write('\n'.join([hdr] + sel) + '\n')
    print(n, len(sel))
