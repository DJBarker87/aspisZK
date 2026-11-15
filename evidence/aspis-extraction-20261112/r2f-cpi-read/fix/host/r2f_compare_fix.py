#!/usr/bin/env python3
"""Lane R2F, fix of round 2f (tool record, not a proof): compare f2_pool_replay outcome files of several Pool ELFs on
the same specs. For every case and label: the result line and the compute units; for every label after the first, whether
its outcome is byte-identical to the first label's apart from the first line (ELF hash, spec, compute, fee) and the
runtime's `Program <id> consumed N of M compute units` log lines (identical: yes / NO). For labels ending in `-heap`
(the heap measurement builds): the bytes the Pool's allocator had handed out when the instruction returned (the
`sol_log_64(0x48454150, bytes, 0, 0, 0)` line), or `none` when no such line was logged (the program aborted).
Writes compare.tsv and heap.tsv in <dir>; exit 0. usage: r2f_compare_fix.py <dir> <label>=<pool.so>..."""
import os, re, sys
D = sys.argv[1]
labels = [a.split('=', 1)[0] for a in sys.argv[2:]]
cases = sorted(f[:-len('.spec.json')] for f in os.listdir(os.path.join(D, 'specs')) if f.endswith('.spec.json'))
CONSUMED = re.compile(r'^# log Program [1-9A-HJ-NP-Za-km-z]+ consumed [0-9]+ of [0-9]+ compute units$')
HEAP = re.compile(r'Program log: 0x48454150, 0x([0-9a-f]+), 0x0, 0x0, 0x0')
def read(label, case):
    p = os.path.join(D, label, case + '.rust')
    if not os.path.exists(p):
        return None
    return open(p).read().split('\n')
plain = [l for l in labels if not l.endswith('-heap')]
heap = [l for l in labels if l.endswith('-heap')]
with open(os.path.join(D, 'compare.tsv'), 'w') as f:
    f.write('case\t' + '\t'.join('%s_result\t%s_compute' % (l, l) for l in plain) + '\t' +
            '\t'.join('%s_identical_to_%s' % (l, plain[0]) for l in plain[1:]) + '\n')
    for c in cases:
        row, ref = [c], None
        same = []
        for l in plain:
            o = read(l, c)
            if o is None:
                row += ['missing', '-']
                same.append('missing')
                continue
            m = re.search(r'compute (\d+)', o[0])
            row += [o[1][len('result '):] if o[1].startswith('result ') else o[1], m.group(1) if m else '-']
            body = [x for x in o[1:] if not CONSUMED.match(x)]
            if ref is None:
                ref = body
            else:
                same.append('yes' if body == ref else 'NO')
        f.write('\t'.join(row + same) + '\n')
with open(os.path.join(D, 'heap.tsv'), 'w') as f:
    f.write('case\t' + '\t'.join('%s_bytes\t%s_result' % (l, l) for l in heap) + '\n')
    for c in cases:
        row = [c]
        for l in heap:
            o = read(l, c)
            if o is None:
                row += ['missing', '-']
                continue
            vals = [int(m.group(1), 16) for x in o for m in [HEAP.search(x)] if m]
            row += [str(vals[-1]) if vals else 'none', o[1][len('result '):] if o[1].startswith('result ') else o[1]]
        f.write('\t'.join(row) + '\n')
print(open(os.path.join(D, 'compare.tsv')).read())
print(open(os.path.join(D, 'heap.tsv')).read())
