#!/usr/bin/env python3
"""F2 (tool record, not a proof): compare the Lean run of one fixture (F2Main output) with the Rust run of the
same fixture (f2_pool_replay / f2_v2_replay output): the result (Ok or the exact error), every account's
post-state (lamports, owner, executable flag, complete data), the return data, and the cross-program calls
the Pool made (program, account keys in order, data bytes), in order.
usage: f2_compare.py <name> <lean output> <rust output>   exit 0 = identical, 1 = a difference"""
import sys
name, lean_p, rust_p = sys.argv[1:4]
def parse(p, lean):
    res, rd, accts, cpis = None, None, {}, []
    for l in open(p, encoding='utf-8'):
        l = l.rstrip('\n')
        if l.startswith('result '): res = l[7:]
        elif l.startswith('return_data'):
            f = l.split(' '); rd = (f[1] if len(f) > 1 else '', f[2] if len(f) > 2 else '')
        elif l.startswith('account '):
            f = l.split(' '); accts[f[1]] = tuple(f[2:6])
        elif lean and l.startswith('event cpi program '):
            f = l.split(' ')
            # event cpi program P data D accounts k:sw ... signer_seed_sets n
            i = f.index('accounts'); j = f.index('signer_seed_sets')
            cpis.append((f[3], f[5], tuple(x.split(':')[0] for x in f[i + 1:j])))
        elif not lean and l.startswith('cpi program '):
            f = l.split(' ')
            i = f.index('accounts')
            cpis.append((f[2], f[4], tuple(f[i + 1:])))
    return res, rd, accts, cpis
L = parse(lean_p, True); R = parse(rust_p, False)
diffs = []
if L[0] != R[0]: diffs.append(f'result: Lean {L[0]!r} Rust {R[0]!r}')
for k in sorted(set(L[2]) | set(R[2])):
    a, b = L[2].get(k), R[2].get(k)
    if a != b:
        what = 'missing' if a is None or b is None else ', '.join(n for n, x, y in zip(('lamports', 'owner', 'executable', 'data'), a, b) if x != y)
        diffs.append(f'account {k}: {what}' + (f' (Lean lamports {a[0]}, Rust lamports {b[0]})' if a and b and a[0] != b[0] else ''))
lrd, rrd = L[1] or ('', ''), R[1] or ('', '')
if lrd[1] != rrd[1] or (lrd[1] and lrd[0] != rrd[0]): diffs.append(f'return data: Lean {lrd} Rust {rrd}')
if L[3] != R[3]:
    diffs.append(f'cross-program calls: Lean {len(L[3])}, Rust {len(R[3])}')
    for i in range(max(len(L[3]), len(R[3]))):
        a = L[3][i] if i < len(L[3]) else None; b = R[3][i] if i < len(R[3]) else None
        if a != b: diffs.append(f'  call {i}: first difference; Lean {"none" if a is None else a[0][:16] + " data " + a[1][:24]} Rust {"none" if b is None else b[0][:16] + " data " + b[1][:24]}'); break
print(f'{name}: result Lean {L[0]} / Rust {R[0]}; accounts {len(L[2])}/{len(R[2])}; calls {len(L[3])}/{len(R[3])}; '
      + ('IDENTICAL' if not diffs else f'DIFFERENT ({len(diffs)})'))
for d in diffs: print('  ' + d)
sys.exit(1 if diffs else 0)
