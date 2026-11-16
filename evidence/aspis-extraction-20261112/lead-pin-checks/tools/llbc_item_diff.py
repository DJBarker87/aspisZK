#!/usr/bin/env python3
# Status: target not yet established. Lead (zk-73), 16 November 2026. Lists which items of two Charon LLBC files
# differ: per-index declarations of each kind (by JSON text), and embedded file contents by file name. A tool
# record; nothing here is a proof. Usage: llbc_item_diff.py <a.llbc> <b.llbc>
import json, sys
A = json.load(open(sys.argv[1]))['translated']; B = json.load(open(sys.argv[2]))['translated']
print('top-level keys equal:', sorted(A) == sorted(B))
for k in sorted(A):
    a, b = A[k], B.get(k)
    if k == 'files':
        fa = {json.dumps(f['name'], sort_keys=True): f.get('contents') for f in a if f}
        fb = {json.dumps(f['name'], sort_keys=True): f.get('contents') for f in b if f}
        d = [n for n in sorted(set(fa) | set(fb)) if fa.get(n) != fb.get(n)]
        print('files: %d vs %d; contents differ in %d: %s' % (len(fa), len(fb), len(d), d[:10]))
        for n in d:
            la, lb = (fa.get(n) or '').split('\n'), (fb.get(n) or '').split('\n')
            print('   ', n, 'lines', len(la), len(lb), 'differing line numbers', [i+1 for i in range(max(len(la), len(lb))) if (la[i] if i < len(la) else None) != (lb[i] if i < len(lb) else None)][:20])
        continue
    if isinstance(a, list) and isinstance(b, list):
        d = [i for i in range(max(len(a), len(b))) if (json.dumps(a[i], sort_keys=True) if i < len(a) else None) != (json.dumps(b[i], sort_keys=True) if i < len(b) else None)]
        names = []
        for i in d[:20]:
            x = a[i] if i < len(a) else b[i]
            names.append((i, json.dumps(x.get('item_meta', {}).get('name'))[:160] if isinstance(x, dict) else str(x)[:80]))
        print('%s: %d vs %d; differ %d' % (k, len(a), len(b), len(d)))
        for i, n in names: print('   ', i, n)
    else:
        print('%s: %s' % (k, 'equal' if json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True) else 'DIFFERS'))
