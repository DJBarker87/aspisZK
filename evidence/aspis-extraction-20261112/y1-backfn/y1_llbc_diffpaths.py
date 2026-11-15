#!/usr/bin/env python3
"""Y1: the JSON paths at which two LLBC files differ (first 40, with both values shortened); the embedded file texts
(`contents`) are compared by hash. usage: y1_llbc_diffpaths.py <a.llbc> <b.llbc>"""
import hashlib, json, sys
a, b = json.load(open(sys.argv[1])), json.load(open(sys.argv[2]))
out = []


def walk(x, y, p):
    if len(out) >= 40:
        return
    if type(x) != type(y):
        out.append((p, str(x)[:150], str(y)[:150])); return
    if isinstance(x, dict):
        for k in sorted(set(x) | set(y)):
            if k == 'contents' and isinstance(x.get(k), str) and isinstance(y.get(k), str):
                if x[k] != y[k]:
                    out.append((p + '/contents', hashlib.sha256(x[k].encode()).hexdigest()[:16], hashlib.sha256(y[k].encode()).hexdigest()[:16]))
                continue
            walk(x.get(k), y.get(k), p + '/' + str(k))
    elif isinstance(x, list):
        if len(x) != len(y):
            out.append((p + ' (length)', len(x), len(y)))
        for i, (u, v) in enumerate(zip(x, y)):
            walk(u, v, p + '[%d]' % i)
    elif x != y:
        out.append((p, str(x)[:150], str(y)[:150]))


walk(a, b, '')
for p, u, v in out:
    print('%s\n    A: %s\n    B: %s' % (p, u, v))
print('# differing paths shown: %d (capped at 40)' % len(out))
