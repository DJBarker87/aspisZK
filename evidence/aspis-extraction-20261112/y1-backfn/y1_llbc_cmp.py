#!/usr/bin/env python3
"""Y1: compare two LLBC files with the embedded source text removed. Charon's LLBC carries, in translated.files, the
full text of every source file it read (`contents`); a source change that changes no item (a comment, a cfg(test)
module) changes that text and so the file's hash. This prints the sha256 of each LLBC as is, the sha256 of its
canonical JSON without the `contents` fields, whether those agree, and which files' contents differ.
usage: y1_llbc_cmp.py <a.llbc> <b.llbc>"""
import hashlib, json, sys


def load(p):
    raw = open(p, 'rb').read()
    d = json.loads(raw)
    files = d.get('translated', d).get('files', [])
    cont = {}
    for f in files:
        if isinstance(f, dict) and 'contents' in f:
            n = json.dumps(f.get('name'), sort_keys=True)
            cont[n] = hashlib.sha256((f.get('contents') or '').encode()).hexdigest()
            f['contents'] = None
    return hashlib.sha256(raw).hexdigest(), hashlib.sha256(json.dumps(d, sort_keys=True).encode()).hexdigest(), cont


a, b = load(sys.argv[1]), load(sys.argv[2])
print('as is:            %s %s %s' % (a[0], b[0], 'equal' if a[0] == b[0] else 'differ'))
print('without contents: %s %s %s' % (a[1], b[1], 'EQUAL' if a[1] == b[1] else 'DIFFER'))
for n in sorted(set(a[2]) | set(b[2])):
    if a[2].get(n) != b[2].get(n):
        print('file text differs: %s' % n)
