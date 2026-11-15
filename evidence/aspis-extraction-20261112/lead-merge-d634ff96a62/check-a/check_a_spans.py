#!/usr/bin/env python3
# Status: target not yet established. Lead (zk-73), 15 November 2026. Check (a), relaxed form, for a candidate
# that must not change any emitted item: for every declaration of the given Charon LLBC files (functions, types,
# globals, trait declarations and impls) whose span lies in a workspace file, the candidate tree must have the
# same text on the same lines (whole lines beg..end) of the same file. A tool record; nothing here is a proof.
# Usage: check_a_spans.py <tree A = emitted source> <tree B = candidate> <out.tsv> <llbc>...
# Plants run first on copies held in memory: a changed character inside one span, and a line inserted above
# one span; both must be reported, or the script exits 3. Exit 0 = no difference, 1 = differences, 2 = usage.
import json, sys, os, hashlib

def spans_of(llbc):
    d = json.load(open(llbc)); t = d['translated']
    files = {}
    for f in t['files']:
        if not f: continue
        n = f['name']; n = n.get('Local') if isinstance(n, dict) else None
        if n and not n.startswith('/'): files[f['id']] = (n, f.get('contents'))
    out = []
    for kind in ('fun_decls', 'type_decls', 'global_decls', 'trait_decls', 'trait_impls'):
        for x in t.get(kind) or []:
            if not x: continue
            sp = x['item_meta']['span']
            data = None
            if isinstance(sp, dict):
                for k in ('Untagged', 'Tagged'):
                    if k in sp: data = sp[k].get('data') if isinstance(sp[k], dict) else None
                if data is None and 'data' in sp: data = sp['data']
                if data is None and 'span' in sp: data = sp['span']
            if data is None or data.get('file_id') not in files: continue
            name = json.dumps(x['item_meta']['name'], sort_keys=True)[:200]
            out.append((kind, files[data['file_id']][0], data['beg']['line'], data['end']['line'], name))
    return out, files

def lines(root, rel, cache):
    if (root, rel) not in cache:
        p = os.path.join(root, rel)
        cache[(root, rel)] = open(p, encoding='utf-8', errors='surrogateescape').read().split('\n') if os.path.exists(p) else None
    return cache[(root, rel)]

def compare(spans, A, B, cache):
    bad = []
    for kind, rel, b, e, name in spans:
        la, lb = lines(A, rel, cache), lines(B, rel, cache)
        if la is None: bad.append((kind, rel, b, e, name, 'missing in emitted tree')); continue
        if lb is None: bad.append((kind, rel, b, e, name, 'missing in candidate')); continue
        if la[b-1:e] != lb[b-1:e]: bad.append((kind, rel, b, e, name, 'text or line differs'))
    return bad

def main():
    if len(sys.argv) < 5: print(__doc__ or 'usage'); sys.exit(2)
    A, B, OUT, LL = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]
    spans = []; emitted_files = {}
    for ll in LL:
        s, f = spans_of(ll); spans += s
        for fid, (n, c) in f.items(): emitted_files[n] = c
    # tree A must be the emitted source: the LLBC's embedded file contents equal tree A's files
    cache = {}
    mism = [n for n, c in emitted_files.items() if c is not None and lines(A, n, cache) != c.split('\n')]
    if mism: print('emitted tree differs from the LLBC file contents:', mism[:5]); sys.exit(2)
    # plants (in memory): change one character in a span; insert a line above a span
    k = next(i for i, s in enumerate(spans) if s[0] == 'fun_decls' and s[3] > s[2])
    _, rel, b, e, _ = spans[k]
    for label, mut in (('changed character', lambda L: L[:b-1] + [L[b-1] + ' '] + L[b:]),
                       ('inserted line above', lambda L: L[:b-1] + [''] + L[b-1:])):
        pc = dict(cache); pc[('PLANT', rel)] = mut(list(lines(B, rel, cache) or lines(A, rel, cache)))
        for (r, f), v in list(cache.items()):
            if r == B and f != rel: pc[('PLANT', f)] = v
        for _, f, _, _, _ in spans:
            if ('PLANT', f) not in pc: pc[('PLANT', f)] = lines(B, f, cache)
        got = compare([spans[k]], A, 'PLANT', pc)
        if not got: print('PLANT ESCAPED:', label); sys.exit(3)
        print('plant %s at %s:%d: reported' % (label, rel, b))
    bad = compare(spans, A, B, cache)
    files = sorted({s[1] for s in spans})
    with open(OUT, 'w') as o:
        o.write('status\tkind\tfile\tbeg\tend\tname\tresult\n')
        for kind, rel, b, e, name in spans:
            r = next((x[5] for x in bad if x[:4] == (kind, rel, b, e)), 'same')
            o.write('Status: target not yet established\t%s\t%s\t%d\t%d\t%s\t%s\n' % (kind, rel, b, e, name, r))
    print('spans %d (in %d workspace files) from %s; differences %d' % (len(spans), len(files), ' '.join(LL), len(bad)))
    for x in bad[:40]: print('  DIFF', x[0], '%s:%d-%d' % (x[1], x[2], x[3]), x[5], x[4][:100])
    sys.exit(1 if bad else 0)

main()
