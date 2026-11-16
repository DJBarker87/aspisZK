#!/usr/bin/env python3
# Status: target not yet established. Lead (zk-73), 15 November 2026. Check (a), relaxed form, for a candidate
# that must not change any emitted item: for every declaration of the given Charon LLBC files (functions, types,
# globals, trait declarations and impls) whose span lies in a workspace file, the candidate tree must have the
# same text on the same lines (whole lines beg..end) of the same file. A tool record; nothing here is a proof.
# Usage: check_a_spans.py [--allow <tsv>] <tree A = emitted source> <tree B = candidate> <out.tsv> <llbc>...
# --allow: listed exceptions, one per line: file<TAB>line<TAB>exact text in A<TAB>exact text in B (no tabs in the
# texts). A span whose ONLY differing lines are listed exceptions (same line count, exact texts) is reported as
# 'allowed'; every listed exception must be found exactly, or the script exits 1.
# Plants run first on copies held in memory: a changed character inside one span, and a line inserted above
# one span; both must be reported, or the script exits 3. Exit 0 = no difference, 1 = differences, 2 = usage.
import json, sys, os, hashlib

def _walk_values(o, table):
    # Charon hash-conses repeated payloads: {"Value": [id, payload]} first, then {"Deduplicated": id}. Collect the
    # span-shaped payloads (a dict with data.file_id/beg/end) by id, over the whole file, in order.
    st = [o]
    while st:
        x = st.pop()
        if isinstance(x, dict):
            v = x.get('Value')
            if isinstance(v, list) and len(v) == 2 and isinstance(v[1], dict) and isinstance(v[1].get('data'), dict) \
                    and 'file_id' in v[1]['data'] and 'beg' in v[1]['data']:
                table.setdefault(v[0], v[1]['data'])
            st.extend(x.values())
        elif isinstance(x, list):
            st.extend(x)

def _span_data(sp, table):
    if not isinstance(sp, dict): return None
    if 'Untagged' in sp and isinstance(sp['Untagged'], dict): return sp['Untagged'].get('data')
    if 'Value' in sp and isinstance(sp['Value'], list): return sp['Value'][1].get('data')
    if 'Deduplicated' in sp: return table.get(sp['Deduplicated'])
    if 'data' in sp: return sp['data']
    return None

def _brace_end(L, b):
    # from header line b (1-based): if braces open there, the line where they balance; else b
    depth = 0; opened = False
    for n in range(b, len(L) + 1):
        t = L[n-1].split('//')[0]
        q = ''; out = []
        for ch in t:
            if q:
                if ch == q: q = ''
                continue
            if ch == '"': q = ch; continue
            out.append(ch)
        t = ''.join(out)
        depth += t.count('{') - t.count('}'); opened = opened or '{' in t
        if n == b and not opened: return b
        if opened and depth <= 0: return n
        if n == b and t.rstrip().endswith(';'): return b
    return b

def _attr_start(L, b):
    n = b
    while 1 < n <= len(L) + 1:
        t = L[n-2].strip()
        if t.startswith('#[') or t.startswith('///') or t.startswith('#![') or (t.endswith(')]') and t.startswith('feature')):
            n -= 1
        else:
            break
    return n

def spans_of(llbc, A):
    d = json.load(open(llbc)); t = d['translated']
    table = {}; _walk_values(t, table)
    files = {}
    for f in t['files']:
        if not f: continue
        n = f['name']; n = n.get('Local') if isinstance(n, dict) else None
        if n and not n.startswith('/'): files[f['id']] = (n, f.get('contents'))
    out = []
    for kind in ('fun_decls', 'type_decls', 'global_decls', 'trait_decls', 'trait_impls'):
        for x in t.get(kind) or []:
            if not x: continue
            data = _span_data(x['item_meta']['span'], table)
            if data is None or data.get('file_id') not in files: continue
            rel = files[data['file_id']][0]; b, e = data['beg']['line'], data['end']['line']
            body = x.get('body') if kind == 'fun_decls' else None
            if isinstance(body, dict):
                for v in body.values():
                    bd = _span_data(v.get('span'), table) if isinstance(v, dict) else None
                    if bd and bd.get('file_id') == data['file_id']:
                        b, e = min(b, bd['beg']['line']), max(e, bd['end']['line'])
            c0 = files[data['file_id']][1]
            if c0 is None and os.path.exists(os.path.join(A, rel)): c0 = open(os.path.join(A, rel), encoding='utf-8', errors='surrogateescape').read()
            L = (c0 or '').split('\n')
            if kind != 'fun_decls' and e == b and b <= len(L): e = _brace_end(L, b)
            b = _attr_start(L, b) if b <= len(L) else b
            name = json.dumps(x['item_meta']['name'], sort_keys=True)[:200]
            out.append((kind, rel, b, e, name))
    return out, files

def lines(root, rel, cache):
    if (root, rel) not in cache:
        p = os.path.join(root, rel)
        cache[(root, rel)] = open(p, encoding='utf-8', errors='surrogateescape').read().split('\n') if os.path.exists(p) else None
    return cache[(root, rel)]

ALLOW = {}
def compare(spans, A, B, cache, allowed=None):
    bad = []
    for kind, rel, b, e, name in spans:
        la, lb = lines(A, rel, cache), lines(B, rel, cache)
        if la is None: bad.append((kind, rel, b, e, name, 'missing in emitted tree')); continue
        if lb is None: bad.append((kind, rel, b, e, name, 'missing in candidate')); continue
        if la[b-1:e] != lb[b-1:e]:
            diff = [n for n in range(b, e+1) if (la[n-1] if n-1 < len(la) else None) != (lb[n-1] if n-1 < len(lb) else None)]
            # same span lines in both trees, every differing line listed with its exact texts (a shift inside the
            # span makes the following lines differ, so it fails here)
            if e <= len(la) and e <= len(lb) and diff and all(ALLOW.get((rel, n)) == (la[n-1], lb[n-1]) for n in diff):
                if allowed is not None: allowed.append((kind, rel, b, e, name, diff))
            else:
                bad.append((kind, rel, b, e, name, 'text or line differs'))
    return bad

def main():
    if len(sys.argv) < 5: print(__doc__ or 'usage'); sys.exit(2)
    args = sys.argv[1:]
    if args[:1] == ['--allow']:
        for l in open(args[1]).read().split('\n'):
            if not l.strip() or l.startswith('#'): continue
            f, n, a, b = l.split('\t'); ALLOW[(f, int(n))] = (a, b)
        args = args[2:]
    A, B, OUT, LL = args[0], args[1], args[2], args[3:]
    spans = []; emitted_files = {}
    for ll in LL:
        s, f = spans_of(ll, A); spans += s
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
    for (rel2, n2), (ta, tb) in list(ALLOW.items()):
        k2 = next((i for i, sp in enumerate(spans) if sp[1] == rel2 and sp[2] <= n2 <= sp[3]), None)
        if k2 is None: print('listed exception not inside any emitted span:', rel2, n2); sys.exit(1)
        L = list(lines(A, rel2, cache)); L[n2-1] = tb + ' // planted'
        pc = {('PLANT', rel2): L}
        if not compare([spans[k2]], A, 'PLANT', pc): print('PLANT ESCAPED: wrong replacement of a listed line'); sys.exit(3)
        print('plant wrong replacement of listed line %s:%d: reported' % (rel2, n2))
    allowed = []
    def plant_at(rel3, n3, label):
        L = list(lines(A, rel3, cache)); L[n3-1] = L[n3-1] + ' '
        if not compare([sp for sp in spans if sp[1] == rel3 and sp[2] <= n3 <= sp[3]][:1], A, 'PLANT', {('PLANT', rel3): L}):
            print('PLANT ESCAPED:', label); sys.exit(3)
        print('plant %s at %s:%d: reported' % (label, rel3, n3))
    fl = max((sp for sp in spans if sp[0] == 'fun_decls'), key=lambda sp: sp[3] - sp[2])
    plant_at(fl[1], (fl[2] + fl[3]) // 2, 'changed character mid-body of the longest function (%d lines)' % (fl[3] - fl[2] + 1))
    ty = next((sp for sp in spans if sp[0] == 'type_decls' and sp[3] - sp[2] >= 2), None)
    if ty: plant_at(ty[1], ty[2] + 1, 'changed character inside a multi-line type')
    at = next((sp for sp in spans if sp[0] == 'fun_decls' and (lines(A, sp[1], cache) or [''])[sp[2]-1].strip().startswith('#[')), None)
    if at: plant_at(at[1], at[2], 'changed attribute line above a function')
    bad = compare(spans, A, B, cache, allowed)
    used = {(x[1], n) for x in allowed for n in x[5]}
    for key in ALLOW:
        if key not in used:
            la, lb = lines(A, key[0], cache), lines(B, key[0], cache)
            if not (la and lb and la[key[1]-1] == ALLOW[key][0] and lb[key[1]-1] == ALLOW[key][1]):
                bad.append(('allow', key[0], key[1], key[1], '', 'listed exception not found exactly'))
    files = sorted({s[1] for s in spans})
    with open(OUT, 'w') as o:
        o.write('status\tkind\tfile\tbeg\tend\tname\tresult\n')
        for kind, rel, b, e, name in spans:
            r = next((x[5] for x in bad if x[:4] == (kind, rel, b, e)), None) or next(('allowed: listed exception at line(s) ' + ','.join(map(str, x[5])) for x in allowed if x[:4] == (kind, rel, b, e)), 'same')
            o.write('Status: target not yet established\t%s\t%s\t%d\t%d\t%s\t%s\n' % (kind, rel, b, e, name, r))
    print('spans %d (in %d workspace files; %d lines covered) from %s; differences %d; allowed by listed exception %d (listed %d)' % (len(spans), len(files), sum(sp[3]-sp[2]+1 for sp in spans), ' '.join(LL), len(bad), len(allowed), len(ALLOW)))
    for x in allowed: print('  ALLOWED', x[0], '%s:%d-%d' % (x[1], x[2], x[3]), 'lines', x[5], x[4][:100])
    for x in bad[:40]: print('  DIFF', x[0], '%s:%d-%d' % (x[1], x[2], x[3]), x[5], x[4][:100])
    sys.exit(1 if bad else 0)

main()
