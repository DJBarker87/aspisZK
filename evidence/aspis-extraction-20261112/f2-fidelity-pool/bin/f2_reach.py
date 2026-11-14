#!/usr/bin/env python3
"""F2 (tool record, not a proof): which external declarations each Pool handler reaches in the emitted Lean.
Text-level call graph over Funs.lean (every top-level `def`/`impl_def`/`theorem` block; a reference is any
occurrence of a declared name as a whole identifier) plus the names declared in the two external templates.
usage: f2_reach.py <raw dir with Funs.lean, FunsExternal_Template.lean, TypesExternal_Template.lean> <root>[+<root>...][,...]
(a root group a+b is the union of the two closures: a handler generic in its runtime plus the runtime instance the dispatcher passes)
Prints, per root: number of reached definitions and the reached externals (functions and types)."""
import re, sys, os
D = sys.argv[1]
roots = sys.argv[2].split(',')
ident = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*")
def blocks(path, ns):
    """yield (full name, body text) for every top-level declaration"""
    lines = open(path, encoding='utf-8').read().split('\n')
    decl = re.compile(r'^(?:private\s+|noncomputable\s+)*(def|impl_def|theorem|abbrev|axiom|structure|inductive|instance|opaque)\b\s*(\S*)')
    cur, body, curns = None, [], ''
    out = []
    i = 0
    nsstack = []
    while i < len(lines):
        l = lines[i]
        m = re.match(r'^namespace\s+(\S+)', l)
        if m:
            nsstack.append(m.group(1)); i += 1; continue
        if re.match(r'^end\s+\S+', l) and nsstack:
            nsstack.pop(); i += 1; continue
        m = decl.match(l)
        if m:
            if cur: out.append((cur, '\n'.join(body)))
            name = m.group(2)
            if not name:  # name on the next line
                i += 1; name = lines[i].strip().split()[0]
            prefix = '.'.join(nsstack)
            cur = (prefix + '.' + name) if prefix else name
            body = [l]
        elif cur is not None:
            if l.startswith('/--') or l.startswith('@['):
                out.append((cur, '\n'.join(body))); cur, body = None, []
            else:
                body.append(l)
        i += 1
    if cur: out.append((cur, '\n'.join(body)))
    return out
funs = blocks(os.path.join(D, 'Funs.lean'), '')
types = blocks(os.path.join(D, 'Types.lean'), '')
ext_f = blocks(os.path.join(D, 'FunsExternal_Template.lean'), '')
ext_t = blocks(os.path.join(D, 'TypesExternal_Template.lean'), '')
ext = {n for n, _ in ext_f} | {n for n, _ in ext_t}
defs = {}
for n, b in funs + types:
    defs[n] = b
# resolve a referenced identifier to a declared name: exact, or with the AspisX2 prefix
known = set(defs) | ext
def resolve(tok):
    for cand in (tok, 'AspisX2.' + tok):
        if cand in known: return cand
    # a projection like `x.y.field`: try shorter prefixes
    parts = tok.split('.')
    for k in range(len(parts) - 1, 0, -1):
        t = '.'.join(parts[:k])
        for cand in (t, 'AspisX2.' + t):
            if cand in known: return cand
    return None
edges = {}
for n, b in defs.items():
    refs = set()
    for tok in ident.findall(b.split('\n', 1)[1] if '\n' in b else ''):
        r = resolve(tok)
        if r and r != n: refs.add(r)
    # signature line too (types)
    for tok in ident.findall(b.split('\n', 1)[0]):
        r = resolve(tok)
        if r and r != n: refs.add(r)
    edges[n] = refs
for e, b in ext_f:
    refs = set()
    for tok in ident.findall(b):
        r = resolve(tok)
        if r and r != e and r in ext: refs.add(r)
    edges[e] = refs
for r in roots:
    parts = [resolve(x) for x in r.split('+')]
    assert all(parts), r
    full = ' + '.join(parts)
    seen, stack = set(), list(parts)
    while stack:
        x = stack.pop()
        if x in seen: continue
        seen.add(x)
        stack.extend(edges.get(x, ()))
    reached_ext = sorted(seen & ext)
    print(f'## {full}: reached declarations {len(seen)}, externals {len(reached_ext)}')
    for x in reached_ext: print(f'  {x}')
print(f'## externals declared in the two templates: {len(ext)}')
