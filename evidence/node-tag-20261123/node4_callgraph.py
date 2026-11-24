#!/usr/bin/env python3
"""Conservative lexical references between emitted Lean defs; run with Funs.lean."""
import collections, hashlib, json, pathlib, re, sys
p = pathlib.Path(sys.argv[1]); original = p.read_text()
# Strip Lean comments (including nested block comments) and string literals, retaining newlines.
def strip(s):
    out = []; i = 0; depth = 0; string = False
    while i < len(s):
        if depth:
            if s.startswith('/-', i): depth += 1; out.extend('  '); i += 2
            elif s.startswith('-/', i): depth -= 1; out.extend('  '); i += 2
            else: out.append('\n' if s[i] == '\n' else ' '); i += 1
        elif string:
            if s[i] == '\u005c': out.extend('  '); i += 2
            elif s[i] == '"': string = False; out.append(' '); i += 1
            else: out.append('\n' if s[i] == '\n' else ' '); i += 1
        elif s.startswith('/-', i): depth = 1; out.extend('  '); i += 2
        elif s.startswith('--', i):
            j = s.find('\n', i); j = len(s) if j < 0 else j
            out.extend(' ' * (j-i)); i = j
        elif s[i] == '"': string = True; out.append(' '); i += 1
        else: out.append(s[i]); i += 1
    assert not depth and not string
    return ''.join(out)
s = strip(original)
pat = re.compile(r'(?m)^(?:@\[[^\n]*\]\s*)?(?:(?:noncomputable|private|protected|partial)\s+)*def\s+([\w.\']+)')
matches = list(pat.finditer(s)); defs = {}
for i, m in enumerate(matches):
    name = m.group(1); assert name not in defs, name
    defs[name] = s[m.end():matches[i+1].start() if i+1 < len(matches) else len(s)]
token = re.compile(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*")
graph = {}
for name, body in defs.items():
    refs = set()
    for t in token.findall(body):
        # Include a declaration used as a projection prefix as well as exact matches.
        while t:
            if t in defs: refs.add(t)
            t = t.rpartition('.')[0]
    graph[name] = sorted(refs - {name})
roots = ['verifier.candidate.one_tx.verify_unobserved', 'verifier.candidate.one_tx.verify_hooked', 'publication_binding.prove_payment_for_publication_os']
assert all(r in defs for r in roots)
parent = {r: None for r in roots}; todo = collections.deque(roots)
while todo:
    u = todo.popleft()
    for v in graph[u]:
        if v not in parent: parent[v] = u; todo.append(v)
def path(n):
    result = []
    while n is not None: result.append(n); n = parent[n]
    return result[::-1]
needle = 'multiproof.BINARY_NODE_TAG'
print(json.dumps({'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(), 'definitions':len(defs), 'roots':roots, 'reachable_count':len(parent), 'reachable':sorted(parent), 'all_tag_references':sorted(n for n,b in defs.items() if needle in b), 'tag_reference_paths':{n:path(n) for n in defs if needle in defs[n] and n in parent}, 'merkle_node4_names':sorted(n for n in defs if re.search(r'node_hash4|DOM_NODE4|radix4',n,re.I)), 'literal_18_definitions':sorted(n for n,b in defs.items() if re.search(r'(?<!\d)18#u8\b',b))}, indent=2))
