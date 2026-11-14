#!/usr/bin/env python3
"""F2 (tool record, not a proof): import closure of a set of root modules, from the `import` lines of the
sources of the translator's Lean library build (W/x3, read only). Prints one module per line with the source
path and the C file Lake produced for it (build/ir/<path>.c), in a dependency order (imports first).
usage: f2_closure.py <root module>[,<root module>...]"""
import os, re, sys
B = os.path.expanduser('~/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean')
TC = os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.36.0-rc2')
pkgs = [B] + [os.path.join(B, '.lake/packages', p) for p in sorted(os.listdir(os.path.join(B, '.lake/packages')))]
def locate(mod):
    rel = mod.replace('.', '/') + '.lean'
    for p in pkgs:
        f = os.path.join(p, rel)
        if os.path.isfile(f):
            return p, f
    return None, None
CORE = ('Init', 'Std', 'Lean', 'Lake')
imp_re = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»\']+)')
def imports(f):
    out = []
    for line in open(f, encoding='utf-8'):
        s = line.strip()
        if s.startswith('--') or not s:
            continue
        m = imp_re.match(line)
        if m:
            out.append(m.group(1).replace('«', '').replace('»', ''))
        elif s in ('module',) or s.startswith('prelude') or s.startswith('/-') or s.startswith('-/') :
            continue
        elif out or not s.startswith(('import', 'public', 'meta')):
            # imports come first; stop at the first other command once imports have been seen
            if not (s.startswith('/-') or s.endswith('-/')):
                if out:
                    break
    return out
order, seen, missing = [], set(), []
def visit(mod, stack=()):
    if mod in seen:
        return
    seen.add(mod)
    if mod.split('.')[0] in CORE:
        return
    p, f = locate(mod)
    if f is None:
        missing.append(mod); return
    for m in imports(f):
        visit(m)
    c = os.path.join(p, '.lake/build/ir', mod.replace('.', '/') + '.c')
    order.append((mod, f, c if os.path.isfile(c) else 'NO_C_FILE'))
sys.setrecursionlimit(100000)
for r in sys.argv[1].split(','):
    visit(r)
for mod, f, c in order:
    print(f'{mod}\t{f}\t{c}')
print(f'# modules {len(order)} missing {len(missing)} {missing[:10]}', file=sys.stderr)
