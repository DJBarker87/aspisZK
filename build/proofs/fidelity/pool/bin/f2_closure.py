#!/usr/bin/env python3
"""F2 (tool record, not a proof): import closure of a set of root modules from the Aeneas Lean backend build.
Prints one module per line with the source path and the C file Lake produced for it (.lake/build/ir/<path>.c),
in dependency order (imports first).
Requires F2_AENEAS_LEAN_DIR pointing to <aeneas-src>/backends/lean (built with Lake).
usage: f2_closure.py <root module>[,<root module>...]"""
import os, re, sys

B = os.environ.get('F2_AENEAS_LEAN_DIR')
if not B or not os.path.isdir(B):
    sys.exit('F2_AENEAS_LEAN_DIR must point to the built Aeneas backends/lean directory')

pkg_root = os.path.join(B, '.lake', 'packages')
pkgs = [B] + [os.path.join(pkg_root, p) for p in sorted(os.listdir(pkg_root)) if os.path.isdir(os.path.join(pkg_root, p))]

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
        elif s in ('module',) or s.startswith('prelude') or s.startswith('/-') or s.startswith('-/'):
            continue
        elif out or not s.startswith(('import', 'public', 'meta')):
            if not (s.startswith('/-') or s.endswith('-/')):
                if out:
                    break
    return out

order, seen, missing = [], set(), []
def visit(mod):
    if mod in seen:
        return
    seen.add(mod)
    if mod.split('.')[0] in CORE:
        return
    p, f = locate(mod)
    if f is None:
        missing.append(mod)
        return
    for m in imports(f):
        visit(m)
    c = os.path.join(p, '.lake', 'build', 'ir', mod.replace('.', '/') + '.c')
    order.append((mod, f, c if os.path.isfile(c) else 'NO_C_FILE'))

sys.setrecursionlimit(100000)
for r in sys.argv[1].split(','):
    visit(r)
for mod, f, c in order:
    print(f'{mod}\t{f}\t{c}')
print(f'# modules {len(order)} missing {len(missing)} {missing[:10]}', file=sys.stderr)
if missing:
    sys.exit(1)
