#!/usr/bin/env python3
"""F1 helper (reads only): the runtime import closure of root modules, from the `// Imports:` header of the C file
Lean writes for each module. A `meta import` is not followed (the C initializer of a module calls only the runtime
initializers of its non-meta imports). Modules of this lane's build are looked up in <build>/c first, then the C
files of the X3 Aeneas library build (W/x3, read only). Init, Std, Lean and Lake are in the toolchain's libraries.

usage: closure.py <build dir> <root module>... > list.tsv   (module, C file; then a summary on stderr)"""
import sys, os

W = os.path.expanduser('~/project-offloads/future-version-20261111')
B = W + '/x3/aeneas-src/backends/lean'
PKG = {'Mathlib': 'mathlib', 'Batteries': 'batteries', 'Aesop': 'aesop', 'Qq': 'Qq', 'Plausible': 'plausible',
       'ProofWidgets': 'proofwidgets', 'LeanSearchClient': 'LeanSearchClient', 'ImportGraph': 'importGraph'}
CORE = ('Init', 'Std', 'Lean', 'Lake')


def cfile(build, mod):
    top = mod.split('.')[0]
    if top in CORE:
        return None
    rel = mod.replace('.', '/') + '.c'
    own = os.path.join(build, 'c', rel)
    if os.path.exists(own):
        return own
    if top in ('Aeneas', 'AeneasMeta'):
        return B + '/.lake/build/ir/' + rel
    if top in PKG:
        return B + '/.lake/packages/' + PKG[top] + '/.lake/build/ir/' + rel
    return 'MISSING'


def imports(path):
    with open(path, errors='replace') as f:
        for line in f:
            if line.startswith('// Imports:'):
                toks = line[len('// Imports:'):].split()
                out, meta, i = [], False, 0
                while i < len(toks):
                    t = toks[i]
                    if t == 'meta':
                        meta = True
                    elif t == 'import':
                        j = i + 1
                        while j < len(toks) and toks[j] in ('all',):
                            j += 1
                        out.append((toks[j], meta))
                        meta = False
                        i = j
                    i += 1
                return out
            if not line.startswith('//'):
                break
    return []


def main():
    build, roots = sys.argv[1], sys.argv[2:]
    seen, stack = {}, list(roots)
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        p = cfile(build, m)
        seen[m] = p
        if p and p != 'MISSING' and os.path.exists(p):
            for im, meta in imports(p):
                if not meta:
                    stack.append(im)
    missing = sorted(m for m, p in seen.items() if p == 'MISSING' or (p and not os.path.exists(p)))
    have = sorted((m, p) for m, p in seen.items() if p and p != 'MISSING' and os.path.exists(p))
    for m, p in have:
        print(m + '\t' + p)
    print('modules %d with C %d core %d missing %d C bytes %d' % (
        len(seen), len(have), sum(1 for p in seen.values() if p is None), len(missing),
        sum(os.path.getsize(p) for _, p in have)), file=sys.stderr)
    if missing:
        print('missing: ' + ' '.join(missing), file=sys.stderr)
        sys.exit(1)


if __name__ == '__main__':
    main()
