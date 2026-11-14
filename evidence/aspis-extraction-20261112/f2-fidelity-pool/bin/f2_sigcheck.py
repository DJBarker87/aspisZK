#!/usr/bin/env python3
"""F2 (tool record, not a proof): check that the package's two external modules declare exactly the names of
the two generated templates, each with the template's signature text.
A template declaration is `axiom NAME SIG` (its doc comment and attributes ignored); a package declaration is
`def NAME SIG := ...` or `abbrev NAME SIG := ...` (attributes and doc comments ignored). SIG texts are compared
after collapsing whitespace. The only allowed difference is `Type _` written `Type` in the binders of the names
listed in ALLOWED (realisations that hold a value of their parameter; see TypesExternal.lean).
usage: f2_sigcheck.py <template dir> <package AspisX2 dir>   exit 0 = pass, 1 = fail"""
import re, sys
ALLOWED = {'core.cell.RefCell', 'core.cell.Ref', 'core.mem.maybe_uninit.MaybeUninit', 'core.slice.iter.Chunks',
           'alloc.rc.Rc', 'core.cell.Ref.Insts.CoreOpsDerefDeref.deref',
           'core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next', 'core.slice.Slice.chunks'}
def norm(s): return ' '.join(s.split())
def template_decls(path):
    t = open(path, encoding='utf-8').read()
    out = {}
    for m in re.finditer(r'^axiom\s+(\S+)(.*?)(?=\n\n|\Z)', t, re.S | re.M):
        out[m.group(1)] = norm(m.group(2))
    return out
def package_decls(path):
    t = open(path, encoding='utf-8').read()
    out = {}
    # only root-level declarations (column 0), outside `namespace ... end` blocks
    depth = 0
    lines = t.split('\n')
    i = 0
    while i < len(lines):
        l = lines[i]
        if re.match(r'^namespace\s', l): depth += 1
        elif re.match(r'^end\s', l): depth -= 1
        m = re.match(r'^(def|abbrev)\s*(\S*)', l)
        if depth == 0 and m:
            j = i
            text = l[m.end():] if m.group(2) else ''
            name = m.group(2)
            if not name:
                j += 1; name = lines[j].strip().split()[0]; text = lines[j].strip()[len(name):]
            buf = [text]
            while ':=' not in buf[-1]:
                j += 1; buf.append(lines[j])
            sig = ' '.join(buf)
            sig = sig[:sig.index(':=')]
            out[name] = norm(sig)
            i = j
        i += 1
    return out
tdir, pdir = sys.argv[1], sys.argv[2]
bad = 0
for tmpl, mine in (('TypesExternal_Template.lean', 'TypesExternal.lean'), ('FunsExternal_Template.lean', 'FunsExternal.lean')):
    T = template_decls(f'{tdir}/{tmpl}'); P = package_decls(f'{pdir}/{mine}')
    missing = sorted(set(T) - set(P)); extra = sorted(set(P) - set(T))
    for n in missing: print(f'FAIL {mine}: missing {n}'); bad += 1
    for n in extra: print(f'FAIL {mine}: not in the template {n}'); bad += 1
    allowed_diff = 0
    for n in sorted(set(T) & set(P)):
        if T[n] == P[n]: continue
        if n in ALLOWED and T[n].replace('Type _', 'Type') == P[n]:
            allowed_diff += 1; continue
        print(f'FAIL {mine}: signature of {n}\n  template: {T[n]}\n  package:  {P[n]}'); bad += 1
    print(f'{mine}: template {len(T)} declarations, package {len(P)}, identical {len(set(T)&set(P)) - allowed_diff}, '
          f'universe-only (Type _ -> Type) {allowed_diff}')
print('PASS' if bad == 0 else f'FAIL ({bad})')
sys.exit(1 if bad else 0)
