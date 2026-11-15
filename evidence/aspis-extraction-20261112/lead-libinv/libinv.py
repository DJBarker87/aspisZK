#!/usr/bin/env python3
# Inventory of Aeneas-library-defined Lean declarations referenced by an emission (zk-73, 15 Nov 2026).
# Usage: libinv.py <Aeneas lean root (dir containing Aeneas/)> <out.tsv> <label>=<emission src dir> ...
# Library side: every `def|abbrev|instance|structure|inductive|class|opaque|axiom|irreducible_def` with its full name
# (namespace stack applied). Emission side: every dotted identifier in Funs.lean/Types.lean (not FunsExternal/TypesExternal).
# A reference R resolves to library name F if F == R or F ends with "." + R (the emission opens Aeneas, Aeneas.Std).
# Also counts arithmetic/bitwise/shift/cast operator tokens per emission (their meaning is the library's scalar ops).
import os, re, sys, collections
root, out = sys.argv[1], sys.argv[2]
ems = [a.split('=', 1) for a in sys.argv[3:]]
decl_re = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+|nonrec\s+)*'
                     r'(def|abbrev|instance|structure|inductive|class|opaque|axiom|irreducible_def|theorem)\s+([^\s:(\[{]+)')
lib = {}  # full name -> (kind, file:line)
for dp, dn, fn in os.walk(os.path.join(root, 'Aeneas')):
    for f in fn:
        if not f.endswith('.lean'):
            continue
        p = os.path.join(dp, f); ns = []
        with open(p, errors='replace') as fh:
            for i, line in enumerate(fh, 1):
                m = re.match(r'^\s*namespace\s+(\S+)', line)
                if m: ns.append(m.group(1)); continue
                m = re.match(r'^\s*end\s+(\S+)\s*$', line)
                if m and ns and ns[-1] == m.group(1): ns.pop(); continue
                m = decl_re.match(line)
                if m and m.group(1) != 'theorem':
                    name = m.group(2)
                    full = '.'.join(ns + [name]) if not name.startswith('_root_.') else name[7:]
                    lib.setdefault(full, (m.group(1), os.path.relpath(p, root) + ':' + str(i)))
by_suffix = collections.defaultdict(list)
for full in lib:
    parts = full.split('.')
    for k in range(len(parts)):
        by_suffix['.'.join(parts[k:])].append(full)
ident = re.compile(r'(?<![A-Za-z0-9_.\'])([A-Za-z_][A-Za-z0-9_\']*(?:\.[A-Za-z_][A-Za-z0-9_\']*)+)')
ops = ['+', '-', '*', '/', '%', '<<<', '>>>', '&&&', '|||', '^^^', '↑', 'UScalar.cast', 'IScalar.cast', 'UScalar.hcast',
       'wrapping_add', 'wrapping_sub', 'wrapping_mul', 'checked_add', 'checked_sub', 'checked_mul', 'overflowing_add',
       'saturating_sub', 'rotate_left', 'rotate_right', 'leading_zeros', 'trailing_zeros']
rows = []; opsum = []
for label, d in ems:
    refs = collections.Counter(); text = ''
    for f in ('Funs.lean', 'Types.lean'):
        p = os.path.join(d, f)
        if os.path.exists(p):
            t = open(p, errors='replace').read(); text += t
            for m in ident.finditer(t): refs[m.group(1)] += 1
    hit = collections.defaultdict(int)
    for r, c in refs.items():
        cands = by_suffix.get(r, [])
        if not cands: continue
        # prefer an exact full-name match, else the shortest Aeneas.Std-qualified candidate
        exact = [x for x in cands if x == r]
        pick = exact[0] if exact else sorted(cands, key=lambda x: (not x.startswith('Aeneas.Std.'), len(x)))[0]
        hit[pick] += c
    for full, c in sorted(hit.items()):
        k, loc = lib[full]
        rows.append((label, full, k, loc, c))
    for o in ops:
        n = len(re.findall(r'(?<![<>&|^+\-*/%])' + re.escape(o) + r'(?![<>&|^+\-*/%=])', text)) if len(o) <= 3 or o == '↑' else text.count(o)
        opsum.append((label, o, n))
with open(out, 'w') as fh:
    fh.write('# Aeneas-library declarations referenced by the emissions (resolved by name suffix; kind and defining file:line)\n')
    fh.write('emission\tlibrary_name\tkind\tdefined_at\treferences\n')
    for r in rows: fh.write('\t'.join(map(str, r)) + '\n')
    fh.write('# operator and scalar-method token counts per emission (meaning: the library scalar operations; '
             'arithmetic is checked in the library, i.e. fails on overflow, where the deployed build wraps)\n')
    for r in opsum: fh.write('#op\t' + '\t'.join(map(str, r)) + '\n')
print(len(lib), 'library declarations;', len(rows), 'referenced (emission, name) pairs')
for label, _ in ems:
    print(label, sum(1 for r in rows if r[0] == label), 'library names')
