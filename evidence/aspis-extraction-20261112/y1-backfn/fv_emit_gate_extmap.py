#!/usr/bin/env python3
"""Gate (ix), check C2 (lead, 15 November): every row of a program's externals.tsv (the externals table the X7 driver
writes from the emission: functions AND types) maps to a row of the program's own trust map(s) at the research head.
A tool record; nothing here is a proof.

Matching is by Rust item path, after the same normalisation on both sides. For a path p the candidate keys are:
  N1  every brace group `{..}` (an impl block, written in full in externals.tsv and in the SDK / Pool maps) replaced
      by `{impl}`, the abbreviation the r2 map uses; e.g.
        core::cell::{impl core::ops::deref::Deref<T> for core::cell::Ref<'_0, T>}::deref  ->  core::cell::{impl}::deref
  N2  a trait impl block `{impl Trait<..> for path::Type<..>}` replaced by the last segment of its self type, the
      form the r2 map uses for some rows; e.g.
        core::slice::iter::{impl ..Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::any  ->  core::slice::iter::Iter::any
A map cell is first cut at a parenthetical note outside braces (` (types)`, ` (Rev<I>::fold)`) and split at `, ` outside
braces (one r2 row lists several types); each piece gets the same candidates. A map row whose trust_row is `-` or
empty names no row and is not used. Two paths match when their candidate sets meet; the exact path is tried first.
A normalised match is weaker than an exact one (an r2-style `{impl}` row covers every impl of that method in the
module), so each row says which it got, and the summary counts both.
Output: one line per externals row (path, kind, the matched map file and row, status, match: exact or the normalised
key), the normalisation of the first rows, the counts, and a final line
`gate (ix-C2 externals) <label>: pass|FAIL (<n> rows without a trust row)`. Exit 0 always.
usage: fv_emit_gate_extmap.py --externals externals.tsv --map M [--map M2 ...] [--label L]"""
import argparse, sys
from collections import defaultdict


def split_top(s, sep):
    out, depth, cur, i = [], 0, '', 0
    while i < len(s):
        c = s[i]
        if c in '{<([':
            depth += 1
        elif c in '}>)]':
            depth -= 1
        if depth == 0 and s.startswith(sep, i):
            out.append(cur); cur = ''; i += len(sep); continue
        cur += c
        i += 1
    out.append(cur)
    return out


def strip_note(s):
    depth = 0
    for i, c in enumerate(s):
        if c == '{':
            depth += 1
        elif c == '}':
            depth -= 1
        elif depth == 0 and s.startswith(' (', i):
            return s[:i]
    return s


def groups(p):
    """[(start, end)] of the top-level brace groups of p"""
    out, depth, st = [], 0, None
    for i, c in enumerate(p):
        if c == '{':
            if depth == 0:
                st = i
            depth += 1
        elif c == '}':
            depth -= 1
            if depth == 0:
                out.append((st, i + 1))
    return out


def self_name(group):
    """the last segment of the self type of `{impl Trait for path::Type<..>}`, or None"""
    g = group[1:-1]
    if not g.startswith('impl '):
        return None
    parts = split_top(g, ' for ')
    if len(parts) < 2:
        return None
    ty = parts[-1].strip()
    base = split_top(ty, '<')[0] if '<' in ty else ty
    base = ty.split('<')[0]
    seg = base.split('::')[-1].strip()
    return seg if seg and seg[0].isalpha() else None


def candidates(p):
    p = p.strip()
    gs = groups(p)
    n1, n2 = '', ''
    last = 0
    ok2 = True
    for a, b in gs:
        n1 += p[last:a] + '{impl}'
        sn = self_name(p[a:b])
        if sn is None:
            ok2 = False
        n2 += p[last:a] + (sn or '')
        last = b
    n1 += p[last:]
    n2 += p[last:]
    c = {p, n1}
    if gs and ok2:
        c.add(n2)
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--externals', required=True)
    ap.add_argument('--map', action='append', required=True)
    ap.add_argument('--label', default='')
    a = ap.parse_args()
    index = {}   # candidate key -> (map file, map cell, row)
    exact = set()   # the map paths as written (each piece of a cell), before normalisation
    for path in a.map:
        lines = open(path, encoding='utf-8').read().splitlines()
        head = lines[0].split('\t')
        kc = head.index('rust_path') if 'rust_path' in head else head.index('external')
        rc = head.index('trust_row')
        for l in lines[1:]:
            f = l.split('\t')
            if len(f) <= max(kc, rc) or f[rc].strip() in ('-', ''):
                continue
            for piece in split_top(strip_note(f[kc]), ', '):
                exact.add(piece.strip())
                for k in candidates(piece):
                    index.setdefault(k, (path.rsplit('/', 1)[-1], f[kc], f[rc]))
    rows = [l.split('\t') for l in open(a.externals, encoding='utf-8').read().splitlines()[1:] if l.strip()]
    print('rust_path\tkind\tmap\tmap row\ttrust row\tstatus\tmatch')
    missing = []
    nmatch = defaultdict(int)
    for f in rows:
        p, kind = f[0], f[1] if len(f) > 1 else '?'
        hit, how = None, None
        # the exact path first; then the normalised keys. A normalised match is weaker: an r2-style `{impl}` row
        # covers every impl of that method in the module.
        for k in [p.strip()] + sorted(candidates(p) - {p.strip()}):
            if k in index:
                hit = index[k]
                how = 'exact' if k == p.strip() and k in exact else 'normalised (%s)' % k
                break
        if hit:
            nmatch['exact' if how == 'exact' else 'normalised'] += 1
            print('%s\t%s\t%s\t%s\t%s\tok\t%s' % (p, kind, hit[0], hit[1], hit[2], how))
        else:
            missing.append((p, kind))
            print('%s\t%s\t-\t-\t-\tFAIL: no trust row\t-' % (p, kind))
    print('# normalisation, first rows: ' + ' | '.join('%s -> %s' % (f[0], sorted(candidates(f[0]) - {f[0]})) for f in rows[:3]))
    print('# externals rows %d (functions %d, types %d); matched exactly %d, by normalisation %d; unmatched %d' % (
        len(rows), sum(1 for f in rows if len(f) > 1 and f[1] == 'function'),
        sum(1 for f in rows if len(f) > 1 and f[1] == 'type'), nmatch['exact'], nmatch['normalised'], len(missing)))
    print('gate (ix-C2 externals) %s: %s (%d rows without a trust row)' % (a.label, 'pass' if not missing else 'FAIL',
                                                                           len(missing)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
