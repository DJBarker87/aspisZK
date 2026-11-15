#!/usr/bin/env python3
"""Gate (ix), check C3 (lead, 15 November): between two consecutive versions of a program's trust map(s), every item
whose class changed is listed in ASPIS-TRUST-MAP-CHANGELOG.md, and every changelog entry for that program matches a
change that actually happened. A tool record; nothing here is a proof.

Items. Every row of the program's externals.tsv (functions and types), looked up in each version exactly as check C2
does (fv_emit_gate_extmap.py: the exact path first, then the {impl} / self-type normalisation), plus every map row of
either version that matches no externals row (an orphan row, keyed by its own path). An item with no row in a version
has the class NONE there, so a row that appears or disappears is a class change.

Class. The trust-row names in the cell: CamelCase identifiers and HM-x codes outside parentheses, FLAG, and NONE
(also for an empty or `-` cell). Annotations do not change the class: `CoreIteratorAny (new, HM-B class)` and
`CoreIteratorAny` are one class; `TrustedStd / HM-B types` and `TrustedStd` are two. A cell whose text changed but
whose class did not is reported as a label change and need not be listed.

Changelog entries. The table rows of the selected section(s) (`--section`: a substring of the `## ` heading; repeat
for several; none selected = no entries). Columns are found by their header: program, item, old (class), new
(class), and an optional transition column, where `same` repeats the row above; `--transition` keeps only entries
whose transition contains the given text. An entry concerns this program when its program cell names it. Its item
cell may list several items separated by `, `. An item of the entry matches a map item when the entry item's last
identifier is the last identifier of the map item's path and its other identifiers (stop words for/impl/type
dropped) all occur in the path, `(type)` restricting to types; and the entry's old / new labels match the item's old
/ new cells: every name of the label (CamelCase identifiers, HM-x codes, FLAG, NONE, also inside parentheses; `no
row` is NONE) occurs in the cell. (The first version required the identifiers in path order; the backfill table
writes `Option PartialEq::eq`, type before trait, so order is no longer used and the last identifier is pinned
instead.) Map files may start with `#` comment lines.
  (a) every item whose class changed must be matched by an entry;
  (b) every item of every entry concerning this program must match an item whose cell changed (class or label).
Output: one line per changed item and per entry, then
`gate (ix-C3 changelog) <label>: pass|FAIL (<a> unlisted class changes, <b> entries without a change)`; with
`--backfill` (transitions before the changelog started) the items are listed as `undocumented` and the last line is
`ix-C3 backfill <label>: <n> undocumented class changes (not counted)`. Exit 0 always.
usage: fv_emit_gate_changelog.py --program P --externals externals.tsv --old M [--old M2] --new M [--new M2]
       --changelog ASPIS-TRUST-MAP-CHANGELOG.md [--section S ...] [--transition T] [--label L] [--backfill]"""
import argparse, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fv_emit_gate_extmap import candidates, split_top, strip_note  # noqa: E402

NAME = re.compile(r'\b(?:[A-Z][a-z0-9]+(?:[A-Z][A-Za-z0-9]*)+|HM-[A-Z]|FLAG|NONE|none)\b')
STOP = {'for', 'impl', 'type'}


def outside_parens(s):
    out, d = '', 0
    for c in s:
        if c == '(':
            d += 1
        elif c == ')':
            d = max(0, d - 1)
        elif d == 0:
            out += c
    return out


def names(s):
    return {('NONE' if n.lower() == 'none' else n) for n in NAME.findall(s)}


def klass(cell):
    if cell is None or cell.strip() in ('', '-'):
        return frozenset({'NONE'})
    n = names(outside_parens(cell))
    return frozenset(n or {'NONE'})


def load(paths):
    """[(map file, path cell, trust cell)] in order; index candidate key -> (path cell, trust cell)"""
    rows, index = [], {}
    for p in paths:
        lines = [l for l in open(p, encoding='utf-8').read().splitlines() if not l.startswith('#')]
        head = lines[0].split('\t')
        kc = head.index('rust_path') if 'rust_path' in head else head.index('external')
        rc = head.index('trust_row')
        kd = head.index('kind') if 'kind' in head else None
        for l in lines[1:]:
            f = l.split('\t')
            if len(f) <= max(kc, rc):
                continue
            rows.append((os.path.basename(p), f[kc], f[rc], f[kd] if kd is not None and len(f) > kd else ''))
            if f[rc].strip() in ('-', ''):
                continue
            for piece in split_top(strip_note(f[kc]), ', '):
                for k in candidates(piece):
                    index.setdefault(k, (f[kc], f[rc]))
    return rows, index


def lookup(index, p):
    for k in [p.strip()] + sorted(candidates(p) - {p.strip()}):
        if k in index:
            return index[k]
    return (None, None)


def idents(s):
    return [t for t in re.findall(r'[A-Za-z_][A-Za-z0-9_]*', s)]


def changelog_entries(path, sections):
    ents, cur, take, cols, prev_tr = [], None, False, None, ''
    for l in open(path, encoding='utf-8').read().splitlines():
        if l.startswith('## '):
            cur = l[3:].strip()
            take = any(s and s in cur for s in sections)
            cols, prev_tr = None, ''
            continue
        if not (take and l.startswith('|')) or re.match(r'^\|[\s:|-]*$', l):
            continue
        c = [x.strip() for x in l.strip().strip('|').split('|')]
        if cols is None:   # the header row of this table
            low = [x.lower() for x in c]
            def col(name):
                return next((i for i, x in enumerate(low) if x == name or x.startswith(name + ' ')), None)
            cols = {k: col(k) for k in ('program', 'item', 'old', 'new', 'transition')}
            continue
        if any(cols[k] is None or cols[k] >= len(c) for k in ('program', 'item', 'old', 'new')):
            continue
        tr = c[cols['transition']] if cols['transition'] is not None and cols['transition'] < len(c) else ''
        if tr.startswith('same'):
            tr = prev_tr + tr[4:]
        prev_tr = tr if tr else prev_tr
        ents.append({'section': cur, 'program': c[cols['program']], 'item': c[cols['item']], 'old': c[cols['old']],
                     'new': c[cols['new']], 'transition': tr})
    return ents


def label_names(s):
    n = names(s)
    if 'no row' in s.lower():
        n.add('NONE')
    return n


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--program', required=True)
    ap.add_argument('--externals', required=True)
    ap.add_argument('--old', action='append', required=True)
    ap.add_argument('--new', action='append', required=True)
    ap.add_argument('--changelog', required=True)
    ap.add_argument('--section', action='append', default=[])
    ap.add_argument('--transition', default=None)
    ap.add_argument('--label', default='')
    ap.add_argument('--backfill', action='store_true')
    a = ap.parse_args()
    ext = [l.split('\t') for l in open(a.externals, encoding='utf-8').read().splitlines()[1:] if l.strip()]
    rows0, i0 = load(a.old)
    rows1, i1 = load(a.new)
    items = []   # (path, kind, old cell, new cell)
    ekeys = set()
    for f in ext:
        ekeys |= candidates(f[0])
        items.append((f[0], f[1] if len(f) > 1 else '', lookup(i0, f[0])[1], lookup(i1, f[0])[1]))
    # orphan map rows: rows of either version matching no externals row, keyed by their own path cell
    orph = {}
    for tag, rows in (('old', rows0), ('new', rows1)):
        for _, path, cell, kind in rows:
            if any(candidates(pc) & ekeys for pc in split_top(strip_note(path), ', ')):
                continue
            o = orph.setdefault(path, {'kind': kind, 'old': None, 'new': None})
            o[tag] = cell
    for path, o in orph.items():
        items.append((path + '  [map row, no externals row]', o['kind'], o['old'], o['new']))
    changed = [(p, k, c0, c1) for p, k, c0, c1 in items if (c0 or '') != (c1 or '')]
    prog = a.program.lower()
    ents = [e for e in changelog_entries(a.changelog, a.section)
            if prog in [x.strip().lower() for x in e['program'].split(',')]
            and (a.transition is None or a.transition in e['transition'])]

    def sub_matches(e, sub, it):
        p, kind, c0, c1 = it
        p = p.split('  [map row')[0]
        toks = [t for t in idents(sub) if t.lower() not in STOP]
        if not toks or ('(type)' in sub and kind != 'type'):
            return False
        pid = idents(p)
        if not pid or toks[-1] != pid[-1] or not set(toks[:-1]) <= set(pid):
            return False
        lo, ln = label_names(e['old']), label_names(e['new'])
        return lo <= names(c0 or 'NONE') and ln <= names(c1 or 'NONE') and bool(lo) and bool(ln)

    def subs(e):
        return [x.strip() for x in split_top(e['item'], ', ') if x.strip()]

    def matches(e, it):
        return any(sub_matches(e, sb, it) for sb in subs(e))

    print('item\tkind\told cell\tnew cell\tclass change\tstatus')
    unlisted = 0
    nclass = 0
    for it in changed:
        p, kind, c0, c1 = it
        cc = klass(c0) != klass(c1)
        cov = [e for e in ents if matches(e, it)]
        if cc:
            nclass += 1
            if a.backfill:
                st = 'undocumented (backfill)' if not cov else 'listed'
            else:
                st = 'listed: ' + cov[0]['item'] if cov else 'FAIL: class change not in the changelog'
            if not cov:
                unlisted += 1
        else:
            st = 'label change only' + ((' (listed: %s)' % cov[0]['item']) if cov else '')
        print('%s\t%s\t%s\t%s\t%s\t%s' % (p, kind, c0 if c0 is not None else '(no row)', c1 if c1 is not None else '(no row)',
                                          '%s -> %s' % ('+'.join(sorted(klass(c0))), '+'.join(sorted(klass(c1)))) if cc else '-', st))
    bad = 0
    print('# changelog entries for %s (sections: %s; transition: %s): %d' % (
        a.program, ', '.join(a.section) or 'none', a.transition if a.transition is not None else 'any', len(ents)))
    for e in ents:
        hit = [it for it in changed if matches(e, it)]
        missing = [sb for sb in subs(e) if not any(sub_matches(e, sb, it) for it in changed)]
        if missing:
            bad += 1
        st = ('FAIL: no such change for ' + ', '.join(missing)) if missing else 'matches: ' + '; '.join(h[0] for h in hit)
        print('entry\t%s\t%s\t%s -> %s\t%s\t%s' % (e['program'], e['item'], e['old'], e['new'], e['transition'] or '-', st))
    print('# items %d (externals rows %d, orphan map rows %d); cells changed %d; class changes %d' % (
        len(items), len(ext), len(orph), len(changed), nclass))
    if a.backfill:
        print('ix-C3 backfill %s: %d undocumented class changes (not counted)' % (a.label, unlisted))
    else:
        print('gate (ix-C3 changelog) %s: %s (%d unlisted class changes, %d entries without a change)' % (
            a.label, 'pass' if not unlisted and not bad else 'FAIL', unlisted, bad))
    return 0


if __name__ == '__main__':
    sys.exit(main())
