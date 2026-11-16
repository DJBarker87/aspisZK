#!/usr/bin/env python3
# Status: target not yet established. Lead (zk-73), 16 November 2026. Check (c), rows part, with listed exceptions.
# A tool record; nothing here is a proof.
# The rows table (fv_emit_tables.py) has columns function, crate, file_lines, source_sha256, translates, elaborates,
# lean_name, lean_kind; source_sha256 is the sha256 of the source lines of file_lines, joined with newlines and
# newline-terminated. A candidate with a listed exception (a line inside an emitted item that check (a) allows) moves
# that item's source_sha256 and nothing else. This compares two rows tables (merge run, candidate run) and passes when:
#   - the same rows exist (key: function + file_lines), and every column other than source_sha256 is equal;
#   - source_sha256 is equal, or the row's span contains a listed exception line, and then each side's hash is the
#     recomputed hash of that side's tree span (so the difference is exactly the source text of the span).
# Plants run first, in memory: a changed non-hash column, a changed hash on a row without a listed line, a wrong hash
# on the allowed row; each must be reported or the script exits 3.
# Usage: rows_cmp.py <allow.tsv> <tree merge> <tree cand> <rows merge> <rows cand>    Exit 0 equal / 1 differs / 2 usage
import sys, hashlib, os

def load(p):
    L = open(p, encoding='utf-8').read().split('\n')
    hdr = L[0].split('\t'); rows = [l.split('\t') for l in L[1:] if l]
    return hdr, rows

def span_hash(tree, fl):
    f, r = fl.rsplit(':', 1); b, e = (int(x) for x in r.split('-'))
    p = os.path.join(tree, f)
    if not os.path.exists(p): return None
    L = open(p, encoding='utf-8', errors='surrogateescape').read().split('\n')
    return hashlib.sha256(('\n'.join(L[b-1:e]) + '\n').encode('utf-8', errors='surrogateescape')).hexdigest()

def has_listed(fl, allow):
    f, r = fl.rsplit(':', 1); b, e = (int(x) for x in r.split('-'))
    return [n for (af, n) in allow if af == f and b <= n <= e]

def compare(hdr, ra, rb, allow, TA, TB, allowed):
    i_fl, i_h = hdr.index('file_lines'), hdr.index('source_sha256')
    key = lambda r: (r[0], r[i_fl])
    da = {}; db = {}
    for r in ra: da.setdefault(key(r), []).append(r)
    for r in rb: db.setdefault(key(r), []).append(r)
    bad = []
    for k in sorted(set(da) | set(db)):
        xa, xb = da.get(k, []), db.get(k, [])
        if len(xa) != len(xb): bad.append((k, 'row count %d vs %d' % (len(xa), len(xb)))); continue
        for a, b in zip(sorted(xa), sorted(xb)):
            if [c for j, c in enumerate(a) if j != i_h] != [c for j, c in enumerate(b) if j != i_h]:
                bad.append((k, 'column other than source_sha256 differs')); continue
            if a[i_h] == b[i_h]: continue
            lines = has_listed(a[i_fl], allow)
            if lines and span_hash(TA, a[i_fl]) == a[i_h] and span_hash(TB, b[i_fl]) == b[i_h]:
                allowed.append((k, lines, a[i_h], b[i_h]))
            else:
                bad.append((k, 'source_sha256 differs' + (' (listed line, but hash not the tree span)' if lines else '')))
    return bad

def main():
    if len(sys.argv) != 6: print('usage: rows_cmp.py <allow.tsv> <tree merge> <tree cand> <rows merge> <rows cand>'); sys.exit(2)
    AL, TA, TB, PA, PB = sys.argv[1:]
    allow = []
    for l in open(AL).read().split('\n'):
        if not l.strip() or l.startswith('#'): continue
        f, n, _, _ = l.split('\t'); allow.append((f, int(n)))
    hdr, ra = load(PA); hdb, rb = load(PB)
    if hdr != hdb: print('headers differ'); sys.exit(1)
    i_fl, i_h = hdr.index('file_lines'), hdr.index('source_sha256')
    # plants
    plain = next(r for r in ra if not has_listed(r[i_fl], allow))
    def planted(mut):
        rb2 = [list(r) for r in rb]
        for r in rb2:
            if r[0] == plain[0] and r[i_fl] == plain[i_fl]: mut(r); break
        return rb2
    for label, mut in (('changed non-hash column', lambda r: r.__setitem__(hdr.index('translates'), 'PLANT')),
                       ('changed hash on a row without a listed line', lambda r: r.__setitem__(i_h, '0' * 64))):
        if not compare(hdr, ra, planted(mut), allow, TA, TB, []): print('PLANT ESCAPED:', label); sys.exit(3)
        print('plant %s (%s): reported' % (label, plain[0]))
    lst = [r for r in rb if has_listed(r[i_fl], allow)]
    for r0 in lst:
        rb2 = [list(r) for r in rb]
        for r in rb2:
            if r[0] == r0[0] and r[i_fl] == r0[i_fl]: r[i_h] = 'f' * 64
        if not compare(hdr, ra, rb2, allow, TA, TB, []): print('PLANT ESCAPED: wrong hash on allowed row', r0[0]); sys.exit(3)
        print('plant wrong hash on a row with a listed line (%s): reported' % r0[0])
    allowed = []
    bad = compare(hdr, ra, rb, allow, TA, TB, allowed)
    print('rows %d vs %d; differences %d; allowed by listed exception %d; rows whose span holds a listed line %d' % (len(ra), len(rb), len(bad), len(allowed), len(lst)))
    for k, lines, ha, hb in allowed: print('  ALLOWED', k[0], k[1], 'lines', lines, 'source_sha256', ha[:16], '->', hb[:16])
    for k, why in bad[:40]: print('  DIFF', k[0], k[1], why)
    sys.exit(1 if bad else 0)

main()
