#!/usr/bin/env python3
"""Lane R2H: compare two X7 runs (a reference run and a round run) of the same driver.
Usage: python3 -I r2h_x7_compare.py <ref run dir> <new run dir> <out dir>
Writes to <out dir>:
  externals-<P>.diff.tsv   rows of externals.tsv removed / added (key: rust_path and kind), and rows whose caller list changed
  lean-<P>.diff.txt        declarations of the four emitted Lean files that are removed, added or changed (unified diff)
  rows-<P>.diff.tsv        rows.tsv functions removed / added / changed (translates, elaborates, source hash, lines)
  native-<P>.diff.txt      native-errors.tsv lines removed / added
  gates.diff.txt           gates.txt and steps.tsv exit codes side by side (paths normalised)
  summary.txt
A tool record; nothing here is a proof."""
import sys, os, re, csv, difflib

ref, new, out = sys.argv[1:4]
os.makedirs(out, exist_ok=True)
summary = []


def norm(s):
    return re.sub(r'/home/dombarker/project-offloads/future-version-20261111/[^ \]]*?/runs/[^/ \]]+/', '<RUN>/', s)


def read_tsv(p):
    with open(p, newline='') as f:
        r = csv.reader(f, delimiter='\t')
        hdr = next(r)
        return hdr, [row for row in r]


def decls(path):
    """Split an emitted Lean file into declarations keyed by the Rust name in its '/-- [name]' header."""
    if not os.path.exists(path):
        return {}
    text = open(path).read().split('\n')
    out, key, buf, seen = {}, '<prelude>', [], {}
    for line in text:
        m = re.match(r'^/-- \[(.*?)\]', line) or re.match(r'^/-\- \[(.*?)\]', line)
        if m:
            out.setdefault(key, []).append('\n'.join(buf))
            key = m.group(1)
            buf = []
        buf.append(line)
    out.setdefault(key, []).append('\n'.join(buf))
    return {k: '\n\n'.join(v) for k, v in out.items()}


for P in ('verifier', 'pool'):
    # externals
    eo = os.path.join(out, f'externals-{P}.diff.tsv')
    rh, rr = read_tsv(os.path.join(ref, P, 'externals.tsv'))
    nh, nr = read_tsv(os.path.join(new, P, 'externals.tsv'))
    ki = rh.index('rust_path'), rh.index('kind')
    ci = rh.index('aspis_callers (file:line of the call)') if 'aspis_callers (file:line of the call)' in rh else len(rh) - 1
    rmap = {(r[ki[0]], r[ki[1]]): r for r in rr}
    nmap = {(r[ki[0]], r[ki[1]]): r for r in nr}
    removed = [k for k in rmap if k not in nmap]
    added = [k for k in nmap if k not in rmap]
    changed = [k for k in rmap if k in nmap and rmap[k] != nmap[k]]
    with open(eo, 'w') as f:
        f.write('change\trust_path\tkind\tclass\tref_callers\tnew_callers\n')
        for k in removed:
            f.write(f'removed\t{k[0]}\t{k[1]}\t{rmap[k][3]}\t{rmap[k][ci]}\t\n')
        for k in added:
            f.write(f'added\t{k[0]}\t{k[1]}\t{nmap[k][3]}\t\t{nmap[k][ci]}\n')
        for k in changed:
            f.write(f'changed\t{k[0]}\t{k[1]}\t{nmap[k][3]}\t{rmap[k][ci]}\t{nmap[k][ci]}\n')
    summary.append(f'{P} externals.tsv: {len(rr)} -> {len(nr)} rows; removed {len(removed)}, added {len(added)}, caller list changed {len(changed)}')
    for k in removed:
        summary.append(f'  removed: {k[0]} ({k[1]})')
    for k in added:
        summary.append(f'  added: {k[0]} ({k[1]})')
    for k in changed:
        summary.append(f'  callers changed: {k[0]} ({k[1]})')
    # Lean files
    rd = [d for d in os.listdir(os.path.join(ref, P, 'aeneas', 'raw'))][0]
    nd = [d for d in os.listdir(os.path.join(new, P, 'aeneas', 'raw'))][0]
    lo = open(os.path.join(out, f'lean-{P}.diff.txt'), 'w')
    for fn in ('Funs.lean', 'Types.lean', 'FunsExternal_Template.lean', 'TypesExternal_Template.lean'):
        a = decls(os.path.join(ref, P, 'aeneas', 'raw', rd, fn))
        b = decls(os.path.join(new, P, 'aeneas', 'raw', nd, fn))
        rem = [k for k in a if k not in b]
        add = [k for k in b if k not in a]
        chg = [k for k in a if k in b and a[k] != b[k]]
        summary.append(f'{P} {fn}: {len(a)} -> {len(b)} declarations; removed {len(rem)}, added {len(add)}, changed {len(chg)}')
        for k in rem:
            summary.append(f'  removed: {k}')
            lo.write(f'=== {fn} removed [{k}]\n{a[k]}\n')
        for k in add:
            summary.append(f'  added: {k}')
            lo.write(f'=== {fn} added [{k}]\n{b[k]}\n')
        for k in chg:
            summary.append(f'  changed: {k}')
            lo.write(f'=== {fn} changed [{k}]\n')
            lo.write('\n'.join(difflib.unified_diff(a[k].split('\n'), b[k].split('\n'), 'ref', 'new', lineterm='')) + '\n')
    lo.close()
    # rows
    rh2, rr2 = read_tsv(os.path.join(ref, P, 'rows.tsv'))
    nh2, nr2 = read_tsv(os.path.join(new, P, 'rows.tsv'))
    ra = {r[0]: r for r in rr2}
    na = {r[0]: r for r in nr2}
    with open(os.path.join(out, f'rows-{P}.diff.tsv'), 'w') as f:
        f.write('change\t' + '\t'.join(rh2) + '\n')
        nrem = nadd = nchg = 0
        for k in ra:
            if k not in na:
                f.write('removed\t' + '\t'.join(ra[k]) + '\n'); nrem += 1
            elif ra[k] != na[k]:
                f.write('ref\t' + '\t'.join(ra[k]) + '\n' + 'new\t' + '\t'.join(na[k]) + '\n'); nchg += 1
        for k in na:
            if k not in ra:
                f.write('added\t' + '\t'.join(na[k]) + '\n'); nadd += 1
    tr = lambda rows: (sum(1 for r in rows if len(r) > 5 and r[4] == 'yes'), sum(1 for r in rows if len(r) > 5 and r[5] == 'yes'))
    summary.append(f'{P} rows.tsv: {len(rr2)} -> {len(nr2)} rows (translates/elaborates yes: {tr(rr2)} -> {tr(nr2)}); removed {nrem}, added {nadd}, changed {nchg}')
    # native errors
    a = open(os.path.join(ref, P, 'native-errors.tsv')).read().split('\n') if os.path.exists(os.path.join(ref, P, 'native-errors.tsv')) else []
    b = open(os.path.join(new, P, 'native-errors.tsv')).read().split('\n') if os.path.exists(os.path.join(new, P, 'native-errors.tsv')) else []
    with open(os.path.join(out, f'native-{P}.diff.txt'), 'w') as f:
        f.write('\n'.join(difflib.unified_diff(a, b, 'ref', 'new', lineterm='')) + '\n')
    tnorm = lambda xs: [re.sub(r' peak_kb \d+ wall [0-9:.]+', '', x) for x in xs]
    errs = lambda xs: next((x.split(';')[0] for x in xs if x.startswith('# errors')), '?')
    summary.append(f'{P} native-errors.tsv: {errs(a)} -> {errs(b)}; identical apart from peak memory and wall: {tnorm(a) == tnorm(b)}')

# gates and steps
ga = [norm(x) for x in open(os.path.join(ref, 'gates.txt')).read().split('\n') if x.strip()]
gb = [norm(x) for x in open(os.path.join(new, 'gates.txt')).read().split('\n') if x.strip()]
def steps(p):
    d = {}
    for line in open(os.path.join(p, 'steps.tsv')).read().split('\n')[1:]:
        c = line.split('\t')
        if len(c) >= 2 and c[0] and c[0] != 'post-phase':
            d[c[0]] = c[1]
    return d
sa, sb = steps(ref), steps(new)
with open(os.path.join(out, 'gates.diff.txt'), 'w') as f:
    f.write('gates.txt (paths normalised), reference vs new:\n')
    f.write('\n'.join(difflib.unified_diff(ga, gb, 'ref', 'new', lineterm='', n=100)) + '\n')
    f.write('\nsteps.tsv exit codes (last value per step):\nstep\tref\tnew\n')
    for k in list(dict.fromkeys(list(sa) + list(sb))):
        f.write(f'{k}\t{sa.get(k, "-")}\t{sb.get(k, "-")}\n')
summary.append(f'gates.txt identical after path normalisation: {ga == gb}; gate lines ref {len(ga)} new {len(gb)}')
summary.append('steps with a different exit code: ' + (', '.join(f'{k} {sa.get(k)}->{sb.get(k)}' for k in dict.fromkeys(list(sa) + list(sb)) if sa.get(k) != sb.get(k)) or 'none'))
open(os.path.join(out, 'summary.txt'), 'w').write('\n'.join(summary) + '\n')
print('\n'.join(summary))
