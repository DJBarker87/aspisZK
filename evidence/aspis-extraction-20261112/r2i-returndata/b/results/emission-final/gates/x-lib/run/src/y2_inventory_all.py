#!/usr/bin/env python3
"""Y2: run y2_inventory.py on every emission of emissions.tsv, then the coverage check. A tool record; nothing here is
a proof.

usage: y2_inventory_all.py <emissions.tsv> <library root (backends/lean)> <out dir>

Coverage: every flagged inventory row (y2_inventory.py: M1 to M5) that the code uses, that is, the emitted Lean names it
directly or the LLBC holds a call it is the library form of (M3), must be named in the library-definition column of
a positive case of y2_cases.tsv, or be listed in y2_notcovered.tsv with the reason. A flagged row reached only as a
field of a library instance, with no direct reference and no LLBC call, is listed as such. Writes
<out>/<label>/{inventory.tsv,lean-libref.tsv,llbc-mut-calls.tsv,summary.txt}, <out>/coverage.tsv and prints
`coverage: pass|FAIL`."""
import subprocess, sys
from pathlib import Path

ET, LIB, OUT = Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3])
D = Path(__file__).resolve().parent
OUT.mkdir(parents=True, exist_ok=True)
ems = [l.split('\t') for l in ET.read_text().splitlines()[1:] if l.strip()]
cases = [l.split('\t') for l in (D / 'y2_cases.tsv').read_text().splitlines()[1:] if l.strip()]
cov = {}
for c in cases:
    if c[5] != 'pos': continue
    for n in c[4].split(','):
        cov.setdefault(n.strip(), set()).add(c[0].split('-')[0])
nc = {}
if (D / 'y2_notcovered.tsv').exists():
    for l in (D / 'y2_notcovered.tsv').read_text().splitlines()[1:]:
        if l.strip(): n, r = l.split('\t', 1); nc[n.strip()] = r.strip()
fail = 0
rows = ['emission\tlibrary definition\tflags\treached\tLLBC calls (M3)\tverdict']
for label, llbc, raw, ns, _src in ems:
    r = subprocess.run([sys.executable, '-I', str(D / 'y2_inventory.py'), label, llbc, raw, ns, LIB, str(OUT)], capture_output=True, text=True)
    print(r.stdout, r.stderr)
    if r.returncode != 0:
        rows.append('%s\t-\t-\t-\t-\tFAIL: inventory exit %d' % (label, r.returncode)); fail += 1; continue
    inv = (OUT / label / 'inventory.tsv').read_text().splitlines()
    hd = inv[0].split('\t')
    for l in inv[1:]:
        d = dict(zip(hd, l.split('\t')))
        n = d['name'].replace('Aeneas.Std.', '', 1)
        used = d['direct'] == 'direct' or 'M3' in d['flags']
        if n in cov: v = 'covered: ' + ', '.join(sorted(cov[n]))
        elif n in nc: v = 'not a case: ' + nc[n]
        elif not used: v = 'not used: a field of a library instance (' + d['direct'] + '), no direct reference, no LLBC call'
        else: v = 'FAIL: used, no case, no reason'; fail += 1
        rows.append('\t'.join([label, n, d['flags'], d['direct'] + (' (%s refs)' % d['refs'] if d['direct'] == 'direct' else ''), d['llbc'][:300] or '-', v]))
    um = [l.split('\t')[0] for l in (OUT / label / 'llbc-mut-calls.tsv').read_text().splitlines()[1:] if '\tUNMATCHED\t' in l]
    for u in um:
        k = 'LLBC:' + u
        if k in nc: rows.append('\t'.join([label, u, 'LLBC', '-', '-', 'not a case: ' + nc[k]]))
        else: rows.append('\t'.join([label, u, 'LLBC', '-', '-', 'FAIL: LLBC &mut call matched to no library definition, external or Aspis trait'])); fail += 1
(OUT.parent / 'coverage.tsv').write_text('\n'.join(rows) + '\n')
print('coverage: %s (%d failing rows)' % ('pass' if fail == 0 else 'FAIL', fail))
sys.exit(0 if fail == 0 else 1)
