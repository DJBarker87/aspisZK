"""Check the staged package, the end-module imports and the Lean axiom reports."""
from collections import Counter
import hashlib
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("assertions must be enabled")

here = Path(__file__).resolve().parent
base, bch, aeneas, lean = (Path(p).resolve() for p in sys.argv[1:])
logs = Path('logs')
lib = Path('lib').resolve()
allowed = {'package': lib, 'pin5_base': base/'lib', 'bch': bch,
           'aeneas': aeneas/'.lake', 'lean': lean.parent}
manifest = {filename[:-5]: sha for sha, filename in
            (line.split() for line in (here/'compiled.sha256').read_text().splitlines())}
order = [line.split()[0] for line in (here/'runs.tsv').read_text().splitlines()[1:]]
assert sorted(order) == sorted(manifest)
runs = ['module\texit\twall_s\trss_kib\tswap\tsha256']
axioms = ['module\ttheorem\tn_axioms\taxioms']
pattern = r"'([^'\n]+)' depends on axioms: \[([^\]]*)\]"
for mod in order:
    record = (logs/f'{mod}.time').read_text().strip()
    name, code, wall, rss, swap, sha = record.split()
    assert name == mod and code == swap == '0' and sha == manifest[mod], mod
    assert hashlib.sha256(Path('src', mod+'.lean').read_bytes()).hexdigest() == sha
    runs.append(record)
    output = (logs/f'{mod}.log').read_text()
    assert not re.search(r'sorryAx|uses .sorry.|: error:|Lean.ofReduceBool|Lean.trustCompiler', output)
    records = re.findall(pattern, output)
    assert len(records) == output.count("depends on axioms:"), mod
    for theorem, raw in records:
        deps = [s.strip() for s in raw.split(',')]
        axioms.append(f"{mod}\t{theorem}\t{len(deps)}\t{','.join(deps)}")
audit = (logs/'audit.log').read_text()
checks = re.findall(pattern, audit)
assert len(checks) == audit.count("depends on axioms:") == 8 and 'sorryAx' not in audit
for name, raw in checks:
    deps = ','.join(s.strip() for s in raw.split(','))
    assert any(row.split('\t')[1] == name and row.endswith('\t'+deps) for row in axioms[1:]), name
seen = set()
counts = Counter()
for line in (logs/'openat.log').read_text().splitlines():
    m = re.search(r'openat\(AT_FDCWD, "([^"]+\.olean)", .*\)\s+= \d+$', line)
    if not m:
        continue
    p = Path(m[1]).resolve()
    if p in seen:
        continue
    seen.add(p)
    root = next((k for k, d in allowed.items() if p.is_relative_to(d)), None)
    if not root:
        raise ValueError(f"Unapproved object root for {p.name}")
    counts[root] += 1
assert all(counts[k] for k in allowed)
missing = sorted(m for m in manifest if lib/(m+'.olean') not in seen)
assert missing == ['CopyHelperPin5','TraceNoisePin5'], missing
for n in ['AspisV2', 'AspisV2Prover']:
    assert base/'lib'/n/'Funs.olean' in seen
_, status, elapsed, rss, swap = (logs/'audit.time').read_text().split()
assert status == swap == '0'
audit_report = ['strace -f -e trace=openat lean -j1 -M7000 -DElab.async=false audit/Probe.lean',
                f'exit={status} wall_s={elapsed} rss_kib={rss} swap={swap}',
                'Distinct .olean files opened', *(f'{k}={counts[k]}' for k in allowed),
                'outside=0', 'standalone='+','.join(missing)]
for filename, rows in [('runs.tsv', runs), ('axioms.tsv', axioms), ('strace.txt', audit_report)]:
    (logs/filename).write_text('\n'.join(rows)+'\n')
print('\n'.join(audit_report))
