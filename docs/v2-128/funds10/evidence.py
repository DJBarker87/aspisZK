"""Collect capped, single-module receipts and reject stale source hashes."""
from pathlib import Path
import hashlib
import re
import sys

modules = '''funds.DoubleSpend AspisV2.TypesExternal AspisV2.Types AspisV2.FunsExternal
AspisV2Pool.TypesExternal AspisV2Pool.Types AspisV2Pool.FunsExternal AspisV2Pool.Funs
AspisV2Pool.JointAliases
funds2.RuntimeRows24 funds2.MarkerUniqueness24 funds2.VaultCustody24
funds5.Outer funds5.Handlers AspisV2.Funs
Dispatch Calls Adapter Writes Readback Custody Effects Genesis Links Processor
Sequence Joint Occupancy Canonical Bytes Withdrawal Projection'''.split()

if sys.argv[1:] == ['--order']:
    print(*modules)
    sys.exit()
rev, = sys.argv[1:]
if not re.fullmatch('[a-f0-9]{40}', rev):
    sys.exit('Expected full source revision')

rows = ['module\texit\twall_s\tmaxrss_KiB\tswaps\tsource_sha256\tprint_axioms\trevision']
reports = []
for mod in modules:
    source = Path('src', mod.replace('.', '/') + '.lean')
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    row = Path('logs', mod + '.time').read_text().strip()
    name, code, wall, rss, swaps, sha = row.split('\t')
    if name != mod or code != '0' or sha != digest or swaps != '0':
        sys.exit('Bad receipt for ' + mod)
    log = Path('logs', mod + '.log').read_text()
    if re.search(r'sorryAx|warning:|error:|ofReduceBool|trustCompiler', log):
        sys.exit('Unexpected diagnostic in ' + mod)
    items = re.findall(r"^'[^']+' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)", log, re.M)
    if len(items) != len(re.findall('^#print axioms ', source.read_text(), re.M)):
        sys.exit('Incomplete axiom report for ' + mod)
    reports.extend(' '.join(item.split()) for item in items)
    rows.append(f'{row}\t{len(items)}\t{rev}')
Path('runs.tsv').write_text('\n'.join(rows)+'\n')
Path('axioms.txt').write_text('\n'.join(reports)+'\n')
print(f'{len(rows)-1} modules, {len(reports)} axiom inspections')
