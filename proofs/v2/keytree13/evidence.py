"""Read only the named focused Lean receipts in a fresh PIN-6 workspace."""
from hashlib import sha256
from pathlib import Path
import re
import sys

v2 = Path(__file__).resolve().parent.parent
baseline = set()
for line in (v2/'auditfix/axioms-pin6.tsv').read_text().splitlines()[1:]:
    baseline.update(t.strip() for t in line.split('\t')[-1].split(',') if t.strip())
assert len(baseline) == 86
# Revisions identify the checked sources for this set of runs.
groups = [
    ('keytree13', 'd9b0aa1a6cdfa24bb897943f9858f38655650c50',
     'Tree13 Identity13 Split13 Adaptive13 Order13 Client13 Shared13'),
    ('keytree13', 'bcb2f085f0354510d2670acec14d2e501b1c03eb',
     'Plan13 PlanLoop13 Selection13 PlanRefine13 Journal13 PlanPayment13'),
    ('keytree13', '74fa1c5154f8cbabcb68f3a7d8f191d9cff3faf4', 'Oracle13 Digest13'),
    ('keytree13', '503c98af155d52d70362001558f4edf4d34d3a7d', 'Codec13 Search13'),
    ('keytree13', '7db834c69c0c663f4d7f7a03f295396bb3775c1d', 'Compose13'),
    ('jointwit', 'd9b0aa1a6cdfa24bb897943f9858f38655650c50', 'Native Settlement SplPath SplLedger'),
    ('jointwit', 'e8206d5fe98902a74954e1b49985f7367b765fa5', 'Joint'),
    ('notices', '90a52455d0b4b4eb16e1a7deb587b8415d10b9c0', 'Notice Packet'),
]
override = sys.argv[1] if len(sys.argv) > 1 else None
if override:
    assert re.fullmatch('[0-9a-f]{40}', override)
for package in ('keytree13','jointwit','notices'):
    path = Path(package)
    out = Path('evidence')/package
    out.mkdir(parents=True,exist_ok=True)
    runs = ['revision\ttarget\tsha256\texit\twall_s\tpeak_rss_KiB\tswaps']
    audits = ['module\ttheorem\tcount\taxioms']
    for pkg,revision,modules in groups:
        if pkg != package:
            continue
        for m in modules.split():
            name = m+'.lean'
            src = (path/'src'/name).read_bytes()
            if (v2/pkg/name).exists():
                assert src == (v2/pkg/name).read_bytes(), name
            measurement = (path/'logs'/(m+'.time')).read_text().strip().split()
            assert len(measurement) == 4 and measurement[0] == measurement[-1] == '0'
            runs.append('\t'.join([override or revision, 'lake env lean -j1 src/'+name,
                                    sha256(src).hexdigest(), *measurement]))
            log = (path/'logs'/(m+'.log')).read_text()
            assert not re.search(r'error:|warning:|sorryAx|ofReduceBool|trustCompiler', log), m
            rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
            assert len(rows) == src.count(b'#print axioms ') > 0, m
            for thm,values in rows:
                names = {x.strip() for x in values.split(',') if x.strip()}
                assert names <= baseline, (thm,names-baseline)
                if thm in ['V2.JointWitness.joint_native','V2.JointWitness.joint_spl']:
                    assert names == baseline
                audits.append('\t'.join([m,thm,str(len(names)),','.join(sorted(names)) or '[]']))
    for name,lines in [('runs6.tsv',runs),('axioms6.tsv',audits)]:
        (out/name).write_text('\n'.join(lines)+'\n')
