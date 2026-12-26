"""Validate focused runs against the staged sources and the PIN-6 axiom list."""
from pathlib import Path
import hashlib
import re
import sys

rev = sys.argv[1]
assert re.fullmatch('[0-9a-f]{40}',rev)
names = ('ByteWord Codec Formats Invoice ViewText RustDigest RustEncode Scan Tags Adaptive '
         'History Identity13 Shared IdentityBytes').split()
baseline = {a.strip() for line in Path('axioms-pin6.tsv').read_text().splitlines()[1:]
            for a in line.split('\t')[1].split(',')}
assert len(baseline) == 86
runs = ['revision\ttarget\texit\tseconds\tpeak_KiB\tswaps']
audit = ['module\ttheorem\taxioms']
hashes = []
def hashfile(p):
    h = hashlib.sha256(p.read_bytes()).hexdigest()
    hashes.append(f'{h}  {p}')
    return h

def measure(target,fields):
    assert len(fields)==4 and fields[0]==fields[-1]=='0',target
    runs.append('\t'.join([rev,target,*fields]))

for name in names:
    src = Path('src',name+'.lean')
    label,status,sec,rss,swap,sha = Path('logs',name+'.time').read_text().strip().split()
    assert label == name and hashfile(src) == sha
    measure('lake env lean '+str(src),[status,sec,rss,swap])
    log = Path('logs',name+'.log').read_text()
    assert not re.search(r'warning:|error:|sorryAx|trustCompiler|ofReduceBool',log)
    results = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    cmds = re.findall(r'^#print axioms (\S+)',src.read_text(),re.M)
    assert len(results)==len(cmds)>0,name
    for cmd,(theorem,deps) in zip(cmds,results):
        assert theorem.split('.')[-1]==cmd
        used = {s.strip() for s in deps.split(',') if s.strip()}
        assert used <= baseline and used <= {'propext','Classical.choice','Quot.sound'},theorem
        audit.append('\t'.join([name,theorem,','.join(sorted(used)) or 'none']))
for p in sorted(Path('rust').iterdir()):
    if p.suffix in {'.rs','.txt','.sh'}:
        hashfile(p)
assert 'test result: ok. 17 passed; 0 failed' in Path('rust.log').read_text()
for name in ('compile','tests'):
    label,*fields = Path('rust',name+'.time').read_text().split()
    assert label == name
    measure('rust.sh '+name,fields)
out = Path('evidence')
out.mkdir(exist_ok=True)
for f,data in [('runs.tsv',runs),('axioms.tsv',audit),('sources.sha256',hashes)]:
    (out/f).write_text('\n'.join(data)+'\n')
print(len(runs)-1,'runs,',len(audit)-1,'axiom reports')
