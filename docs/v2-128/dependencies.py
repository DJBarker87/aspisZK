"""Conservative review queue from explicit Lean imports, independent of build time."""
import hashlib,csv, io, re, subprocess, collections
from pathlib import Path
rev='43efee80665356da7e07ca4cbb9617f7f1f01cbc'
root=Path(__file__).resolve().parent
manifest='build/proofs/selection/SELECTION-RELEASE-20261208.tsv'
rows=list(csv.DictReader(io.StringIO(subprocess.check_output(['git','show',rev+':'+manifest],cwd=root,text=True)),delimiter='\t'))
names={r['module'] for r in rows}
assert len(names)==len(rows)
edges=collections.defaultdict(set)
category={}
p=subprocess.Popen(['git','cat-file','--batch'],cwd=root,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
missing=[]
for r in rows:
    path=r['source_path']
    mod=r['module']
    category[mod]=path.split('/')[1]
    p.stdin.write(f"{r['commit']}:{path}\n".encode())
    p.stdin.flush()
    info=p.stdout.readline().split()
    if info[-1]==b'missing':
        missing.append(mod)
        continue
    size=int(info[-1])
    head=p.stdout.read(min(size,65536))
    digest=hashlib.sha256(head)
    left=size-len(head)
    while left:
        part=p.stdout.read(min(left,65536))
        assert part
        digest.update(part)
        left-=len(part)
    assert p.stdout.read(1)==b'\n' and digest.hexdigest()==r['sha256'], mod
    for dep in re.findall(rb'(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z_0-9.]+)',head):
        dep=dep.decode()
        if dep in names:
            edges[dep].add(mod)
p.stdin.close()
assert p.wait()==0
print('manifest',len(names),'missing paths',len(missing),'import edges',sum(map(len,edges.values())))
def closure(seeds):
    stack=list(seeds)
    seen=set(stack)
    while stack:
        for node in edges[stack.pop()]-seen:
            stack.append(node)
            seen.add(node)
    return seen
ver={'AspisX1.Funs','AspisX1.Types'}
pro={'ProverAspis.Funs','ProverAspis.Types'}
bounds={'AspisNumeric','GSFixedInputDecoderFamily','R0C.V3.Q22Law','R1QueryResidualBridge','R1TwoFoldExtraction','R1UnifiedQueryDensity'}
assert (ver|pro|bounds)<=names
for s in (ver,pro,bounds,ver|pro|bounds):
    print('seeds',sorted(s),'reachable',len(closure(s)))
impact=closure(ver|pro|bounds)
for name,n in sorted(collections.Counter(category.values()).items()):
    print(name,n,sum(category[m]==name for m in impact))
print('missing',missing)
print('direct imports outside seed set',len(set().union(*(edges[s] for s in ver|pro|bounds))-(ver|pro|bounds)))
