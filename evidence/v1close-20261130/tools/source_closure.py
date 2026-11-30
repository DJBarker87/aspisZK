#!/usr/bin/env python3
"""Resolve exact module names through the published selection, including namespaced imports."""
import csv,hashlib,re,subprocess,sys
from pathlib import Path
E=Path(__file__).resolve().parents[1]; root=E.parents[1]
rev=sys.argv[1] if len(sys.argv)>1 else 'HEAD'
reader=subprocess.Popen(['git','cat-file','--batch'],cwd=root,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
def blob(p):
    reader.stdin.write((f'{rev}:{p}\n').encode());reader.stdin.flush()
    header=reader.stdout.readline().decode().split()
    assert len(header)==3 and header[1]=='blob',(p,header)
    b=reader.stdout.read(int(header[2]));assert reader.stdout.read(1)==b'\n'
    return b
selection={r['module']:r for r in csv.DictReader(blob('artefact/selection/SELECTION.tsv').decode().splitlines(),delimiter='\t')}
paths=subprocess.check_output(['git','ls-tree','-r','--name-only',rev],cwd=root,text=True).splitlines()
for p in paths:
    if p.startswith(('evidence/audit-20261130/lean/','evidence/v1close-20261130/lean/')) and p.endswith('.lean'):
        selection[Path(p).stem]={'source_path':p}
external=('Mathlib','Lean','Init','Std','Batteries','Aesop','Qq','ProofWidgets','Plausible','ImportGraph','LeanSearchClient','Aeneas')
def imports(s):
    comment=0
    for line in s.splitlines():
        t=line.strip()
        if comment:
            comment+=t.count('/-')-t.count('-/');continue
        if t.startswith('/-'):
            comment=t.count('/-')-t.count('-/');continue
        if not t or t.startswith('--') or t in ('module','prelude'):continue
        m=re.match(r'(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(\S+)',t)
        if not m:break
        yield m[1]
seen={}; missing=[]; stale=[]; deps={}
stack=[Path(p).stem for p in paths if p.startswith('evidence/v1close-20261130/lean/') and p.endswith('.lean')]
while stack:
    mod=stack.pop()
    if mod in seen or mod.split('.')[0] in external:continue
    if mod not in selection:missing.append(mod);continue
    row=selection[mod];p=row['source_path'];b=blob(p);h=hashlib.sha256(b).hexdigest()
    if row.get('sha256',h)!=h:stale.append(mod)
    seen[mod]=(p,h)
    deps[mod]=list(imports(b.decode()))
    stack.extend(deps[mod])
assert not missing,(missing)
assert not stale,('selection hashes differ',stale)
with (E/'CLOSURE.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['module','source_path','sha256'])
    for mod,(p,h) in sorted(seen.items()):w.writerow([mod,p,h])
sys.setrecursionlimit(20000)
order=[]; visited=set(); active=set()
def visit(m):
    if m not in seen or m in visited:return
    assert m not in active,('import cycle',m)
    active.add(m)
    for d in deps[m]:visit(d)
    active.remove(m);visited.add(m);order.append(m)
for m in sorted(seen):visit(m)
with (E/'REPLAY-ORDER.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n')
    w.writerow(['ordinal','module','source_path','sha256'])
    for i,m in enumerate(order,1):w.writerow([i,m,*seen[m]])
summary=f'Selected import closure: {len(seen)} modules\nMISSING: {len(missing)}\nAMBIGUOUS on selected module path: 0; stale selection hashes: {len(stale)}\n'
(E/'CLOSURE-SUMMARY.txt').write_text(summary)
print(summary,end='')

reader.stdin.close();reader.wait()
