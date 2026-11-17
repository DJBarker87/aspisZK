# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import csv, gzip, hashlib, json, re, shutil
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'x21env';C=D/'export-r3a'; C.mkdir()
for name in ['record','joint','gates-r3a','env','scripts']:
 src=D/name; dest=C/name;dest.mkdir()
 for p in src.rglob('*'):
  if not p.is_file() or any(part in ['out','__pycache__'] for part in p.relative_to(src).parts):continue
  q=dest/p.relative_to(src);q.parent.mkdir(parents=True,exist_ok=True)
  if p.suffix=='.jsonl':
   with gzip.open(str(q)+'.gz','wb') as f: f.write(p.read_bytes())
  else: shutil.copyfile(p,q)
for p in D.glob('*.log'):shutil.copyfile(p,C/p.name)
R=C/'receipts';R.mkdir();rows=[]
for p in sorted((W/'receipts').glob('X21ENV-*')):
 if p.name=='X21ENV-r3a-collect':continue # receipt is copied after collection exits
 shutil.copytree(p,R/p.name)
 def read(n):return (p/n).read_text().strip() if (p/n).is_file() else ''
 time=read('time.log')
 def val(pattern):
  m=re.search(pattern,time);return m[1] if m else ''
 rows.append([p.name,read('exit'),read('scope_wall'),val(r'Maximum resident set size \(kbytes\): (\d+)'),read('cgroup_memory_peak'),val(r'Swaps: (\d+)')])
with (C/'receipts-summary.tsv').open('w') as f:
 wr=csv.writer(f,delimiter='\t',lineterminator='\n');wr.writerow(['attempt','exit','scope_wall_seconds','peak_rss_kb','cgroup_memory_peak_bytes','swaps']);wr.writerows(rows)
inputs={}
for root in [D/'scripts',D/'install-r3a',D/'env',D/'runs/4d5140e0925']:
 for p in root.rglob('*'):
  if p.is_file():inputs[str(p)]=hashlib.sha256(p.read_bytes()).hexdigest()
(C/'round2-inputs.json').write_text(json.dumps({'status':'target not yet established','pin':'25693841f3e5e57814811a6a05ccb14d4147b957','sha256':inputs},indent=2)+'\n')
print('collected',len(rows),'prior receipts')
