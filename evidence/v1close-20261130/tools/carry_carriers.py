#!/usr/bin/env python3
"""Carry exact absent carrier modules, provenance, and successful cached receipts."""
import csv, hashlib, json, pathlib, re, subprocess
E=pathlib.Path('evidence/v1close-20261130')
rev='dff381da44e41208eabe0432e2ded72d174e8add'
def read(p): return subprocess.check_output(['git','show',rev+':'+p])
paths=subprocess.check_output(['git','ls-tree','-r','--name-only',rev],text=True).splitlines()
local=subprocess.check_output(['git','ls-files','*.lean'],text=True).splitlines()
localmods={pathlib.Path(p).stem for p in local}
byname={}
for p in paths:
 if p.endswith('.lean'): byname.setdefault(pathlib.Path(p).stem,[]).append(p)
seen=set(); copied=[]
def walk(m):
 if m in seen or m in localmods or '.' in m: return
 seen.add(m)
 pp=byname.get(m,[])
 assert len(pp)==1,(m,pp)
 p=pp[0]; b=read(p)
 dest=E/'lean/vendor-ms-carriers'/pathlib.Path(p).name
 dest.parent.mkdir(exist_ok=True); dest.write_bytes(b)
 copied.append((m,str(dest),p,hashlib.sha256(b).hexdigest()))
 for n in re.findall(r'^import\s+(\S+)',b.decode(),re.M): walk(n)
walk('AdaptiveAspisProof')
with (E/'CARRIERS-PROVENANCE.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['module','source_path','origin_path','sha256','origin_branch','origin_revision'])
 for row in copied:w.writerow([*row,'codex/pv-ms-carriers-20261130',rev])
ledgers=[]
for p in ['evidence/ms-carriers-20261130/LEDGER.json','evidence/ms-carriers-20261130/HIT-REUSED-LEDGER.json','evidence/manyspend2-20261130/LEDGER.json','evidence/manyspend2-20261130/LEDGER-ITEMS12.json']:
 ledgers+=json.loads(read(p))
receipts=[]
for m,d,p,h in copied:
 rows=[r for r in ledgers if r.get('source_sha256')==h and r.get('exit')==0]
 assert rows,(m,h)
 r=rows[-1]
 receipts.append({k:r[k] for k in ['run','target','source_revision','source_sha256','host_relative','exit','wall','peak_rss_kib','swap'] if k in r})
(E/'CARRIERS-REUSED-LEDGER.json').write_text(json.dumps(receipts,indent=2)+'\n')
print('Carried',len(copied),'absent modules; matching successful receipts',len(receipts))
