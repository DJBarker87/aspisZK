from pathlib import Path
import json,collections
D=Path('/tmp/rebuild-x20'); graph=collections.defaultdict(set); sets=collections.defaultdict(list)
for l in (D/'r33-import-graph.tsv').read_text().splitlines():
 a,_,b=l.partition('\t');graph[a].update([b] if b else [])
for l in (D/'import-headers.tsv').read_text().splitlines():
 m,p,ds=l.split('\t');graph[m].update(ds.split());r=p[:-len(m.replace('.','/')+'.olean')].rstrip('/');sets[r].append(m)
affected={m for m in graph if m=='Aeneas' or m.startswith(('Aeneas.','AeneasMeta'))}
while True:
 new=affected|{m for m,ds in graph.items() if ds&affected}
 if new==affected:break
 affected=new
rows=[]
for root,ms in sets.items():
 a=sorted(set(ms)&affected);rows.append(dict(root=root,total=len(ms),affected=a,pure=sorted(set(ms)-affected)));print(root.split('20261111/')[-1],len(ms),len(a))
unknown=sorted({d for m,ds in graph.items() for d in ds if d not in graph});print('unresolved',len(unknown),unknown[:50])
(D/'import-classification.json').write_text(json.dumps(rows,indent=2));(D/'graph.json').write_text(json.dumps({m:sorted(ds) for m,ds in graph.items()}));(D/'affected.json').write_text(json.dumps(sorted(affected)))
