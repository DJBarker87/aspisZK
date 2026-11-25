#!/usr/bin/env python3
"""Stage historical dependency-query inputs from git, reusing identical sources."""
import argparse,csv,hashlib,io,pathlib,subprocess
p=argparse.ArgumentParser();p.add_argument('destination');a=p.parse_args()
e=pathlib.Path('evidence/unify-20261125');dest=pathlib.Path(a.destination);dest.mkdir();(dest/'src-delta').mkdir()
revision='84d7fb237ab'
def show(path):return subprocess.check_output(['git','show',revision+':'+path])
old=list(csv.DictReader(io.StringIO(show('evidence/repro-20261124/code/MANIFEST.tsv').decode()),delimiter='\t'))
current={r['module']:r for r in csv.DictReader((e/'MANIFEST.tsv').open(),delimiter='\t')};rows=[]
for r in old:
 m=r['module']
 if m.split('.')[0] in {'Aeneas','AeneasMeta'}:continue
 rel=m.replace('.','/')+'.lean';source=r['candidate_source']
 if m in current and r['sha256']==current[m]['sha256']:path='src/'+rel
 else:
  b=show(source);assert hashlib.sha256(b).hexdigest()==r['sha256'],m
  file=dest/'src-delta'/rel;file.parent.mkdir(parents=True,exist_ok=True);file.write_bytes(b)
  path='codec-inputs/src-delta/'+rel
 rows.append(dict(module=m,path=path,source_path=source,source_commit=revision,sha256=r['sha256']))
with (dest/'BEFORE.tsv').open('w') as f:
 w=csv.DictWriter(f,list(rows[0]),delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
print('historical sources:',len(rows),'delta files:',sum(r['path'].startswith('codec-inputs') for r in rows))
