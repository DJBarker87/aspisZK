#!/usr/bin/env python3
"""Export the complete unified source graph, including certificate roots."""
import argparse,csv,graphlib,hashlib,io,pathlib,subprocess
p=argparse.ArgumentParser();p.add_argument('--revision',required=True);p.add_argument('--stage',required=True);a=p.parse_args()
e='evidence/unify-20261125';rev=subprocess.check_output(['git','rev-parse',a.revision],text=True).strip()
def show(f):return subprocess.check_output(['git','show',rev+':'+f])
def table(f):return list(csv.DictReader(io.StringIO(show(e+'/'+f).decode()),delimiter='\t'))
rows=[r for name in ['MANIFEST.tsv','MANIFEST-cert.tsv','MANIFEST-cert-prereqs.tsv'] for r in table(name)];by={r['module']:r for r in rows};assert len(rows)==len(by)==3573
order=list(graphlib.TopologicalSorter({m:[d for d in r['imports'].split(',') if d in by] for m,r in by.items()}).static_order())
dest=pathlib.Path(a.stage);dest.mkdir();(dest/'src').mkdir();(dest/'tools').mkdir();(dest/'objects').mkdir();(dest/'receipts').mkdir()
for r in rows:
 b=show(r['source_path']);assert hashlib.sha256(b).hexdigest()==r['sha256'],r['module']
 f=dest/'src'/pathlib.Path(*r['module'].split('.')).with_suffix('.lean');f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(b)
for f in subprocess.check_output(['git','ls-tree','-r','--name-only',rev,e+'/lean',e+'/tools'],text=True).splitlines():
 if f.endswith('.lean'):(dest/'src'/pathlib.Path(f).name).write_bytes(show(f))
 elif f.endswith(('.py','.sh')):(dest/'tools'/pathlib.Path(f).name).write_bytes(show(f))
def write(f,rs,fields):
 with (dest/f).open('w') as out:
  w=csv.DictWriter(out,fields,delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rs)
write('MANIFEST.tsv',rows,list(rows[0]));write('ORDER.tsv',[dict(sequence=i+1,module=m) for i,m in enumerate(order)],['sequence','module'])
for name in ['MANIFEST-cert.tsv','ROOTS.tsv','ROOTS-cert.tsv']:(dest/name).write_bytes(show(e+'/'+name))
(dest/'SOURCE_REVISION').write_text(rev+'\n')
print('complete unified export:',len(rows),'sources; roots include certificate; no project objects exported')
