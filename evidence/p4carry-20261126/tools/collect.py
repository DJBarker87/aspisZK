#!/usr/bin/env python3
"""Extract short carry tables from completed host walk; keep raw outputs on host."""
import csv, pathlib, re, sys
W=pathlib.Path.cwd(); T=W/'tree/evidence/p4carry-20261126'; O=W/'tables'; O.mkdir()
def read(p):
 with p.open(newline='') as f: return list(csv.DictReader(f,delimiter='\t'))
def write(name,header,rows):
 with (O/name).open('w',newline='') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(header);w.writerows(rows)
rows=read(T/'CARRY.tsv'); status={r['module']:r['status'] for r in read(W/'STATUS.tsv')}; ledger=read(W/'LEDGER.tsv')
if set(status)!=set(r['module'] for r in rows): raise ValueError('incomplete walk status')
revision=sys.argv[1]; done=[r for r in rows if status[r['module']]=='compiled']
write('MANIFEST-ADD-P4-66.tsv',['module','rule','source_path','commit','sha256','imports'],[(r['module'],'privacy-only',r['source_path'],revision,r['sha256'],r['imports']) for r in done])
write('ORDER-ADD-P4-66.tsv',['position','module','kind'],[(i,r['module'],'privacy-only') for i,r in enumerate(done,1)])
failed=[]
for r in rows:
 n=r['module']; st=status[n]
 if st=='compiled': continue
 error=''
 if st=='failed':
  p=W/'receipts'/(n+'.output')
  for line in p.read_text(errors='replace').splitlines():
   if (m:=re.search(r'error(?:\([^)]*\))?:\s*(.*)',line)):
    error='error: '+m.group(1).strip(); break
  if not error: error='No Lean error line; inspect retained receipt.'
  error=re.sub(r'/(?:[^\s:]+/)+[^\s:]+', '[path]', error)
 deps=','.join(d for d in r['imports'].split(',') if status.get(d) not in (None,'compiled'))
 failed.append((n,st,deps,error))
write('FAILED-P4-66.tsv',['module','status','unavailable_dependencies','first_error'],failed)
write('LEDGER.tsv',['target','exit','wall_seconds','peak_rss_kib','swap','source_revision','source_sha256'],[(r['target'],r['exit'],r['wall_seconds'],r['peak_rss_kib'],r['swap'],r['source_revision'],r['source_sha256']) for r in ledger])
print('compiled',len(done),'failed',sum(x[1]=='failed' for x in failed),'blocked',sum(x[1]=='blocked' for x in failed),'not attempted',sum(x[1]=='not attempted' for x in failed))
