#!/usr/bin/env python3
"""Extract short dependent-walk status and new compiler errors."""
import csv,pathlib,re
W=pathlib.Path.cwd(); J=W/'fixes/walk6'; O=J/'tables'; O.mkdir()
def read(p):
 with p.open(newline='') as f:return list(csv.DictReader(f,delimiter='\t'))
def write(n,h,rows):
 with (O/n).open('w',newline='') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(h);w.writerows(rows)
status=read(J/'STATUS.tsv'); ledger=read(J/'LEDGER.tsv')
write('STATUS6.tsv',['module','status'],[(r['module'],r['status']) for r in status])
h=['target','exit','wall_seconds','peak_rss_kib','swap','source_revision','source_sha256']
write('LEDGER6.tsv',h,[[r[x] for x in h] for r in ledger])
errors=[]
for r in ledger:
 if r['exit']=='0':continue
 n=r['target']; lines=(J/'receipts'/(n+'.output')).read_text(errors='replace').splitlines();error='No Lean error line; inspect receipt.'
 for line in lines:
  if (m:=re.search(r'error(?:\([^)]*\))?:\s*(.*)',line)):
   error='error: '+m.group(1);break
 error=re.sub(r'/(?:[^\s:]+/)+[^\s:]+','[path]',error);errors.append((n,error))
write('ERRORS6.tsv',['module','first_error'],errors)
print('new invocations',len(ledger),'new failures',len(errors))
