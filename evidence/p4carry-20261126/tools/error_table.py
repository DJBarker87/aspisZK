#!/usr/bin/env python3
"""Extract first Lean error for initial failed targets."""
import csv,pathlib,re
W=pathlib.Path.cwd(); O=W/'fixes/errors/ERRORS1.tsv'
rows=list(csv.DictReader((W/'LEDGER.tsv').open(),delimiter='\t'));out=[]
for row in rows:
 if row['exit']=='0':continue
 n=row['target'];lines=(W/'receipts'/(n+'.output')).read_text(errors='replace').splitlines();err='No Lean error line; inspect retained receipt.'
 for line in lines:
  if (m:=re.search(r'error(?:\([^)]*\))?:\s*(.*)',line)):
   err='error: '+m.group(1);break
 err=re.sub(r'/(?:[^\s:]+/)+[^\s:]+','[path]',err);out.append((n,err))
with O.open('w',newline='') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('module','first_error'));w.writerows(out)
print('diagnostics',len(out))
