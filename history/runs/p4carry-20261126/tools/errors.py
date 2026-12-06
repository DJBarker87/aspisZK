#!/usr/bin/env python3
"""Display bounded compiler diagnostics, excluding host paths."""
import csv,pathlib,re
W=pathlib.Path.cwd()
rows=list(csv.DictReader((W/'LEDGER.tsv').open(),delimiter='\t'))
for row in rows:
 if row['exit']=='0': continue
 n=row['target']; lines=(W/'receipts'/(n+'.output')).read_text(errors='replace').splitlines(); out=[]
 for i,line in enumerate(lines):
  if re.search(r'error(?:\([^)]*\))?:',line) or 'failed to' in line.lower() or 'unknown module' in line.lower():
   out.extend(lines[i:i+3])
  if len(out)>=9: break
 print('\n'+n)
 if not out: out=lines[-4:]
 for line in out[:9]:
  line=re.sub(r'/(?:[^\s:]+/)+[^\s:]+', '[path]',line)
  print(line[:500])
