#!/usr/bin/env python3
"""Repair metadata extraction from unchanged pinned source; never run Lean."""
import csv,pathlib,subprocess,sys
e=pathlib.Path('evidence/unify-20261125');sys.path.insert(0,str(e/'tools'));sys.argv=['prepare.py','library']
from prepare import header,show,sha
rows=list(csv.DictReader((e/'HEADLINES-BEFORE.tsv').open(),delimiter='\t'))
corrections=list(csv.DictReader((e/'HEADER-CORRECTIONS.tsv').open(),delimiter='\t')) if (e/'HEADER-CORRECTIONS.tsv').exists() else []
for r in rows:
 text=show(r['commit'],r['file']);assert sha(text)==r['sha256']
 full=header(text,r['headline'].split('.')[-1])
 if full!=r['header']:
  corrections.append(dict(headline=r['headline'],file=r['file'],commit=r['commit'],sha256=r['sha256'],old_reported_header=r['header'],full_source_header=full,reason='metadata parser stopped at nested named-argument or bare-let assignment; source unchanged'))
  r['header']=full
def write(name,data,fields):
 with (e/name).open('w') as f:
  w=csv.DictWriter(f,fields,delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(data)
write('HEADLINES-BEFORE.tsv',rows,list(rows[0]))
write('HEADER-CORRECTIONS.tsv',corrections,['headline','file','commit','sha256','old_reported_header','full_source_header','reason'])
print('header metadata corrections:',len(corrections))
for r in corrections:print(r['headline'],len(r['old_reported_header']),'->',len(r['full_source_header']))
