#!/usr/bin/env python3
"""Turn the saved audit output into AUDIT-SAT-66.tsv (declaration, logical axioms, opaque constants, statement)."""
import re,csv,pathlib
E=pathlib.Path(__file__).resolve().parents[1]
t=(E/'AUDIT-SAT-66.txt').read_text()
logical={'propext','Classical.choice','Quot.sound'}
pos=t.index("'PTOP.")
head,tail=t[:pos],t[pos:]
stm={}
for blk in re.split(r'\n(?=PTOP\.[A-Za-z0-9_.]+ :)',head.strip()):
  name=blk.split(' :',1)[0]
  stm[name]=' '.join(blk.split())
ax={}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]",tail):
  ax[m[1]]=[a.strip() for a in m[2].replace('\n',' ').split(',')]
rows=[]
for n,a in ax.items():
  rows.append((n,';'.join(x for x in a if x in logical),';'.join(x for x in a if x not in logical),stm[n]))
with (E/'AUDIT-SAT-66.tsv').open('w') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('declaration','logical_axioms','opaque_library_constants','statement'));w.writerows(rows)
print(len(rows),'declarations; sorryAx present:',any('sorryAx' in r[1]+r[2] for r in rows))
