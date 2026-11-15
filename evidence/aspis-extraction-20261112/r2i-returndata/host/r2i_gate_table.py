"""Status: target not yet established. Verbatim gate-line inventory, not a validator."""
import csv
from pathlib import Path
r=Path(__file__).resolve().parent.parent/'results'
base=r/'emission-final'
rows=[]
for p in sorted(base.rglob('*.txt')):
 for i,line in enumerate(p.read_text(errors='replace').splitlines(),1):
  if 'gate (' in line:rows.append(['Status: target not yet established',str(p.relative_to(base)),i,line])
with (r/'gate-lines-final.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['status','file','line','text']);w.writerows(rows)
print('Status: target not yet established',len(rows),'verbatim lines; expected plant FAIL lines retained')
