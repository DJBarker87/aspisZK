"""Matched four/five-coordinate diagnostics, with each empty bracket subtracted."""
import csv, json, re
from pathlib import Path

root=Path(__file__).parent
s=json.loads((root/'opening2-evidence/copy-profile.json').read_text())
marks=[]; last=None
for line in s['rows'][0]['logs']:
    if '0x50524f46' in line: last=int(line.split(', ')[1],16)
    if 'units remaining' in line and last is not None:
        marks.append((last,int(re.search(r'(\d+) units',line)[1])));last=None
d=dict(marks)
overhead=d[80]-d[81]
assert overhead==210
five={r['component']:int(r['CU']) for r in csv.DictReader((root/'opening-profile.csv').open())}
rows=[]
for label,a,b in [('selector table',100,101),('Poseidon terminal',101,102),('payment constraints',102,103),('two copy checks',103,104),('constraint combination',104,105),('opening batching weights',30,31),('opening aggregation and query folds',31,32),('final opening weights',40,41),('Merkle and SHA',50,51)]:
    four=d[a]-d[b]-overhead
    rows.append((label,four,five[label],five[label]-four))
four=sum(marks[i][1]-marks[i+1][1]-overhead for i,(k,_) in enumerate(marks[:-1]) if k==20 and marks[i+1][0]==21)
label='ten Horner rounds and decode'
rows.append((label,four,five[label],five[label]-four))
with (root/'opening2-attribution.csv').open('w') as f:
    w=csv.writer(f,lineterminator='\n');w.writerow(['component','four_coordinate_CU','five_coordinate_CU','difference_CU']);w.writerows(rows)
for row in rows: print('| '+' | '.join(map(str,row))+' |')
print('Instrumented COPY total',s['rows'][0]['transaction_cu'])
