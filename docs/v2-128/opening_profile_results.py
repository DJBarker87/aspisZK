"""Extract diagnostic markers and subtract the measured empty-bracket cost."""
import json,re,sys,csv
s=json.load(open(sys.argv[1])); row=s['rows'][0]
marks=[];last=None
for line in row['logs']:
    if '0x50524f46' in line:last=int(line.split(', ')[1],16)
    if 'units remaining' in line and last is not None:
        marks.append((last,int(re.search(r'(\d+) units',line)[1])));last=None
# Mark 81 followed immediately by mark 20 measures one empty bracket.
d=dict(marks); overhead=d[83 if 83 in d else 81]-next(v for k,v in marks[marks.index((83 if 83 in d else 81,d[83 if 83 in d else 81]))+1:] if k==20)
out=csv.writer(sys.stdout);out.writerow(['component','CU','kind'])
for label,a,b in [('field multiplication, 32 iterations',80,81),('cached field multiplication, 32 iterations',82,83),('selector table',100,101),('Poseidon terminal',101,102),('payment constraints',102,103),('two copy checks',103,104),('constraint combination',104,105),('opening batching weights',30,31),('opening aggregation and query folds',31,32),('final opening weights',40,41),('Merkle and SHA',50,51)]:
    if a not in d or b not in d:continue
    out.writerow([label,d[a]-d[b]-overhead,'measured diagnostic bracket'])
rounds=[marks[i][1]-marks[i+1][1]-overhead for i,(k,_) in enumerate(marks[:-1]) if k==20 and marks[i+1][0]==21]
out.writerow(['ten Horner rounds and decode',sum(rounds),'measured diagnostic bracket'])
out.writerow(['empty bracket',overhead,'measured instrumentation'])
out.writerow(['transaction total',row['transaction_cu'],'instrumented diagnostic total'])
