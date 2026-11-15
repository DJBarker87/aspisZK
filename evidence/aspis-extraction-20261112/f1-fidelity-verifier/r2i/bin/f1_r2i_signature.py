"""Status: target not yet established. Compare complete external inventories and template signatures."""
from pathlib import Path
import re,sys,difflib,json
w=Path(sys.argv[1]); d=w/'f1/r2i/results/signature';d.mkdir(parents=True,exist_ok=True)
a=w/'r2h/x7/runs/r2h-f0b57a47776/verifier';b=w/'r2i/x7/runs/f75314f3394/verifier'
def sig(p):
 s=p.read_text();s=re.sub(r'/\-.*?\-/','',s,flags=re.S);s=re.sub(r'@\[.*?\]','',s,flags=re.S)
 return {m[0]:' '.join(m[1].split()) for m in re.findall(r'axiom\s+([^\s:]+)\s*(.*?)(?=\naxiom|\Z)',s,re.S)}
def allsig(p):
 return {k:v for f in ['FunsExternal_Template.lean','TypesExternal_Template.lean'] for k,v in sig(p/'aeneas/raw/AspisX1'/f).items()}
x,y=allsig(a),allsig(b);old='solana_program.program.set_return_data';new='set_return_data_v1'
def check(x,y):
 assert set(x)-set(y)=={old}; assert set(y)-set(x)=={new}
 assert x[old]==y[new]
 assert all(x[k]==y[k] for k in set(x)&set(y))
plant=dict(y);plant[new]=': Slice Std.U64 → Result Unit'
try:check(x,plant)
except AssertionError: print('PLANT signature changed U8 to U64: rejected')
else:raise Exception('plant missed')
check(x,y)
(d/'externals.diff').write_text(''.join(difflib.unified_diff((a/'externals.tsv').read_text().splitlines(True),(b/'externals.tsv').read_text().splitlines(True),fromfile='r2h',tofile='r2i')))
(d/'signatures.json').write_text(json.dumps({'r2h':x,'r2i':y},indent=2)+'\n')
print('REAL',len(x),'to',len(y),'rows; SDK set_return_data replaced by set_return_data_v1, identical Slice U8 -> Result Unit; all shared signatures identical.')
for p in [a/'externals.tsv',b/'externals.tsv']:
 print(p,len(p.read_text().splitlines())-1)
print('Full metadata differences: results/signature/externals.diff')
