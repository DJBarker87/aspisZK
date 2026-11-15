"""Status: target not yet established. Conservative emitted-declaration reference closure, not a proof."""
from pathlib import Path
import re,sys,json,hashlib,difflib
w=Path(sys.argv[1]);d=w/'f1/r2ib';out=d/'results/identity';out.mkdir(parents=True,exist_ok=True)
a=w/'r2i/x7/runs/f75314f3394/verifier';b=w/'r2ib/x7/runs/d634ff96a62/verifier'
def clean(s):
 s=re.sub(r'/\-.*?\-/',' ',s,flags=re.S)
 s=re.sub(r'--[^\n]*',' ',s)
 return re.sub(r'@\[.*?\]',' ',s,flags=re.S)
def defs(s):
 s=clean(s);ms=list(re.finditer(r'^def\s+(\S+)',s,re.M));ans={}
 for i,m in enumerate(ms):
  text=s[m.end():ms[i+1].start() if i+1<len(ms) else s.index('end AspisX1',m.end())]
  ans[m[1]]=' '.join(text.split())
 assert len(ms)==len(ans)
 return ans
def tokens(s):return set(re.findall(r'[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*',s))
x,y=[defs((p/'aeneas/raw/AspisX1/Funs.lean').read_text()) for p in (a,b)]
assert x.keys()==y.keys()
graph={k:sorted(tokens(v)&y.keys()) for k,v in y.items()}
verify='aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved';digest='SolanaDigest.Insts.Aspis_coreDigestDigest32'
trace=clean((d/'pkg/F1/Trace.lean').read_text());roots=sorted(tokens(trace)&y.keys()|{digest})
def closure(roots):
 seen=set();todo=list(roots)
 while todo:
  k=todo.pop()
  if k in seen:continue
  assert k in graph,k
  seen.add(k);todo+=graph[k]
 return sorted(seen)
sets={'verify':closure([verify,digest]),'intermediate':closure(roots)}
changed=lambda aa,bb:sorted(k for k in aa.keys()|bb.keys() if aa.get(k)!=bb.get(k))
# Plant a reached declaration body change, then require the carryover decision to reject it.
p=dict(y);p[verify]+=' PLANTED'
assert set(changed(x,p))&set(sets['verify']);print('PLANT reached body change rejects carryover')
q=dict(y);q[verify]+=' '+next(iter(y));assert next(iter(y)) in tokens(q[verify]);print('PLANT inserted reference appears in reference scanner')
diff=changed(x,y)
(out/'changed-declarations.txt').write_text('\n'.join(diff)+'\n')
(out/'graph.json').write_text(json.dumps(graph,indent=2)+'\n')
(out/'intermediate-roots.txt').write_text('\n'.join(roots)+'\n')
for kind,ls in sets.items():
 data=('\n'.join(ls)+'\n').encode();(out/(kind+'-reached.txt')).write_bytes(data)
 hits=sorted(set(ls)&set(diff));assert not hits,hits
 assert all(x[k]==y[k] for k in ls)
 print('REAL',kind,len(ls),'reached declarations; sha256',hashlib.sha256(data).hexdigest(),'; changed intersection',hits)
for f in ['Types.lean','FunsExternal_Template.lean','TypesExternal_Template.lean']:
 aa=(a/'aeneas/raw/AspisX1'/f).read_bytes();bb=(b/'aeneas/raw/AspisX1'/f).read_bytes();assert aa==bb;print('REAL identical',f,hashlib.sha256(bb).hexdigest())
def sig(p):
 s=clean(p.read_text());return {m[0]:' '.join(m[1].split()) for m in re.findall(r'axiom\s+([^\s:]+)\s*(.*?)(?=\naxiom|\Z)',s,re.S)}
sigs=[{k:v for f in ['FunsExternal_Template.lean','TypesExternal_Template.lean'] for k,v in sig(p/'aeneas/raw/AspisX1'/f).items()} for p in (a,b)]
assert len(sigs[0])==45
p=dict(sigs[1]);p['set_return_data_v1']=': Slice Std.U64 → Result Unit';assert sigs[0]!=p;print('PLANT external U8 to U64 rejected')
assert sigs[0]==sigs[1];(out/'signatures.json').write_text(json.dumps(sigs[1],indent=2)+'\n')
assert (a/'externals.tsv').read_bytes()==(b/'externals.tsv').read_bytes()
print('REAL 45 signatures and full externals.tsv identical; no realisation change')
print('REAL differing declarations:',*diff,sep='\n')
(out/'funs.diff').write_text(''.join(difflib.unified_diff((a/'aeneas/raw/AspisX1/Funs.lean').read_text().splitlines(True),(b/'aeneas/raw/AspisX1/Funs.lean').read_text().splitlines(True),fromfile='round2i',tofile='r2ib')))
(out/'input-hashes.txt').write_text('\n'.join(hashlib.sha256((p/'aeneas/raw/AspisX1'/f).read_bytes()).hexdigest()+'  '+str(p/'aeneas/raw/AspisX1'/f) for p in (a,b) for f in ['Funs.lean','Types.lean','FunsExternal_Template.lean','TypesExternal_Template.lean'])+'\n')
