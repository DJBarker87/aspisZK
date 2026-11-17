from pathlib import Path
import json,re,hashlib,subprocess
R=Path('docs/research/future-version/refine/STATE-REKEY-X21-20261117');D=R/'round2';L=Path('docs/research/future-version/lean/refine');status='Status: target not yet established'
def sha(b):return hashlib.sha256(b).hexdigest()
def save(n,v):(D/n).write_text(json.dumps(v,indent=2)+'\n')
mods={str(p.relative_to(L))[:-5].replace('/','.'):p for p in L.rglob('*.lean')}
graph={m:[x for x in re.findall(r'^import\s+([\w.]+)',p.read_text(),re.M) if x in mods] for m,p in mods.items()}
root='AspisStateTerminalBounds9';affected={root}
while True:
 n=affected|{m for m,im in graph.items() if any(x in affected for x in im)}
 if n==affected:break
 affected=n
assert affected=={root},affected
order=[]
def visit(m):
 if m in order:return
 for x in graph[m]:visit(x)
 order.append(m)
visit(root)
known=json.loads((R/'PREFLIGHT.json').read_text())['verified_dependencies']
for r in json.loads((R/'RESULTS.json').read_text()):
 if r['result']=='PASSED':known[r['module']]=r
for r in json.loads(Path('docs/research/future-version/refine/REKEY-X21-20261117-round5b/COMPILES.json').read_text()):
 assert r['exit']==0
 known[r['module']]=r
expected={}
for m in order:
 p=mods[m];h=sha(p.read_bytes());k=known[m];assert k['source_sha256']==h,(m,h,k['source_sha256'])
 expected[m]={'source':str(p),'source_sha256':h,'object_sha256':k['object_sha256'],'overlay':'state-rekey' if m.startswith('AspisState') and m!=root else 'p0/rekey','imports':graph[m]}
save('PLAN.json',{'status':status,'revision':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),'root':root,'STATE_importers':[],'all_importers':sorted(affected-{root}),'repository_dependency_order':order,'modules':expected})
s=mods[root].read_text();base=subprocess.check_output(['git','show','eeedfc7d0bc:'+str(mods[root])],text=True);assert base==s
sigs={m[1]:s[m.start():s.index(':=',m.end())] for m in re.finditer(r'^(?:(?:noncomputable|private|protected) )?(?:def|theorem) (\w+)\b',s,re.M)}
save('SIGNATURES.json',{'status':status,'baseline':'eeedfc7d0bc','old_sha256':sha(base.encode()),'new_sha256':sha(s.encode()),'changed_signatures':[],'binder_exception_used':False,'declarations':[{'name':n,'before':v,'after':v} for n,v in sigs.items()]})
(D/'SIGNATURE-DIFF.patch').write_text('')
(D/'EXTRACT-SIGNATURES.py').write_text(Path(__file__).read_text())
