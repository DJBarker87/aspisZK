"""Collect final hash-matched receipts; never invokes Lean or any regression."""
from pathlib import Path
import json,re,hashlib,subprocess
rec=Path(__file__).parent;src=rec.parent/'lean/refine'
mods=json.loads((rec/'P3-JOIN-R43-ALL-MODULES.json').read_text());rs=json.loads((rec/'P3-JOIN-R43-COMPILES.json').read_text())
final=[];missing=[];axioms={};metrics=[]
allowed={'propext','Classical.choice','Quot.sound'}
def fullrev(s):return subprocess.check_output(['git','rev-parse',s],text=True).strip()
for r in rs:
 f=r['receipt_files'];time=f.get('time.log','');wall=re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (\S+)',time)
 rss=re.search(r'Maximum resident set size \(kbytes\): (\d+)',time);swap=re.search(r'Swaps: (\d+)',time)
 met=dict(attempt=r['attempt'],exit=r['exit'],target=r['target'],sha256=r['sha256'],source_revision_reported=r['source_revision'],wall=wall.group(1) if wall else None,peak_rss_kib=int(rss[1]) if rss else None,swaps=int(swap[1]) if swap else None,limits=f.get('limits.txt'),memory_events=f.get('memory_events'),scope_wall=f.get('scope_wall'),admission=f.get('admission.log'))
 try:met['source_revision_full']=fullrev(r['source_revision'])
 except subprocess.CalledProcessError:pass
 metrics.append(met)
for m in mods:
 p=src/(m+'.lean');h=hashlib.sha256(p.read_bytes()).hexdigest();matches=[r for r in rs if Path(r['target']).stem==m and r['sha256']==h and r['exit']==0]
 if not matches:missing.append(m);continue
 r=matches[-1];rev=fullrev(r['source_revision']);rel=str(p.resolve().relative_to(Path.cwd()))
 assert subprocess.check_output(['git','show',rev+':'+rel])==p.read_bytes(),(m,rev)
 out=r['receipt_files'].get('stdout.log','');assert 'sorryAx' not in out and 'ofReduceBool' not in out,m
 for name,lst in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",out,re.S):
  names={n.strip() for n in lst.split(',') if n.strip()};assert names<=allowed,(name,names)
  axioms[name]=dict(axioms=sorted(names),attempt=r['attempt'])
 for name in re.findall(r"'([^']+)' does not depend on any axioms",out):axioms[name]=dict(axioms=[],attempt=r['attempt'])
 final.append(dict(module=m,file=rel,sha256=h,source_revision=rev,successful_attempt=r['attempt'],exit=0,LEAN_PATH=r['LEAN_PATH']))
if (rec/'P3-JOIN-R43-ENV.json').exists():
 objects={r['module']:r for r in json.loads((rec/'P3-JOIN-R43-ENV.json').read_text())['objects']}
 for r in final:r.update(object=objects[r['module']]['path'],object_sha256=objects[r['module']]['sha256'],object_size=objects[r['module']]['size'])
(rec/'P3-JOIN-R43-FINAL.json').write_text(json.dumps(final,indent=2)+'\n')
(rec/'P3-JOIN-R43-METRICS.json').write_text(json.dumps(metrics,indent=2)+'\n')
(rec/'P3-JOIN-R43-AXIOMS.json').write_text(json.dumps(axioms,indent=2)+'\n')
if missing:print('MISSING:',', '.join(missing));raise SystemExit(1)
statements=json.loads((rec/'P3-JOIN-R43-DECLARATIONS.json').read_text())
assert all(s['name'] in axioms for s in statements),[s['name'] for s in statements if s['name'] not in axioms]
intervals=sorted((list(map(float,m['scope_wall'].split()))+[m['attempt']]) for m in metrics if m['scope_wall'])
assert all(a[1]<=b[0] for a,b in zip(intervals,intervals[1:])), 'Overlapping lane scopes'
assert all(m['swaps']==0 for m in metrics if m['swaps'] is not None)
assert all(m['limits'] and 'memory.swap.max 0' in m['limits'] and 'memory.max 8589934592' in m['limits'] for m in metrics)
print(len(final),'clean X20 source compiles;',len(axioms),'distinct accepted declaration audits;',len(metrics),'serial capped attempts; zero swaps')
