"""Select exact final-source receipts and audit the single imported axioms run.
Run locally after copying r35-compiles.json to P3-JOIN-R35-COMPILES.json.
"""
from pathlib import Path
import json,hashlib,re,sys,subprocess
root=Path('docs/research/future-version');rec=root/'refine'
rows=json.loads((rec/'P3-JOIN-R35-COMPILES.json').read_text())
revisions={r['source_revision']:subprocess.check_output(['git','rev-parse',r['source_revision']],text=True).strip() for r in {r['source_revision']:r for r in rows}.values()}
for r in rows:r['source_revision_resolved']=revisions[r['source_revision']]
(rec/'P3-JOIN-R35-COMPILES.json').write_text(json.dumps(rows,indent=2)+'\n')
(rec/'P3-JOIN-R35-SOURCE-REVISIONS.json').write_text(json.dumps(revisions,indent=2)+'\n')
newmods=json.loads((rec/'P3-JOIN-R35-MODULES.json').read_text())
oldmods=[x['module'] for x in json.loads((rec/'P3-JOIN-R34-FINAL.json').read_text())['final']]
mods=sorted(set(newmods+oldmods))
final=[];missing=[]
for n in mods:
 p=root/'lean/refine'/(n+'.lean');sha=hashlib.sha256(p.read_bytes()).hexdigest()
 good=[r for r in rows if Path(r['target']).stem==n and r['sha256']==sha and r['exit']==0 and 'sorryAx' not in json.dumps(r) and '/p0/parse/objs-x20:' in r.get('LEAN_PATH','') and '/x6/objs' not in r.get('LEAN_PATH','')]
 if not good:missing.append(n);continue
 r=good[-1]
 final.append(dict(module=n,sha256=sha,successful_attempt=r['attempt'],exit=0,LEAN_PATH=r['LEAN_PATH']))
if missing:print('Missing final source receipts:',missing);raise SystemExit(1)
audit=next(r for r in reversed(rows) if Path(r['target']).stem=='AspisPinnedRound35Audit' and r['exit']==0)
output=audit['receipt_files']['stdout.log']
dep_audit=next(r for r in reversed(rows) if Path(r['target']).stem=='AspisPinnedRound34Audit' and r['exit']==0)
dep_output=dep_audit['receipt_files']['stdout.log']
allowed={'propext','Classical.choice','Quot.sound'};audits=[];bad=[]
for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",output,re.S):
 axioms=[x.strip() for x in (m[3] or '').replace('\n',' ').split(',') if x.strip()]
 entry=dict(theorem=m[1],axioms=axioms)
 audits.append(entry)
 if set(axioms)-allowed:bad.append(entry)
expected=json.loads((rec/'P3-JOIN-R35-STATEMENTS.json').read_text())
assert {e['name'] for e in expected}=={a['theorem'] for a in audits},'Audit declaration set mismatch'
assert not bad,bad
dep_entries=[]
for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",dep_output,re.S):
 axioms=[x.strip() for x in (m[3] or '').replace('\n',' ').split(',') if x.strip()]
 assert not set(axioms)-allowed,(m[1],axioms)
 dep_entries.append(dict(theorem=m[1],axioms=axioms))
assert 'sorryAx' not in output and 'ofReduceBool' not in output
(rec/'P3-JOIN-R35-FINAL.json').write_text(json.dumps(dict(source_revision=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),source_identity='Final-source hashes compiled after merging future-version in fresh p0/parse/objs-x20; see each receipt for source revision and full X20 path',final=final),indent=2)+'\n')
(rec/'P3-JOIN-R35-AXIOMS.json').write_text(json.dumps(dict(attempt=audit['attempt'],allowed=sorted(allowed),audits=audits,dependency_audit_attempt=dep_audit['attempt'],dependency_audits=dep_entries,unexpected=bad),indent=2)+'\n')
print(len(final),'final-source modules;',len(audits),'new and',len(dep_entries),'dependency clean theorem audits')

metrics=[]
for r in rows:
 t=r['receipt_files']['time.log']
 def field(pattern):
  m=re.search(pattern,t)
  assert m,(r['attempt'],pattern)
  return m[1]
 wall=field(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): ([^\n]+)')
 sec=0.0
 for part in wall.strip().split(':'):sec=60*sec+float(part)
 rss=int(field(r'Maximum resident set size \(kbytes\): (\d+)'))
 swaps=int(field(r'Swaps: (\d+)'))
 limits=r['receipt_files']['limits.txt']
 assert 'memory.max 8589934592' in limits and 'memory.swap.max 0' in limits
 metrics.append(dict(module=Path(r['target']).stem,attempt=r['attempt'],sha256=r['sha256'],source_revision=r['source_revision'],exit=r['exit'],wall=wall,wall_seconds=sec,peak_RSS_KiB=rss,swaps=swaps))
summary=dict(attempts=len(metrics),exit_counts={str(e):sum(x['exit']==e for x in metrics) for e in sorted({x['exit'] for x in metrics})},max_RSS=max(metrics,key=lambda x:x['peak_RSS_KiB']),max_wall=max(metrics,key=lambda x:x['wall_seconds']),total_swaps=sum(x['swaps'] for x in metrics),targets=metrics)
(rec/'P3-JOIN-R35-METRICS.json').write_text(json.dumps(summary,indent=2)+'\n')
print('max RSS',summary['max_RSS']['peak_RSS_KiB'],'KiB; max wall',summary['max_wall']['wall'],'; swaps',summary['total_swaps'])
