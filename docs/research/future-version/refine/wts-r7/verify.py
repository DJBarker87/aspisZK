"""Read-only verification of the committed Round-7 graph/compile evidence."""
from pathlib import Path
import hashlib,json,re
D=Path(__file__).resolve().parent
R=D.parent
rows=json.loads((R/'P2-WTS-20261116-R7-DEPENDENCIES.json').read_text())
receipts=json.loads((R/'P2-WTS-20261116-R7-COMPILES.json').read_text())
g={}
graph=D/'import-graph.tsv'
for line in graph.read_text().splitlines():
 m,_,i=line.partition('\t');g.setdefault(m,set()).update([i] if i else [])
for r in rows:
 todo=[r['module']];cl=set()
 while todo:
  m=todo.pop()
  if m in cl:continue
  assert m in g,m
  cl.add(m);todo.extend(g[m])
 t=r['tool_output']
 assert t['graph_sha256']==hashlib.sha256(graph.read_bytes()).hexdigest()
 assert r['closure_count']==len(cl)
 assert t['closure_modules_sha256']==hashlib.sha256(('\n'.join(sorted(cl))+'\n').encode()).hexdigest()
 assert r['reaches_R0P_Core']==('R0P.Core' in cl)
 path=t['path_to_R0P_Core']
 if path:
  assert path[0]==r['module'] and path[-1]=='R0P.Core'
  assert all(b in g[a] for a,b in zip(path,path[1:]))
 src=R.parent/'lean/refine'/(r['module']+'.lean')
 assert hashlib.sha256(src.read_bytes()).hexdigest()==r['sha256']
 assert set(re.findall(r'^import\s+(\S+)',src.read_text(),re.M))==g[r['module']]-{'Init'}
 if r['action']=='recompile':
  matches=[c for c in receipts if c['kind']=='compile' and c['module']==r['module'] and c['exit']==0]
  assert len(matches)==1,r['module']
  assert matches[0]['sha256']==r['sha256']
# Dependency order among the newly compiled modules.
compiled=[c for c in receipts if c['kind']=='compile' and c['exit']==0]
pos={c['module']:i for i,c in enumerate(compiled)}
for m,i in pos.items():
 assert all(pos[n]<i for n in g[m] if n in pos)
for c in receipts:
 assert c['exit']==0,c['attempt']
 paths=c['LEAN_PATH'].split(':')
 assert paths[0].endswith('/p0/wts/objs') and paths[1].endswith('/p0/bind/objs')
 assert next(i for i,x in enumerate(paths) if x.endswith('/p0/bind/objs'))<next(i for i,x in enumerate(paths) if x.endswith('/x6/objs'))
 assert c['swaps']=='0'
 limits=c['receipt']['limits.txt']
 assert 'memory.max 8589934592\n' in limits and 'memory.swap.max 0\n' in limits
 assert c['wall'] and c['peak_RSS_KiB']
 assert not re.search(r'\b(sorryAx|ofReduceBool)\b',c['receipt']['stdout.log'])
assert len(rows)==73 and sum(r['remaining_67'] for r in rows)==67
assert len(compiled)==50 and sum(r['action']=='no_recompile_needed' for r in rows)==17
assert {c['module'] for c in receipts if c['kind']=='final-audit'}=={'AspisWeightsRound5Audit','AspisWeightsHweights'}
print('Verified: 73 committed hashes/imports, 67 decisions, 50 serial recompiles, 17 unaffected, exact graph closure evidence, bind-first paths, resource receipts, two final audits.')
