# Status: target not yet established
from pathlib import Path
import json,hashlib,base64
w=Path('/home/dombarker/project-offloads/future-version-20261111');f=w/'f3f'
expected={'F3F-vdep-2/artifacts/aspis_r1_cost_probe_program.so':'6d0b85c5bb502d86264b6092a17b0e0114169a4159369ae8ef1b420b1abf5806','F3F-pdep-1/artifacts/aspis_pool.so':'ef97f4f224d8ab2c654f94b4e5718e5ab01fc6f5a8109e345809c63af72d6a3e','F3F-vaspis-dep-1/artifacts/aspis_r1_cost_probe_program.so':'ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9'}
for rel,h in expected.items():assert hashlib.sha256((f/'out'/rel).read_bytes()).hexdigest()==h,rel
reports={}
for d in sorted((f/'runs').iterdir()):
 if not (d/'report.json').exists():continue
 report=json.loads((d/'report.json').read_text());assert report['status']=='EQUAL';reports[d.name]=report['totals']
 for mode in ['flip','drop']:
  p=json.loads((d/f'report-{mode}.json').read_text());assert p['status']=='DIFFERENT';assert any(r.get('first_difference') for r in p['runs'])
 if d.name.startswith('replay-'):
  runs=json.loads((d/'sbf/runs.json').read_text())['runs'];assert len(runs)==report['totals']['compared']
  for r in runs:
   assert r['instrumented']['error'] is None and r['deployed']['error'] is None,r['name']
   assert r['host_input']=='written'
   nodes=[]
   for l in r['instrumented']['logs']:
    if l.startswith('Program data: '):
     fields=[base64.b64decode(x) for x in l[14:].split(' ')]
     if fields[0] in [b'F3P',b'F3N',b'F3S']: nodes.append(l)
   assert not nodes,(r['name'],len(nodes))
assert reports['verifier']['compared']==66
assert reports['pool']['compared']==12 and reports['pool']['runs']==14
summary={'status':'Status: target not yet established','source':'d634ff96a62d499a5d9553e1fef4983efbc4b9ef','reports':reports,'all_reference_ELFs_reproduced':True,'extra_settlements_Pool_tree_records':0}
(f/'summary.json').write_text(json.dumps(summary,indent=1)+'\n');print(json.dumps(summary,indent=1))
