from pathlib import Path
import subprocess,json,re,hashlib
R=Path(__file__).parent;L=Path('docs/research/future-version/lean/refine');W='/home/dombarker/project-offloads/future-version-20261111';host='dombarker@100.108.41.90'
def remote(p):return subprocess.check_output(['ssh','-o','BatchMode=yes',host,'cat '+W+'/p0/rekey/'+p])
rounds=['r5d','r5e','r5f','r5g','r5h','r5i','r5j','r5k','r5l'];allrows=[]
# Associate shorthand controller labels with exact committed source revisions by hash.
revs=subprocess.check_output(['git','rev-list','d646580ed85^..HEAD']).decode().splitlines()
for rr in rounds:
 rows=json.loads(remote(rr+'-results.json'))
 for row in rows:
  row['controller_source_revision']=row['source_revision'];p=L/(row['module'].replace('.','/')+'.lean')
  matches=[]
  for rev in revs:
   b=subprocess.check_output(['git','show',rev+':'+str(p)])
   if hashlib.sha256(b).hexdigest()==row['source_sha256']:matches.append(rev)
  assert matches,(rr,row['module']);row['source_revision']=matches[-1];row['provenance']='exact committed source revision verified by sha256; controller shorthand retained separately'
 allrows+=rows
 (R/(rr+'-COMPILES.json')).write_text(json.dumps(rows,indent=2)+'\n')
 (R/(rr+'-RUNNER.py')).write_bytes(remote(rr+'-run.py'))
final={r['module']:r for r in allrows if r['exit']==0}
order=json.loads((R/'CLOSURE.json').read_text())['order'];assert set(order)==set(final)
for m in order:
 r=final[m];assert hashlib.sha256((L/(m.replace('.','/')+'.lean')).read_bytes()).hexdigest()==r['source_sha256']
 assert 'sorryAx' not in r['axioms_log']+r['compile_log']
 assert 'memory.swap.max 0' in r['receipt']['limits.txt']
 assert 'Swaps: 0' in r['receipt']['time.log']
(R/'COMPILES.json').write_text(json.dumps([final[m] for m in order],indent=2)+'\n')
known={};logical={'propext','Classical.choice','Quot.sound'}
for p in Path('docs/research/future-version/refine').glob('**/AXIOMS.json'):
 if p.parent==R:continue
 try:
  a=json.load(open(p));known.update({r['axiom']:r for r in a['external_axioms']})
 except (KeyError,TypeError):pass
for p in Path('docs/research/future-version/refine').glob('**/TRUST-ADDITIONS.json'):
 a=json.load(open(p));known.update({r['axiom']:r for r in a['external_axioms']})
seen=set()
for r in final.values():
 for names in re.findall(r'depends on axioms: \[([^]]*)\]',r['axioms_log']):seen.update(x.strip() for x in names.split(',') if x.strip())
unknown=seen-logical-set(known);assert not unknown,unknown
(R/'AXIOMS.json').write_text(json.dumps(dict(logical_axioms=sorted(seen&logical),external_axioms=[known[n] for n in sorted(seen-logical)],new_unmapped_axioms=[],attribution='reused exact sealed-X21 external declaration/trust-row mappings from prior committed AXIOMS.json records'),indent=2)+'\n')
rows=['| Module | Exit | Wall | Peak RSS KiB | Swaps |','| --- | ---: | --- | ---: | ---: |']
for m in order:
 t=final[m]['receipt']['time.log'];wall=re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (\S+)',t)[1];rss=re.search(r'Maximum resident set size \(kbytes\): (\d+)',t)[1]
 rows.append(f'| {m} | 0 | {wall} | {rss} | 0 |')
(R/'RESOURCE-TABLE.md').write_text('\n'.join(rows)+'\n')
print('verified clean compiles',len(final),'external axioms',len(seen-logical))
