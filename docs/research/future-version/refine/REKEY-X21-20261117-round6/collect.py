from pathlib import Path
import json,re,hashlib,subprocess
R=Path(__file__).parent;B=R.parent;L=Path('docs/research/future-version/lean/refine');W='/home/dombarker/project-offloads/future-version-20261111';host='dombarker@100.108.41.90'
def remote(p):return subprocess.check_output(['ssh','-o','BatchMode=yes',host,'cat '+W+'/p0/rekey/'+p])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
rows=json.loads(remote('r6-results.json'));(R/'COMPILES.json').write_text(json.dumps(rows,indent=2)+'\n')
plan=json.load(open(R/'PLAN.json'));assert len(rows)==len(plan['order']);assert all(r['exit']==0 for r in rows)
previous={}
for dirname in ['REKEY-X21-20261117-receipts','REKEY-X21-20261117-round2']:
 for f in sorted((B/dirname).glob('[0-9]*.json')):
  r=json.load(open(f))
  if r.get('exit')==0:previous[r['module']]={**r,'evidence_file':str(f)}
for name in ['AspisPaymentCommonAgreement','AspisPaymentPublicAgreement','AspisPaymentRequestAgreement']:
 f=B/'REKEY-X21-20261117-round4'/(name+'.json');r=json.load(open(f));assert r['exit']==0;previous[name]={**r,'evidence_file':str(f)}
f=B/'REKEY-X21-20261117-round5b/COMPILES.json'
for r in json.load(open(f)):previous[r['module']]={**r,'evidence_file':str(f)}
for r in rows:previous[r['module']]={**r,'evidence_file':str(R/'COMPILES.json')}
manifest=json.load(open(B/'REKEY-X21-20261117-receipts/CLOSURE.json'))['order'];assert len(manifest)==233
accepted=[]
for m in manifest:
 r=previous[m];assert r['exit']==0;assert sha(L/(m.replace('.','/')+'.lean'))==r['source_sha256'],m
 assert not any(bad in r['axioms_log'] for bad in ['sorryAx','ofReduceBool'])
 accepted.append({k:r[k] for k in ['module','source_sha256','object_sha256','attempt','evidence_file']})
(R/'TALLY.json').write_text(json.dumps(dict(clean=233,total=233,blocked=[],fresh_round6=len(rows),reused=233-len(rows),modules=accepted),indent=2)+'\n')
known={};logical={'propext','Classical.choice','Quot.sound'}
for p in B.glob('**/AXIOMS.json'):
 if p.parent==R:continue
 try:known.update({r['axiom']:r for r in json.load(open(p))['external_axioms']})
 except (KeyError,TypeError):pass
for p in B.glob('**/TRUST-ADDITIONS.json'):
 known.update({r['axiom']:r for r in json.load(open(p))['external_axioms']})
seen=set()
for r in rows:
 assert sha(L/(r['module'].replace('.','/')+'.lean'))==r['source_sha256']
 assert 'Swaps: 0' in r['receipt']['time.log'];assert 'memory.swap.max 0' in r['receipt']['limits.txt']
 for names in re.findall(r'depends on axioms: \[([^]]*)\]',r['axioms_log']):seen.update(x.strip() for x in names.split(',') if x.strip())
assert not seen-logical-set(known),seen-logical-set(known)
(R/'AXIOMS.json').write_text(json.dumps(dict(logical_axioms=sorted(seen&logical),external_axioms=[known[n] for n in sorted(seen-logical)],new_unmapped_axioms=[],attribution='Exact sealed-X21 declaration and trust-row attribution reused from accepted prior records'),indent=2)+'\n')
table=['| Module | Exit | Wall | Peak RSS KiB | Swaps |','| --- | ---: | --- | ---: | ---: |']
for r in rows:
 t=r['receipt']['time.log'];wall=re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (\S+)',t)[1];rss=re.search(r'Maximum resident set size \(kbytes\): (\d+)',t)[1]
 table.append(f'| {r["module"]} | 0 | {wall} | {rss} | 0 |')
(R/'RESOURCE-TABLE.md').write_text('\n'.join(table)+'\n')
print('233/233 clean; fresh',len(rows),'external axioms',len(seen-logical))
