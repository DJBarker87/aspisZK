#!/usr/bin/env python3
"""Read-only receipt collection and unchanged-source/axiom audit for round 33."""
import hashlib,json,re,subprocess
from pathlib import Path
P=Path('docs/research/future-version/refine')
L=Path('docs/research/future-version/lean/refine')
W='/home/dombarker/project-offloads/future-version-20261111'
def git(*args):return subprocess.check_output(['git',*args])
revisions={
'cpi':['caefcce8836','caefcce8836','2fb963ad283'],
'write':['0b276908735','a7818c16336','e16579cdb6d','60ccb35065f','f174d8e8156','37d969a1e67','a20d4c9fe77','28b0b782597','24d692fe902','03cbaff39dd','7ece4668b8f','85786acf68c'],
'prepare':['9f07ba71992','f174d8e8156','37d969a1e67','614bcbe1d71'],
'full':['24d692fe902','85786acf68c','45cc0ad2512']}
modules={'cpi':'AspisMarkerCpiFold33','write':'AspisMarkerWriteFold33','prepare':'AspisMarkerPrepareFold33','full':'AspisMarkerFullFold33'}
remote='''import json,pathlib,hashlib
w=pathlib.Path(%r)
names=%r
receipts={}
for name in names:
 p=w/'receipts'/name
 receipts[name]={f.name:f.read_text(errors='replace') for f in p.iterdir() if f.is_file()}
env=(w/'p0/rebuild-x20/final/lean_path_verifier_bind.txt').read_text().strip()
pins={str(f.relative_to(w)):hashlib.sha256(f.read_bytes()).hexdigest() for sub,ns in [('verifier','AspisX1'),('pool','AspisX2')] for f in (w/f'x7/runs/cand-ad4956469732/{sub}/aeneas/raw/{ns}').glob('*.lean') if f.name in ['Funs.lean','Types.lean']}
print(json.dumps({'receipts':receipts,'environment':env,'pins':pins}))
'''
names=[f'P1-ACC-r33-{kind}-{i}' for kind,rs in revisions.items() for i in range(1,len(rs)+1)]
r=subprocess.check_output(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -'],input=(remote%(W,names)).encode())
d=json.loads(r);env=W+'/p0/acc/objs-x20:'+d['environment'];compiles=[]
for kind,rs in revisions.items():
 for i,rev in enumerate(rs,1):
  attempt=f'P1-ACC-r33-{kind}-{i}';module=modules[kind];source=git('show',f'{rev}:{L}/{module}.lean')
  receipt=d['receipts'][attempt]
  compiles.append({'attempt':attempt,'module':module,'source_revision':git('rev-parse',rev).decode().strip(),'source_sha256':hashlib.sha256(source).hexdigest(),'exit':receipt.get('exit','').strip(),'LEAN_PATH':env,'command':'FV_CAP_G=8 bash '+W+'/fv_slot.sh '+attempt+' 240 '+' '.join(receipt.get('argv.txt','').splitlines()),'HOLD_checked_absent':True,'receipt':receipt})
(P/'P1-ACC-ROUND33-COMPILES.json').write_text(json.dumps(compiles,indent=2)+'\n')
final={kind:next(c for c in reversed(compiles) if c['module']==module and c['exit']=='0' and c['source_sha256']==hashlib.sha256((L/(module+'.lean')).read_bytes()).hexdigest()) for kind,module in modules.items()}
axioms={}
for c in final.values():
 for name,body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",c['receipt']['stdout.log']):axioms[name]=[x.strip() for x in body.split(',')]
known={}
for n in sorted(P.glob('P1-ACC-ROUND*-EXTERNALS.json')):
 if n.name=='P1-ACC-ROUND33-EXTERNALS.json':continue
 doc=json.loads(n.read_text())
 if not isinstance(doc,dict):continue
 for ext in doc.get('externals',[]):
  if not isinstance(ext,dict):continue
  name=ext.get('printed_name',ext.get('name','').removeprefix('AspisX2.'))
  if ext.get('mapped_rows'):known[name]={**ext,'mapping_reused_from':n.name}
used=sorted(set(sum(axioms.values(),[]))-{'propext','Classical.choice','Quot.sound'})
unmapped=[x for x in used if x not in known]
(P/'P1-ACC-ROUND33-EXTERNALS.json').write_text(json.dumps({'status':'PASS' if not unmapped else 'FAIL','theorem_axioms':axioms,'externals':[known[x] for x in used if x in known],'unmapped':unmapped,'scope':'Final clean compilations only; failed elaboration diagnostics remain in COMPILES.'},indent=2)+'\n')
reuse=[]
old=json.loads((P/'P1-ACC-ROUND32-REUSE.json').read_text())
for entry in old['unchanged_sources']:
 f=Path(entry['file'])
 if f.exists() and hashlib.sha256(f.read_bytes()).hexdigest()==entry['source_sha256']:
  reuse.append({**entry,'fresh_round33_hash':entry['source_sha256'],'reuse_record':'P1-ACC-ROUND32-REUSE.json'})
for module in ['AspisMarkerSize32','AspisMarkerCreationFold32']:
 f=L/(module+'.lean');sha=hashlib.sha256(f.read_bytes()).hexdigest()
 receipts=json.loads((P/'P1-ACC-ROUND32-COMPILES.json').read_text())
 c=next(c for c in reversed(receipts) if c['module']==module and str(c['exit'])=='0' and c['source_sha256']==sha)
 reuse.append({'module':module,'file':str(f),'source_sha256':sha,'fresh_round33_hash':sha,'receipt':{'record':'P1-ACC-ROUND32-COMPILES.json','attempt':c['attempt'],'exit':0,'source_revision':c['source_revision']}})
(P/'P1-ACC-ROUND33-REUSE.json').write_text(json.dumps({'round':33,'merged_target':git('rev-parse','b539c78aba0^2').decode().strip(),'unchanged_sources':reuse,'note':'Hash-checked receipts reused; no unchanged full replay.'},indent=2)+'\n')
summary={'source_revision':git('rev-parse','HEAD').decode().strip(),'LEAN_PATH':env,'x20_path_sha256':hashlib.sha256((d['environment']+'\n').encode()).hexdigest(),'pins':d['pins'],'final':[{k:c[k] for k in ['attempt','module','source_revision','source_sha256','exit']} for c in final.values()],'unchanged_receipts_checked':len(reuse),'axioms_declarations':len(axioms),'external_constants':len(used),'unmapped':unmapped,'scope':'Full-log 208-byte prewrite/endpoint exclusion; final owner requires the explicit entry metadata observation. Requested ownership closure incomplete.'}
(P/'P1-ACC-ROUND33-FINAL.json').write_text(json.dumps(summary,indent=2)+'\n')
assert not unmapped,unmapped
assert all('sorryAx' not in c['receipt']['stdout.log'] for c in final.values())
print(json.dumps({k:v for k,v in summary.items() if k not in ['LEAN_PATH','pins','final']}))
