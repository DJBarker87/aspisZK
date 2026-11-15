# Status: target not yet established
import json,hashlib,os,gzip
from pathlib import Path
w=Path('/home/dombarker/project-offloads/future-version-20261111'); f=w/'f3f'; d=f/'specs-r2i';d.mkdir(exist_ok=True)
sets=[('r2i',w/'r2i/results/litesvm-final-1')]
manifest={'aspis':[],'pin2':[]}; rows=[]
for label,root in sets:
 for result in sorted((root/'round').glob('*.rust')):
  spec=root/'specs/round'/result.with_suffix('.spec.json').name
  if not spec.exists(): spec=Path(str(spec)+'.gz')
  assert spec.exists(),spec
  data=gzip.decompress(spec.read_bytes()) if spec.suffix=='.gz' else spec.read_bytes()
  s=json.loads(data); verifier=(s.get('verifier') or {}).get('program')
  if 'result ok\n' not in result.read_text() or not verifier: continue
  group='aspis' if s['pool_program'].startswith('4hx') else 'pin2'; name=label+':'+s['name'];s['name']=name
  p=d/(name.replace(':','-')+'.json');tmp=p.with_suffix('.new');tmp.write_text(json.dumps(s)+'\n');os.replace(tmp,p);manifest[group].append(str(p))
  rows.append({'name':name,'group':group,'spec':str(spec),'spec_sha256':hashlib.sha256(spec.read_bytes()).hexdigest(),'uncompressed_spec_sha256':hashlib.sha256(data).hexdigest(),'prior_result':str(result),'prior_result_sha256':hashlib.sha256(result.read_bytes()).hexdigest()})
for g,v in manifest.items(): (d/(g+'.json')).write_text(json.dumps(v,indent=1)+'\n')
(d/'inventory.json').write_text(json.dumps({'status':'Status: target not yet established','settlements':rows},indent=1)+'\n')
print('Status: target not yet established');print({g:len(v) for g,v in manifest.items()})
