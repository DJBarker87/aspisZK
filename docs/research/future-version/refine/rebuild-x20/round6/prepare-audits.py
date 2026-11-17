import json,gzip,importlib.util,hashlib,subprocess,re
from pathlib import Path
R=Path('docs/research/future-version/refine');D=R/'rebuild-x20/round6';plan=json.loads((D/'source-plan.json').read_text());nodes=plan['nodes'];nodes.update({'bound:'+r['module']:r for r in list(nodes.values()) if 'bound:'+r['module'] not in nodes});gates=json.loads((R/'rebuild-x20/round5/module-gates.json').read_text());wanted={r['module'] for r in gates if r['axiom_gate'] in ['NO_INDEPENDENT_RECORDED_AXIOM_DECLARATION','MISSING_BASELINE']};wanted|={'AspisParserRowShapes','AspisRRObligationChronologicalProvider','AspisRRObligationConditionalTableLaw','AspisRRObligationOperationalRealization','AspisRRObligationSourcePaths','AspisRRObligationDecoderPaths','AspisRR23Observers','AspisRR23Targets','AspisRRObligationPublicHybridLaw','AspisPoolSeedCreationTrace','AspisWeightsRowJoin','AspisPayoutModel','contracts.SdkTypeModels_poolPubkeyEq'}
spec=importlib.util.spec_from_file_location('a',R/'rebuild-x20/tools/check_import_resolution.py');a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
land={m:nodes['bound:'+m]['path'] for m in wanted};candidates={m:[] for m in wanted}
for p in sorted(R.rglob('*.json')):
 if p.name.startswith('REBUILD-X20') or 'rebuild-x20' in p.parts:continue
 try:v=json.loads(p.read_text())
 except ValueError:continue
 for pointer,row in a.walk_json(v,land):
  m=row['module'];lp=row.get('LEAN_PATH');ex=row.get('exit',row.get('exit_code'))
  if not lp or '$' in lp or '/x20/' in lp or '/rebuild-x20/' in lp or str(ex).strip() not in ['0','None']:continue
  h=row.get('source_sha256',row.get('source-sha256',row.get('sha256')))
  if isinstance(h,str):
   hit=re.search(r'[0-9a-f]{64}',h);h=hit[0] if hit else None
  expected=nodes['bound:'+m]['source_sha256']
  if h and h!=expected:continue
  source_candidates=sorted({token.removesuffix('.new').replace('$W',a.W) for text in a.strings(row) for token in re.findall(r'[\w$./-]+\.lean(?:\.new)?',text) if token.removesuffix('.new').endswith('/'+m.replace('.','/')+'.lean') and (token.startswith(a.W+'/') or token.startswith('$W/'))})
  candidates[m].append(dict(source_candidates=source_candidates,module=m,record=str(p),pointer=pointer,attempt=row.get('attempt'),source_sha256=h,LEAN_PATH=lp,expected_source_sha256=expected))
# Prefer explicit source-hash evidence; keep all candidate provenance to diagnose unrecoverable records.
for m,rs in candidates.items():rs.sort(key=lambda r:(r['source_sha256'] is None,r['record'],r['pointer']))
(D/'old-environment-candidates.json').write_text(json.dumps(candidates,indent=2)+'\n')
# Per-observation resolution evidence from the exact source whose hash is in each landing receipt.
findings=json.loads((R/'rebuild-x20/round5/axiom-findings.json').read_text());observations=[]
for f in findings:
 for v in f['baseline_variants']:
  for rec in v['records']:
   if 'choice' not in rec['axioms']:continue
   owner='AspisPayoutModel' if f['declaration'].startswith('AspisPayout.') else 'contracts.SdkTypeModels_poolPubkeyEq';n=nodes['bound:'+owner];b=subprocess.check_output(['git','show',plan['revision']+':'+n['path']]);assert hashlib.sha256(b).hexdigest()==rec['source_sha256']
   opens=[dict(line=i,text=l) for i,l in enumerate(b.decode().splitlines(),1) if l.startswith('open ') and 'Classical' in l.split()]
   assert opens
   observations.append(dict(module=f['module'],declaration=f['declaration'],record=rec,source_path=n['path'],source_sha256=hashlib.sha256(b).hexdigest(),open_Classical=opens,resolved_constant='Classical.choice',rule='Exact recorded-source hash and open Classical in that source; binding ruling 2(c).'))
(D/'choice-per-observation.json').write_text(json.dumps(observations,indent=2)+'\n')
print('old env candidates',len(candidates),'recoverable',sum(bool(rs) for rs in candidates.values()),'choice observations',len(observations))
