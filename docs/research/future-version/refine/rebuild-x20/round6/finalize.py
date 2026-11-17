import json,gzip,re,hashlib,collections
from pathlib import Path
D=Path('docs/research/future-version/refine/rebuild-x20/round6');P=D.parent/'round5';plan=json.loads((D/'source-plan.json').read_text());rows=json.load(gzip.open(D/'replay-receipts.json.gz','rt'))['results'];audits=json.load(gzip.open(D/'audit-receipts.json.gz','rt'));comparisons=json.load(gzip.open(D/'axiom-comparisons.json.gz','rt'));pairs=json.loads((P/'external-map-verified.json').read_text());S={'propext','Classical.choice','Quot.sound'}
oldrows=json.load(gzip.open(P/'replay-receipts.json.gz','rt'))['results']+json.load(gzip.open(P/'delta-receipts.json.gz','rt'))['results'];blocked={r['universe']+':'+r['module']:r for r in oldrows if r['status']=='blocked'};by={r['universe']+':'+r['module']:r for r in rows};blockedresult=[dict(context=k,module=r['module'],old_status='blocked',current_status=by[k]['status'],exit=by[k].get('exit'),attempt=by[k].get('attempt'),source_sha256=by[k]['source_sha256']) for k,r in blocked.items()];assert len(blockedresult)==255
(D/'blocked-context-results.json').write_text(json.dumps(blockedresult,indent=2)+'\n')
focus=[]
for m in ['AspisStage2TransportOCASix','AspisStage2TransportOCASeven','AspisStage2TransportOCALib']:
 r=by['bound:'+m];cs=[c for c in comparisons if c['module']==m];focus.append(dict(module=m,compile_status=r['status'],exit=r.get('exit'),attempt=r.get('attempt'),source_sha256=r['source_sha256'],LEAN_PATH=r.get('LEAN_PATH'),axioms_equal=bool(cs) and all(c['gate']=='PASS' and all(not v['extra'] and not v['missing'] for v in c['baseline_variants']) for c in cs),comparisons=cs))
(D/'oca-focused-results.json').write_text(json.dumps(focus,indent=2)+'\n')
used={n for c in comparisons for n in c['actual']}-S;externals=[]
for n in sorted(used):
 ps=[p for p in pairs if p['new_name']==n];externals.append(dict(name=n,trust_rows=[dict(program=p['program'],row=p['x19_row'].get('verifier_trust_row' if p['program']=='verifier' else 'pool_trust_row'),source=p['raw_source_line']) for p in ps],map_record='../round5/external-map-verified.json',verified=bool(ps) and all(p['same_external_verified'] for p in ps)))
(D/'observed-externals-trust-rows.json').write_text(json.dumps(externals,indent=2)+'\n')
# Every fresh nonzero's complete bytes, plus retained unchanged failures.
parts=['# Round 6 non-zero Lean exits\n']
for r in rows+audits:
 if r.get('exit',0)==0:continue
 parts+=['\n## '+r['module']+' — exit '+str(r['exit'])+ (' (unchanged round 5 receipt reused)' if r.get('reused_failure_evidence') else '')+'\n']
 for key in ['stdout.log','stderr.log','time.log','exit']:
  parts+=['\n'+key+'\n```text\n'+r['receipt'].get(key,'')+'```\n']
(D/'compiler-errors.md').write_text(''.join(parts))
recovery=json.loads((D/'old-recovery.json').read_text());wanted={r['module']:r['axiom_gate'] for r in json.loads((P/'module-gates.json').read_text()) if r['axiom_gate'] in ['NO_INDEPENDENT_RECORDED_AXIOM_DECLARATION','MISSING_BASELINE']};oldsummary=[]
for m,why in wanted.items():
 r=next(x for x in recovery if x['module']==m);oldsummary.append(dict(module=m,round5_gap=why,round6_recovery=r))
(D/'missing-baseline-results.json').write_text(json.dumps(oldsummary,indent=2)+'\n')
print('blocked',collections.Counter(r['current_status'] for r in blockedresult));print('OCA',[(r['module'],r['exit'],r['axioms_equal']) for r in focus]);print('old baselines',collections.Counter('recovered' if r['round6_recovery'].get('exit')==0 else 'unrecovered' for r in oldsummary))
