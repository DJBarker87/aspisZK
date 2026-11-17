#!/usr/bin/env python3
"""Evidence-only comparison; never fills a missing baseline from new objects."""
import json,gzip,re,collections,hashlib
from pathlib import Path
D=Path('docs/research/future-version/refine/rebuild-x20/round6');P=D.parent/'round5';S={'propext','Classical.choice','Quot.sound'}
plan=json.loads((D/'source-plan.json').read_text());nodes=plan['nodes'];rows=json.load(gzip.open(D/'replay-receipts.json.gz','rt'))['results'];audits=json.load(gzip.open(D/'audit-receipts.json.gz','rt'));pairs=json.loads((P/'external-map-verified.json').read_text());base=json.load(gzip.open(D/'landing-axioms.json.gz','rt'))['declarations'];prior=json.load(gzip.open(P/'axiom-comparisons.json.gz','rt'))['comparisons'];allowed=S|{p['new_name'] for p in pairs}
contexts={(r['universe'],r['module']):r for r in rows}
primary={r['module']:r for r in rows if r['landed'] and (r['universe']=='bound' or r['module'] in plan['prebinding_targets'])}
old={};current={};fresh={};cycles={};seed_inspector=None
for b in audits:
 if b['exit']:continue
 if b['kind']=='seed-diagnostic':seed_inspector=b
 for m in re.finditer(r'R6_DECL (\{.*\})',b['receipt']['stdout.log']):
  r=json.loads(m[1]);r['attempt']=b['attempt'];r['axioms']=sorted(r['axioms'])
  if b['kind']=='old-baseline':
   r['baseline_source_sha256']=b['provenance']['expected_source_sha256'];old[(r['owner'],r['name'])]=r
  else:
   u='unbound' if '/round6/unbound/out' in b['LEAN_PATH'] else 'bound';current[(u,r['name'])]=r
 for m in re.finditer(r'R6_FRESH (\{.*\})',b['receipt']['stdout.log']):fresh[json.loads(m[1])['name']]=json.loads(m[1])
 for m in re.finditer(r'R6_CYCLE_CACHE (\{.*\})',b['receipt']['stdout.log']):cycles[json.loads(m[1])['name']]=json.loads(m[1])
 for m in re.finditer(r'R6_FRESH_OLD (\{.*\})',b['receipt']['stdout.log']):
  value=json.loads(m[1]);k=('AspisPoolSeedCreationTrace',value['name']);old[k]['cached_axioms_before_fresh_walk']=old[k]['axioms'];old[k]['axioms']=sorted(value['axioms'])
choice=json.loads((D/'choice-per-observation.json').read_text());choicekeys={(r['declaration'],r['record']['record'],r['record']['pointer']) for r in choice}
weightsold=old.get(('AspisWeightsRowJoin','AspisRefine.weights_circle_coeff_0'));weightsnew=current.get(('bound','AspisRefine.weights_circle_coeff_0'));weights_same=bool(weightsold and weightsnew and weightsold['type'].encode()==weightsnew['type'].encode())
(D/'weights-printed-statement.json').write_text(json.dumps(dict(byte_identical=weights_same,old=weightsold,current=weightsnew),indent=2)+'\n')
seed=fresh.get('AspisRefine.Pool.SeedCreationCalls');diagnostic=dict(imported_cached=current.get(('bound','AspisRefine.Pool.SeedCreationCalls')),constructor_first_cache_reproduction=cycles.get('AspisRefine.Pool.SeedCreationCalls'),successful_inspector=seed_inspector['attempt'] if seed_inspector else None,external_declaration_is_axiom=bool(seed_inspector and 'axiom AspisX2.solana_system_interface.instruction.create_account_with_seed' in seed_inspector['receipt']['stdout.log']),collector_source_sha256='b39bd22253a76816ee6d24284e69674d0b491be343fd71f9ee9376833d1485f6',fresh=seed,external_present=bool(seed and 'AspisX2.solana_system_interface.instruction.create_account_with_seed' in seed['axioms']))
comparisons=[]
def compare(module,u,name,actual,oldrecords,owner,sourcehash):
 cl=nodes[u+':'+module]['class'];ps=[p for p in pairs if cl=='joint' or p['program']==cl];variants=[]
 for e in oldrecords:
  expected=set(e['axioms']);resolution=None
  if 'choice' in expected and (name,e.get('record'),e.get('pointer')) in choicekeys:expected.remove('choice');expected.add('Classical.choice');resolution='choice-per-observation.json'
  mapped=set(expected&S);errors=[];mapping={}
  for n in expected-S:
   opts={p['new_name'] for p in ps if p['old_name']==n or p['new_name']==n}
   if len(opts)!=1:errors.append(dict(name=n,reason='unresolved external map'));continue
   v=next(iter(opts));mapping[n]=v;mapped.add(v)
  extra=set(actual)-mapped;missing=mapped-set(actual);subset=False
  if missing and missing<=S and not extra and name=='AspisRefine.weights_circle_coeff_0' and weights_same:subset=True
  okay=not errors and not extra and (not missing or subset) and len(set(mapping.values()))==len(mapping)
  variants.append(dict(record=e,expected_mapped=sorted(mapped),actual=actual,extra=sorted(extra),missing=sorted(missing),external_map=mapping,choice_resolution=resolution,logical_strict_subset_accepted=subset,pass_gate=okay,errors=errors))
 unknown=set(actual)-allowed
 gate='PASS' if variants and all(v['pass_gate'] for v in variants) and not unknown else 'MISSING_BASELINE' if not variants else 'FAIL'
 comparisons.append(dict(module=module,universe=u,declaration=name,owner=owner,source_sha256=sourcehash,actual=actual,gate=gate,unknown=sorted(unknown),baseline_variants=variants))
# Preserve previous observations for exact source-context keys except modules reaudited.
investigations=set(json.loads((D/'old-environment-candidates.json').read_text()))
reaudit_keys={(r['universe'],r['module']) for r in rows if r['status']=='pass' or r['module'] in investigations}
for r in prior:
 key=(r['universe'],r['module'])
 if key not in contexts or key in reaudit_keys:continue
 row=contexts[key]
 if row['source_sha256']!=r['source_sha256']:continue
 records=[rec for v in r['baseline_variants'] for rec in v['records']]
 recovered=old.get((r['owner'],r['declaration']));ownernode=nodes.get(r['universe']+':'+r['owner'])
 if recovered and ownernode and recovered['baseline_source_sha256']==ownernode['source_sha256']:
  records.append(dict(axioms=recovered['axioms'],record='round6/audit-receipts.json.gz',attempt=recovered['attempt'],source_sha256=recovered['baseline_source_sha256'],type=recovered['type']))
 actual=r['actual']
 if r['declaration']=='AspisRefine.Pool.SeedCreationCalls' and diagnostic['external_present']:actual=sorted(seed['axioms'])
 compare(r['module'],r['universe'],r['declaration'],actual,records,r['owner'],r['source_sha256'])
for (u,module),row in contexts.items():
 if (u,module) not in reaudit_keys:continue
 requested=set(re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",row.get('receipt',{}).get('stdout.log','')))
 # For reused modules, keep the original requested declaration set from round 5.
 requested|={r['declaration'] for r in prior if r['module']==module and r['universe']==u}
 for (cu,n),item in current.items():
  if cu!=u or (item['owner']!=module and n not in requested):continue
  recovered=old.get((item['owner'],n));historical=base.get(n,[])
  if module=='AspisPoolSeedCreationTrace' and n not in requested and not historical:continue
  if n not in requested and not historical and not recovered:continue
  ownernode=nodes.get(u+':'+item['owner']);hashes={row['source_sha256']}
  if ownernode:hashes.add(ownernode['source_sha256'])
  if n=='AspisContracts.CoreArraySliceOps.sliceArrayEq':hashes.add('5bfdb2099f893a989372e82aa5a3e44f8a0db54f8a07c7e851b42db91a9674af')
  def recorded_hash(e):
   value=e.get('source_sha256');match=re.search(r'[0-9a-f]{64}',value) if isinstance(value,str) else None
   return match[0] if match else None
  exact=[e for e in historical if recorded_hash(e) in hashes];records=exact or [e for e in historical if recorded_hash(e) is None]
  if recovered and ownernode and recovered['baseline_source_sha256']==ownernode['source_sha256']:records=records+[dict(axioms=recovered['axioms'],record='round6/audit-receipts.json.gz',attempt=recovered['attempt'],source_sha256=ownernode['source_sha256'] if ownernode else row['source_sha256'],type=recovered['type'],provenance='New audit of retained old object in recorded old environment; see old-recovery.json')]
  actual=item['axioms']
  if n=='AspisRefine.Pool.SeedCreationCalls' and diagnostic['external_present']:actual=sorted(seed['axioms'])
  compare(module,u,n,actual,records,item['owner'],row['source_sha256'])
missing_current=[]
for (u,module),row in contexts.items():
 if (u,module) not in reaudit_keys or row['status'] not in ['pass','reused']:continue
 requested=set(re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",row.get('receipt',{}).get('stdout.log','')))
 for n in requested:
  if (row['universe'],n) not in current:missing_current.append(dict(module=module,universe=row['universe'],declaration=n))
(D/'missing-current-observations.json').write_text(json.dumps(missing_current,indent=2)+'\n')
by=collections.defaultdict(list)
for r in comparisons:by[(r['universe'],r['module'])].append(r)
gates=[]
for m,r in primary.items():
 cs=by[(r['universe'],m)];count=dict(collections.Counter(x['gate'] for x in cs));own=[x for (u,n),x in current.items() if u==r['universe'] and x['owner']==m];oldown=[x for (owner,n),x in old.items() if owner==m]
 gate='COMPILE_FAILED' if r['status']=='failed' else 'COMPILE_BLOCKED' if r['status']=='blocked' else 'FAIL' if count.get('FAIL') else 'MISSING_BASELINE' if count.get('MISSING_BASELINE') else 'PASS' if cs else 'EMPTY_OLD_AND_NEW_MODULE' if not own and not oldown and any(b['kind']=='old-baseline' and b['imports']==[m] and b['exit']==0 for b in audits) else 'NO_RECORDED_DECLARATION'
 gates.append(dict(module=m,universe=r['universe'],classification=r['class'],compile_status=r['status'],exit=r.get('exit'),axiom_gate=gate,declaration_counts=count))
with gzip.open(D/'axiom-comparisons.json.gz','wt') as f:json.dump(comparisons,f,sort_keys=True)
(D/'module-gates.json').write_text(json.dumps(gates,indent=2)+'\n');(D/'axiom-findings.json').write_text(json.dumps([r for r in comparisons if r['gate']!='PASS'],indent=2)+'\n');(D/'seed-diagnostic.json').write_text(json.dumps(diagnostic,indent=2)+'\n')
unaccepted=[dict(universe=u,declaration=n,unknown=sorted(set(r['axioms'])-allowed),attempt=r['attempt']) for (u,n),r in current.items() if set(r['axioms'])-allowed]
(D/'unaccepted-axioms.json').write_text(json.dumps(unaccepted,indent=2)+'\n')
summary=dict(missing_current_observations=len(missing_current),unaccepted_current_observations=len(unaccepted),declaration_counts=dict(collections.Counter(r['gate'] for r in comparisons)),module_counts=dict(collections.Counter(r['axiom_gate'] for r in gates)),weights_printed_statement_identical=weights_same,seed_fresh_external_present=diagnostic['external_present'])
(D/'axiom-gate-summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2))
