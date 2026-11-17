#!/usr/bin/env python3
"""Exact axiom sets after a verified, injective same-external map.
Standard axioms are never renamed. Unknowns, ambiguities, missing baselines,
non-bijections, extra/missing axioms and type/provenance failures are findings.
"""
import json,gzip,re,collections,hashlib
from pathlib import Path
D=Path('docs/research/future-version/refine/rebuild-x20/round5')
P=Path('/tmp/rebuild-x20-round5');STANDARD={'propext','Classical.choice','Quot.sound'}
def compare(expected,actual,pairs):
 expected=set(expected);actual=set(actual);mapping={};errors=[]
 for old in expected-STANDARD:
  options=[p for p in pairs if p['old_name']==old or p['new_name']==old]
  options={p['new_name']:p for p in options}
  if len(options)!=1:errors.append(dict(name=old,reason='unknown or ambiguous external',candidates=sorted(options)));continue
  row=next(iter(options.values()))
  if not row.get('same_external_verified',False):errors.append(dict(name=old,reason='same-external provenance/type gate failed'));continue
  mapping[old]=row['new_name']
 injective=len(set(mapping.values()))==len(mapping)
 if not injective:errors.append(dict(reason='external map is not injective'))
 mapped=(expected&STANDARD)|set(mapping.values())
 std_equal=(expected&STANDARD)==(actual&STANDARD)
 equal=mapped==actual
 return dict(pass_gate=not errors and injective and std_equal and equal,external_map=mapping,external_map_bijective_on_listed_sets=injective and set(mapping.values())==actual-STANDARD,standard_axioms_exact=std_equal,mapped_expected=sorted(mapped),actual=sorted(actual),set_equality=equal,missing=sorted(mapped-actual),extra=sorted(actual-mapped),errors=errors)
# Independent comparator plants: no subset comparison or standard-axiom rename.
pair=dict(old_name='old',new_name='new',same_external_verified=True)
plants={
 'positive':compare(['propext','old'],['propext','new'],[pair])['pass_gate'],
 'extra_rejected':not compare(['old'],['new','Quot.sound'],[pair])['pass_gate'],
 'missing_rejected':not compare(['old','Quot.sound'],['new'],[pair])['pass_gate'],
 'choice_spelling_not_renamed':not compare(['choice'],['Classical.choice'],[pair])['pass_gate'],
 'noninjective_rejected':not compare(['old','old2'],['new'],[pair,dict(pair,old_name='old2')])['pass_gate'],
 'wrong_external_rejected':not compare(['old'],['new'],[dict(pair,same_external_verified=False)])['pass_gate'],
 'ambiguous_rejected':not compare(['old'],['new'],[pair,dict(pair,new_name='new2')])['pass_gate']}
assert all(plants.values()),plants
(D/'axiom-comparator-plants.json').write_text(json.dumps(plants,indent=2)+'\n')
if not (P/'scratch-results.json').exists():
 print('comparator plants passed; awaiting replay/audit evidence');raise SystemExit(0)
scratch=json.loads((P/'scratch-results.json').read_text());ext=next(r for r in scratch if r['module']=='ExternalTypeAudit');assert ext['exit']==0
actual_types={}
for m in re.finditer(r'ROUND5_EXTERNAL (\{.*\})',ext['receipt']['stdout.log']):
 r=json.loads(m[1]);actual_types[r['name']]=r['type']
pairs=json.loads((D/'external-map-inputs.json').read_text())
flat=json.loads((P/'flat-types-results.json').read_text());flat_old={};flat_new={}
for receipt in flat:
 assert receipt['exit']==0
 values={}
 for match in re.finditer(r'ROUND5_FLAT_TYPE (\{.*\})',receipt['receipt']['stdout.log']):
  value=json.loads(match[1]);values[value['name']]=value['type']
 if receipt['kind']=='packaged':flat_new=values
 else:flat_old[receipt['kind'].removeprefix('raw-')]=values
for r in pairs:
 ns='AspisX1.' if r['program']=='verifier' else 'AspisX2.'
 r['retained_x19_printed_type']=r['raw_printed_type']
 r['initial_packaged_printed_type']=actual_types.get(r['new_name'])
 r['raw_printed_type']=flat_old[r['program']][r['old_name']]
 r['packaged_printed_type']=flat_new[r['new_name']]
 r['type_rendering']='pp.fullNames=true; Format.pretty width=100000 on both raw and packaged types'
 r['printed_type_equal_modulo_program_namespace']=r['packaged_printed_type'] is not None and r['raw_printed_type'].replace(ns,'')==r['packaged_printed_type'].replace(ns,'')
 r['same_external_verified']=r['declaration_block_identical'] and r['printed_type_equal_modulo_program_namespace'] and bool(r['raw_source_line'])
(D/'external-map-verified.json').write_text(json.dumps(pairs,indent=2)+'\n')
program_maps={}
for prog in ['verifier','pool']:
 ps=[r for r in pairs if r['program']==prog];program_maps[prog]=dict(entries=len(ps),domain_unique=len({r['old_name'] for r in ps})==len(ps),range_unique=len({r['new_name'] for r in ps})==len(ps),same_external_all=all(r['same_external_verified'] for r in ps))
plan=json.loads((D/'delta/source-plan.json').read_text());nodes=plan['nodes'];baselines=json.load(gzip.open(D/'landing-axioms-final.json.gz','rt'))['declarations'];audits=json.loads((P/'axioms-results.json').read_text());replay=json.loads((P/'results.json').read_text())['results']+json.loads((P/'delta-results.json').read_text())['results'];primary={r['module']:r for r in replay if r['landed'] and (r['universe']=='bound' or r['module'] in plan['prebinding_targets'])}
old_zero=next(r for r in scratch if r['module']=='OldZerocheckAxioms')
if old_zero['exit']==0:
 assert old_zero['input_object_sha256']=='cab3051fbda1a159f07c9a8dc2aae2aac418548e9440592a727e5a4d4cfe36ba'
 for m in re.finditer(r'OLD_ZEROCHECK_AXIOMS (\{.*\})',old_zero['receipt']['stdout.log']):
  r=json.loads(m[1]);baselines.setdefault(r['name'],[]).append(dict(axioms=sorted(r['axioms']),module='R0P.Zerocheck',source_sha256=nodes['bound:R0P.Zerocheck']['source_sha256'],record='round5/scratch-receipts.json.gz:OldZerocheckAxioms',input_object_sha256=old_zero['input_object_sha256'],provenance='New audit of retained hash-matched x6 Aeneas-free object; not a recovered historical environment receipt.'))
observed={};comparisons=[]
for batch in audits:
 if batch['exit']!=0:continue
 for m in re.finditer(r'ROUND5_AXIOMS (\{.*\})',batch['receipt']['stdout.log']):
  r=json.loads(m[1]);r['axioms']=sorted(r['axioms']);observed[(batch['universe'],r['name'])]=r
 for module in batch['requested_by']:
  row=next((r for r in replay if r['universe']==batch['universe'] and r['module']==module),None)
  if not row:
   row=dict(nodes[batch['universe']+':'+module])
  source=(P/batch['universe']/'src'/(module.replace('.','/')+'.lean'))
  # The batch's explicit target list includes original #print axioms requests.
  requested=set(re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",row.get('receipt',{}).get('stdout.log','')))
  if module=='R0P.Zerocheck':
   requested|={n for s in scratch if s['module']=='R0P.Zerocheck' for n in re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",s['receipt'].get('stdout.log',''))}
  scope=[r for (u,n),r in observed.items() if u==batch['universe'] and (r['owner']==module or n in requested)]
  # Restrict observations to this batch; earlier audit requests can share names.
  batch_names={json.loads(m[1])['name'] for m in re.finditer(r'ROUND5_AXIOMS (\{.*\})',batch['receipt']['stdout.log'])}
  scope=[r for r in scope if r['name'] in batch_names]
  for item in scope:
   owner=nodes.get(batch['universe']+':'+item['owner']);hashes={row['source_sha256']}
   if owner:hashes.add(owner['source_sha256'])
   old=baselines.get(item['name'],[])
   def recorded_hash(r):
    v=r.get('source_sha256');m=re.search(r'[0-9a-f]{64}',v) if isinstance(v,str) else None
    return m[0] if m else None
   exact=[r for r in old if recorded_hash(r) in hashes]
   chosen=exact if exact else [r for r in old if recorded_hash(r) is None]
   # Keep all distinct sets at the chosen provenance tier; never choose by match.
   byset=collections.defaultdict(list)
   for r in chosen:byset[tuple(r['axioms'])].append(r)
   selected_pairs=[p for p in pairs if row['class']=='joint' or p['program']==row['class']]
   # Model-only modules have no emitted externals; no program is guessed.
   allowed=set(STANDARD)|{p['new_name'] for p in pairs}
   unknown=sorted(set(item['axioms'])-allowed)
   r=dict(module=module,universe=batch['universe'],classification=row['class'],declaration=item['name'],owner=item['owner'],source_sha256=row['source_sha256'],actual=item['axioms'],actual_unaccepted_axioms=unknown,baseline_tier='same-source-hash' if exact else 'landing record without source hash',historical_evidence_count=len(old),baseline_variants=[])
   for expected,records in byset.items():
    c=compare(expected,item['axioms'],selected_pairs);c.update(expected=list(expected),records=records);r['baseline_variants'].append(c)
   r['gate']='PASS' if byset and not unknown and all(c['pass_gate'] for c in r['baseline_variants']) else 'MISSING_BASELINE' if not byset else 'FAIL'
   comparisons.append(r)
# Candidate: the same Prop definition, independently compiled in scratch only.
candidate=next((r for r in scratch if r['module']=='CoreArraySliceOps_sliceArrayEq_x20'),None)
candchecks=[];candgate=None
if candidate:
 candname='AspisContracts.CoreArraySliceOps.sliceArrayEq';stdout=candidate['receipt']['stdout.log'];m=re.search(r"'"+re.escape(candname)+r"' depends on axioms:\s*\[([^\]]*)\]",stdout);actual=sorted(x.strip() for x in m[1].split(',') if x.strip()) if m else []
 candbaselines=baselines[candname];candsets=collections.defaultdict(list)
 for r in candbaselines:candsets[tuple(r['axioms'])].append(r)
 candchecks=[dict(compare(e,actual,[p for p in pairs if p['program']=='verifier']),expected=list(e),records=rs) for e,rs in candsets.items()]
 candgate=candidate['exit']==0 and bool(m) and all(c['pass_gate'] for c in candchecks)
by_module=collections.defaultdict(list)
for r in comparisons:by_module[(r['universe'],r['module'])].append(r)
module_gates=[]
for mod,row in primary.items():
 cs=by_module[(row['universe'],mod)];counts=dict(collections.Counter(r['gate'] for r in cs))
 gate='COMPILE_BLOCKED' if row['status']=='blocked' else 'COMPILE_FAILED' if row['status']=='failed' else 'FAIL' if any(r['gate']=='FAIL' for r in cs) else 'MISSING_BASELINE' if any(r['gate']=='MISSING_BASELINE' for r in cs) else 'PASS' if cs else 'NO_INDEPENDENT_RECORDED_AXIOM_DECLARATION'
 module_gates.append(dict(module=mod,universe=row['universe'],classification=row['class'],compile_status=row['status'],exit=row.get('exit'),axiom_gate=gate,declaration_counts=counts))
with gzip.open(D/'axiom-comparisons.json.gz','wt') as f:json.dump(dict(program_maps=program_maps,comparator_plants=plants,comparisons=comparisons,module_gates=module_gates,candidate=dict(gate=candgate,comparisons=candchecks)),f,sort_keys=True)
(D/'axiom-gate-summary.json').write_text(json.dumps(dict(program_maps=program_maps,counts=dict(collections.Counter(r['gate'] for r in comparisons)),module_counts=dict(collections.Counter(r['axiom_gate'] for r in module_gates)),candidate_gate=candgate),indent=2)+'\n')
print((D/'axiom-gate-summary.json').read_text())
