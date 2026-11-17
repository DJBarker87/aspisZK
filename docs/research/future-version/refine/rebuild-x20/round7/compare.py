"""Delta-only comparison; preserve round-6 evidence for unchanged recursive keys."""
import json,gzip,re,collections,hashlib
from pathlib import Path
D=Path('docs/research/future-version/refine/rebuild-x20/round7');P=D.parent/'round6';S={'propext','Classical.choice','Quot.sound'}
plan=json.loads((D/'source-plan.json').read_text());oldplan=json.loads((P/'source-plan.json').read_text());nodes=plan['nodes'];rows=json.load(gzip.open(D/'replay-receipts.json.gz','rt'))['results'];audits=json.load(gzip.open(D/'audit-receipts.json.gz','rt'));pairs=json.loads((D.parent/'round5/external-map-verified.json').read_text());base=json.load(gzip.open(D/'landing-axioms.json.gz','rt'))['declarations'];allowed=S|{p['new_name'] for p in pairs}
assert all(nodes[k]['key']==v['key'] for k,v in oldplan['nodes'].items())
current={};oldlaw=None
for b in audits:
 if b['exit']:continue
 for m in re.finditer(r'R7_DECL (\{.*\})',b['receipt']['stdout.log']):
  r=json.loads(m[1]);r['attempt']=b['attempt'];r['axioms']=sorted(r['axioms'])
  if b['kind']=='round17-baseline':
   if r['name']=='AspisRR.Obligations.PublicHybridLaw':oldlaw=r
  else:current[(r['owner'],r['name'])]=r
comparisons=[];missing_current=[]
newrows=[r for r in rows if r['universe']+':'+r['module'] not in oldplan['nodes']]
for row in newrows:
 module=row['module'];u=row['universe'];requested=set(re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",row.get('receipt',{}).get('stdout.log','')))
 owned={n for (owner,n) in current if owner==module};found={n for (_,n) in current}
 missing_current += [dict(module=module,name=n) for n in requested-found]
 for (owner,n),item in current.items():
  if owner!=module and n not in requested:continue
  if n not in requested and not base.get(n):continue
  hashes={row['source_sha256']};ownernode=nodes.get(u+':'+owner)
  if ownernode:hashes.add(ownernode['source_sha256'])
  hist=base.get(n,[])
  def h(e):
   v=e.get('source_sha256');m=re.search(r'[0-9a-f]{64}',v) if isinstance(v,str) else None;return m[0] if m else None
  records=[e for e in hist if h(e) in hashes] or [e for e in hist if h(e) is None]
  variants=[];actual=set(item['axioms']);cl=row['class'];ps=[p for p in pairs if cl=='joint' or p['program']==cl]
  for e in records:
   mapped=set(e['axioms'])&S;errors=[];mapping={}
   for n0 in set(e['axioms'])-S:
    opts={p['new_name'] for p in ps if p['old_name']==n0 or p['new_name']==n0}
    if len(opts)!=1:errors.append(dict(name=n0,reason='unresolved external'));continue
    v=next(iter(opts));mapping[n0]=v;mapped.add(v)
   variants.append(dict(record=e,expected_mapped=sorted(mapped),actual=sorted(actual),extra=sorted(actual-mapped),missing=sorted(mapped-actual),external_map=mapping,errors=errors,pass_gate=not errors and actual==mapped and len(set(mapping.values()))==len(mapping)))
  unknown=actual-allowed;gate='PASS' if variants and all(v['pass_gate'] for v in variants) and not unknown else 'MISSING_BASELINE' if not variants else 'FAIL'
  comparisons.append(dict(module=module,universe=u,declaration=n,owner=owner,source_sha256=row['source_sha256'],actual=sorted(actual),gate=gate,unknown=sorted(unknown),baseline_variants=variants,current=item))
# The four tooling exclusions supersede round-6 gaps, not their retained evidence.
excluded={r['module'] for r in json.loads((D/'tooling-dispositions.json').read_text())['modules']}
gates=json.loads((P/'module-gates.json').read_text());primary={r['module']:r for r in rows if r['landed'] and (r['universe']=='bound' or r['module'] in plan['prebinding_targets'])}
for g in gates:
 g['evidence']='round6/module-gates.json; unchanged recursive key'
 if g['module'] in excluded:g['prior_axiom_gate']=g['axiom_gate'];g['axiom_gate']='EXCLUDED_TOOLING'
# A shim introduces no declaration. The imported contract is byte-identical across revisions.
m='TrustedStd_rangeClone';shim=nodes['bound:'+m];contract=nodes['bound:contracts.TrustedStd_rangeClone'];oldcontract=oldplan['nodes']['bound:contracts.TrustedStd_rangeClone'];assert contract['source_sha256']==oldcontract['source_sha256'];assert shim['imports']==['contracts.TrustedStd_rangeClone'];assert primary[m]['status'] in ['pass','reused']
contract_gate=next(g for g in gates if g['module']=='contracts.TrustedStd_rangeClone');assert contract_gate['axiom_gate']=='PASS'
g=next(g for g in gates if g['module']==m);g.update(axiom_gate='PASS_IMPORT_SHIM',disposition='Binding ruling 1: own gate exit 0 plus import resolution; baseline belongs to byte-identical imported contracts file.',baseline_contract_sha256=contract['source_sha256'],import_resolves_to=primary['contracts.TrustedStd_rangeClone']['output'])
# Round-17 baseline uses its receipt, retained hash-matched old source/object and new #print axioms.
name='AspisRR.Obligations.PublicHybridLaw';law=current[('AspisRRObligationPublicHybridLaw',name)];assert oldlaw
oldreceipt=json.loads((D/'public-law-baseline-provenance.json').read_text())['receipt'];assert oldreceipt['source_sha256']==primary['AspisRRObligationPublicHybridLaw']['source_sha256']
law_same=oldlaw['axioms']==law['axioms'] and oldlaw['type']==law['type'] and set(law['axioms'])<=allowed
publiclaw=dict(module='AspisRRObligationPublicHybridLaw',original_receipt=oldreceipt,old_observation=oldlaw,current=law,byte_identical_printed_type=oldlaw['type']==law['type'],exact_axiom_equality=oldlaw['axioms']==law['axioms'],gate='PASS' if law_same else 'FAIL',historical_compile_stdout_has_print_axioms=False,note='Round-17 Prop-only source emitted no #print axioms itself. The baseline #print is a separately labelled round-7 inspection of its retained old object on the recorded round-17 LEAN_PATH, not a fabricated historical output.')
(D/'public-law-disposition.json').write_text(json.dumps(publiclaw,indent=2)+'\n');g=next(g for g in gates if g['module']=='AspisRRObligationPublicHybridLaw');g.update(axiom_gate=publiclaw['gate'],evidence='round7/public-law-disposition.json',declaration_counts={publiclaw['gate']:1})
for row in newrows:
 cs=[c for c in comparisons if c['module']==row['module'] and c['universe']==row['universe']];count=dict(collections.Counter(c['gate'] for c in cs));gate='COMPILE_FAILED' if row['status']=='failed' else 'COMPILE_BLOCKED' if row['status']=='blocked' else 'FAIL' if count.get('FAIL') else 'MISSING_BASELINE' if count.get('MISSING_BASELINE') else 'PASS' if cs else 'NO_RECORDED_DECLARATION'
 gates.append(dict(module=row['module'],universe=row['universe'],classification=row['class'],compile_status=row['status'],exit=row.get('exit'),axiom_gate=gate,declaration_counts=count,evidence='round7/delta-axiom-comparisons.json.gz'))
assert len(gates)==len(primary)==len({g['module'] for g in gates})
accepted={'PASS','EMPTY_OLD_AND_NEW_MODULE','EXCLUDED_TOOLING','PASS_IMPORT_SHIM'};failures=[g for g in gates if g['axiom_gate'] not in accepted];unaccepted=[c for c in comparisons if c['unknown']]
summary=dict(frozen_revision=plan['revision'],upstream=plan['upstream'],branch_refine_modules=len(primary),upstream_refine_modules=len(primary)-1,delta_modules=len(newrows),module_counts=dict(collections.Counter(g['axiom_gate'] for g in gates)),delta_declaration_counts=dict(collections.Counter(c['gate'] for c in comparisons)),missing_current_observations=missing_current,unaccepted_current_observations=len(unaccepted),failures=failures,approved=not failures and not missing_current and not unaccepted and all(b['exit']==0 for b in audits),supporting_context_missing_baselines_retained_uncredited=json.loads((P/'axiom-gate-summary.json').read_text())['declaration_counts']['MISSING_BASELINE'])
(D/'gate-summary.json').write_text(json.dumps(summary,indent=2)+'\n');(D/'module-gates.json').write_text(json.dumps(gates,indent=2)+'\n');(D/'axiom-findings.json').write_text(json.dumps([c for c in comparisons if c['gate']!='PASS'],indent=2)+'\n')
with gzip.open(D/'delta-axiom-comparisons.json.gz','wt') as f:json.dump(comparisons,f,sort_keys=True)
print(json.dumps(summary,indent=2))
