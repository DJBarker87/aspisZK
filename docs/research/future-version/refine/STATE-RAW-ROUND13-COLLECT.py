"""Exact-source final ledger, axiom mapping, and read-only X21 cache checks."""
from pathlib import Path
import hashlib,json,re,shlex,subprocess
from collections import Counter
B=Path('docs/research/future-version');R=B/'refine';W='/home/dombarker/project-offloads/future-version-20261111'
files=[B/'lean/refine'/name for name in ['AspisStateRawSpendScope13.lean', 'AspisStateRawSpendCases13.lean', 'AspisStateRawSpendPublished13.lean', 'AspisStateRawSpendSelection13.lean', 'AspisStateRawSpendFinal13.lean', 'AspisStateRawSpendStep13.lean', 'AspisStateRawSpend13.lean', 'AspisStateRawSpendAudit13.lean', 'AspisStateRawSpendInduction13.lean', 'AspisStateRawSpendResult13.lean', 'AspisStateRawSpendCommitted13.lean']]
compiles=json.loads((R/'STATE-RAW-ROUND13-COMPILES.json').read_text());final=[]
for f in files:
 h=hashlib.sha256(f.read_bytes()).hexdigest()
 candidates=[c for c in compiles if c['target']==f.name and c['source_sha256']==h and c['exit']==0]
 assert candidates,f
 c=candidates[-1]
 assert not c['receipt']['stderr.log'] and not any(s in c['receipt']['stdout.log'] for s in ['sorryAx','error:']),f
 c=dict(c,repository_source=str(f));final.append(c)
logical={'propext','Classical.choice','Quot.sound'}
maps={a['axiom']:a for a in json.loads((R/'STATE-REKEY-X21-20261117/AXIOMS.json').read_text())['external_axioms']}
audits=[]
for c in [c for c in final if c['target']=='AspisStateRawSpendAudit13.lean']:
 for name,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",c['receipt']['stdout.log']):
  audits.append({'theorem':name,'attempt':c['attempt'],'axioms':[s.strip() for s in ax.split(',')]})
for a in json.loads((R/'NULLIFIER-ROUND3-20261117.json').read_text())['accepted_external_trust_rows']:
 maps.setdefault(a['name'],dict(a,axiom=a['name'],current_x21_receipt='REKEY-X21-20261117-receipts/167-AspisPublishedNullifier.json'))
used=set().union(*(set(a['axioms']) for a in audits));unknown=used-logical-maps.keys()
assert audits and not unknown,(len(audits),unknown)
(R/'STATE-RAW-ROUND13-AXIOMS.json').write_text(json.dumps({'audits':audits,'mapping_source':'STATE-REKEY-X21-20261117/AXIOMS.json + NULLIFIER-ROUND3-20261117.json (X21 rekey receipt 167)',
 'external_axioms':[maps[x] for x in sorted(used-logical)],'unmapped_or_forbidden':sorted(unknown)},indent=2)+'\n')
audit=next(c for c in final if c['target']=='AspisStateRawSpendAudit13.lean')
assert '⋯' not in audit['receipt']['stdout.log'],'incomplete signature display'
text='# STATE-RAW round 13 — Spend1: F6/F8/F9 and final theorem: full statements, contracts and proofs\n\n'
text+='All new elaborated theorem signatures, expanded target predicates, actual source selection and SDK bytes boundary:\n\n```text\n'+audit['receipt']['stdout.log']+'```\n\n'
text+='## Source and axiom ledger\n\n'
for c in final:
 f=Path(c['repository_source']);lines=f.read_text().splitlines()
 text+='### '+c['target']+'\n\nSource `'+str(f)+'`, SHA256 `'+c['source_sha256']+'`, attempt `'+c['attempt']+'`.\n\n'
 text+='Declarations: '+', '.join('`'+m.group(1)+'` :'+str(i) for i,l in enumerate(lines,1) if (m:=re.match(r'^(?:theorem|def _root_\.)\s*(\S+)',l)))+'.\n\n'
 if c['target']!='AspisStateRawSpendAudit13.lean':
  text+='Compiled output / axiom audit:\n\n```text\n'+c['receipt']['stdout.log']+'```\n\n'
 text+='Exact source, including every hypothesis and proof:\n\n```lean\n'+c['source_snapshot']+'```\n\n'
(R/'STATE-RAW-ROUND13-STATEMENTS.md').write_text(text.rstrip()+'\n')
old=json.loads((R/'STATE-RAW-ROUND12-REUSE.json').read_text())
expected={p:v['sha256'] for p,v in old['fingerprints'].items() if v['sha256']}
expected.update({p:v['sha256'] for p,v in old['direct_objects'].items()})
expected.update({
 W+'/p0/sraw/objs-x21/AspisStateRawDesign1.olean':'91a02976cb7e8567ca3a9dad28fc21deb9e77599b88739a8b36ab7af4ec0eea7',
 W+'/p0/sraw/AspisStateRawDesign1.lean':'ad05d3118f4ff42500c088fa8692497612785bbeaa1c771b20c1b793685cbd63',
 W+'/p0/acc/objs-x21/AspisMarkerOwner35X21.olean':'d88aa74051fe674924a16182db93e7ce4a668f440c8d657d6e6668c83425c877',
 W+'/p0/acc/src-r36/AspisMarkerOwner35X21.lean':'b32e3ea4201c2efa19adde955749766e9eb60c642d9d274e2ce895ee49e00eba',
})
join_receipts=[]
for module in ['AspisPublishedNullifier','AspisPaymentConcrete','AspisPaymentResultAgreement']:
 candidates=[p for folder in ['REKEY-X21-20261117-receipts','REKEY-X21-20261117-round2'] for p in (R/folder).glob('*-'+module+'.json') if json.loads(p.read_text()).get('exit')==0]
 assert len(candidates)==1,(module,candidates)
 record=json.loads(candidates[0].read_text())
 source=Path(record['file'])
 assert hashlib.sha256(source.read_bytes()).hexdigest()==record['source_sha256'],module
 cmd=record['command'];obj=cmd[cmd.index('-o')+1]
 expected[obj]=record['object_sha256']
 expected[cmd[-1]]=record['source_sha256']
 join_receipts.append({'module':module,'receipt':str(candidates[0]),'source_sha256':record['source_sha256'],'object_sha256':record['object_sha256'],'attempt':record['attempt']})
model=next(m for m in json.loads((R/'REKEY-X21-20261117-round2/REUSE.json').read_text())['modules'] if m['module']=='AspisCampaignNullifier')
assert hashlib.sha256(Path(model['source']).read_bytes()).hexdigest()==model['source_sha256']
expected[model['host_source']]=model['source_sha256']
for ref in model['references']: expected[ref['destination']]=ref['sha256']
join_receipts.append(dict(model,receipt='REKEY-X21-20261117-round2/REUSE.json',original_receipt='NULLIFIER-20261117.json / NULLIFIER-model-7'))
q={'expected':expected,'W':W,'names':[c['target'].removesuffix('.lean') for c in final]}
remote='''import pathlib,json,hashlib,sys,subprocess
q=json.load(sys.stdin); out={'fingerprints':{},'direct_objects':{}}
for p,h in q['expected'].items():
 f=pathlib.Path(p); actual=hashlib.sha256(f.read_bytes()).hexdigest() if f.is_file() else None
 out['fingerprints'][p]={'sha256':actual,'previous_sha256':h,'match_previous':actual==h,'resolved':str(f.resolve())}
for name in q['names']:
 f=pathlib.Path(q['W']+'/p0/sraw/objs-x21/'+name+'.olean')
 out['direct_objects'][str(f)]={'sha256':hashlib.sha256(f.read_bytes()).hexdigest(),'resolved':str(f.resolve())}
out['lane_disk_KiB']=subprocess.check_output(['du','-sk',q['W']+'/p0/sraw'],text=True).split()[0]
print(json.dumps(out))
'''
r=subprocess.run(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -c '+shlex.quote(remote)],input=json.dumps(q),text=True,capture_output=True,check=True)
reuse=json.loads(r.stdout);assert all(v['match_previous'] for v in reuse['fingerprints'].values())
reuse.update(join_receipts=join_receipts,inherited_record='STATE-RAW-ROUND12-REUSE.json',unchanged_accepted_prior_gate_reruns=0,
 duplicate_round13_source_compiles=sum(n-1 for n in Counter((c['target'],c['source_sha256']) for c in compiles).values() if n>1),
 cached_references='Unchanged accepted STATE-RAW and inherited X21 objects referenced in place; no object tree copied and no accepted gate replayed.',
 final_sources=[{'file':c['repository_source'],'source_sha256':c['source_sha256'],'attempt':c['attempt']} for c in final])
(R/'STATE-RAW-ROUND13-REUSE.json').write_text(json.dumps(reuse,indent=2)+'\n')
summary=[]
for c in final:
 t=c['receipt']['time.log'];wall=next(l.rsplit(': ',1)[1].strip() for l in t.splitlines() if 'Elapsed (wall clock)' in l)
 rss=re.search(r'Maximum resident set size \(kbytes\): (\d+)',t);swap=re.search(r'Swaps: (\d+)',t)
 summary.append({'target':c['target'],'attempt':c['attempt'],'exit':0,'wall':wall,
  'peak_RSS_KiB':int(rss[1]),'swap':int(swap[1]),'source_sha256':c['source_sha256']})
intervals=sorted((float(c['receipt']['scope_wall'].split()[0]),float(c['receipt']['scope_wall'].split()[1]),c['attempt']) for c in compiles)
assert all(a[1] <= b[0] for a,b in zip(intervals,intervals[1:])), 'overlapping lane scopes'
(R/'STATE-RAW-ROUND13-FINAL.json').write_text(json.dumps({'launched_capped_scopes':len(intervals),'overlapping_lane_scope_pairs':0,'duplicate_target_source_hash_launches':reuse['duplicate_round13_source_compiles'],'final':summary,'axiom_audits':len(audits),'mapped_externals':len(used-logical),
 'matching_inherited_fingerprints':len(expected),'attempts_retained':len(compiles),'final_linter_warning_count':sum(c['receipt']['stdout.log'].count('warning:') for c in final),'baseline_revision':final[0]['source_revision']},indent=2)+'\n')
print(json.dumps({'modules':len(final),'audits':len(audits),'externals':len(used-logical),'fingerprints':len(expected),'attempts':len(compiles),'lane_KiB':reuse['lane_disk_KiB']}))
