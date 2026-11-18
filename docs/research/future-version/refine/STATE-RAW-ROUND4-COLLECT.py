"""Collect exact final statements/audits and check accepted X21 cache reuse."""
from pathlib import Path
import hashlib,json,re,shlex,subprocess
B=Path('docs/research/future-version'); R=B/'refine'; W='/home/dombarker/project-offloads/future-version-20261111'
compiles=json.loads((R/'STATE-RAW-ROUND4-COMPILES.json').read_text())
final=[]
for name in ['AspisStateRawPoolOutcome4','AspisStateRawSource4','AspisStateRawOccurrence4']:
 source=B/'lean/refine'/f'{name}.lean'; h=hashlib.sha256(source.read_bytes()).hexdigest()
 candidates=[c for c in compiles if c['target']==source.name and c['source_sha256']==h and c['exit']==0]
 assert candidates,source
 c=candidates[-1];assert 'sorryAx' not in c['receipt']['stdout.log'] and 'warning:' not in c['receipt']['stdout.log'] and not c['receipt']['stderr.log']
 final.append(c)
logical={'propext','Classical.choice','Quot.sound'}
maps={a['axiom']:a for a in json.loads((R/'STATE-REKEY-X21-20261117/AXIOMS.json').read_text())['external_axioms']}
audits=[]
for c in final:
 for name,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",c['receipt']['stdout.log']):
  audits.append({'theorem':name,'attempt':c['attempt'],'axioms':[s.strip() for s in ax.split(',')]})
used=set().union(*(set(a['axioms']) for a in audits));unknown=used-logical-maps.keys()
assert len(audits)==9 and not unknown,unknown
(R/'STATE-RAW-ROUND4-AXIOMS.json').write_text(json.dumps({'audits':audits,'mapping_source':'STATE-REKEY-X21-20261117/AXIOMS.json','external_axioms':[maps[x] for x in sorted(used-logical)],'unmapped_or_forbidden':sorted(unknown)},indent=2)+'\n')
text='# STATE-RAW round 4 — full compiled statements and audits\n\n'
for c in final:
 text+='## '+c['target']+'\n\nAttempt `'+c['attempt']+'`, SHA256 `'+c['source_sha256']+'`.\n\n```text\n'+c['receipt']['stdout.log']+'```\n\n'
 text+='Exact source (including every hypothesis and proof):\n\n```lean\n'+c['source_snapshot']+'```\n\n'
(R/'STATE-RAW-ROUND4-STATEMENTS.md').write_text(text.rstrip()+'\n')
expected={p:v['sha256'] for p,v in json.loads((R/'STATE-RAW-ROUND3-REUSE.json').read_text())['fingerprints'].items() if v['sha256']}
old3=json.loads((R/'STATE-RAW-ROUND3-COMPILES.json').read_text())[-1]
expected[W+'/p0/sraw/round3/02/AspisStateRawOccurrenceGap3.lean']=old3['source_sha256']
q={'expected':expected,'W':W,'names':[c['target'].removesuffix('.lean') for c in final]}
remote='''import pathlib,json,hashlib,sys
q=json.load(sys.stdin); out={'fingerprints':{},'direct_objects':{}}
for p,h in q['expected'].items():
 f=pathlib.Path(p); actual=hashlib.sha256(f.read_bytes()).hexdigest() if f.is_file() else None
 out['fingerprints'][p]={'sha256':actual,'previous_sha256':h,'match_previous':actual==h,'resolved':str(f.resolve())}
for name in q['names']+['AspisStateRawOccurrenceGap3']:
 f=pathlib.Path(q['W']+'/p0/sraw/objs-x21/'+name+'.olean')
 out['direct_objects'][str(f)]={'sha256':hashlib.sha256(f.read_bytes()).hexdigest(),'resolved':str(f.resolve())}
print(json.dumps(out))
'''
r=subprocess.run(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -c '+shlex.quote(remote)],input=json.dumps(q),text=True,capture_output=True,check=True)
reuse=json.loads(r.stdout);assert all(v['match_previous'] for v in reuse['fingerprints'].values())
reuse.update(inherited_record='STATE-RAW-ROUND3-REUSE.json',unchanged_gate_reruns=0,missing_non_dependency='Historical design-02.olean remains unneeded, as recorded in round 3; excluded from matching claims.')
(R/'STATE-RAW-ROUND4-REUSE.json').write_text(json.dumps(reuse,indent=2)+'\n')
print('Final modules:',len(final),'audits:',len(audits),'mapped externals:',len(used-logical),'matching inherited fingerprints:',len(expected),'attempts retained:',len(compiles))
for c in final:
 print(c['target'],c['attempt'],c['source_sha256'])
 print('\n'.join(l for l in c['receipt']['time.log'].splitlines() if any(x in l for x in ['Elapsed','Maximum resident','Swaps:'])))
