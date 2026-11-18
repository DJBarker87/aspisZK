from pathlib import Path
import hashlib,json,re,subprocess,sys
BASE=Path('docs/research/future-version'); REC=BASE/'refine'
W='/home/dombarker/project-offloads/future-version-20261111'
source=BASE/'lean/refine/AspisStateRawOccurrenceGap3.lean'
revision=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
old=json.loads((REC/'STATE-RAW-ROUND1-REUSE.json').read_text())
expected={p:v['sha256'] for p,v in old['inherited_fingerprints'].items()}
expected.update({p:v['sha256'] for p,v in old['other_fingerprints'].items()})
for v in old['direct_imports']: expected[v['object']]=v['sha256']
request={'expected':expected,'W':W}
remote='''import pathlib,json,hashlib,sys
q=json.load(sys.stdin); w=q['W']; result={'compiles':[],'fingerprints':{}}
for n in ['01','02']:
 a='STATE-RAW-r3-gap-'+n; d=pathlib.Path(w+'/receipts/'+a); s=pathlib.Path(w+'/p0/sraw/round3/'+n+'/AspisStateRawOccurrenceGap3.lean')
 r={p.name:p.read_text() for p in d.iterdir() if p.is_file()}
 result['compiles'].append({'attempt':a,'source_sha256':hashlib.sha256(s.read_bytes()).hexdigest(),'source_snapshot':s.read_text(),'receipt':r})
for p,h in q['expected'].items():
 f=pathlib.Path(p); actual=hashlib.sha256(f.read_bytes()).hexdigest() if f.is_file() else None
 result['fingerprints'][p]={'sha256':actual,'previous_sha256':h,'match_previous':actual==h,'resolved':str(f.resolve())}
print(json.dumps(result))
'''
import shlex
if '--offline' in sys.argv:
 data={'compiles':json.loads((REC/'STATE-RAW-ROUND3-COMPILES.json').read_text()),'fingerprints':json.loads((REC/'STATE-RAW-ROUND3-REUSE.json').read_text())['fingerprints']}
else:
 r=subprocess.run(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -c '+shlex.quote(remote)],input=json.dumps(request),text=True,capture_output=True,check=True)
 data=json.loads(r.stdout)
for c in data['compiles']:
 c.update(target=str(source),source_revision=revision,source_revision_note='merged baseline plus exact source SHA256; new source only',exit=int(c['receipt']['exit']),HOLD='absent immediately before launch; launch shell test',cap_GiB=8)
 c['command_argv']=c['receipt']['argv.txt'].splitlines()
 c['LEAN_PATH']=next(x.removeprefix('LEAN_PATH=') for x in c['command_argv'] if x.startswith('LEAN_PATH='))
(REC/'STATE-RAW-ROUND3-COMPILES.json').write_text(json.dumps(data['compiles'],indent=2)+'\n')
final=data['compiles'][-1]
assert final['exit']==0 and final['source_sha256']==hashlib.sha256(source.read_bytes()).hexdigest()
assert 'warning:' not in final['receipt']['stdout.log'] and not final['receipt']['stderr.log']
audit=[]
for name,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",final['receipt']['stdout.log']):
 audit.append({'theorem':name,'attempt':final['attempt'],'axioms':[s.strip() for s in ax.split(',')]})
logical={'propext','Classical.choice','Quot.sound'}
maps={x['axiom']:x for x in json.loads((REC/'STATE-REKEY-X21-20261117/AXIOMS.json').read_text())['external_axioms']}
used=set().union(*(set(a['axioms']) for a in audit)); unknown=used-logical-maps.keys()
assert len(audit)==3 and not unknown,unknown
(REC/'STATE-RAW-ROUND3-AXIOMS.json').write_text(json.dumps({'audits':audit,'mapping_source':'STATE-REKEY-X21-20261117/AXIOMS.json','external_axioms':[maps[x] for x in sorted(used-logical)],'unmapped_or_forbidden':sorted(unknown)},indent=2)+'\n')
(REC/'STATE-RAW-ROUND3-REUSE.json').write_text(json.dumps({'inherited_record':'STATE-RAW-ROUND1-REUSE.json','fingerprints':data['fingerprints'],'unchanged_gate_reruns':0},indent=2)+'\n')
missing={p:v for p,v in data['fingerprints'].items() if not v['match_previous']}
assert set(missing)=={W+'/p0/sraw/design-02.olean'} and all(v['sha256'] is None for v in missing.values())
reuse=json.loads((REC/'STATE-RAW-ROUND3-REUSE.json').read_text())
reuse['missing_non_dependency']={'path':W+'/p0/sraw/design-02.olean','reason':'Historical round-1 output absent at its old path; not imported by the round-3 source. No recompile or matching-fingerprint claim for this artifact.'}
(REC/'STATE-RAW-ROUND3-REUSE.json').write_text(json.dumps(reuse,indent=2)+'\n')
(REC/'STATE-RAW-ROUND3-STATEMENTS.md').write_text('# STATE-RAW round 3 — exact compiled statements\n\nInterface evidence only; F2 is incomplete.\n\n```text\n'+final['receipt']['stdout.log']+'```\n')
print('Collected',len(data['compiles']),'clean compiles;',len(audit),'audits;',len(used-logical),'mapped externals;',sum(v['match_previous'] for v in data['fingerprints'].values()),'matching inherited fingerprints; one missing non-dependency recorded')
