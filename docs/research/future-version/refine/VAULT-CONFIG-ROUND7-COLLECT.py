"""Compile-free receipt collection. Status: target not yet established."""
from pathlib import Path
import hashlib, json, re, subprocess

BASE = Path('docs/research/future-version')
REFINE = BASE / 'refine'
SOURCE = BASE / 'lean/refine/AspisVaultTerminalWrite7.lean'
W = '/home/dombarker/project-offloads/future-version-20261111'
HOST = 'dombarker@100.108.41.90'
REVISIONS = ['d0148535b9c', '13cfc248314', 'dc2c55fbcd6']
ATTEMPTS = [f'VAULT-CONFIG-r7-terminal-writes-{i:02}' for i in range(1, 4)]

def git(*args):
    return subprocess.check_output(['git', *args])

def sha(data):
    return hashlib.sha256(data).hexdigest()

modules = {}
def visit(mod):
    if mod in modules:
        return
    p = BASE / 'lean/refine' / (mod.replace('.', '/') + '.lean')
    if not p.exists():
        return
    b = p.read_bytes()
    modules[mod] = {'source': str(p), 'sha256': sha(b)}
    for line in b.decode().splitlines():
        if line.startswith('import '):
            for child in line[7:].split():
                visit(child)
visit('AspisVaultTerminalWrite7')

request = {'modules': modules, 'attempts': ATTEMPTS, 'w': W}
remote = '''
from pathlib import Path
import json,hashlib
request = json.loads(REQUEST)
w = Path(request['w'])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return p.read_text() if p.exists() else None
base = (w/'p0/vault/round7-lean-path.txt').read_text().strip()
roots = [Path(r) for r in base.split(':')]
sources = [w/'state-rekey/src', w/'p0/rekey/src',w/'p0/vault']
deps = {}
for mod,local in request['modules'].items():
 rel = mod.replace('.','/')
 obj = next((root/(rel+'.olean') for root in roots if (root/(rel+'.olean')).exists()),None)
 src = next((root/(rel+'.lean') for root in sources if (root/(rel+'.lean')).exists()),None)
 deps[mod] = dict(local, object=str(obj) if obj else None,
   object_sha256=sha(obj) if obj else None, host_source=str(src) if src else None,
   host_source_sha256=sha(src) if src else None,
   source_match=(sha(src)==local['sha256']) if src else None)
receipts = {}
for attempt in request['attempts']:
 d=w/'receipts'/attempt
 receipts[attempt]={p.name:p.read_text() for p in d.iterdir() if p.is_file()}
selected=[]
for f in [w/'p0/rekey/r6-results.json',w/'state-rekey/RESULTS.json',w/'state-rekey/round2/COMPILES.json']:
 d=json.loads(f.read_text()); rows=d if isinstance(d,list) else [d]
 for row in rows:
  if row.get('module') in ['AspisVaultEveryWrite6','AspisStateRuntime6','AspisStateTerminalBounds9']:
   selected.append({'record':str(f),'result':row})
paths = [w/'pool-r3a/x7/runs/4d5140e0925/pool/aeneas/raw/AspisX2'/f for f in ['Funs.lean','Types.lean']]
paths += [w/'x7/runs/cand-ad4956469732/verifier/aeneas/raw/AspisX1'/f for f in ['Funs.lean','Types.lean']]
paths += [w/'x21env/env/lean_path_joint.txt']
raw={str(p):sha(p) if p.exists() else None for p in paths}
programs={str(p.relative_to(w/'x21env/joint/out')):sha(p) for p in (w/'x21env/joint/out').rglob('*') if p.is_file()}
print(json.dumps({'LEAN_PATH':base,'dependencies':deps,'receipts':receipts,
 'reused_receipts':selected,'raw_sources':raw,'sealed_program_objects':programs,
 'lane_bytes':sum(p.stat().st_size for p in (w/'p0/vault').rglob('*') if p.is_file())}))
'''.replace('REQUEST', repr(json.dumps(request)))
result = subprocess.run(['ssh', '-o', 'BatchMode=yes', HOST, 'python3', '-'],
                        input=remote, text=True, capture_output=True, check=True)
data = json.loads(result.stdout)
guard=json.loads((REFINE/'REKEY-X21-20261117-round6/FINAL-GUARD.json').read_text())
assert all(data['sealed_program_objects'].get(k)==v for k,v in guard['sealed_program_objects_verified'].items())
verified=[]
for row in guard['accepted_source_objects_verified']+guard['read_only_state_objects_verified']:
    mod=row['module']
    if mod in data['dependencies']:
        actual=data['dependencies'][mod]
        assert actual['sha256']==row['source_sha256'],mod
        assert actual['object_sha256']==row['object_sha256'],mod
        verified.append(row)
data['rekey_guard_comparison']={'sealed_file_count':len(guard['sealed_program_objects_verified']),
    'source_object_pairs':verified,'result':'all compared pairs matched',
    'record':'REKEY-X21-20261117-round6/FINAL-GUARD.json'}
(REFINE/'VAULT-CONFIG-ROUND7-REUSE.json').write_text(json.dumps({k:v for k,v in data.items() if k!='receipts'},indent=2)+'\n')
attempts=[]
for attempt,rev in zip(ATTEMPTS,REVISIONS):
    b=git('show',f'{rev}:{SOURCE}')
    receipt=data['receipts'][attempt]
    attempts.append({'attempt':attempt,'source_revision':git('rev-parse',rev).decode().strip(),
      'source':str(SOURCE),'source_sha256':sha(b),'LEAN_PATH':data['LEAN_PATH'],
      'exit':int(receipt['exit'].strip()),'receipt_root':f'{W}/receipts/{attempt}',
      'command':f'FV_CAP_G=8 bash {W}/fv_slot.sh {attempt} 300 bash {W}/p0/vault/round7-run.sh',
      'receipt':receipt})
(REFINE/'VAULT-CONFIG-ROUND7-COMPILES.json').write_text(json.dumps(attempts,indent=2)+'\n')
log=attempts[-1]['receipt']['stdout.log']
sets = {name:re.split(r',\s*',values.strip()) for name,values in re.findall(
    r"'([^']+)' depends on axioms: \[([^\]]*)\]",log)}
accepted=json.loads((REFINE/'REKEY-X21-20261117-round6/AXIOMS.json').read_text())
lookup={x['axiom']:x for x in accepted['external_axioms']}
logical={'propext','Classical.choice','Quot.sound'}
all_axioms=set().union(*(set(v) for v in sets.values()))
unknown=sorted(all_axioms-logical-set(lookup))
audit={'theorems':sets,'logical_axioms':sorted(all_axioms&logical),
       'external_axioms':[lookup[a] for a in sorted(all_axioms-logical) if a in lookup],
       'unmapped_or_forbidden':unknown,'attribution':'Exact-name attribution reused from accepted REKEY-X21-20261117-round6/AXIOMS.json; raw axiom output is in COMPILES.'}
(REFINE/'VAULT-CONFIG-ROUND7-AXIOMS.json').write_text(json.dumps(audit,indent=2)+'\n')
numbered='\n'.join(f'{i:4} {line}' for i,line in enumerate(SOURCE.read_text().splitlines(),1))
(REFINE/'VAULT-CONFIG-ROUND7-STATEMENTS.md').write_text(
 '# Round 7 complete source and elaborated checks\n\nStatus: target not yet established.\n\n'
 'The source below is authoritative where the pretty-printer elides a term.\n\n```lean\n'+numbered+
 '\n```\n\nFinal exit-0 output:\n\n```text\n'+log+'\n```\n')
missing=[m for m,r in data['dependencies'].items() if not r['object']]
mismatch=[m for m,r in data['dependencies'].items() if r['source_match'] is False]
print(json.dumps({'modules':len(modules),'missing_objects':missing,'mismatched_sources':mismatch,
 'source_not_located':sum(r['source_match'] is None for r in data['dependencies'].values()),
 'unmapped_axioms':unknown,'theorems':list(sets),'lane_bytes':data['lane_bytes']},indent=2))
assert len(sets)==3 and not unknown and not missing and not mismatch
