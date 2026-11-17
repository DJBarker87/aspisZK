#!/usr/bin/env python3
"""Collect existing receipts and source/trust inventories; launches no build."""
import csv, hashlib, io, json, pathlib, re, subprocess
ROOT=pathlib.Path(__file__).resolve().parents[4]
D=ROOT/'docs/research/future-version/refine'
L=ROOT/'docs/research/future-version/lean/refine'
W='/home/dombarker/project-offloads/future-version-20261111'
def git(*args): return subprocess.check_output(['git',*args],cwd=ROOT,text=True)
def sha(b): return hashlib.sha256(b).hexdigest()
def write(name,value): (D/name).write_text(json.dumps(value,indent=2)+'\n')
files=sorted(p for p in L.glob('AspisVault*6.lean'))
compiles=json.loads((D/'VAULT-CONFIG-ROUND6-COMPILES.json').read_text())
final={}
for p in files:
 h=sha(p.read_bytes())
 candidates=[e for e in compiles['attempts'] if e['target']==p.name and e['source_sha256']==h and e['exit']==0]
 assert candidates,p
 e=candidates[-1]; assert 'sorryAx' not in json.dumps(e)
 final[p.name]=e
for e in compiles['attempts']:
 t=e['receipt'].get('time.log','')
 def field(label):
  m=re.search(re.escape(label)+r':\s*([^\n]+)',t); return m.group(1) if m else None
 e.update(wall=field('Elapsed (wall clock) time (h:mm:ss or m:ss)'),peak_RSS_KiB=field('Maximum resident set size (kbytes)'),swap=field('Swaps'))
 e['receipt_directory']=W+'/receipts/'+e['attempt']+'/'
 e['environment_path_sha256']='f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2'
write('VAULT-CONFIG-ROUND6-COMPILES.json',compiles)
# Read the X20 external declarations; raw templates and their source doc paths
# provide the identity check, while the adopted trust map supplies each row.
remote='''import pathlib,json,hashlib
w=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
ps=list((w/'x20/joint/src').glob('Aspis*/[FT]*External.lean'))
ps+=list((w/'x7/runs/cand-ad4956469732/pool/aeneas/raw/AspisX2').glob('*External_Template.lean'))
print(json.dumps({str(p):{'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'text':p.read_text()} for p in ps}))'''
r=subprocess.run(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -c '+__import__('shlex').quote(remote)],capture_output=True,text=True,check=True)
external_files=json.loads(r.stdout)
inventory={}; raw_names=set()
for path,body in external_files.items():
 text=body['text']; ns=''
 for m in re.finditer(r'^namespace\s+(\S+)|^end(?:\s+[^\n]+)?|^axiom\s+([^\s(:]+)',text,re.M):
  if m.group(1): ns=(ns+'.' if ns else '')+m.group(1)
  elif m.group(2):
   name=m.group(2); full=ns+'.'+name if ns else name
   blocks=list(re.finditer(r'/--.*?-/',text[:m.start()],re.S))
   title=blocks[-1].group(0).partition('Source:')[0].removeprefix('/--').strip() if blocks else ''
   if title.endswith(':'): title=title[:-1].rstrip()
   if title.startswith('[') and title.endswith(']'): title=title[1:-1]
   rust=' '.join(title.split())
   entry={'declaration':full,'rust_path':rust,'file':path,'line':text[:m.start()].count('\n')+1,'file_sha256':body['sha256']}
   if 'Template' in path: raw_names.add(name)
   else: inventory[full]=entry
  else: ns='.'.join(ns.split('.')[:-1])
map_path='docs/research/100bit-spend-path-20261013/evidence/pin2-replay-20261111/ASPIS-POOL-EXTERNALS-TRUST-MAP-d634ff96a62.tsv'
map_text=git('show','3dbb6b35d880f5124de55a9e48595aa34515a849:'+map_path)
rows={}
for line,row in enumerate(csv.DictReader(io.StringIO(map_text),delimiter='\t'),2): rows[' '.join(row['rust_path'].split())]={'line':line,**row}
axioms={}; all_external=set(); theorems=[]
for p in files:
 e=final[p.name]; output=e['receipt']['stdout.log']
 audits=[]
 for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]",output,re.S):
  names=[n.strip() for n in m.group(2).split(',') if n.strip()]
  assert not set(names)&{'sorryAx','ofReduceBool'}
  audits.append({'theorem':m.group(1),'axioms':names})
  all_external.update(set(names)-{'propext','Classical.choice','Quot.sound'})
 axioms[p.name]={'sha256':sha(p.read_bytes()),'successful_attempt':e['attempt'],'audits':audits}
 for n,line in enumerate(p.read_text().splitlines(),1):
  m=re.match(r'theorem\s+(\S+)',line)
  if m: theorems.append({'name':'AspisRefine.Pool.VaultConfig.Write6.'+m.group(1),'file':str(p.relative_to(ROOT)),'line':n})
externals={}; missing=[]
for name in sorted(all_external):
 if name not in inventory: missing.append({'axiom':name,'reason':'not in X20 external files'});continue
 e=inventory[name]; raw=name.removeprefix('AspisX2.').removeprefix('AspisX1.')
 if raw not in raw_names: missing.append({'axiom':name,'reason':'not in pinned Pool template'})
 if e['rust_path'] not in rows: missing.append({'axiom':name,'rust_path':e['rust_path'],'reason':'no exact trust row'});continue
 externals[name]={**e,'pinned_template_name_present':raw in raw_names,'trust_map':map_path,'trust_map_revision':'3dbb6b35d880f5124de55a9e48595aa34515a849','trust_map_row':rows[e['rust_path']]}
write('VAULT-CONFIG-ROUND6-AXIOMS.json',{'modules':axioms,'external_axioms':externals,'unmapped':missing,'trust_map_sha256':sha(map_text.encode())})
assert not missing,[(m['axiom'],m['reason']) for m in missing]
# Fresh source inventory of the refinement-local dependency closure. The X20
# path pins the emitted/model/Aeneas object roots; old overlay is never used.
module_paths={str(p.relative_to(L))[:-5].replace('/','.'):p for p in L.rglob('*.lean')}
closure={}; pending=[p.stem for p in files]
while pending:
 mod=pending.pop()
 if mod in closure or mod not in module_paths: continue
 p=module_paths[mod]; data=p.read_bytes(); imports=re.findall(r'^import\s+(\S+)',data.decode(),re.M)
 closure[mod]={'file':str(p.relative_to(ROOT)),'sha256':sha(data),'imports':imports}
 pending.extend(imports)
changed=[]
for mod,e in closure.items():
 if mod.startswith('AspisVault') and mod.endswith('6'): continue
 old=subprocess.check_output(['git','show','389459cd05f:'+e['file']],cwd=ROOT)
 if sha(old)!=e['sha256']:changed.append(e['file'])
assert not changed,changed
write('VAULT-CONFIG-ROUND6-INPUTS.json',{'head':git('rev-parse','HEAD').strip(),'initial_upstream_merge':'37369519fba','final_upstream_merge':'c9056f4d52f73a61149516ad9b81553f38f586e5','source_modules':closure,'upstream_changed_in_dependency_closure':changed,'theorems':theorems,'raw_emission_sha256':{'verifier/Funs':'7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3','verifier/Types':'83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40','pool/Funs':'af38ecb89e35009ed2d72dae89ecabb7a24b768128e571fb6b45a6bee78e2e13','pool/Types':'dee7b939cd6ed0ec5afca935596b143f04f25db75cc5cbed78796c34aef68d35'},'environment':'X20','environment_path_sha256':'f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2','lane_bytes':88841366})
text='# Round 6 — complete statements and final axiom audits\n\n'
for p in files:
 text+='## '+p.name+'\n\nSHA256 `'+sha(p.read_bytes())+'`; final receipt `'+final[p.name]['attempt']+'`.\n\n```lean\n'
 text+='\n'.join(f'{i:4} {line}' for i,line in enumerate(p.read_text().splitlines(),1))+'\n```\n\n```text\n'+final[p.name]['receipt']['stdout.log']+'\n```\n\n'
(D/'VAULT-CONFIG-ROUND6-STATEMENTS.md').write_text(text)
print(json.dumps({'new_modules':len(files),'theorems':len(theorems),'external_axioms':len(externals),'local_dependency_modules':len(closure),'final_attempts':{n:e['attempt'] for n,e in final.items()}},indent=2))
