from pathlib import Path
import re,json,hashlib,subprocess,tarfile
D=Path(__file__).parent; root=Path('docs/research/future-version/lean/refine')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
mods=json.load(open(D/'stream-a-landed.json'))['modules']
for p in root.rglob('*.lean'):
 m=str(p.relative_to(root).with_suffix('')).replace('/','.')
 mods[m]={'source':str(p),'source_sha256':sha(p),'imports':re.findall(r'^import\s+(\S+)',p.read_text(),re.M)}
targets=sorted(m for m in mods if m.startswith('AspisState') and '.' not in m)
def closure(m,seen=None):
 seen=set() if seen is None else seen
 if m in seen:return seen
 seen.add(m)
 for d in mods.get(m,{}).get('imports',[]):closure(d,seen)
 return seen
cl={m:sorted(closure(m)-{m}) for m in targets}
order=[]
while len(order)<len(targets):
 ready=sorted(m for m in targets if m not in order and not(set(cl[m])&set(targets)-set(order)))
 assert ready,'cycle'
 order+=ready
lp='/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:'+Path('docs/research/future-version/env/x21/lean_path_pool_bind.txt').read_text().strip()
plan={'LEAN_PATH':lp,'status':'Status: target not yet established','revision':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),'stream_a_revision':subprocess.check_output(['git','rev-parse','origin/aspis/rekey-x21-20261117'],text=True).strip(),'order':order,'modules':{m:mods[m] for m in sorted(set().union(*(set(v) for v in cl.values()))|set(targets)) if m in mods},'closure':cl}
(D/'PLAN.json').write_text(json.dumps(plan,indent=2)+'\n')
with tarfile.open(D/'sources.tar.gz','w:gz') as t:
 for m in targets:t.add(mods[m]['source'],arcname=m+'.lean')
print('\n'.join(f'{i+1} {m}' for i,m in enumerate(order)))
