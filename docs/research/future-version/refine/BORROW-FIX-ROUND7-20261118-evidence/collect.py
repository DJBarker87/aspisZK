"""Collect existing receipts; BUILD_USER and BUILD_HOST are private inputs.
Public records retain metrics, source/git hashes and hashes of original logs.
No compile is launched. W denotes the build-root path and is redacted in output.
"""
import hashlib,json,os,pathlib,re,subprocess
D=pathlib.Path(__file__).parent
BUILD_USER=os.environ['BUILD_USER']
BUILD_HOST=os.environ['BUILD_HOST']
W=os.environ.get('BUILD_ROOT',f'/home/{BUILD_USER}/project-offloads/future-version-20261111')
HOST=f'{BUILD_USER}@{BUILD_HOST}'
def public(x):
 if isinstance(x,str):
  return x.replace(W,'W').replace(BUILD_USER,'BUILD_USER').replace(BUILD_HOST,'BUILD_HOST')
 if isinstance(x,list): return [public(v) for v in x]
 if isinstance(x,dict): return {public(k):public(v) for k,v in x.items()}
 return x
remote=f'''import pathlib,json,hashlib
W=pathlib.Path({W!r})
a=[]
for d in sorted((W/'receipts').glob('BFIX7*')):
 if not (d/'exit').exists(): continue
 files={{p.name:p.read_text() for p in d.iterdir() if p.is_file()}}
 a.append({{'attempt':d.name,'files':files,'raw_file_sha256':{{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in d.iterdir() if p.is_file()}}}})
print(json.dumps(a))
'''
r=subprocess.run(['ssh','-o','BatchMode=yes',HOST,'python3 -'],input=remote,text=True,capture_output=True,check=True)
items=json.loads(r.stdout)
for item in items:
 f=item['files']; lines=f['stdout.log'].splitlines()
 item.update(target=f['argv.txt'].splitlines()[-1],source_sha256=lines[1].split()[0],
  revision=subprocess.check_output(['git','rev-parse',lines[2]],text=True).strip(),
  exit=int(f['exit']),LEAN_PATH=lines[0].removeprefix('LEAN_PATH='),
  wall=re.search(r'Elapsed .*?: (.*)',f['time.log']).group(1),
  peak_rss_kb=int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',f['time.log']).group(1)),
  swaps=int(re.search(r'Swaps: (\d+)',f['time.log']).group(1)),
  receipt_path='W/receipts/'+item['attempt'],
  command='FV_CAP_G=8 bash $W/fv_slot.sh '+item['attempt']+' 300 bash $W/p0/bfix/scripts/run.sh '+f['argv.txt'].splitlines()[-1])
items=public(items)
root=pathlib.Path('docs/research/future-version/lean/refine')
paths=sorted(root.glob('AspisVaultPhysical*7.lean'))
final=[]
for p in paths:
 h=hashlib.sha256(p.read_bytes()).hexdigest()
 matches=[a for a in items if a['source_sha256']==h and a['exit']==0]
 final.append({'file':str(p),'sha256':h,'successful_attempt':matches[-1]['attempt'] if matches else None})
(D/'COMPILES.json').write_text(json.dumps({'environment_pin':'25693841f3e','redaction':'W=BUILD_ROOT; BUILD_USER/BUILD_HOST are private environment inputs. Original logs retained on host; raw_file_sha256 authenticates original bytes. Displayed command/paths use these public substitutions.','runner_reference':'Unchanged run.sh and existing compiled dependency overlays reused by LEAN_PATH reference; no dependency object tree copied.','attempts':items,'final':final},indent=2)+'\n')
text=['# Round 7 exact source and statement appendix','All source hashes and line numbers refer to these exact bytes. Full statements include all binders. No Layer 1 refinement is claimed.']
for p in paths:
 text.extend(['','## '+str(p),'SHA256 '+hashlib.sha256(p.read_bytes()).hexdigest(),'```lean']+[f'{i:4}  {l}'.rstrip() for i,l in enumerate(p.read_text().splitlines(),1)]+['```'])
(D/'STATEMENTS.md').write_text('\n'.join(text)+'\n')
audit=next(i for i in items if i['attempt']=='BFIX7-audit-01')
real=[i for i in items if i['attempt'].startswith('BFIX7-realshape-') and i['exit']==0][-1]
text=['# Executed round-7 theorem audits','Public paths use W and BUILD_USER; original stdout hashes are in COMPILES.json.']
for a in [audit,real]:
 text.extend(['','## '+a['receipt_path'],'Git revision '+a['revision']+'; source SHA256 '+a['source_sha256'],'```text',a['files']['stdout.log'],'```'])
(D/'AXIOMS.md').write_text('\n'.join(text)+'\n')
print(json.dumps(final,indent=2))
