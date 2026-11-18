import hashlib,json,pathlib,re,subprocess
D=pathlib.Path(__file__).parent
W='/home/dombarker/project-offloads/future-version-20261111'
remote='''import pathlib,json
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
a=[]
for d in sorted((W/'receipts').glob('BFIX7*')):
 if not (d/'exit').exists(): continue
 a.append({'attempt':d.name,'files':{p.name:p.read_text() for p in d.iterdir() if p.is_file()}})
print(json.dumps(a))
'''
r=subprocess.run(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -'],input=remote,text=True,capture_output=True,check=True)
items=json.loads(r.stdout)
for item in items:
 f=item['files']; out=f['stdout.log']; lines=out.splitlines()
 item.update(target=f['argv.txt'].splitlines()[-1],source_sha256=lines[1].split()[0],
  revision=subprocess.check_output(['git','rev-parse',lines[2]],text=True).strip(),
  exit=int(f['exit']),LEAN_PATH=lines[0].removeprefix('LEAN_PATH='),
  wall=re.search(r'Elapsed .*?: (.*)',f['time.log']).group(1),
  peak_rss_kb=int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',f['time.log']).group(1)),
  swaps=int(re.search(r'Swaps: (\d+)',f['time.log']).group(1)),
  receipt_path='W/receipts/'+item['attempt'],
  command='FV_CAP_G=8 bash $W/fv_slot.sh '+item['attempt']+' 300 bash $W/p0/bfix/scripts/run.sh '+f['argv.txt'].splitlines()[-1])
root=pathlib.Path('docs/research/future-version/lean/refine')
paths=sorted(root.glob('AspisVaultPhysical*7.lean'))
final=[]
for p in paths:
 h=hashlib.sha256(p.read_bytes()).hexdigest()
 matches=[a for a in items if a['source_sha256']==h and a['exit']==0]
 final.append({'file':str(p),'sha256':h,'successful_attempt':matches[-1]['attempt'] if matches else None})
(D/'COMPILES.json').write_text(json.dumps({'environment_pin':'25693841f3e','runner_reference':'BORROW-FIX-20261118-evidence/COMPILES.json; unchanged run.sh; existing compiled dependency overlays reused by LEAN_PATH reference; no dependency object tree copied','attempts':items,'final':final},indent=2)+'\n')
text=['# Round 7 exact source and statement appendix','All paths below are additions. Line numbers belong to the source bytes hashed here. Full statements include every binder and definition used to interpret the local interface. No complete runtime refinement is claimed.']
for p in paths:
 text.extend(['','## '+str(p),'SHA256 '+hashlib.sha256(p.read_bytes()).hexdigest(),'```lean']+[f'{i:4}  {l}'.rstrip() for i,l in enumerate(p.read_text().splitlines(),1)]+['```'])
(D/'STATEMENTS.md').write_text('\n'.join(text)+'\n')
print(json.dumps(final,indent=2))

audit=next(i for i in items if i['attempt']=='BFIX7-audit-01')
(D/'AXIOMS.md').write_text('# Complete executed round-7 audit\n\nReceipt W/receipts/BFIX7-audit-01, revision '+audit['revision']+'; source SHA256 '+audit['source_sha256']+'. Every new theorem is checked here.\n\n```text\n'+audit['files']['stdout.log']+'\n```\n')

real=[i for i in items if i['attempt'].startswith('BFIX7-realshape-') and i['exit']==0]
if real:
 with (D/'AXIOMS.md').open('a') as f:
  f.write('\n## Final real-shaped satisfier audit\n\nReceipt '+real[-1]['receipt_path']+', revision '+real[-1]['revision']+'.\n\n```text\n'+real[-1]['files']['stdout.log']+'\n```\n')
