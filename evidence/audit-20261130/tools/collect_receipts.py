#!/usr/bin/env python3
"""Collect summary records, never raw host stdout/stderr files."""
import csv,hashlib,json,os,pathlib,re,subprocess,sys
E=pathlib.Path(__file__).resolve().parents[1];root=E.parents[1]
revisions=['e5f4584e4fe','e5f4584e4fe','da7eaab37e9','f4bbe113d63','f4bbe113d63','92f3b5df22a','92f3b5df22a','fe3498bd819','bd51f41e52f','e82aa6b9cb7']
if len(sys.argv)>1: revisions += [sys.argv[1]]*7
revisions += sys.argv[2:]
remote='''import pathlib,json
w=pathlib.Path.home()/'project-offloads/codex-pv-audit'
out={}
for r in sorted((w/'receipts').glob('j*')):
 if (r/'DONE').exists(): out[r.name]={k:(r/k).read_text() for k in ('ledger.tsv','output') if (r/k).exists()}
p=w/'source-cache-check.json'
if p.exists():out['cache']=json.loads(p.read_text())
print(json.dumps(out))
'''
cmd=['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',os.environ['BUILD_SSH'],
 'export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh"; systemd-run --user --scope --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 python3 -']
p=subprocess.run(cmd,input=remote,capture_output=True,text=True,check=True)
result=json.loads(p.stdout);rows=[];axioms={}
for i,rev in enumerate(revisions,1):
 label=f'j{i:03d}';r=result[label]; row=list(csv.DictReader(r['ledger.tsv'].splitlines(),delimiter='\t'))[0]
 full=subprocess.check_output(['git','rev-parse',rev],cwd=root,text=True).strip()
 data=subprocess.check_output(['git','show',full+':'+row['target']],cwd=root)
 assert hashlib.sha256(data).hexdigest()==row['source_sha256']
 row['source_revision']=full; rows.append(row)
 if row['exit']=='0':
  for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]",r['output'],re.S):
   vals=[x.strip().replace('choice','Classical.choice') if x.strip()=='choice' else x.strip() for x in m[2].split(',')]
   assert 'sorryAx' not in vals
   axioms[m[1]]=(label,','.join(vals))
  for m in re.finditer(r"'([^']+)' does not depend on any axioms",r['output']):axioms[m[1]]=(label,'')
with (E/'LEDGER.tsv').open('w') as f:
 w=csv.DictWriter(f,fieldnames=list(rows[0]),delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
with (E/'AXIOMS.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['declaration','successful_run','axioms'])
 for n,(label,ax) in sorted(axioms.items()):w.writerow([n,label,ax])
if 'cache' in result:(E/'CACHE-CHECK.json').write_text(json.dumps(result['cache'],indent=2)+'\n')
print('Summary receipts:',len(rows),'successful axiom sets:',len(axioms))
