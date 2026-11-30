#!/usr/bin/env python3
"""Collect summary records, never raw host stdout/stderr files."""
import csv,hashlib,json,os,pathlib,re,subprocess,sys
E=pathlib.Path(__file__).resolve().parents[1];root=E.parents[1]
remote='''import pathlib,json
w=pathlib.Path.home()/'project-offloads/codex-pv-v1close'
out={}
for r in sorted((w/'receipts').glob('j*')):
 if (r/'DONE').exists(): out[r.name]={k:(r/k).read_text() for k in ('ledger.tsv','output') if (r/k).exists()}
print(json.dumps(out))
'''
cmd=['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',os.environ['BUILD_SSH'],
 'export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh"; systemd-run --user --scope --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 python3 -']
p=subprocess.run(cmd,input=remote,capture_output=True,text=True,check=True)
result=json.loads(p.stdout);rows=[];axioms={}
for label,r in sorted(result.items()):
 if 'ledger.tsv' not in r: continue  # Preflight failure: no Lean process was launched.
 row=list(csv.DictReader(r['ledger.tsv'].splitlines(),delimiter='\t'))[0]
 rev=row['source_revision']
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
 w=csv.writer(f,delimiter='\t',lineterminator='\n',quoting=csv.QUOTE_ALL);w.writerow(['declaration','successful_run','axioms'])
 for n,(label,ax) in sorted(axioms.items()):w.writerow([n,label,ax])
print('Summary receipts:',len(rows),'successful axiom sets:',len(axioms))
