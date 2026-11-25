#!/usr/bin/env python3
"""Commit each immutable portable receipt, then acknowledge that target remotely."""
import argparse,csv,io,json,pathlib,subprocess,time,shlex
P=argparse.ArgumentParser();P.add_argument('endpoint');P.add_argument('--once',action='store_true');a=P.parse_args()
E=pathlib.Path('evidence/unify-20261125');lane='project-offloads/codex-pv-unify-20261125'
def ssh(cmd):
 return subprocess.check_output(['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',a.endpoint,cmd],stderr=subprocess.DEVNULL,text=True)
def scope(command):
 return 'export W="$HOME/'+lane+'"; export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh" >/dev/null 2>&1; systemd-run --user --scope --quiet --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 '+command
fields=['run','target','exit','wall_seconds','peak_rss_kib','swap','source_revision','source_sha256','command']
while True:
 try:data=json.loads(ssh(scope('python3 "$W/tools/status.py"')))
 except (subprocess.CalledProcessError,json.JSONDecodeError):
  if a.once:raise
  time.sleep(60);continue
 for r in data['pending']:
  path=E/'LEDGER.tsv';old=list(csv.DictReader(path.open(),delimiter='\t')) if path.exists() else []
  if not any(x['run']==r['run'] for x in old):
   with path.open('w') as f:
    writer=csv.DictWriter(f,fields,delimiter='\t',lineterminator='\n');writer.writeheader();writer.writerows(old);writer.writerow({k:r[k] for k in fields})
   if r['exit']:
    p=E/'FAILURES.tsv';prior=list(csv.DictReader(p.open(),delimiter='\t')) if p.exists() else []
    with p.open('w') as f:
     writer=csv.DictWriter(f,['module','run','exit','diagnostic'],delimiter='\t',lineterminator='\n');writer.writeheader();writer.writerows(prior);writer.writerow(dict(module=r['target'],run=r['run'],exit=r['exit'],diagnostic=r.get('diagnostic','')))
   for p in [path,E/'FAILURES.tsv']:
    if p.exists():
     text=p.read_text();assert all(x not in text for x in [a.endpoint,*a.endpoint.split('@'),'/'+ 'home/','/'+ 'Users/'])
   subprocess.run(['git','add',str(E/'LEDGER.tsv')]+([str(E/'FAILURES.tsv')] if (E/'FAILURES.tsv').exists() else []),check=True,stdout=subprocess.DEVNULL)
   subprocess.run(['git','commit','-m',f"Unify: record {r['target']} exit {r['exit']}; Tool record, nothing proved"],check=True,stdout=subprocess.DEVNULL)
   print(r['run'],r['target'],r['exit'],flush=True)
  # ACK follows a durable local commit; it is never sent for an unrecorded target.
  ssh(scope('touch "$W/receipts/'+r['run']+'/ACK"'))
 if data['done']:
  print(json.dumps(data['summary']),flush=True);break
 if a.once:break
 time.sleep(2)
