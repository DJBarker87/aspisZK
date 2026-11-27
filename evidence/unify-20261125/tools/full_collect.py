#!/usr/bin/env python3
"""Commit each immutable portable receipt, then acknowledge that target remotely."""
import argparse,csv,io,json,pathlib,subprocess,time,shlex,re
P=argparse.ArgumentParser();P.add_argument('endpoint');P.add_argument('--once',action='store_true');P.add_argument('--target',action='append');P.add_argument('--done-marker',default='DONE-full');a=P.parse_args()
assert re.fullmatch(r'DONE(?:-[A-Za-z0-9_-]+)?',a.done_marker)
E=pathlib.Path('evidence/unify-20261125');lane=__import__('os').environ['UNIFY_LANE']
assert re.fullmatch(r'project-offloads/[A-Za-z0-9_-]+',lane)
def ssh(cmd):
 return subprocess.check_output(['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4','-o','ControlMaster=auto','-o','ControlPersist=300','-o','ControlPath=/tmp/pv-unify-ssh-%C',a.endpoint,cmd],stderr=subprocess.DEVNULL,text=True)
def scope(command):
 return 'export W="$HOME/'+lane+'"; export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh" >/dev/null 2>&1; systemd-run --user --scope --quiet --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 '+command
def git(*args):
 while True:
  # Receipt paths are explicit. Avoid rescanning unrelated untracked files
  # for the status printed by every commit; preserve the commit/ACK barrier.
  config=['-c','status.showUntrackedFiles=no'] if args[0]=='commit' else []
  r=subprocess.run(['git',*config,*args],capture_output=True,text=True)
  if r.returncode==0:return r.stdout
  if 'index.lock' in r.stderr:
   time.sleep(2);continue
  raise RuntimeError(r.stderr)
fields=['run','target','exit','wall_seconds','peak_rss_kib','swap','source_revision','source_sha256','command']
while True:
 if pathlib.Path('/tmp/pv-unify-full-collector-stop').exists():break
 try:data=json.loads(ssh(scope('python3 "$W/tools/status.py" '+a.done_marker)))
 except (subprocess.CalledProcessError,json.JSONDecodeError):
  if a.once:raise
  time.sleep(60);continue
 for r in data['pending']:
  if a.target and r['target'] not in a.target:continue
  path=E/'LEDGER-full.tsv';old=list(csv.DictReader(path.open(),delimiter='\t')) if path.exists() else []
  if not any(x['run']==r['run'] for x in old):
   with path.open('w') as f:
    writer=csv.DictWriter(f,fields,delimiter='\t',lineterminator='\n');writer.writeheader();writer.writerows(old);writer.writerow({k:r[k] for k in fields})
   if r['exit']:
    p=E/'FAILURES-full.tsv';prior=list(csv.DictReader(p.open(),delimiter='\t')) if p.exists() else []
    with p.open('w') as f:
     writer=csv.DictWriter(f,['module','run','exit','diagnostic'],delimiter='\t',lineterminator='\n');writer.writeheader();writer.writerows(prior);writer.writerow(dict(module=r['target'],run=r['run'],exit=r['exit'],diagnostic=r.get('diagnostic','')))
   for p in [path,E/'FAILURES-full.tsv']:
    if p.exists():
     text=p.read_text();assert all(x not in text for x in [a.endpoint,*a.endpoint.split('@'),'/'+ 'home/','/'+ 'Users/'])
   git('add',str(E/'LEDGER-full.tsv'),*([str(E/'FAILURES-full.tsv')] if (E/'FAILURES-full.tsv').exists() else []))
   git('commit','-m',f"Unify: certificate {r['target']} exit {r['exit']}; Tool record, nothing proved")
   print(r['run'],r['target'],r['exit'],flush=True)
  committed=list(csv.DictReader(io.StringIO(git('show','HEAD:'+str(path))),delimiter='\t'))
  if not any(x['run']==r['run'] for x in committed):
   git('add',str(path))
   git('commit','-m',f"Unify: recover {r['target']} receipt before acknowledgement; Tool record, nothing proved")
  # ACK follows a durable local commit; it is never sent for an unrecorded target.
  ssh(scope('touch "$W/receipts/'+r['run']+'/ACK"'))
 if data['done']:
  print(json.dumps(data['summary']),flush=True);break
 if a.once:break
 time.sleep(0.2)
