#!/usr/bin/env python3
"""Commit portable per-target receipts before acknowledging the next target."""
import argparse, csv, io, json, pathlib, subprocess, time
P=argparse.ArgumentParser();P.add_argument('endpoint');P.add_argument('--once',action='store_true');P.add_argument('--phase',choices=['layout','emission'],default='layout');a=P.parse_args()
E=pathlib.Path('evidence/rootswitch-20261125')
assert subprocess.check_output(['git','branch','--show-current'],text=True).strip()=='codex/pv-rootswitch-20261125'
def ssh(cmd):
    return subprocess.check_output(['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15',
        '-o','ServerAliveCountMax=4','-o','ControlMaster=auto','-o','ControlPersist=300',
        '-o','ControlPath=/tmp/rootswitch-ssh-%C',a.endpoint,cmd],stderr=subprocess.DEVNULL,text=True)
def scope(cmd):
    return 'export W="$HOME/project-offloads/rootswitch"; export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh" >/dev/null 2>&1; systemd-run --user --scope --quiet --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 '+cmd
def git(*args):
    while True:
        r=subprocess.run(['git','-c','status.showUntrackedFiles=no',*args],capture_output=True,text=True)
        if r.returncode==0:return r.stdout
        if 'index.lock' in r.stderr: time.sleep(2);continue
        raise RuntimeError(r.stderr)
prefix='EMISSION-' if a.phase=='emission' else ''
marker='DONE-emission' if a.phase=='emission' else 'DONE'
fields=['run','target','exit','wall_seconds','peak_rss_kib','swap','source_revision','source_sha256','object_sha256','command']
if a.phase=='emission':fields.insert(-1,'context_sha256')
def read(p): return list(csv.DictReader(p.open(),delimiter='\t')) if p.exists() else []
def write(p, rows, fields):
    with p.open('w') as f:
        w=csv.DictWriter(f,fields,delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
def portable(s):
    assert all(x not in s for x in [a.endpoint,*a.endpoint.split('@'),'/'+ 'home/', '/'+ 'Users/']), 'private host identifier in portable evidence'
pending_ack=None
while True:
    if pathlib.Path('/tmp/rootswitch-collector-stop').exists(): break
    command='python3 "$W/tools/status.py" '+marker+' --wait '+('0' if a.once else '55')
    if pending_ack:command+=' --ack '+pending_ack
    try:
        data=json.loads(ssh(scope(command)))
        pending_ack=None
    except (subprocess.CalledProcessError,json.JSONDecodeError):
        if a.once:raise
        time.sleep(30);continue
    for r in data['pending']:
        path=E/(prefix+'LEDGER.tsv');old=read(path)
        if not any(x['run']==r['run'] for x in old):
            write(path, old+[{k:r[k] for k in fields}], fields)
            paths=[path]
            if r['exit']:
                failures=E/(prefix+'FAILURES.tsv')
                write(failures,read(failures)+[dict(module=r['target'],run=r['run'],exit=r['exit'],diagnostic=r.get('diagnostic',''))],
                      ['module','run','exit','diagnostic']);paths.append(failures)
            for p in paths:portable(p.read_text())
            git('add',*map(str,paths))
            git('commit','-m',f"Root switch: {r['target']} exit {r['exit']}; Composition record, target not established")
            print(r['run'],r['target'],r['exit'],flush=True)
        committed=list(csv.DictReader(io.StringIO(git('show','HEAD:'+str(path))),delimiter='\t'))
        assert any(x['run']==r['run'] for x in committed), 'receipt not committed'
        assert pending_ack is None,'multiple pending targets at a sequential barrier'
        pending_ack=r['run']
        if a.once:
            ssh(scope('touch "$W/receipts/'+pending_ack+'/ACK"'));pending_ack=None
    if data['done']:
        print(json.dumps(data['summary']),flush=True);break
    if a.once:break
    if not pending_ack:time.sleep(1)
