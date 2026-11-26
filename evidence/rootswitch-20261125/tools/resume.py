#!/usr/bin/env python3
"""Replace our idle controller at a receipt barrier; retain all source/objects.

Only tool files change. A live compile or an unrelated process is never stopped.
Run with local collection stopped, then resume collection after submission.
"""
import argparse, pathlib, shlex, subprocess
p=argparse.ArgumentParser();p.add_argument('endpoint');p.add_argument('--round',required=True)
mode=p.add_mutually_exclusive_group();mode.add_argument('--pause-only',action='store_true');mode.add_argument('--start-stopped',action='store_true');a=p.parse_args()
assert a.round.replace('-','').replace('_','').isalnum()
E='evidence/rootswitch-20261125'
assert pathlib.Path('/tmp/rootswitch-collector-stop').exists(), 'stop collector first'
assert not subprocess.check_output(['git','diff','HEAD','--',E+'/tools']), 'commit tools first'
rev=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
barrier='''import json,os,pathlib,signal
w=pathlib.Path(os.environ['W']);pending=[p for p in (w/'receipts').glob('*/result.json') if not (p.parent/'ACK').exists()]
assert len(pending)==1,('need exactly one completed unacknowledged target',len(pending))
expected=['python3',str(w/'tools/controller.py')]
pids=[]
for d in pathlib.Path('/proc').iterdir():
 if d.name.isdigit():
  try:cmd=(d/'cmdline').read_bytes().split(b'\\0');cmd=[v.decode() for v in cmd if v]
  except (FileNotFoundError,PermissionError):continue
  if cmd==expected:pids.append(int(d.name))
assert len(pids)==1,('our controller count',len(pids))
pid=pids[0]
assert not pathlib.Path(f'/proc/{pid}/task/{pid}/children').read_text().strip(),'controller has an active child'
os.kill(pid,signal.SIGTERM)
(w/'RUN-STATUS').write_text('paused at completed receipt barrier'+chr(10))
'''
def run(cmd, stdin=None):
    return subprocess.run(['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',a.endpoint,cmd],stdin=stdin,capture_output=True,check=True)
prefix='export W="$HOME/project-offloads/rootswitch"; export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh" >/dev/null 2>&1; systemd-run --user --scope --quiet --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 '
if not a.start_stopped:
    run(prefix+'python3 -c '+shlex.quote(barrier))
else:
    check='''import os,pathlib
w=pathlib.Path(os.environ['W'])
for d in pathlib.Path('/proc').iterdir():
 if not d.name.isdigit():continue
 try:cmd=[x.decode() for x in (d/'cmdline').read_bytes().split(b'\\0') if x]
 except (FileNotFoundError,PermissionError):continue
 assert cmd!=['python3',str(w/'tools/controller.py')],'controller already active'
 assert not any(x=='--root='+str(w/'src') for x in cmd),'lane Lean process still active'
'''
    run(prefix+'python3 -c '+shlex.quote(check))
if a.pause_only:
    print('paused our controller at a completed receipt barrier; retained all sources, objects and receipts')
    raise SystemExit(0)
archive=subprocess.Popen(['git','archive',rev,E+'/tools'],stdout=subprocess.PIPE)
cmd=prefix+'''bash -c 'set -eu; mkdir -p "$W/tool-revisions/''' + rev + '''"; tar -xf - -C "$W/tool-revisions/''' + rev + '''"; cp "$W/tool-revisions/''' + rev + '/' + E + '''/tools/"* "$W/tools/"; printf "%s\\n" ''' + shlex.quote(rev) + ''' > "$W/SOURCE_REVISION"; printf "%s\\n" active > "$W/RUN-STATUS"; nohup env ROOTSWITCH_ROUND=''' + shlex.quote(a.round) + ''' bash "$W/tools/launch.sh" > "$W/''' + a.round + '''-launcher" 2>&1 < /dev/null &' '''
run(cmd,archive.stdout);archive.stdout.close();assert archive.wait()==0
print('resumed at committed tools',rev,'round',a.round)
