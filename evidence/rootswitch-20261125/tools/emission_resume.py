#!/usr/bin/env python3
"""Pause/restart only our idle emission controller, retaining all accepted objects.

This deploys committed tool changes only. It never changes a selected Lean source.
"""
import argparse,pathlib,shlex,subprocess
p=argparse.ArgumentParser();p.add_argument('endpoint');p.add_argument('--round',required=True)
mode=p.add_mutually_exclusive_group();mode.add_argument('--pause-only',action='store_true');mode.add_argument('--start-stopped',action='store_true');a=p.parse_args()
assert a.round.replace('-','').replace('_','').isalnum()
E='evidence/rootswitch-20261125'
assert pathlib.Path('/tmp/rootswitch-collector-stop').exists(),'stop collector first'
assert not subprocess.check_output(['git','diff','HEAD','--',E+'/tools']),'commit tools first'
rev=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
barrier='''import json,os,pathlib,signal
w=pathlib.Path(os.environ['W']);pending=[p for p in (w/'receipts').glob('*/result.json') if not (p.parent/'ACK').exists()]
assert len(pending)==1,('need one completed unacknowledged receipt',len(pending))
assert json.loads(pending[0].read_text()).get('context_sha256'),'not an emission barrier'
expected=['python3',str(w/'tools/emission_controller.py')];pids=[]
for d in pathlib.Path('/proc').iterdir():
 if not d.name.isdigit():continue
 try:cmd=[x.decode() for x in (d/'cmdline').read_bytes().split(b'\\0') if x]
 except (FileNotFoundError,PermissionError):continue
 if cmd==expected:pids.append(int(d.name))
assert len(pids)==1,('our emission controller count',len(pids))
pid=pids[0];assert not pathlib.Path(f'/proc/{pid}/task/{pid}/children').read_text().strip(),'controller has an active child'
os.kill(pid,signal.SIGTERM);(w/'EMISSION-RUN-STATUS').write_text('paused at completed receipt barrier'+chr(10))
'''
def run(cmd,stdin=None):
    return subprocess.run(['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',a.endpoint,cmd],stdin=stdin,capture_output=True,check=True)
prefix='export W="$HOME/project-offloads/rootswitch"; export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh" >/dev/null 2>&1; systemd-run --user --scope --quiet --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 '
if not a.start_stopped:run(prefix+'python3 -c '+shlex.quote(barrier))
else:
    check='''import os,pathlib
w=pathlib.Path(os.environ['W']);assert (w/'DONE').exists(),'layout walk incomplete'
assert not (w/'DONE-emission').exists(),'emission walk complete; no unchanged replay'
assert (w/'EMISSION_SOURCE_REVISION').exists(),'emission sources not installed'
for d in pathlib.Path('/proc').iterdir():
 if not d.name.isdigit():continue
 try:cmd=[x.decode() for x in (d/'cmdline').read_bytes().split(b'\\0') if x]
 except (FileNotFoundError,PermissionError):continue
 assert not any(x==str(w/'tools'/n) for n in ['controller.py','emission_controller.py'] for x in cmd),'lane controller already active'
 assert not any(x=='--root='+str(w/n) for n in ['src','emission-src'] for x in cmd),'lane Lean process active'
'''
    run(prefix+'python3 -c '+shlex.quote(check))
if a.pause_only:
    print('paused our emission controller; retained all source, objects and receipts');raise SystemExit(0)
archive=subprocess.Popen(['git','archive',rev,E+'/tools'],stdout=subprocess.PIPE)
script='set -eu; mkdir -p "$W/tool-revisions/'+rev+'"; tar -xf - -C "$W/tool-revisions/'+rev+'"; cp "$W/tool-revisions/'+rev+'/'+E+'/tools/"* "$W/tools/"; printf "%s\\n" '+shlex.quote(rev)+' > "$W/EMISSION_SOURCE_REVISION"; printf "%s\\n" active > "$W/EMISSION-RUN-STATUS"; nohup env ROOTSWITCH_EMISSION_ROUND='+shlex.quote(a.round)+' bash "$W/tools/emission_launch.sh" > "$W/'+a.round+'-launcher" 2>&1 < /dev/null &'
run(prefix+'bash -c '+shlex.quote(script),archive.stdout);archive.stdout.close();assert archive.wait()==0
print('resumed committed emission tools',rev,'round',a.round)
