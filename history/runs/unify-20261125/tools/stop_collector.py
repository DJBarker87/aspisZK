#!/usr/bin/env python3
"""Stop collection only at its own receipt barrier; never interrupt a git child."""
import argparse,pathlib,re,subprocess,time
p=argparse.ArgumentParser();p.add_argument('--clear',action='store_true');a=p.parse_args()
sentinel=pathlib.Path('/tmp/pv-unify-collector-stop');label='local.codex.pv-unify-20261125.collector'
if a.clear:
 sentinel.unlink(missing_ok=True);print('cleared deliberate collection stop');raise SystemExit
sentinel.touch();deadline=time.monotonic()+55
def active():
 pids=[]
 for line in subprocess.check_output(['ps','-axo','pid=,command='],text=True).splitlines():
  parts=line.strip().split(None,2)
  if len(parts)>=3 and pathlib.Path(parts[1]).name.lower().startswith('python') and 'evidence/unify-20261125/tools/collect.py' in parts[2]:pids.append(int(parts[0]))
 service=subprocess.run(['launchctl','list',label],capture_output=True,text=True)
 match=re.search(r'"PID"\s*=\s*(\d+)',service.stdout)
 if match:pids.append(int(match[1]))
 return sorted(set(pids))
while active() and time.monotonic()<deadline:time.sleep(.2)
assert not active(),'collector remains active; leave sentinel and wait, do not signal it'
subprocess.run(['launchctl','remove',label],capture_output=True)
print('collector stopped gracefully; idle service unregistered')
