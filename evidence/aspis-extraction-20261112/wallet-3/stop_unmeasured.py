#!/usr/bin/env python3
"""Status: target not yet established. Stop only our zero-call admission waiter."""
import json,os,pathlib,signal,subprocess
w=pathlib.Path.home()/'project-offloads/future-version-20261111/wallet-3'
public=w/'size-14/public'
assert not list(public.glob('size-transfer-*.json')) and not list(public.glob('size-withdrawal-*.json'))
assert all(not json.loads(s)['admit'] for p in public.glob('conditions-*.jsonl') for s in p.read_text().splitlines())
lines=subprocess.check_output(['systemctl','--user','list-units','--type=scope','--state=running','--no-legend','--plain'],text=True).splitlines()
units=[s.split()[0] for s in lines if '/wallet-3/receipts/WALLET3-size-27' in s]
assert len(units)==1
cg=subprocess.check_output(['systemctl','--user','show',units[0],'-p','ControlGroup','--value'],text=True).strip()
owned=[]
for pid in pathlib.Path('/sys/fs/cgroup'+cg+'/cgroup.procs').read_text().split():
    try:args=pathlib.Path('/proc/'+pid+'/cmdline').read_bytes().split(b'\0')
    except FileNotFoundError:continue
    if args[0]==str(w/'target/release/examples/paired').encode() and args[1]==str(w/'size-14').encode():owned.append(int(pid))
assert len(owned)==1
(w/'premeasurement-stop-27.json').write_text(json.dumps(dict(status='target not yet established',unit=units[0],own_child=owned[0],measured_pairs=0,reason='reserve free slot locks while existing lanes finish; prevent continuous admission from starving the exclusive window'),indent=2)+'\n')
os.kill(owned[0],signal.SIGTERM)
