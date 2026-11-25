#!/usr/bin/env python3
"""Status: target not yet established. Read-only host admission snapshot."""
import json,os,pathlib,subprocess,sys,time
own=pathlib.Path('/proc/self/cgroup').read_text().strip().split(':')[-1].split('/')
scopes=[];heavy=[]
for mode in ([],['--user']):
    r=subprocess.run(['systemctl',*mode,'list-units','--type=scope','--state=running','--no-legend','--plain'],capture_output=True,text=True,check=True)
    for line in r.stdout.splitlines():
        name=line.split()[0]
        details=subprocess.run(['systemctl',*mode,'show',name,'-p','MemoryMax','-p','MemoryCurrent'],capture_output=True,text=True,check=True).stdout
        scopes.append(dict(mode=mode,name=name,properties=details))
        if name in own or name=='init.scope' or name.startswith(('session-','docker-','machine-','run-')):continue
        heavy.append(name)
uptime=subprocess.run(['uptime'],capture_output=True,text=True,check=True).stdout.strip()
load=float(pathlib.Path('/proc/loadavg').read_text().split()[0])
v=dict(status='target not yet established',time_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),uptime=uptime,load=load,own_cgroup=own,scopes=scopes,other_heavy_scopes=heavy,admit=load<4 and not heavy)
print(json.dumps(v),flush=True)
sys.exit(0 if v['admit'] else 75)
