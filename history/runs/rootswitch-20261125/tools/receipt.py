#!/usr/bin/env python3
"""Write a small portable receipt; retain all raw timing/output on host."""
import hashlib,json,os,pathlib,sys
m,attempt,rc,cap,mem=sys.argv[1:];w=pathlib.Path(os.environ['W']);p=w/'receipts'/attempt
values=(p/'time').read_text().splitlines()[-1].split('\t') if (p/'time').exists() else ['unknown']*3
r=dict(run=attempt,target=m,exit=int(rc),wall_seconds=values[0],peak_rss_kib=values[1],swap=values[2],source_revision=(w/'SOURCE_REVISION').read_text().strip(),source_sha256=hashlib.sha256((w/'src'/pathlib.Path(*m.split('.')).with_suffix('.lean')).read_bytes()).hexdigest(),command=f'turn.sh; systemd-run --user --scope MemoryHigh={int(cap)-1}G MemoryMax={cap}G MemorySwapMax=0 lake env env LEAN_PATH=$LEAN_PATH lean --root=$W/src -j1 -M{mem} -DElab.async=false')
extra={'AspisFormal.CircleFibreRoots':' -DmaxRecDepth=20000','R0P.CircleSampler':' -DmaxHeartbeats=1000000'}.get(m,'')
rel=m.replace('.','/')
r['command']+=extra+' -o $W/objects/'+rel+'.olean $W/src/'+rel+'.lean'
obj=w/'objects'/pathlib.Path(*m.split('.')).with_suffix('.olean')
r['object_sha256']=hashlib.sha256(obj.read_bytes()).hexdigest() if int(rc)==0 else ''
if int(rc) and obj.exists():
 obj.rename(p/'FAILED.olean')
tmp=p/'result.tmp';tmp.write_text(json.dumps(r)+'\n');tmp.rename(p/'result.json')
