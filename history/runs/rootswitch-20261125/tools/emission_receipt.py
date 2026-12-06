#!/usr/bin/env python3
import json,sys
from emission_core import W, source, digest, context, object_path
m,label,rc,cap,mem=sys.argv[1:];p=W/'receipts'/label
values=(p/'time').read_text().splitlines()[-1].split('\t') if (p/'time').exists() else ['unknown']*3
root='$W/emission-src' if m.startswith('ProverAspis.') else '$W/src';rel=m.replace('.','/')
command=f'turn.sh; systemd-run --user --scope MemoryHigh={int(cap)-1}G MemoryMax={cap}G MemorySwapMax=0 lake env env LEAN_PATH=$LEAN_PATH lean --root={root} -j1 -M{mem} -DElab.async=false'
command+={'AspisFormal.CircleFibreRoots':' -DmaxRecDepth=20000','R0P.CircleSampler':' -DmaxHeartbeats=1000000'}.get(m,'')
r=dict(run=label,target=m,exit=int(rc),wall_seconds=values[0],peak_rss_kib=values[1],swap=values[2],
       source_revision=(W/'EMISSION_SOURCE_REVISION').read_text().strip(),source_sha256=digest(source(m)),
       context_sha256=context(m),object_sha256=digest(object_path(m)) if int(rc)==0 else '',
       command=command+f' -o $W/objects-emission/{rel}.olean {root}/{rel}.lean')
if int(rc) and object_path(m).exists():object_path(m).rename(p/'FAILED.olean')
(p/'result.tmp').write_text(json.dumps(r)+'\n');(p/'result.tmp').rename(p/'result.json')
