#!/usr/bin/env python3
"""Host-only serial affected-closure rebuild. Stops at the first failed target.

Existing round-one successes are reused only with matching source and object.
Every affected predecessor must be in the success ledger before launch.
"""
import csv, hashlib, json, os, pathlib, re, subprocess, time

W = pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
L = W / 'p0/bind'
if (L/'STOP-raw-serializer-obstruction').exists():
    raise SystemExit('STOP: raw serializer correction exceeds proof-only scope; see R-BIND-ROUND2.md')
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p, data):
    q = p.with_name(p.name + '.new'); q.write_text(data); q.replace(p)
rows = {r['module']: r for r in csv.DictReader((L/'records/impact.tsv').open(), delimiter='\t')}
deps = {m: set(r['imports'].split(',')) & rows.keys() for m,r in rows.items()}
order = []
def visit(m):
    if m in order: return
    for d in sorted(deps[m]): visit(d)
    order.append(m)
for m in sorted(rows): visit(m)
assert len(order) == 550
for m in order:
    p = L/'src'/(m.replace('.', '/')+'.lean')
    if not p.exists():
        p.parent.mkdir(parents=True, exist_ok=True)
        put(p, pathlib.Path(rows[m]['source']).read_text())
put(L/'records/rebuild-order.json', json.dumps(order, indent=2)+'\n')
ledger = L/'ledger.tsv'
fields = ['module','source_sha256','attempt','exit','wall','peak_RSS_KiB']
if not ledger.exists(): put(ledger, '\t'.join(fields)+'\n')
success = {r['module']: r for r in csv.DictReader(ledger.open(), delimiter='\t') if r['exit']=='0'}
def record(m, a, rc):
    r = W/'receipts'/a
    txt = (r/'time.log').read_text()
    wall = re.search(r'Elapsed .*?: (.*)',txt)[1]
    rss = re.search(r'Maximum resident set size.*?: (.*)',txt)[1]
    row = dict(zip(fields,[m,sha(L/'src'/(m.replace('.','/')+'.lean')),a,str(rc),wall,rss]))
    with ledger.open('a') as f: csv.DictWriter(f,fieldnames=fields,delimiter='\t',lineterminator='\n').writerow(row)
    if rc==0: success[m]=row
# Round one had an independent, already audited topological codec port.
for line in (L/'records/compiles.jsonl').read_text().splitlines():
    r=json.loads(line);m=r['module']
    if m not in rows or m in success or r['exit']!=0: continue
    p=L/'src'/(m.replace('.','/')+'.lean');o=L/'objs'/(m.replace('.','/')+'.olean')
    if sha(p)==r['source_sha256'] and o.exists(): record(m,r['attempt'],0)
base=(W/'p0/lead/lean_path_verifier.txt').read_text().strip()
env=dict(os.environ,LEAN_PATH=str(L/'objs')+':'+base,FV_CAP_G='8')
lean=str(pathlib.Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean')
for m in order:
    p=L/'src'/(m.replace('.','/')+'.lean');o=L/'objs'/(m.replace('.','/')+'.olean')
    if m in success and success[m]['source_sha256']==sha(p) and o.exists(): continue
    for d in deps[m]:
        dp=L/'src'/(d.replace('.','/')+'.lean');do=L/'objs'/(d.replace('.','/')+'.olean')
        assert d in success and success[d]['source_sha256']==sha(dp) and do.exists(), ('stale affected edge',m,d)
    while (W/'p0/HOLD').exists():
        print('HOLD: no compile launched',flush=True);time.sleep(180)
    a='R-BIND2-'+m.replace('.','_')+'-'+str(time.time_ns())
    tmp=L/'staging'/a;tmp.mkdir(parents=True)
    cmd=[lean,'-j1','-M7000','-DElab.async=false','-R',str(L/'src'),'-o',str(tmp/'target.olean'),str(p)]
    print('START',len(success),m,a,flush=True)
    rc=subprocess.run(['bash',str(W/'fv_slot.sh'),a,'600']+cmd,env=env).returncode
    rec=dict(module=m,attempt=a,source_sha256=sha(p),command=cmd,exit=rc,LEAN_PATH=env['LEAN_PATH'])
    with (L/'records/compiles.jsonl').open('a') as f: f.write(json.dumps(rec)+'\n')
    if rc==0:
        o.parent.mkdir(parents=True,exist_ok=True)
        if o.exists():
            q=L/'quarantine'/a;q.mkdir();o.rename(q/o.name)
        (tmp/'target.olean').replace(o)
    record(m,a,rc)
    if rc:
        print((W/'receipts'/a/'stdout.log').read_text(),flush=True)
        raise SystemExit(rc)
print('COMPLETE',len(success),flush=True)
