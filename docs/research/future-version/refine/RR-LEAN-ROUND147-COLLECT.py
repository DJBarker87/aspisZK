#!/usr/bin/env python3
"""Read existing receipts only; never launches a compiler."""
import hashlib, json, os, pathlib, re, subprocess
root = pathlib.Path(__file__).resolve().parent
endpoint = os.environ['RR_BUILD_SSH']
host_root = os.environ['RR_BUILD_ROOT']
remote = "import json,pathlib\nw=pathlib.Path(" + repr(host_root) + ")\n" + r'''
out=[]
for p in sorted((w/'receipts').glob('rr-r147-*')):
    if not p.is_dir(): continue
    receipt={f.name:f.read_text(errors='replace') for f in p.iterdir() if f.is_file()}
    out.append({'attempt':p.name,'receipt':receipt})
print(json.dumps(out))
'''
r=subprocess.run(['ssh','-o','BatchMode=yes',endpoint,'python3','-'],input=remote,text=True,capture_output=True,check=True)
entries=json.loads(r.stdout)
for e in entries:
    out=e['receipt'].get('stdout.log','')
    command_revision=re.search(r'^source_revision=([0-9a-f]{7,40})$',out,re.M)
    if command_revision:
        e['command_revision']=subprocess.check_output(['git','rev-parse',command_revision.group(1)],text=True).strip()
    m=re.search(r'([0-9a-f]{64})\s+\S*/([^/]+\.lean)',out)
    if m:
        sha,target=m.groups()
        e['source_sha256']=sha
        e['target']=target
        file='docs/research/future-version/lean/refine/'+target
        revisions=subprocess.check_output(['git','log','--format=%H','--',file],text=True).splitlines()
        for revision in revisions:
            blob=subprocess.run(['git','show',revision+':'+file],capture_output=True)
            if blob.returncode==0 and hashlib.sha256(blob.stdout).hexdigest()==sha:
                e['source_revision']=revision
                break
    e['exit']=int(e['receipt'].get('exit',e['receipt'].get('exit.txt','-1')).strip())
    e['LEAN_PATH']=next((x.removeprefix('LEAN_PATH=') for x in out.splitlines() if x.startswith('LEAN_PATH=')),'')
# Public records substitute W for the build root and BUILD_USER for its
# home directory. Everything else in the original receipts stays verbatim.
def public_text(t):
    t=t.replace(host_root,'W')
    return re.sub(r'/home/[^/\s:]+/', '/home/BUILD_USER/', t)
(root/'RR-LEAN-ROUND147-RECEIPTS.json').write_text(public_text(json.dumps(entries,indent=2))+'\n')
paths=sorted(pathlib.Path('docs/research/future-version/lean/refine').glob('AspisRR147*.lean'))
text=['# Round 147 — full source statements and line references','',
      'All definitions, parameters and hypotheses are preserved. Exact-source successful receipts determine validation; failed attempts receive no proof credit. Read the record for the original-fixture correction and scope.','']
for p in paths:
    text += ['## '+p.name,'','SHA256: '+hashlib.sha256(p.read_bytes()).hexdigest(),'','```lean']
    text += [f'{n:4}: {line}'.rstrip() for n,line in enumerate(p.read_text().splitlines(),1)]
    text += ['```','']
(root/'RR-LEAN-ROUND147-STATEMENTS.md').write_text('\n'.join(text))
metrics=['# Round 147 — compile attempts','','| Attempt | Target | Git revision | Exit | Wall | Peak RSS KiB | Swap |','| --- | --- | --- | ---: | --- | ---: | ---: |']
for e in entries:
    t=e['receipt'].get('time.log','')
    def field(pattern):
        m=re.search(pattern,t)
        return m.group(1) if m else '?'
    wall=field(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.+)')
    rss=field(r'Maximum resident set size \(kbytes\): (\d+)')
    swap=field(r'Swaps: (\d+)')
    metrics.append(f"| {e['attempt']} | {e.get('target','?')} | {e.get('source_revision','?')} | {e['exit']} | {wall} | {rss} | {swap} |")
(root/'RR-LEAN-ROUND147-METRICS.md').write_text('\n'.join(metrics)+'\n')
