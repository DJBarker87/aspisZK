#!/usr/bin/env python3
"""Read existing receipts only; never launches a compiler."""
import hashlib, json, pathlib, re, subprocess
root = pathlib.Path(__file__).resolve().parent
remote = r'''
import json,pathlib
w=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
out=[]
for p in sorted((w/'receipts').glob('rr-r146-*')):
    if not p.is_dir(): continue
    receipt={f.name:f.read_text(errors='replace') for f in p.iterdir() if f.is_file()}
    out.append({'attempt':p.name,'receipt':receipt})
print(json.dumps(out))
'''
r=subprocess.run(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3','-'],input=remote,text=True,capture_output=True,check=True)
entries=json.loads(r.stdout)
for e in entries:
    out=e['receipt'].get('stdout.log','')
    command_revision=re.search(r'^source_revision=([0-9a-f]{7,40})$',out,re.M)
    if command_revision: e['command_revision']=subprocess.check_output(['git','rev-parse',command_revision.group(1)],text=True).strip()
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
(root/'RR-LEAN-ROUND146-RECEIPTS.json').write_text(json.dumps(entries,indent=2)+'\n')
# Preserve full source statements and definitions, with exact line references.
paths=sorted(pathlib.Path('docs/research/future-version/lean/refine').glob('AspisRR146*.lean'))
text=['# Round 146 — complete source statements and definitions','',
      'Final per-ask RENEW/CACHE/MEMO modes, non-shared events, shared-consistent suffix, and retained sampling transfer; obligation 12 remains open. All results are model theorems. Read the record for retained hypotheses and limitations.','']
for p in paths:
    text += ['## '+p.name,'','SHA256: '+hashlib.sha256(p.read_bytes()).hexdigest(),'','```lean']
    text += [f'{n:4}: {line}'.rstrip() for n,line in enumerate(p.read_text().splitlines(),1)]
    text += ['```','']
(root/'RR-LEAN-ROUND146-STATEMENTS.md').write_text('\n'.join(text))
