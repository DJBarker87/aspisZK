"""Collect existing capped receipts; never launch a build."""
import hashlib,json,pathlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent
w='/home/dombarker/project-offloads/future-version-20261111'
remote="""import json,pathlib
w=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
print(json.dumps({d.name:{p.name:p.read_text() for p in d.iterdir() if p.is_file()} for d in sorted((w/'receipts').glob('rr-r122-diagnostic-*'))}))
"""
raw=json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90',"python3 - <<'PY'\n"+remote+"PY"],text=True))
attempts=[]
for name,r in raw.items():
    out=r['stdout.log']; timing=r['time.log']
    h=re.search(r'\n([0-9a-f]{64})  .*?/([^/]+)\.lean',out)
    attempts.append(dict(attempt=name,target=h[2],source_sha256=h[1],
      source_revision=re.search(r'source_revision=(\S+)',out)[1],exit=int(r['exit'].strip()),
      wall=re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.*)',timing)[1],
      peak_RSS_KiB=int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',timing)[1]),
      swaps=int(re.search(r'Swaps: (\d+)',timing)[1]),
      LEAN_PATH=re.search(r'LEAN_PATH=(.*)',out)[1],receipt=r,
      command=f'FV_CAP_G=8 bash {w}/fv_slot.sh {name} 180 bash {w}/p0/rr/rr50-compile.sh {h[2]} '+re.search(r'source_revision=(\S+)',out)[1]))
p=root.parent/'lean/refine/AspisRR122SeedGuessDiagnostic.lean'
data=p.read_bytes(); sha=hashlib.sha256(data).hexdigest()
a=next(x for x in attempts if x['attempt']=='rr-r122-diagnostic-3')
assert a['source_sha256']==sha and a['exit']==0 and 'sorryAx' not in a['receipt']['stdout.log']
(root/'RR-LEAN-ROUND122-RECEIPTS.json').write_text(json.dumps(dict(attempts=attempts,final=[dict(module=p.stem,sha256=sha,successful_attempt=a['attempt'])]),indent=2)+'\n')
(root/'RR-LEAN-ROUND122-STATEMENTS.md').write_text('# Round 122 exact statements\n\nAll results are finite model diagnostics/local oracle-helper results. No client counterexample or source-to-model refinement is claimed. All hypotheses and definitions are reproduced below.\n\nSHA256 `'+sha+'`.\n\n```lean\n'+'\n'.join(f'{n}: {s}' for n,s in enumerate(data.decode().splitlines(),1))+'\n```\n')
print(json.dumps({k:v for k,v in a.items() if k not in ('receipt','LEAN_PATH','command')},indent=2))
