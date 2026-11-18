"""Collect existing capped receipts and exact statements; never launch builds."""
import hashlib,json,pathlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent
w='/home/dombarker/project-offloads/future-version-20261111'
remote="""import json,pathlib
w=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
print(json.dumps({d.name:{p.name:p.read_text() for p in d.iterdir() if p.is_file()} for d in sorted((w/'receipts').glob('rr-r123-*'))}))
"""
raw=json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90',"python3 - <<'PY'\n"+remote+"PY"],text=True))
modules=['AspisRR123SaltInputs','AspisRR123SeedHop','AspisRR123SeedGuessBound','AspisRR123LedgerBridge']
paths={m:root.parent/'lean/refine'/f'{m}.lean' for m in modules}
committed={}
for m,p in paths.items():
    rel=str(p.relative_to(pathlib.Path.cwd())) if p.is_relative_to(pathlib.Path.cwd()) else str(p)
    revs=subprocess.check_output(['git','log','--format=%H','--',rel],text=True).splitlines()
    for rev in revs:
        data=subprocess.check_output(['git','show',f'{rev}:{rel}'])
        committed[hashlib.sha256(data).hexdigest()]=rev
attempts=[]
for name,r in raw.items():
    out=r['stdout.log']; timing=r['time.log']
    h=re.search(r'\n([0-9a-f]{64})  .*?/([^/]+)\.lean',out)
    reported=re.search(r'source_revision=(\S+)',out)[1]
    verified=committed[h[1]]
    try:
        blob=subprocess.check_output(['git','show',f'{reported}:docs/research/future-version/lean/refine/{h[2]}.lean'],stderr=subprocess.DEVNULL)
        assert hashlib.sha256(blob).hexdigest()==h[1]
        verified=reported
    except (subprocess.CalledProcessError,AssertionError):
        pass
    attempts.append(dict(attempt=name,target=h[2],source_sha256=h[1],
      source_revision=verified,source_revision_argument=reported,
      revision_argument_matches_verified_source=(reported==verified or verified.startswith(reported)),
      exit=int(r['exit'].strip()),
      wall=re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.*)',timing)[1],
      peak_RSS_KiB=int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',timing)[1]),
      swaps=int(re.search(r'Swaps: (\d+)',timing)[1]),
      LEAN_PATH=re.search(r'LEAN_PATH=(.*)',out)[1],receipt=r,
      command=f'FV_CAP_G=8 bash {w}/fv_slot.sh {name} 180 bash {w}/p0/rr/rr50-compile.sh {h[2]} '+reported))
final=[];statements=[]
for m,p in paths.items():
    data=p.read_bytes();sha=hashlib.sha256(data).hexdigest()
    good=[a for a in attempts if a['source_sha256']==sha and a['exit']==0 and 'sorryAx' not in a['receipt']['stdout.log']]
    assert good,m
    a=good[-1]
    final.append(dict(module=m,sha256=sha,successful_attempt=a['attempt']))
    statements.append('\n## '+m+'\n\nFile `'+str(p.relative_to(root.parent))+'`; SHA256 `'+sha+'`.\n\n```lean\n'+'\n'.join(f'{n}: {s}' for n,s in enumerate(data.decode().splitlines(),1))+'\n```\n')
(root/'RR-LEAN-ROUND123-RECEIPTS.json').write_text(json.dumps(dict(attempts=attempts,final=final),indent=2)+'\n')
(root/'RR-LEAN-ROUND123-STATEMENTS.md').write_text('# Round 123 exact statements\n\nAll results are authored-model or local mathematical/oracle helpers. Every definition and hypothesis is reproduced below; no client refinement or endpoint is claimed.\n'+''.join(statements))
for f in final:
    a=next(a for a in attempts if a['attempt']==f['successful_attempt'])
    print(json.dumps({k:v for k,v in a.items() if k not in ('receipt','LEAN_PATH','command')},indent=2))
