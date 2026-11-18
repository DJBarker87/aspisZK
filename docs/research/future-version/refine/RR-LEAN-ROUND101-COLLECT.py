"""Collect existing receipts only; never launch a compile."""
import hashlib, json, pathlib, re, subprocess
ROOT = pathlib.Path(__file__).resolve().parent
W = '/home/dombarker/project-offloads/future-version-20261111'
remote = '''import json,pathlib
w=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
print(json.dumps({a:{p.name:p.read_text() for p in (w/'receipts'/a).iterdir() if p.is_file()} for a in ['rr-r101-coordinates-1','rr-r101-coordinates-2','rr-r101-coordinates-3','rr-r101-coordinates-4','rr-r101-coordinates-5']}))
'''
data = json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 - <<\'PY\'\n'+remote+'PY'],text=True))
attempts=[]
for name,receipt in data.items():
    stdout=receipt['stdout.log']
    attempts.append(dict(attempt=name,target='AspisRR101RepeatedCoordinates',
        source_revision=re.search(r'source_revision=(\S+)',stdout)[1],
        source_sha256=re.search(r'\n([0-9a-f]{64})  ',stdout)[1],
        exit=int(receipt['exit'].strip()),
        LEAN_PATH=re.search(r'LEAN_PATH=(.*)',stdout)[1],receipt=receipt))
source=ROOT.parent/'lean/refine/AspisRR101RepeatedCoordinates.lean'
result=dict(attempts=attempts,final=dict(sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
    successful_attempt='rr-r101-coordinates-5'),
    prework_head='1775f03af9c704d1f5c9332332323f142c2e0a31',
    merged_origin_future_version='15aaa3b97024f5af38ad571bb65df4d2be7ccb52',
    landing_origin_future_version='12b0277afeae35dc37d9f49c1e763f76395fce2d',
    client_pin='aee17fea8c4c1a015fe04de70cef1a283be2519e',
    status='STOP: unrestricted repeated address family does not have the coordinate product law; intended Q22 no-Coll domination remains open')
(ROOT/'RR-LEAN-ROUND101-RECEIPTS.json').write_text(json.dumps(result,indent=2)+'\n')
lines=source.read_text().splitlines()
(ROOT/'RR-LEAN-ROUND101-STATEMENTS.md').write_text(
    '# Round 101 complete symbolic source and statements\n\n'
    'These are symbolic model counterexample/interpreter facts, not the requested distinct-chain domination or obligation 9.\n\n```text\n'+
    '\n'.join(f'{i}: {line}' for i,line in enumerate(lines,1))+'\n```\n')
