"""Collect existing receipts only; never launch a compile."""
import hashlib, json, pathlib, re, subprocess
ROOT = pathlib.Path(__file__).resolve().parent
W = '/home/dombarker/project-offloads/future-version-20261111'
remote = '''import json,pathlib
w=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
print(json.dumps({a:{p.name:p.read_text() for p in (w/'receipts'/a).iterdir() if p.is_file()} for a in ['rr-r100-earliest-1','rr-r100-earliest-2']}))
'''
data = json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 - <<\'PY\'\n'+remote+'PY'],text=True))
attempts=[]
for name,receipt in data.items():
    stdout=receipt['stdout.log']
    attempts.append(dict(attempt=name,target='AspisRR100EarliestAudit',
        source_revision=re.search(r'source_revision=(\S+)',stdout)[1],
        source_sha256=re.search(r'\n([0-9a-f]{64})  ',stdout)[1],
        exit=int(receipt['exit'].strip()),
        LEAN_PATH=re.search(r'LEAN_PATH=(.*)',stdout)[1],receipt=receipt))
source=ROOT.parent/'lean/refine/AspisRR100EarliestAudit.lean'
result=dict(attempts=attempts,final=dict(sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
    successful_attempt='rr-r100-earliest-2'),
    prework_head='337253f084f1a13d6c31e53bdf3d66c569e50911',
    merged_origin_future_version='15aaa3b97024f5af38ad571bb65df4d2be7ccb52',
    client_pin='aee17fea8c4c1a015fe04de70cef1a283be2519e',
    status='STOP at step (3); obligation 9 and epsilonCoverage attachment open')
(ROOT/'RR-LEAN-ROUND100-RECEIPTS.json').write_text(json.dumps(result,indent=2)+'\n')
lines=source.read_text().splitlines()
(ROOT/'RR-LEAN-ROUND100-STATEMENTS.md').write_text(
    '# Round 100 complete symbolic source and statements\n\n'
    'These are model indexing/oracle-interpreter lemmas, not obligation 9.\n\n```text\n'+
    '\n'.join(f'{i}: {line}' for i,line in enumerate(lines,1))+'\n```\n')
