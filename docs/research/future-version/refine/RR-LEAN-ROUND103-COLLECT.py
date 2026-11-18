"""Collect capped receipts and exact statements; never launch a compile."""
import hashlib, json, pathlib, re, subprocess
ROOT = pathlib.Path(__file__).resolve().parent
W = '/home/dombarker/project-offloads/future-version-20261111'
final = {
    'AspisRR103Decoder': 'rr-r103-decoder-1',
    'AspisRR103CandidateDecoder': 'rr-r103-candidate-3',
    'AspisRR103SimulatorExclusion': 'rr-r103-simulator-1',
    'AspisRR103EarliestAttachment': 'rr-r103-attachment-3',
    'AspisRR103ChainInjection': 'rr-r103-injection-1',
    'AspisRR103PriorKernel': 'rr-r103-prior-kernel-1',
}
remote = """import json,pathlib
w=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
print(json.dumps({d.name:{p.name:p.read_text() for p in d.iterdir() if p.is_file()} for d in sorted((w/'receipts').glob('rr-r103-*'))}))
"""
raw = json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90',
    "python3 - <<'PY'\n"+remote+"PY"],text=True))
attempts = []
for name,receipt in raw.items():
    out = receipt['stdout.log']
    timing = receipt['time.log']
    h = re.search(r'\n([0-9a-f]{64})  .*?/([^/]+)\.lean',out)
    assert h, name
    attempts.append(dict(attempt=name,target=h[2],source_sha256=h[1],
        source_revision=re.search(r'source_revision=(\S+)',out)[1],
        exit=int(receipt['exit'].strip()),
        wall=re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.*)',timing)[1],
        peak_RSS_KiB=int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',timing)[1]),
        swaps=int(re.search(r'Swaps: (\d+)',timing)[1]),
        LEAN_PATH=re.search(r'LEAN_PATH=(.*)',out)[1],receipt=receipt))
records=[]
statements=['# Round 103 exact statements and symbolic source\n',
    'All results are authored oracle-interpreter/model theorems. Earliest-cut paid/owner/inventory attachment is proved. No same-event campaign union, source refinement or endpoint is claimed.\n']
for module,attempt in final.items():
    source=ROOT.parent/'lean/refine'/f'{module}.lean'
    data=source.read_bytes()
    sha=hashlib.sha256(data).hexdigest()
    rec=next(a for a in attempts if a['attempt']==attempt)
    assert rec['source_sha256']==sha and rec['exit']==0 and 'sorryAx' not in rec['receipt']['stdout.log'], module
    records.append(dict(module=module,sha256=sha,successful_attempt=attempt))
    statements += [f'## {module}.lean\n\nSHA256 `{sha}`. Every binder and hypothesis is below.\n\n```text\n'+
        '\n'.join(f'{n}: {line}' for n,line in enumerate(data.decode().splitlines(),1))+'\n```\n']
result=dict(attempts=attempts,final=records,
    initial_head='fd2111a0bd3',
    merged_origin_future_version='bea9241e368b14b41a01b0c702c554726f0081ff',
    client_pin='aee17fea8c4c1a015fe04de70cef1a283be2519e',
    status='Earliest-cut paid/owner/inventory and all22 attachment, clean chain overlap injection, and local actual-prior-inventory kernel proved; SAME-event stopped campaign union remains unproved. Obligation 9 OPEN.')
(ROOT/'RR-LEAN-ROUND103-RECEIPTS.json').write_text(json.dumps(result,indent=2)+'\n')
(ROOT/'RR-LEAN-ROUND103-STATEMENTS.md').write_text('\n'.join(statements))
print(json.dumps(dict(attempts=len(attempts),final=records),indent=2))
