"""Collect capped receipts and exact statements; never launch a compile."""
import hashlib, json, pathlib, re, subprocess
ROOT = pathlib.Path(__file__).resolve().parent
W = '/home/dombarker/project-offloads/future-version-20261111'
final = {
    'AspisRR105PrefixSelector': 'rr-r105-prefix-4',
    'AspisRR105EarliestPrefix': 'rr-r105-earliest-1',
}

remote = """import json,pathlib
w=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
print(json.dumps({d.name:{p.name:p.read_text() for p in d.iterdir() if p.is_file()} for d in sorted((w/'receipts').glob('rr-r105-*'))}))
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
# One intermediate successful attempt had a mistyped revision argument.
# Preserve the raw receipt, correct the index by the verified committed hash.
for attempt in attempts:
    if attempt['attempt'] == 'rr-r105-prefix-2':
        attempt['source_revision_recorded'] = attempt['source_revision']
        attempt['source_revision'] = '3b382172562'
        attempt['revision_correction'] = 'Wrapper argument f10d9 was a transcription error; source SHA256 verified against 3b382172562. Raw stdout is retained unchanged. This is not a final-source attempt.'
for attempt in attempts:
    committed = subprocess.check_output(['git','show',attempt['source_revision']+':docs/research/future-version/lean/refine/'+attempt['target']+'.lean'])
    assert hashlib.sha256(committed).hexdigest() == attempt['source_sha256'], attempt['attempt']
records=[]
statements=['# Round 105 exact statements and symbolic source\n',
    'All results are authored oracle-interpreter/model theorems. Strict-prefix selection and exact earliest block/kind branch attachment are proved. Selection of a covered unparameterized branch and the campaign sum remain unproved. No obligation9 closure, source refinement or endpoint is claimed.\n']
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
    initial_head='5c9db84b9a2',
    merged_origin_future_version='aa57400ecd1',
    client_pin='aee17fea8c4c1a015fe04de70cef1a283be2519e',
    status='ONE deliverable incomplete. Prefix interpreter and earliest exact block/kind branch attachment compile. All-coordinate prefix eligibility, covered chosen branch, E_i inclusion for that branch and paid-family plus ONE final-slot campaign sum remain unproved. Obligation9 OPEN.')
(ROOT/'RR-LEAN-ROUND105-RECEIPTS.json').write_text(json.dumps(result,indent=2)+'\n')
(ROOT/'RR-LEAN-ROUND105-STATEMENTS.md').write_text('\n'.join(statements))
print(json.dumps(dict(attempts=len(attempts),final=records),indent=2))
