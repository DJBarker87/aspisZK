"""Collect capped receipts and exact statements; never launch a compile."""
import hashlib, json, pathlib, re, subprocess
ROOT = pathlib.Path(__file__).resolve().parent
W = '/home/dombarker/project-offloads/future-version-20261111'
final = {
    'AspisRR106ChosenInventory': 'rr-r106-inventory-2',
}

remote = """import json,pathlib
w=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
print(json.dumps({d.name:{p.name:p.read_text() for p in d.iterdir() if p.is_file()} for d in sorted((w/'receipts').glob('rr-r106-*'))}))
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
for attempt in attempts:
    committed = subprocess.check_output(['git','show',attempt['source_revision']+':docs/research/future-version/lean/refine/'+attempt['target']+'.lean'])
    assert hashlib.sha256(committed).hexdigest() == attempt['source_sha256'], attempt['attempt']
records=[]
statements=['# Round 106 exact statement and symbolic source\n',
    'This is an authored conditional operational-model theorem. The actual chosen owner has exact prior/terminal inventory and raw pullback equality. Chosen-chain/root agreement, coverage, E_i inclusion and the campaign sum remain unproved. No obligation9 closure, source refinement or endpoint is claimed.\n']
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
    initial_head='28b4ae72042',
    initial_merge_result='Already up to date at initial HEAD 28b4ae72042',
    final_merged_origin_future_version='ae41a7ceb91d9d4d6fc64a26e459ffa6b91477ef',
    client_pin='aee17fea8c4c1a015fe04de70cef1a283be2519e',
    status='ONE deliverable incomplete. Exact inventory/raw-pullback equality and the cap for the actual chosen owner compile. Its chain/root agreement with the accepted candidate, coverage, E_i inclusion and paid-family plus ONE final-slot campaign sum remain unproved. Obligation9 OPEN.')
(ROOT/'RR-LEAN-ROUND106-RECEIPTS.json').write_text(json.dumps(result,indent=2)+'\n')
(ROOT/'RR-LEAN-ROUND106-STATEMENTS.md').write_text('\n'.join(statements))
print(json.dumps(dict(attempts=len(attempts),final=records),indent=2))
