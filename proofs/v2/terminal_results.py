"""Collect only completed signed settlements, comparing case and proof identities."""
from pathlib import Path
from hashlib import sha256
import csv, json, sys

out = csv.writer(sys.stdout,lineterminator='\n')
out.writerow(['version','asset','operation','fee','limit','cu','proof_sha256','verifier_sha256'])
seen = {}
for name in sys.argv[1:]:
    elf = sha256(Path(name+'.so').read_bytes()).hexdigest()
    for asset in ['spl','sol']:
        kind = 'diag' if name in ('terminal','fast_e','lazy_e') else 'strict'
        receipt = json.loads(Path(name,f'{name}-{asset}-{kind}.json').read_text())
        assert receipt['verifier_sha256']==elf
        cases = set()
        for r in receipt['rows']:
            key = asset,r['operation'],r['fee']
            assert key not in cases and r['replay_unchanged'] and not r['before']
            cases.add(key)
            limit = 2000000 if kind == 'diag' else 1400000
            assert r['transaction_cu'] <= limit
            assert seen.setdefault(key,r['proof_sha256'])==r['proof_sha256']
            out.writerow([name,*key,limit,r['transaction_cu'],r['proof_sha256'],elf])
        assert cases=={(asset,k,f) for k in ['transfer','withdrawal'] for f in [0,37]}
