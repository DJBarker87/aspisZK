"""Compare the seven final challenges on matching seed 1 payments."""
from pathlib import Path
from hashlib import sha256
import csv, json, sys

out = csv.writer(sys.stdout,lineterminator='\n')
out.writerow(['coordinates','asset','operation','fee','cu','proof_sha256','verifier_sha256'])
prefixes = {}
for width,folder,program in [(4,sys.argv[1],'shared'),(8,'seed1','digits'),(6,'six','six')]:
    root = Path(folder)
    elf = sha256((root.parent/(program+'.so')).read_bytes()).hexdigest()
    for asset in ['spl','sol']:
        receipt = json.loads((root/f'{root.name}-{asset}-strict.json').read_text())
        assert receipt['verifier_sha256']==elf
        cases = set()
        for r in receipt['rows']:
            key = asset,r['operation'],r['fee']
            assert key not in cases and r['replay_unchanged'] and not r['before']
            cases.add(key)
            native = '-native' if asset=='sol' else ''
            file, = (root/'stage2-fixtures').glob(f"{key[1]}{native}-{key[2]}-*.bin")
            data = file.read_bytes()
            assert prefixes.setdefault(key,data[:-384])==data[:-384]
            assert sha256(data[-84423:]).hexdigest()==r['proof_sha256']
            out.writerow([width,*key,r['transaction_cu'],r['proof_sha256'],elf])
        assert cases=={(asset,k,f) for k in ['transfer','withdrawal'] for f in [0,37]}
