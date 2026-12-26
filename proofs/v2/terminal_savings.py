"""Check matched proof hashes and SBF programs across both seeds."""
import csv, json, sys
from hashlib import sha256
from pathlib import Path

out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow(['seed','version','asset','operation','fee','cu','saved','proof_sha256','verifier_sha256'])
base={}
for seed,folder,elf in [(1,'seed1','digits'),(1,'factor','factor'),(1,'share','share'),(2,'digits','digits'),(2,'share2','share')]:
    digest=sha256(Path(elf+'.so').read_bytes()).hexdigest()
    for asset in ['spl','sol']:
        data=json.loads(Path(folder,f'{folder}-{asset}-strict.json').read_text())
        assert data['verifier_sha256']==digest
        cases=set()
        for r in data['rows']:
            op,fee=r['operation'],r['fee']
            assert (op,fee) not in cases and r['replay_unchanged'] and not r['before']
            cases.add((op,fee))
            key=seed,asset,op,fee
            cu,h=r['transaction_cu'],r['proof_sha256']
            if elf=='digits': base[key]=cu,h
            prev,expected=base[key]
            assert h==expected and cu<=1400000
            out.writerow([seed,elf,asset,op,fee,cu,prev-cu,h,digest])
        assert cases=={(op,fee) for op in ['transfer','withdrawal'] for fee in [0,37]}
