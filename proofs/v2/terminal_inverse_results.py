"""Compare the appended reciprocal proof with the same eight-limb statement."""
from hashlib import sha256
from pathlib import Path
import csv, json, sys

out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow(['asset','operation','fee','proof_bytes','cu','saved','proof_sha256','verifier_sha256'])
for asset in ['spl','sol']:
    previous={}
    for variant in ['share','inverse']:
        root=Path(variant)
        receipt=json.loads((root/f'{variant}-{asset}-strict.json').read_text())
        elf=sha256(Path(variant+'.so').read_bytes()).hexdigest()
        assert receipt['verifier_sha256']==elf
        cases=set()
        for r in receipt['rows']:
            key=r['operation'],r['fee']
            assert key not in cases and r['replay_unchanged'] and not r['before']
            cases.add(key)
            native='-native' if asset=='sol' else ''
            file,=(root/'stage2-fixtures').glob(f'{key[0]}{native}-{key[1]}-*.bin')
            data=file.read_bytes()
            cu=r['transaction_cu']
            if variant=='share':
                previous[key]=data,cu
                continue
            old,base=previous[key]
            assert len(data)==len(old)+500 and data[:-500]==old
            h=sha256(data[-84923:]).hexdigest()
            assert h==r['proof_sha256']
            out.writerow([asset,*key,84923,cu,base-cu,h,elf])
        assert cases=={(op,fee) for op in ['withdrawal','transfer'] for fee in [0,37]}
