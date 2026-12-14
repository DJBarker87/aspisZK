"""Match signed transactions by public bytes and all non-certificate proof bytes."""
import csv, json, sys
from hashlib import sha256
from pathlib import Path

out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow(['variant','asset','operation','fee','limit','cu','proof_sha256','verifier_sha256'])
seen={}
split_proofs={}
for variant in ['inverse',*sys.argv[1:]]:
    kind='strict' if variant=='inverse' else 'diag'
    limit=1400000 if kind=='strict' else 2000000
    elf=sha256(Path(variant+'.so').read_bytes()).hexdigest()
    for asset in ['spl','sol']:
        receipt=json.loads(Path(variant,f'{variant}-{asset}-{kind}.json').read_text())
        assert receipt['verifier_sha256']==elf
        cases=set()
        for r in receipt['rows']:
            op,fee=r['operation'],r['fee']
            key=asset,op,fee
            assert key not in cases and r['replay_unchanged'] and not r['before']
            cases.add(key)
            native='-native' if asset=='sol' else ''
            file,=Path(variant,'stage2-fixtures').glob(f'{op}{native}-{fee}-*.bin')
            data=file.read_bytes()
            h=sha256(data[-84923:]).hexdigest()
            assert h==r['proof_sha256'] and r['transaction_cu']<=limit
            old=seen.setdefault(key,data)
            assert data[:-884]==old[:-884] and data[-500:]==old[-500:]
            if kind=='diag': assert data[-884:-500]!=old[-884:-500]
            if variant=='split': split_proofs[key]=data
            if variant=='fused': assert data==split_proofs[key]
            out.writerow([variant,*key,limit,r['transaction_cu'],h,elf])
        assert cases=={(asset,op,fee) for op in ['withdrawal','transfer'] for fee in [0,37]}
