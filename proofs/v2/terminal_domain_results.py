"""Check each signed receipt against the same fixture and program bytes."""
import csv, json, sys, os
from hashlib import sha256
from pathlib import Path
out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow(['variant','asset','operation','fee','cu','proof_sha256','verifier_sha256'])
q=int(os.getenv('COUNT','19'))
length={17:96411,18:96783,19:97955}[q]
if os.getenv("SEM12"):
    assert q == 17
    length = 100907 if os.getenv("SEM12") == "mask" else 100891
seen={}
for name in sys.argv[1:]:
    diagnostic=name=='spaced'
    elf=sha256(Path(('domain' if diagnostic else 'wide' if name=='limited' else name)+'.so').read_bytes()).hexdigest()
    kind='diag' if diagnostic else 'strict'
    for asset in ['spl','sol']:
        receipt=json.loads(Path(name,f'{name}-{asset}-{kind}.json').read_text())
        assert receipt['verifier_sha256']==elf
        cases=set()
        for row in receipt['rows']:
            key=asset,row['operation'],row['fee']
            assert key not in cases and row['replay_unchanged'] and not row['before']
            cases.add(key)
            native='-native' if asset=='sol' else ''
            path,=Path(name,'stage2-fixtures').glob(f'{key[1]}{native}-{key[2]}-*.bin')
            data=path.read_bytes()
            assert seen.setdefault(key,data)==data
            if os.getenv("SEM12"):
                assert len(data)==1948+length
            proof=sha256(data[-length:]).hexdigest()
            assert proof==row['proof_sha256'] and row['transaction_cu']<=(1299999 if name=="limited" or os.getenv("SEM12") else 1400000)
            out.writerow([name,*key,row['transaction_cu'],proof,elf])
        assert cases=={(asset,op,fee) for op in ['withdrawal','transfer'] for fee in [0,37]}
