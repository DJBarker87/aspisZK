"""Match signed proof receipts and per-attempt guard diagnostics."""
import csv, json, re, sys
from pathlib import Path
root=Path(sys.argv[1])
out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow('stage asset operation fee seed rank124_lanes padding aggregate semantic pivots settled cu proof_sha256'.split())
baseline={r['proof_sha256']:r for r in csv.DictReader(open('mix84.csv')) if r['probe']=='low'}
for prefix,folder in [('ext','extended'),('pivot','pivot'),('holdout','holdout')]:
    for asset in ('sol','spl'):
        name=f'{prefix}-{asset}-strict'
        log=(root/(name+'.log')).read_text()
        data=json.loads((root/folder/(name+'.json')).read_text())
        assert data['verifier_sha256']==next(iter(baseline.values()))['verifier_sha256']
        receipts=iter(data['rows'])
        cases=log.split('fixture withdrawal=')[1:]
        assert len(cases)==4
        for case in cases:
            head=case.splitlines()[0].split()
            op='withdrawal' if head[0]=='true' else 'transfer'
            fee=int(head[1].split('=')[1])
            for trial in case.split('fixture seed ')[1:]:
                seed=int(trial.splitlines()[0])
                lanes=set(re.findall(r'trace25 lane=(\d+) count=\d+ rank=124 target=124',trial))
                flags=re.search(r'extended padding=(\w+) aggregate=(\w+) semantic=(\w+)',trial)
                pivots=re.search(r'extended sem_pivots=(\d+)',trial)
                cu=proof=''
                ok='ok before=false' in trial
                if ok:
                    r=next(receipts)
                    assert (op,fee)==(r['operation'],r['fee']) and r['replay_unchanged']
                    cu,proof=r['transaction_cu'],r['proof_sha256']
                    assert cu<=1299999 and (proof in baseline)==(prefix!='holdout')
                out.writerow([prefix,asset,op,fee,seed,len(lanes),*(flags.groups() if flags else ['']*3),pivots[1] if pivots else '',int(ok),cu,proof])
        assert next(receipts,None) is None
