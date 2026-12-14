"""Validate matched LiteSVM receipts, then emit compact rows without logs."""
import csv, json, sys, re
from pathlib import Path
root = Path(sys.argv[1])
out = csv.writer(sys.stdout, lineterminator='\n')
out.writerow('probe asset operation fee strict_pass strict_cu diagnostic_cu proof_sha256 verifier_sha256'.split())
def receipt(name):
    data = json.loads((root/('full'+sys.argv[2] if len(sys.argv)>2 else 'full26')/(name+'.json')).read_text())
    assert data['after_pool_sha256'] == data['before_pool_sha256'] == 'daae4b104f7f0a325c8f424249cd760d5b3d6442193358df1d397ea475309085'
    return data['rows'], data['verifier_sha256']
for mode in (sys.argv[3:] or 'base mixed field fast8 lazy8 shadow4 shadow6 hash both'.split()):
    passed, peak = 0, 0
    for asset in ('sol','spl'):
        baseline,_ = receipt(('signed' if 'signed' in sys.argv[3:] and 'base' not in sys.argv[3:] else 'base')+'-'+asset+'-strict')
        name = mode+'-'+asset
        strict,elf = receipt(name+'-strict')
        log = (root/(name+'-strict.log')).read_text()
        events = re.findall(r'^(ok|FAIL) .*? [Cc][Uu]=(\d+)',log,re.M)
        assert len(events)==4 and len(strict)==sum(e=='ok' for e,_ in events)
        diag = len(strict)<4
        rows,other = receipt(name+'-diag') if diag else (strict,elf)
        assert len(rows)==len(baseline)==4 and other==elf
        for row,b,(status,cost) in zip(rows,baseline,events):
            ok = status=='ok'
            cu = row['transaction_cu']
            assert row['proof_sha256']==b['proof_sha256'] and row['replay_unchanged']
            limit=1299999 if mode=='low' else 1400000
            assert ok == (cu<=limit) and int(cost)==min(cu,limit)
            if ok:
                assert any(r['proof_sha256']==row['proof_sha256'] and r['transaction_cu']==cu and r['replay_unchanged'] for r in strict)
            passed+=ok
            peak=max(peak,cu)
            out.writerow([mode,asset,row['operation'],row['fee'],int(ok),cost,cu if diag else '',row['proof_sha256'],elf])
    print(mode,passed,peak,file=sys.stderr)
