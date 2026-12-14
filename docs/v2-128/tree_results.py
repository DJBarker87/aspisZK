"""Process raised-cap supplemental probes. No strict pass is inferred."""
import csv,json,sys
from pathlib import Path

q = sys.argv[2] if len(sys.argv)>2 else '25'
folder = Path(sys.argv[1])/('full'+q)
def rows(probe,asset,cap='diag'):
    obj=json.loads((folder/f'{probe}-{asset}-{cap}.json').read_text())
    assert len(obj['rows'])==4
    assert obj['after_pool_sha256']==obj['before_pool_sha256']=='daae4b104f7f0a325c8f424249cd760d5b3d6442193358df1d397ea475309085'
    assert all(r['replay_unchanged'] for r in obj['rows'])
    return {r['proof_sha256']:(r['transaction_cu'],obj['verifier_sha256']) for r in obj['rows']}

out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow('probe asset proof_sha256 verifier_sha256 baseline_cu diagnostic_cu extra_cu paired_delta'.split())
for name in (sys.argv[3:] or 'bin32 bin40 four32 four40 eight32 eight40 sixteen40 ref32 tree432 tree440 tree832 tree836 tree840'.split()):
    paired='ref32' if name.startswith(('ref','tree')) else 'bin32'
    costs=[]
    for asset in ('sol','spl'):
        base=rows('fast8',asset,'strict')
        ref=rows(paired,asset)
        test=rows(name,asset)
        assert len(base)==4 and test.keys()==base.keys()==ref.keys()
        for proof,(cu,elf) in test.items():
            delta=cu-ref[proof][0]
            baseline=base[proof][0]
            out.writerow([name,asset,proof,elf,baseline,cu,cu-baseline,delta])
            costs.append((cu-baseline,delta,baseline+delta))
    print(name,[(min(c),max(c)) for c in zip(*costs)], file=sys.stderr)
