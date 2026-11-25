#!/usr/bin/env python3
"""Status: target not yet established. Extract retained receipts; no RPC or gate replay."""
import hashlib,json,pathlib,sys
from solders.transaction import VersionedTransaction
root=pathlib.Path(sys.argv[1]);out=pathlib.Path(sys.argv[2]);out.mkdir(exist_ok=True)
rows=[];terminals=[]
for path in (root/'public').glob('*.finalized.json'):
    final=json.loads(path.read_text())['transaction']
    rawpath=path.with_name(path.name.replace('.finalized.json','.json'))
    raw=json.loads(rawpath.read_text());wire=bytes.fromhex(raw['wire_hex'])
    tx=VersionedTransaction.from_bytes(wire)
    row=dict(label=raw['label'],signature=raw['signature'],slot=final['slot'],compute_units=final['meta'].get('computeUnitsConsumed'),error=final['meta']['err'],signed_bytes_sha256=hashlib.sha256(wire).hexdigest())
    for ix in tx.message.instructions:
        data=bytes(ix.data)
        if data.startswith(b'ASQ8'):
            row['operation']='withdrawal' if data[104:108]==b'ASWP' else 'transfer'
            row['amount']=int.from_bytes(data[252:256],'little') if row['operation']=='withdrawal' else None
            terminals.append(row)
    rows.append(row)
rows.sort(key=lambda r:(r['slot'],r['signature']));terminals.sort(key=lambda r:r['slot'])
(out/'transactions.json').write_text(json.dumps(dict(status='Status: target not yet established',transactions=rows),indent=2)+'\n')
(out/'terminals.json').write_text(json.dumps(dict(status='Status: target not yet established',terminals=terminals),indent=2)+'\n')
(out/'CU.tsv').write_text('label\toperation\tamount\tsignature\tslot\tCU\terror\tsigned_bytes_sha256\n'+''.join('\t'.join(str(r.get(k,'')) for k in ['label','operation','amount','signature','slot','compute_units','error','signed_bytes_sha256'])+'\n' for r in rows))
result=json.loads((root/'public/result.json').read_text());(out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
# Keep every secret local; report only values and counts, never keys/openings.
zeros=[json.loads(p.read_text())['value'] for p in (root/'private').glob('zero-change-*.json')]
keepers=[json.loads(p.read_text())['value'] for p in (root/'private').glob('keeper-*.json')]
retention=dict(status='Status: target not yet established',host_root=str(root),retained_zero_change_values=zeros,keeper_input_count=len(keepers),keeper_input_value=sum(keepers),retained_base_key_files=len(list((root/'private').glob('base-*.key'))),retained_candidate_records=len(list((root/'private').glob('candidates-*.json'))),key_cleanup=False)
(out/'retention.json').write_text(json.dumps(retention,indent=2)+'\n')
print(json.dumps(dict(status='Status: target not yet established',finalized_transactions=len(rows),terminals=len(terminals),terminal_cu=[r['compute_units'] for r in terminals],vault=result['vault_tokens'],destination=result['destination_tokens'])))
