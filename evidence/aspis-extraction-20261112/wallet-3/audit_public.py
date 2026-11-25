#!/usr/bin/env python3
"""Status: target not yet established. On-device scan; exports counts, never unused candidates."""
import hashlib,json,pathlib,sys
from solders.transaction import VersionedTransaction
from solders.pubkey import Pubkey
root=pathlib.Path(sys.argv[1]);public=root/'public';private=root/'private'
transactions=[];terminals=[]
for path in public.glob('*.json'):
    record=json.loads(path.read_text())
    if 'wire_hex' not in record:continue
    wire=bytes.fromhex(record['wire_hex']);assert len(wire)<=1232
    assert hashlib.sha256(wire).hexdigest()==record['bytes_sha256']
    tx=VersionedTransaction.from_bytes(wire);assert str(tx.signatures[0])==record['signature']
    receipt=path.with_suffix('.finalized.json')
    final=json.loads(receipt.read_text())['transaction'] if receipt.exists() else None
    transactions.append((wire,record,final))
    if final is None:continue
    for index,ix in enumerate(tx.message.instructions):
        if bytes(ix.data).startswith(b'ASQ8'):
            assert index==len(tx.message.instructions)-1
            assert bytes(tx.message.instructions[index-1].data).startswith(b'ASC8')
            terminals.append((final['slot'],bytes(ix.data)[:320],final['meta']['err'],record['signature'],record['bytes_sha256']))
assert transactions
selected=set()
for path in public.glob('recovery-*.json'):
    plan=json.loads(path.read_text())
    # create_account_with_seed has payer, selected target, base in that order.
    assert len(plan)==1 and len(plan[0]['accounts'])>=2
    selected.add(bytes(Pubkey.from_string(plan[0]['accounts'][1][0])))
patterns=0;published_calls=0;unpublished_calls=0
for path in private.glob('candidates-*.json'):
    c=json.loads(path.read_text());keys=list(map(bytes.fromhex,c['keys']));seeds=list(map(bytes.fromhex,c['seeds']))
    used=[i for i,key in enumerate(keys) if key in selected]
    assert len(used)<=1
    if used and any(keys[used[0]] in wire for wire,_,final in transactions if final is not None):published_calls+=1
    else:unpublished_calls+=1
    for i in range(8):
        if i in used:continue
        for wire,_,_ in transactions:assert keys[i] not in wire and seeds[i] not in wire
        patterns+=2
for keeper in private.glob('keeper-*.json'):
    n=json.loads(keeper.read_text())
    for wire,_,_ in transactions:assert bytes.fromhex(n['key']) not in wire
notes=json.loads((private/'notes.json').read_text())['notes']
for i,n in enumerate(notes):
    for wire,_,_ in transactions:
        assert bytes.fromhex(n['key']) not in wire
        if i:assert bytes.fromhex(n['salt']) not in wire
terminals.sort()
assert len(terminals)==3
assert terminals[0][1]==terminals[1][1] and terminals[0][2] is not None and terminals[1][2] is None
assert terminals[2][2] is None
approvals=len(list(public.glob('session-approval-*.json')))
assert approvals==3
approval_records=[json.loads(p.read_text()) for p in public.glob('session-approval-*.json')]
assert sum(v['allowance']==100_000_000 for v in approval_records)==1
assert sum(v['allowance']==2_000_000_000 for v in approval_records)==2
fundings=sum(record['label'].startswith('session-funding-') for _,record,_ in transactions)
assert fundings==3
report=dict(status='target not yet established',transactions=sum(final is not None for _,_,final in transactions),local_unsigned_or_unsent_records=sum(final is None for _,_,final in transactions),patterns_checked=patterns,
    published_calls=published_calls,unpublished_calls=unpublished_calls,approvals=approvals,delegated_fundings=fundings,
    terminals=[dict(slot=t[0],request_sha256=hashlib.sha256(t[1]).hexdigest(),error=t[2],signature=t[3],bytes_sha256=t[4]) for t in terminals],
    unused_seeds_and_addresses_absent=True,nullifier_keys_absent=True,private_note_salts_absent=True,
    same_request_after_finalized_failure=True)
(public/'transcript-audit.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
