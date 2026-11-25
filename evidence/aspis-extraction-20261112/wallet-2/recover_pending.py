#!/usr/bin/env python3
"""Status: target not yet established. Recover only lane-owned seeded accounts.
No key is deleted. Verify retained authority, account owners, seed derivations and
lookup-table authority before closing anything. Preserve all signed-byte receipts.
"""
import base64,importlib.util,io,json,pathlib,sys,time
from solders.pubkey import Pubkey
from solders.keypair import Keypair
from solders.instruction import Instruction,AccountMeta
from solders.message import Message
from solders.hash import Hash
from solders.transaction import Transaction,VersionedTransaction
root=pathlib.Path(sys.argv[1]);phase=sys.argv[2];module=pathlib.Path(sys.argv[3])
private=root/'private';public=root/'public'
old_args,old_stdin=sys.argv,sys.stdin
sys.argv=[str(module),str(private),str(public)];sys.stdin=io.StringIO('')
spec=importlib.util.spec_from_file_location('local_effects',module);L=importlib.util.module_from_spec(spec);spec.loader.exec_module(L)
sys.argv,sys.stdin=old_args,old_stdin
SYSTEM=Pubkey.default();UPLOAD=Pubkey.from_string('9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5');ALT=Pubkey.from_string('AddressLookupTab1e1111111111111111111111111')
payer=Pubkey.from_string(json.loads((public/'setup-identities.json').read_text())['keys']['payer'])
def account(address):
    v=L.rpc('getAccountInfo',[str(address),dict(encoding='base64',commitment='finalized')])['value']
    return v,base64.b64decode(v['data'][0],validate=True) if v else b''
def balance(address):return L.rpc('getBalance',[str(address),dict(commitment='finalized')])['value']
def send(label,ixs,key):
    h=L.rpc('getLatestBlockhash',[dict(commitment='confirmed')])['value']['blockhash']
    tx=Transaction.new_signed_with_payer(ixs,key.pubkey(),[key],Hash.from_string(h))
    result=L.send_many([bytes(tx).hex()],label)
    assert result==['Success']
    return str(tx.signatures[0])
def sweep(key,reserve):
    base=key.pubkey();amount=balance(base)
    h=Hash.from_string(L.rpc('getLatestBlockhash',[dict(commitment='confirmed')])['value']['blockhash'])
    template=Instruction(SYSTEM,(2).to_bytes(4,'little')+amount.to_bytes(8,'little'),[AccountMeta(base,True,True),AccountMeta(payer,False,True)])
    msg=Message.new_with_blockhash([template],base,h)
    fee=L.rpc('getFeeForMessage',[base64.b64encode(bytes(msg)).decode(),dict(commitment='confirmed')])['value'];assert fee is not None
    if amount<=reserve+fee:return None
    ix=Instruction(SYSTEM,(2).to_bytes(4,'little')+(amount-reserve-fee).to_bytes(8,'little'),template.accounts)
    return send('recovery-refund',[ix],key)
def tables_for(base):
    found=set()
    for path in public.glob('*.json'):
        v=json.loads(path.read_text())
        if not isinstance(v,dict) or 'wire_hex' not in v:continue
        tx=VersionedTransaction.from_bytes(bytes.fromhex(v['wire_hex']));m=tx.message
        for ix in m.instructions:
            if m.account_keys[ix.program_id_index]!=ALT or bytes(ix.data)[:4]!=(0).to_bytes(4,'little'):continue
            keys=[m.account_keys[i] for i in ix.accounts]
            if len(keys)>=2 and keys[1]==base:
                slot=int.from_bytes(bytes(ix.data)[4:12],'little')
                expected=Pubkey.find_program_address([bytes(base),slot.to_bytes(8,'little')],ALT)[0]
                assert expected==keys[0];found.add(expected)
    return sorted(found,key=str)
def run():
    results=[]
    for path in public.glob('recovery-*.json'):
        plan=json.loads(path.read_text())
        if not isinstance(plan,list):continue
        assert len(plan)==1
        v=plan[0];data=bytes.fromhex(v['data']);assert v['program']==str(SYSTEM) and data[:4]==(3).to_bytes(4,'little')
        base=Pubkey.from_bytes(data[4:36]);n=int.from_bytes(data[36:44],'little');assert n==32
        seed=data[44:44+n].decode('ascii');space=int.from_bytes(data[52+n:60+n],'little');owner=Pubkey.from_bytes(data[60+n:92+n]);assert owner==UPLOAD
        target=Pubkey.from_string(v['accounts'][1][0]);assert target==Pubkey.create_with_seed(base,seed,owner)
        assert v['accounts'][0][0]==str(base)
        keypath=private/('base-'+str(base)+'.key');assert keypath.is_file() and not keypath.is_symlink() and keypath.stat().st_mode&0o077==0
        key=Keypair.from_seed(keypath.read_bytes());assert key.pubkey()==base
        before=dict(base=balance(base),proof=balance(target));tables=tables_for(base)
        instructions=[];table_states=[]
        proof,body=account(target)
        if proof and proof['lamports']:
            assert proof['owner']==str(UPLOAD) and not proof['executable'] and len(body)==space
            if phase=='prepare':instructions.append(Instruction(UPLOAD,bytes([2,32])+seed.encode(),[AccountMeta(target,False,True),AccountMeta(base,True,True)]))
        for table in tables:
            meta,body=account(table)
            if not meta or not meta['lamports']:continue
            assert meta['owner']==str(ALT) and not meta['executable'] and len(body)>=56
            assert body[:4]==(1).to_bytes(4,'little') and body[21]==1 and body[22:54]==bytes(base)
            deactivated=int.from_bytes(body[4:12],'little');table_states.append((table,deactivated))
            if phase=='prepare' and deactivated==2**64-1:
                instructions.append(Instruction(ALT,(3).to_bytes(4,'little'),[AccountMeta(table,False,True),AccountMeta(base,True,False)]))
        if not before['base'] and not before['proof'] and not table_states:continue
        signatures=[]
        if instructions:signatures.append(send('recovery-close-deactivate',instructions,key))
        if phase=='finish':
            assert balance(target)==0
            for table,deactivated in table_states:
                assert deactivated!=2**64-1
                while L.rpc('getSlot',[dict(commitment='confirmed')])<deactivated+514:time.sleep(1)
                signatures.append(send('recovery-table-close',[Instruction(ALT,(4).to_bytes(4,'little'),[AccountMeta(table,False,True),AccountMeta(base,True,False),AccountMeta(payer,False,True)])],key))
                assert balance(table)==0
        refund=sweep(key,1_000_000 if phase=='prepare' and table_states else 0)
        if refund:signatures.append(refund)
        after=dict(base=balance(base),proof=balance(target),tables={str(t):balance(t) for t in tables})
        assert after['proof']==0
        if phase=='finish':assert after['base']==0 and not any(after['tables'].values())
        results.append(dict(base=str(base),proof=str(target),refund_destination=str(payer),before=before,after=after,signatures=signatures,keys_retained=True))
    report=dict(status='target not yet established',phase=phase,accounts=results)
    output=public/f'pending-recovery-{phase}-{time.time_ns()}.json';L.durable(output,json.dumps(report,indent=2).encode())
    print(json.dumps(report,indent=2))
try:run()
except Exception as e:
    print('Local recovery failed; keys and account plans retained ('+type(e).__name__+').',file=sys.stderr)
    raise SystemExit(1)
