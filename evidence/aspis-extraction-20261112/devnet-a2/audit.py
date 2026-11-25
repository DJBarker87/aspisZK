#!/usr/bin/env python3
"""Status: target not yet established. Read-only final local inventory; no transactions."""
import base64, importlib.util, json, os, pathlib, sys, time
from solders.keypair import Keypair
from solders.pubkey import Pubkey
from solders.transaction import VersionedTransaction
W=pathlib.Path.home()/'project-offloads/future-version-20261111';ROOT=W/'devnet-a2';RUN=ROOT/'local-03'
os.environ['ASPIS_RPC_URL']='http'+':'+'/'*2+'127.0.0.1:'+str(19899)
helper=ROOT/'src/crates/aspis-wallet/examples/devnet_a2_rpc.py'
sys.argv=[str(helper),str(RUN/'loader-keys'),str(RUN/'audit-public'),str(RUN/'loader-keys/payer.json'),'run']
spec=importlib.util.spec_from_file_location('adapter',helper);a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
result=RUN/'new-pool/public/result.json';deadline=time.monotonic()+2100
while not result.exists():
    receipt=W/'receipts/DEVNETA2-local-06/exit'
    if receipt.exists():raise RuntimeError('main attempt ended without complete asset result')
    if time.monotonic()>deadline:raise RuntimeError('final inventory wait timed out')
    time.sleep(1)
addresses={}
for directory in [RUN/'loader-keys',RUN/'old-pool/private',RUN/'new-pool/private']:
    for path in directory.glob('*.key'):
        addresses[str(Keypair.from_seed(path.read_bytes()).pubkey())]=str(path.relative_to(RUN))
    for path in directory.glob('*.json'):
        value=json.loads(path.read_text())
        if isinstance(value,list) and len(value)==64 and all(isinstance(x,int) for x in value):
            addresses[str(Keypair.from_bytes(bytes(value)).pubkey())]=str(path.relative_to(RUN))
# Include controlled PDAs and the still-funded, deliberately unsent old proof.
# The first inventory covered keypair addresses; this adds vaults, proof/ALT,
# checkpoint and ProgramData accounts rather than rerunning any transaction.
def public_addresses(value,label):
    if isinstance(value,dict):
        for key,item in value.items():public_addresses(item,label+'.'+key)
    elif isinstance(value,list):
        for index,item in enumerate(value):public_addresses(item,label+'.'+str(index))
    elif isinstance(value,str):
        try:public=str(Pubkey.from_string(value))
        except Exception:return
        addresses.setdefault(public,label)
for name in ['old-pool','new-pool']:
    plan=json.loads((RUN/name/'public/plan.json').read_text())
    public_addresses(plan['accounts'],name+'/public/plan.json:accounts')
for program in json.loads((RUN/'new-pool/public/program-hashes.json').read_text())['programs']:
    addresses.setdefault(program['programdata'],'ProgramData for '+program['program'])
old_keys=json.loads((RUN/'old-pool/public/setup-identities.json').read_text())['keys']
loader=Pubkey.from_string('BPFLoaderUpgradeab1e11111111111111111111111')
addresses[str(Pubkey.find_program_address([bytes(Pubkey.from_string(old_keys['verifier']))],loader)[0])]='old verifier ProgramData'
old=VersionedTransaction.from_bytes(bytes.fromhex(json.loads((RUN/'old-pool/public/old-spend-before.json').read_text())['wire']))
for public in old.message.account_keys:addresses.setdefault(str(public),'old terminal static account')
for lookup in old.message.address_table_lookups:
    public=str(lookup.account_key);addresses[public]='retained old proof lookup table'
    value=a.rpc('getAccountInfo',[public,dict(encoding='base64',commitment='finalized')])['value']
    assert value is not None
    raw=base64.b64decode(value['data'][0]);assert len(raw)>=56 and (len(raw)-56)%32==0
    for offset in range(56,len(raw),32):addresses.setdefault(str(Pubkey.from_bytes(raw[offset:offset+32])),'old terminal lookup account')
balances=[]
for public,path in sorted(addresses.items()):
    response=a.rpc('getAccountInfo',[public,dict(encoding='base64',commitment='finalized')]);value=response['value']
    row=dict(public=public,retained_key=path,slot=response['context']['slot'],lamports=value['lamports'] if value else 0,owner=value['owner'] if value else None)
    if value and value['owner']=='TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA':
        raw=base64.b64decode(value['data'][0])
        if len(raw)==165:row.update(token_amount=int.from_bytes(raw[64:72],'little'),mint=str(Pubkey.from_bytes(raw[:32])),authority=str(Pubkey.from_bytes(raw[32:64])))
    balances.append(row)
keys=json.loads((RUN/'new-pool/public/setup-identities.json').read_text())['keys']
hashes=[a.program_hash(a.POOL,'9bfa408ab9f819cd75ce765921fda4adc25015d7850588665235207c8728c873'),a.program_hash(keys['verifier'],'ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9',True)]
report=dict(status='Status: target not yet established',scope='local validator, read only',balances=balances,post_upgrade_program_hashes=hashes,refund_destination=keys['payer'],all_keys_retained=True)
a.durable(RUN/'AUDIT-ALL.json',json.dumps(report,indent=2).encode());print('Read-only final inventory captured')
