#!/usr/bin/env python3
"""Status: target not yet established. DEVNET-A2 RPC adapter.
Endpoint comes only from the process environment. Private keys and notes stay in
private/, never in exported records. Public signed bytes are retained before send.
"""
import base64, hashlib, json, os, pathlib, sys, time
import urllib.request, re
from solders.keypair import Keypair
from solders.pubkey import Pubkey
from solders.hash import Hash
from solders.instruction import Instruction, AccountMeta
from solders.message import Message
from solders.transaction import Transaction, VersionedTransaction

rehearsal = os.environ.get('ASPIS_REHEARSE') == '1'
measurement = None

planning = sys.argv[4] == 'plan'
# Never inspect configuration files or fallback endpoints.
url = None if planning else os.environ['ASPIS_RPC_URL']
opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
private, records = map(pathlib.Path, sys.argv[1:3])
private.mkdir(mode=0o700, parents=True, exist_ok=True)
assert private.stat().st_mode & 0o077 == 0
records.mkdir(parents=True, exist_ok=True)

def durable(path, data, secret=False):
    fd = os.open(path, os.O_WRONLY|os.O_CREAT|os.O_EXCL, 0o600 if secret else 0o644)
    with os.fdopen(fd,'wb') as f:
        f.write(data); f.flush(); os.fsync(f.fileno())
    fd=os.open(path.parent,os.O_RDONLY); os.fsync(fd); os.close(fd)

def rpc(method, params):
    if method == 'sendTransaction' and rehearsal:
        raise RuntimeError('ASPIS_REHEARSE: blocked sendTransaction before network call')
    if rehearsal:
        print(json.dumps(dict(event='rehearsal_rpc_read', method=method)), file=sys.stderr, flush=True)
    if measurement is not None and not measurement['approved']:
        measurement['methods'].append(method)
    if method == 'sendTransaction' and measurement is not None and not measurement['sent']:
        measurement['sent'] = True
        print(json.dumps(dict(event='first_payment_send', payment=measurement['payment'], monotonic=time.monotonic(), preapproval_rpc_methods=measurement['methods'])), file=sys.stderr, flush=True)
    request=urllib.request.Request(url,json.dumps(dict(jsonrpc='2.0',id=1,method=method,params=params)).encode(),{'Content-Type':'application/json'})
    with opener.open(request,timeout=30) as r: out=json.load(r)
    if 'error' in out: raise RuntimeError('RPC rejected request')
    return out['result']

def key(name):
    if name == 'payer':
        return Keypair.from_bytes(bytes(json.loads(pathlib.Path(sys.argv[3]).read_text())))
    path=private/(name+'.key')
    if not path.exists(): durable(path,os.urandom(32),True)
    assert path.stat().st_mode & 0o077 == 0
    k = Keypair.from_seed(path.read_bytes())
    public_file=private/(name+'.json')
    if not public_file.exists(): durable(public_file,json.dumps(list(bytes(k))).encode(),True)
    return k

def ix(v):
    return Instruction(Pubkey.from_string(v['program']),bytes.fromhex(v['data']),
        [AccountMeta(Pubkey.from_string(a[0]),a[1],a[2]) for a in v['accounts']])

def send_many(wires, label, negative=False, signatures=None):
    assert not planning and not negative
    if rehearsal:
        print(json.dumps(dict(event='rehearsal_first_send_blocked', label=label, monotonic=time.monotonic(), transactions=len(wires))), file=sys.stderr, flush=True)
        raise RuntimeError('ASPIS_REHEARSE: blocked send before network call')
    results=[]
    if signatures is None:
        # named() is classic setup, the only remaining classic transaction path.
        assert all(len(bytes.fromhex(w)) <= 1232 for w in wires)
        signatures=[str(VersionedTransaction.from_bytes(bytes.fromhex(w)).signatures[0]) for w in wires]
    pending=[]
    for wire,signature in zip(wires,signatures):
        data=bytes.fromhex(wire)
        row=dict(status='Status: target not yet established', label=label,
            signature=signature, signed_bytes_sha256=hashlib.sha256(data).hexdigest(),
            slot=None, compute_units=None, outcome='signed', accounts=[])
        def record():
            # Each update is atomic; unsigned configuration and endpoints never enter results.
            path=records/'transactions.json'
            rows=json.loads(path.read_text()) if path.exists() else []
            rows=[r for r in rows if r['signature']!=signature]+[row]
            tmp=path.with_suffix('.tmp')
            with open(tmp,'w') as f:
                json.dump(rows,f,indent=2); f.flush(); os.fsync(f.fileno())
            os.replace(tmp,path)
        record()
        encoded=base64.b64encode(data).decode()
        # A load-balanced endpoint can simulate on a node that has not yet seen the blockhash the
        # signer just fetched. Re-simulate the SAME signed bytes (never re-sign, never send) a bounded
        # number of times; any other result, or exhaustion, takes the normal path below.
        for _ in range(12):
            simulation=rpc('simulateTransaction',[encoded,dict(encoding='base64',sigVerify=True,commitment='confirmed')])
            if simulation['value']['err']!='BlockhashNotFound':break
            row['blockhash_not_found_retries']=row.get('blockhash_not_found_retries',0)+1
            time.sleep(1.0)
        row.update(simulation_slot=simulation.get('context',{}).get('slot'),simulation_error=simulation['value']['err'],simulation_compute_units=simulation['value'].get('unitsConsumed'),simulation_logs=[re.sub(r'\b[A-Za-z][A-Za-z0-9+.-]*://[^\s]+','[endpoint redacted]',line) for line in simulation['value'].get('logs',[])])
        if simulation['value']['err'] is not None:
            row['outcome']='simulation rejected';record()
            raise RuntimeError('simulation rejected; retained keys and recorded transaction')
        row['outcome']='submitting after successful simulation';record()
        pending.append((encoded,signature,row.copy()))
    # Submission has no finality dependency between disjoint proof writes.
    for encoded,signature,row in pending:
        sent=rpc('sendTransaction',[encoded,dict(encoding='base64',skipPreflight=True,maxRetries=3)])
        assert sent==signature
        row['outcome']='sent';record()
    for encoded,signature,row in pending:
        deadline=time.monotonic()+150
        while time.monotonic()<deadline:
            status=rpc('getSignatureStatuses',[[signature],dict(searchTransactionHistory=True)])['value'][0]
            if status and status['confirmationStatus']=='finalized':break
            time.sleep(0.2)
        else:raise RuntimeError('unknown transaction outcome; retain keys')
        metadata=rpc('getTransaction',[signature,dict(encoding='json',commitment='finalized',maxSupportedTransactionVersion=1)])
        row.update(slot=metadata['slot'],compute_units=metadata['meta'].get('computeUnitsConsumed'),
            fee=metadata['meta']['fee'],loaded_accounts=(metadata['meta'].get('loadedAddresses') or {}),outcome='finalized' if status['err'] is None else 'rejected')
        record()
        if status['err'] is not None:raise RuntimeError('finalized transaction rejected; retain keys')
        results.append('Success')
    return results

def named(v):
    keys=[key(n) for n in v['keys']]
    block=rpc('getLatestBlockhash',[dict(commitment='confirmed')])['value']['blockhash']
    t=Transaction.new_signed_with_payer([ix(i) for i in v['instructions']],keys[0].pubkey(),keys,Hash.from_string(block))
    return send_many([bytes(t).hex()],v.get('label','setup'),v.get('negative',False))[0]

def dispatch(v):
    global measurement
    op=v['op']
    if op=='measurement_begin':
        measurement = dict(payment=v['payment'], methods=[], approved=False, sent=False)
        return True
    if op=='measurement_approval':
        if measurement is not None:
            measurement['approved'] = True
            print(json.dumps(dict(event='payment_approval', payment=measurement['payment'], monotonic=time.monotonic(), preapproval_rpc_methods=measurement['methods'])), file=sys.stderr, flush=True)
        return True
    if op=='rpc':
        assert v['method'] in ('getAccountInfo','getMinimumBalanceForRentExemption','getLatestBlockhash','getBalance','getSlot','getFeeForMessage','getSignatureStatuses')
        return rpc(v['method'],v['params'])
    if op=='approve_session':
        number=max([int(p.stem.split('-')[-1]) for p in records.glob('session-approval-*.json')]+[0])+1
        durable(records/('session-approval-'+str(number)+'.json'),json.dumps(dict(status='Status: target not yet established',request=v['request'],allowance=v['allowance'],calls=v['calls'],approval='operator authorized DEVNET-A2 run')).encode())
        return True
    if op=='keys': return {n:str(key(n).pubkey()) for n in ['payer','governance','mint','source','destination','verifier']}
    if op=='retain':
        data=bytes.fromhex(v['secret']); k=Keypair.from_seed(data)
        assert str(k.pubkey())==v['public']
        durable(private/('base-'+v['public']+'.key'),data,True)
        return True
    if op=='retain_plan':
        wire=json.dumps(dict(status='Status: target not yet established',instructions=v['instructions'])).encode()
        durable(records/('recovery-'+hashlib.sha256(wire).hexdigest()+'.json'),wire)
        return True
    if op=='named': return named(v)
    if op=='sign_payment_open': return bytes(key('payer').sign_message(bytes.fromhex(v['message']))).hex()
    if op=='batch': return send_many(v['wires'],v.get('label','payment'),v.get('negative',False),v.get('signatures'))
    if op=='wait':
        end=time.monotonic()+600
        while rpc('getSlot',[dict(commitment='confirmed')])<v['slot']:
            if time.monotonic()>end: raise RuntimeError('slot wait timeout')
            time.sleep(1)
        return True
    raise RuntimeError('unknown local operation')

def program_hash(address, expected, immutable=False):
    loader='BPFLoaderUpgradeab1e11111111111111111111111'
    program=rpc('getAccountInfo',[address,dict(encoding='base64',commitment='finalized')])['value']
    assert program and program['owner']==loader and program['executable']
    data=base64.b64decode(program['data'][0]); assert data[:4]==(2).to_bytes(4,'little')
    pd=str(Pubkey.from_bytes(data[4:36]))
    account=rpc('getAccountInfo',[pd,dict(encoding='base64',commitment='finalized')])['value']
    assert account['owner']==loader
    raw=base64.b64decode(account['data'][0]);assert raw[:4]==(3).to_bytes(4,'little')
    if immutable:assert raw[12]==0
    # Loader may reserve zero padding beyond the ELF; exact known lengths are bound below.
    size=346992 if address==POOL else None
    body=raw[45:]
    if size is not None:
        assert not any(body[size:]);body=body[:size]
    assert hashlib.sha256(body).hexdigest()==expected
    return dict(program=address,programdata=pd,sha256=expected,bytes=len(body),authority_none=raw[12]==0)

POOL='4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1'
REGISTRY='9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q'
UPLOAD='9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5'
original_dispatch=dispatch
def dispatch(v):
    if v['op']=='plan':
        keys=original_dispatch(dict(op='keys'))
        steps=[
          ('EXTERNAL Pool extend + upgrade', [POOL], 2.6, '6672 bytes extension plus loader buffer rent; separate retained loader buffer'),
          ('EXTERNAL fresh verifier deploy + finalize', [keys['verifier']], 30.0, 'conservative ceiling including temporary loader buffer; measure artifact rent before deployment'),
          ('create-mint',[keys['payer'],keys['mint']],0.0015,''),
          ('create-source',[keys['source'],keys['mint'],keys['governance']],0.0021,''),
          ('create-destination',[keys['destination'],keys['mint'],keys['governance']],0.0021,''),
          ('mint-supply',[keys['mint'],keys['source']],0.000005,'2000 test tokens'),
          ('registry-init',[REGISTRY,v['registry_account'],v['master']],0.01,''),
          ('registry-schedule',[v['registry_account'],v['entry'],keys['verifier']],0.01,''),
          ('wait activation + registry-activate',[v['registry_account'],v['entry']],0.000005,''),
          ('registry-freeze',[v['registry_account']],0.000005,''),
          ('pool-init',[POOL,v['master'],v['vault'],keys['mint']]+v['lanes'],0.15,''),
          ('verifier-buffer',[keys['verifier'],keys['payer']],0.014,''),
          ('deposit',[v['master'],keys['source'],v['vault']]+v['lanes'],0.05,'1000 test tokens'),
          ('keeper deposits 0..255 for transfer output lane',[v['master'],keys['source'],v['vault']]+v['lanes'],0.1,'retained keeper notes; runtime-selected lane/page accounts'),
          ('checkpoint-0',[v['master']]+v['lanes'],0.02,'checkpoint PDA sequence 0'),
          ('transfer session funding, proof upload batches, terminal',[UPLOAD,keys['verifier'],v['entry'],v['vault']],2.0,'real proof; retained generated upload base and PDA accounts'),
          ('keeper provisioning withdrawal lane',[v['master'],keys['source'],v['vault']]+v['lanes'],0.05,'runtime-selected lane/page accounts'),
          ('checkpoint-1',[v['master']]+v['lanes'],0.02,'checkpoint PDA sequence 1'),
          ('withdrawal session funding, proof upload batches, terminal',[UPLOAD,keys['verifier'],v['entry'],v['vault'],keys['destination']],2.0,'250 test tokens'),
          ('verifier-refund',[keys['verifier'],keys['payer']],0.000005,'refund to retained payer; no key cleanup')]
        # Expand each deterministic keeper transaction and its concrete history page.
        counts=[0]*8;counts[v['deposit_lane']]=1
        expanded=[]
        for name,accounts,cost,note in steps:
            if name.startswith('keeper deposits') or name=='keeper provisioning withdrawal lane':
                spend=0 if name.startswith('keeper deposits') else 1
                lane=v['spend_lanes'][spend];index=counts[lane]
                target=256 if spend==0 else index+1 if index==0 or index%256==255 else index
                count=target-index
                for position in range(index,target):
                    expanded.append((f'keeper-{spend}-{position}',[v['master'],v['lanes'][lane],v['root_pages'][lane][position//256],keys['source'],v['vault'],keys['governance']],cost/max(1,count),'public deposit of 1 test token; retained operator note'))
                counts[lane]=target
            elif name.startswith('checkpoint-'):
                spend=int(name[-1]);expanded.append((name,accounts+[v['checkpoints'][spend]],cost,note))
            elif name.startswith('transfer session') or name.startswith('withdrawal session'):
                spend=0 if name.startswith('transfer') else 1
                lane=v['spend_lanes'][spend]
                terminal_accounts=accounts+[v['master'],v['lanes'][lane],v['root_pages'][lane][counts[lane]//256],v['checkpoints'][spend],v['verifier_checkpoint']]
                for action,estimate in [('fund session and create/extend lookup table',0.02),('create proof upload PDA',1.9),('write proof chunks (one transaction per chunk)',0.01),('terminal',0.02),('close proof upload to retained base',0.000005),('deactivate lookup table',0.000005),('wait 514 slots and refund lookup rent to payer',0.000005),('refund remaining base SOL to payer',0.000005)]:
                    expanded.append((('transfer' if spend==0 else 'withdrawal')+' '+action,terminal_accounts,estimate,'proof/base/lookup addresses are derived and retained during proving; each write is separately simulated and recorded'))
                counts[lane]+=1
            elif name=='verifier-buffer':expanded.append((name,accounts+[v['verifier_checkpoint']],cost,note))
            else:expanded.append((name,accounts,cost,note))
        steps=expanded
        loader='BPFLoaderUpgradeab1e11111111111111111111111'
        for index,(name,accounts,cost,note) in enumerate(steps):
            if name.startswith('EXTERNAL'):
                program=POOL if 'Pool' in name else keys['verifier']
                accounts=accounts+[str(Pubkey.find_program_address([bytes(Pubkey.from_string(program))],Pubkey.from_string(loader))[0]),loader]
            steps[index]=(name,list(dict.fromkeys([keys['payer'],'11111111111111111111111111111111']+accounts)),cost,note)
        report=dict(status='Status: target not yet established',keys=keys,accounts=v,
            steps=[dict(step=n,accounts=a,estimated_sol=cost,notes=note) for n,a,cost,note in steps],
            estimated_sol_ceiling=sum(x[2] for x in steps),estimate='offline conservative budget; not RPC rent/fee quotation')
        durable(records/'plan.json',json.dumps(report,indent=2).encode())
        return report
    if v['op']=='inventory':
        addresses=set(v['accounts'])
        for path in private.glob('*.key'):
            addresses.add(str(Keypair.from_seed(path.read_bytes()).pubkey()))
        for row in json.loads((records/'transactions.json').read_text()):
            addresses.update(row.get('accounts',[]))
            for values in row.get('loaded_accounts',{}).values():addresses.update(values)
        balances=[]
        token='TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA'
        for public in sorted(addresses):
            info=rpc('getAccountInfo',[public,dict(encoding='base64',commitment='finalized')])
            value=info['value'];row=dict(address=public,slot=info['context']['slot'],lamports=value['lamports'] if value else 0,owner=value['owner'] if value else None)
            if value and value['owner']==token:
                raw=base64.b64decode(value['data'][0])
                if len(raw)==165:row.update(token_amount=int.from_bytes(raw[64:72],'little'),mint=str(Pubkey.from_bytes(raw[:32])),token_authority=str(Pubkey.from_bytes(raw[32:64])))
            balances.append(row)
        durable(records/'final-balances.json',json.dumps(dict(status='Status: target not yet established',balances=balances,all_keys_retained=True),indent=2).encode())
        return True
    if v['op']=='preflight':
        assert not (records/'run-started.json').exists(),'partial run requires manual reconciliation'
        hashes=[program_hash(POOL,'9bfa408ab9f819cd75ce765921fda4adc25015d7850588665235207c8728c873'),
          program_hash(str(key('verifier').pubkey()),'97faf0cda9c7b798db862ba6226a677ab253c607e988f7f77d83fdc37ecc5678',True),
          program_hash(REGISTRY,'7ad46f0d4b102a7c9699149d23bf6e065b6151feeaca95977d0a3146167d01ab',True),
          program_hash(UPLOAD,'9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874')]
        durable(records/'program-hashes.json',json.dumps(dict(status='Status: target not yet established',programs=hashes),indent=2).encode())
        balance = rpc('getBalance',[str(key('payer').pubkey()),dict(commitment='finalized')])['value']
        if not rehearsal: assert balance >= 5_000_000_000
        else: print(json.dumps(dict(event='rehearsal_balance_check_skipped', lamports=balance)), file=sys.stderr, flush=True)
        durable(records/'run-started.json',json.dumps(dict(status='Status: target not yet established')).encode())
        return True
    return original_dispatch(v)

if __name__ == '__main__':
    for line in sys.stdin:
        try:
            result=dispatch(json.loads(line))
            print(json.dumps(dict(ok=result)),flush=True)
        except Exception as e:
            # Error text from network libraries may contain URLs: never serialize it.
            # Simulation details contain only the already public transaction.
            message='DEVNET-A2 operation failed; retain keys and inspect results (details redacted)'
            print(json.dumps(dict(error=message)),flush=True)
