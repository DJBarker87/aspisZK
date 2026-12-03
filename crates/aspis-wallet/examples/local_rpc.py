#!/usr/bin/env python3
"""Status: target not yet established. Local-only RPC adapter for local.rs.
Endpoint comes only from the process environment. Private keys and notes stay in
private/, never in exported records. Public signed bytes are retained before send.
"""
import base64, concurrent.futures, hashlib, ipaddress, json, os, pathlib, sys, time
import urllib.parse, urllib.request
from solders.keypair import Keypair
from solders.pubkey import Pubkey
from solders.hash import Hash
from solders.instruction import Instruction, AccountMeta
from solders.message import Message
from solders.transaction import Transaction, VersionedTransaction

url = os.environ['ASPIS_LOCAL_RPC']
u = urllib.parse.urlsplit(url)
assert u.scheme == 'http' and not u.username and not u.password and u.path in ('','/')
assert u.hostname == 'localhost' or ipaddress.ip_address(u.hostname).is_loopback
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
    request=urllib.request.Request(url,json.dumps(dict(jsonrpc='2.0',id=1,method=method,params=params)).encode(),{'Content-Type':'application/json'})
    with opener.open(request,timeout=30) as r: out=json.load(r)
    if 'error' in out: raise RuntimeError('RPC rejected request')
    return out['result']

def key(name):
    path=private/(name+'.key')
    if not path.exists(): durable(path,os.urandom(32),True)
    assert path.stat().st_mode & 0o077 == 0
    return Keypair.from_seed(path.read_bytes())

def ix(v):
    return Instruction(Pubkey.from_string(v['program']),bytes.fromhex(v['data']),
        [AccountMeta(Pubkey.from_string(a[0]),a[1],a[2]) for a in v['accounts']])

def send_many(wires, label, negative=False, signatures=None):
    if signatures is None:
        # Setup still builds classic transactions with solders; only these
        # retain the classic 1232-byte envelope.
        assert all(len(bytes.fromhex(w)) <= 1232 for w in wires)
        signatures=[str(VersionedTransaction.from_bytes(bytes.fromhex(w)).signatures[0]) for w in wires]
    paths=[]
    for wire, signature in zip(wires,signatures):
        data=bytes.fromhex(wire)
        path=records/(signature+'.json')
        durable(path,json.dumps(dict(status='target not yet established',label=label,signature=signature,
            bytes_sha256=hashlib.sha256(data).hexdigest(),wire_hex=wire)).encode())
        paths.append(path)
    def send(w):
        wire=base64.b64encode(bytes.fromhex(w)).decode()
        simulation=rpc('simulateTransaction',[wire,dict(encoding='base64',sigVerify=True,commitment='confirmed')])
        if simulation['value']['err'] is not None and not negative:
            # Only public transaction simulation logs; never an endpoint or secret.
            raise RuntimeError('simulation rejected: '+json.dumps(simulation['value']))
        return rpc('sendTransaction',[wire,dict(encoding='base64',skipPreflight=True,maxRetries=3)])
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        sent=list(pool.map(send,wires))
    assert sent==signatures
    deadline=time.monotonic()+150
    while time.monotonic()<deadline:
        statuses=rpc('getSignatureStatuses',[signatures,dict(searchTransactionHistory=True)])['value']
        if all(s and s['confirmationStatus']=='finalized' for s in statuses): break
        time.sleep(1)
    else: raise RuntimeError('unknown transaction outcome; retain keys')
    for path,sig in zip(paths,signatures):
        metadata=rpc('getTransaction',[sig,dict(encoding='json',commitment='finalized',maxSupportedTransactionVersion=1)])
        durable(path.with_suffix('.finalized.json'),json.dumps(dict(status='target not yet established',transaction=metadata)).encode())
    return ['Success' if s['err'] is None else 'Rejected' for s in statuses]

def named(v):
    keys=[key(n) for n in v['keys']]
    # Resume only exact already-finalized setup messages. Payment approvals
    # always require a new explicit authorization and are never auto-replayed.
    if v.get('label') != 'payment-approval':
        for path in records.glob('*.finalized.json'):
            raw=path.with_name(path.name.replace('.finalized.json','.json'))
            if not raw.exists():continue
            previous=json.loads(raw.read_text())
            if previous.get('label')!=v.get('label'):continue
            final=json.loads(path.read_text())['transaction']
            if final['meta']['err'] is not None:continue
            old=VersionedTransaction.from_bytes(bytes.fromhex(previous['wire_hex']))
            expected=Message.new_with_blockhash([ix(i) for i in v['instructions']],keys[0].pubkey(),old.message.recent_blockhash)
            assert bytes(expected)==bytes(old.message), 'resume message changed; reconcile manually'
            return 'Success'
    block=rpc('getLatestBlockhash',[dict(commitment='confirmed')])['value']['blockhash']
    t=Transaction.new_signed_with_payer([ix(i) for i in v['instructions']],keys[0].pubkey(),keys,Hash.from_string(block))
    return send_many([bytes(t).hex()],v.get('label','setup'),v.get('negative',False))[0]

def dispatch(v):
    op=v['op']
    if op=='rpc':
        assert v['method'] in ('getAccountInfo','getMinimumBalanceForRentExemption','getLatestBlockhash','getBalance','getSlot','getFeeForMessage','requestAirdrop','getSignatureStatuses')
        return rpc(v['method'],v['params'])
    if op=='pre_upload_resume':
        for path in records.glob('*.finalized.json'):
            raw=path.with_name(path.name.replace('.finalized.json','.json'))
            if not raw.exists():continue
            tx=VersionedTransaction.from_bytes(bytes.fromhex(json.loads(raw.read_text())['wire_hex']))
            assert not any(bytes(i.data).startswith(b'ASQ8') for i in tx.message.instructions),'terminal already submitted; reconcile manually'
        for path in records.glob('recovery-*.json'):
            plan=json.loads(path.read_text())[0]
            for account in plan['accounts'][:2]:
                assert rpc('getBalance',[account[0],dict(commitment='finalized')])['value']==0,'funded proof/base; reconcile manually'
        return True
    if op=='approve_session':
        number=max([int(p.stem.split('-')[-1]) for p in records.glob('session-approval-*.json')]+[0])+1
        durable(records/('session-approval-'+str(number)+'.json'),json.dumps(dict(status='target not yet established',request=v['request'],allowance=v['allowance'],calls=v['calls'],approval='local harness user approval')).encode())
        return True
    if op=='keys': return {n:str(key(n).pubkey()) for n in ['payer','governance','mint','source','destination']}
    if op=='failed_request':  # compares the semantic request (first 356 bytes); the delivery digest (356..388) differs between attempts
        for path in records.glob('*.finalized.json'):
            final=json.loads(path.read_text())['transaction']
            if final['meta']['err'] is None:continue
            raw=path.with_name(path.name.replace('.finalized.json','.json'))
            if not raw.exists():continue
            previous=json.loads(raw.read_text())
            tx=VersionedTransaction.from_bytes(bytes.fromhex(previous['wire_hex']))
            if any(bytes(i.data).startswith(b'ASQ8') and bytes(i.data)[:356].hex()==v['request'][:712] for i in tx.message.instructions):return True
        return False
    if op=='deposited_opening':
        found=[]
        for path in records.glob('*.finalized.json'):
            raw=path.with_name(path.name.replace('.finalized.json','.json'))
            if not raw.exists():continue
            previous=json.loads(raw.read_text())
            if previous.get('label')!='deposit':continue
            final=json.loads(path.read_text())['transaction']
            assert final['meta']['err'] is None
            tx=VersionedTransaction.from_bytes(bytes.fromhex(previous['wire_hex']))
            for i in tx.message.instructions:
                data=bytes(i.data)
                if data.startswith(b'AS8D'):
                    found.append(dict(owner=data[8:40].hex(),salt=data[48:80].hex(),amount=int.from_bytes(data[40:44],'little')))
        assert len(found)==1
        return found[0]
    if op=='retain':
        data=bytes.fromhex(v['secret']); k=Keypair.from_seed(data)
        assert str(k.pubkey())==v['public']
        durable(private/('base-'+v['public']+'.key'),data,True)
        return True
    if op=='retain_plan':
        wire=json.dumps(v['instructions']).encode()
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

for line in sys.stdin:
    try:
        result=dispatch(json.loads(line))
        print(json.dumps(dict(ok=result)),flush=True)
    except Exception as e:
        # Error text from network libraries may contain URLs: never serialize it.
        # Simulation details contain only the already public transaction.
        message=str(e)
        if not message.startswith('simulation rejected:'): message='local transport failed; retain keys'
        print(json.dumps(dict(error=message)),flush=True)
