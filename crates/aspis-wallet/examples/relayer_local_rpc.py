#!/usr/bin/env python3
"""Status: target not yet established. Local-only RPC adapter for local.rs.
Endpoint comes only from the process environment. Private keys and notes stay in
private/, never in exported records. Public signed bytes are retained before send.
"""
import base64, concurrent.futures, hashlib, ipaddress, json, os, pathlib, sys, time, subprocess, threading, http.server, http.client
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
        assert v['method'] in ('getAccountInfo','getMinimumBalanceForRentExemption','getLatestBlockhash','getBalance','getSlot','getFeeForMessage','requestAirdrop','getSignatureStatuses','getTransaction')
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
    if op=='keys': return {n:str(key(n).pubkey()) for n in ['payer','governance','mint','source','destination','payout','funding','keeper']}
    if op=='failed_request':
        for path in records.glob('*.finalized.json'):
            final=json.loads(path.read_text())['transaction']
            if final['meta']['err'] is None:continue
            raw=path.with_name(path.name.replace('.finalized.json','.json'))
            if not raw.exists():continue
            previous=json.loads(raw.read_text())
            tx=VersionedTransaction.from_bytes(bytes.fromhex(previous['wire_hex']))
            if any(bytes(i.data).startswith(b'ASQ8') and bytes(i.data)[:320].hex()==v['request'] for i in tx.message.instructions):return True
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
    if op=='sign_payment_open': raise RuntimeError('user payment signing is forbidden in relay flow')
    if op=='batch': return send_many(v['wires'],v.get('label','payment'),v.get('negative',False),v.get('signatures'))
    if op=='wait':
        end=time.monotonic()+600
        while rpc('getSlot',[dict(commitment='confirmed')])<v['slot']:
            if time.monotonic()>end: raise RuntimeError('slot wait timeout')
            time.sleep(1)
        return True
    raise RuntimeError('unknown local operation')

recovery=private/'relay-recovery'
service=None
proxy=None
snapshots={}
retry_count=0

def balance(p): return rpc('getBalance',[str(p),dict(commitment='finalized')])['value']
def tokens(p):
    v=rpc('getAccountInfo',[str(p),dict(encoding='base64',commitment='finalized')])['value']
    return int.from_bytes(base64.b64decode(v['data'][0])[64:72],'little')

def relay_dispatch(v):
    global service,proxy,retry_count
    op=v['op']
    if op=='relay_config':
        recovery.mkdir(mode=0o700)
        c=dict(v['deployment'],funding_key_path=str(private/'funding.key'),payout_token_account=v['payout'],fee_table=[[77,37,37]],
            listen='127.0.0.1:24881',rpc_url=url,recovery_directory=str(recovery))
        durable(private/'relay-config.json',json.dumps(c).encode(),True)
        return True
    if op=='relay_start':
        service=subprocess.Popen([os.environ['ASPIS_RELAYER_BIN'],str(private/'relay-config.json')],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        class Proxy(http.server.BaseHTTPRequestHandler):
            refused=False
            def log_message(self,*args): pass
            def handle_request(self):
                n=int(self.headers.get('Content-Length','0'));body=self.rfile.read(n)
                if self.command=='POST' and os.environ.get('ASPIS_RELAYER_CASE')=='refusal' and not Proxy.refused:
                    Proxy.refused=True;status=409;result=b'reprove'
                else:
                    c=http.client.HTTPConnection('127.0.0.1',24881,timeout=600)
                    c.request(self.command,self.path,body,{'Content-Length':str(len(body))})
                    r=c.getresponse();status=r.status;result=r.read();c.close()
                self.send_response(status);self.send_header('Content-Length',str(len(result)));self.end_headers();self.wfile.write(result)
            do_GET=handle_request
            do_POST=handle_request
        for _ in range(100):
            try:
                c=http.client.HTTPConnection('127.0.0.1',24881,timeout=1);c.request('GET','/fees');assert c.getresponse().status==200;c.close();break
            except Exception:
                if service.poll() is not None:raise RuntimeError('service exited')
                time.sleep(.1)
        else:raise RuntimeError('service startup timeout')
        proxy=http.server.HTTPServer(('127.0.0.1',24882),Proxy)
        threading.Thread(target=proxy.serve_forever,daemon=True).start()
        return True
    if op=='relay_stop':
        service.terminate();service.wait(timeout=10);proxy.shutdown();return True
    if op=='payment_begin':
        snapshots[v['kind']]=dict(wires=set(recovery.glob('*.finalized')),user=balance(key('payer').pubkey()),funding=balance(key('funding').pubkey()),payout=tokens(key('payout').pubkey()))
        return True
    if op=='payment_end':
        before=snapshots[v['kind']];paths=sorted(set(recovery.glob('*.finalized'))-before['wires']);assert paths
        transactions=[];fees=0;funding_delta=0;unrefunded=0;opens=0;terminals=0;closes=0;token_deltas={}
        user=str(key('payer').pubkey());funding=str(key('funding').pubkey());bases=set()
        # On-chain metadata for EVERY wire, including funding and cleanup.
        for path in paths:
            sig=path.stem
            tx=rpc('getTransaction',[sig,dict(encoding='json',commitment='finalized',maxSupportedTransactionVersion=1)])
            assert tx and tx['meta']['err'] is None
            message=tx['transaction']['message'];keys=message['accountKeys'];pre=tx['meta']['preBalances'];post=tx['meta']['postBalances']
            assert user not in keys and str(key('governance').pubkey()) not in keys, 'user appears in payment account keys'
            n=message['header']['numRequiredSignatures'];assert n==1
            signer=keys[0]
            if signer!=funding:bases.add(signer)
            fees+=tx['meta']['fee']
            if funding in keys:funding_delta+=post[keys.index(funding)]-pre[keys.index(funding)]
            # The only permanent SOL increase may be Pool nullifier rent.
            unrefunded+=sum(post[i]-pre[i] for i,k in enumerate(keys) if k!=funding)
            for ix in message['instructions']:
                # base58 decoder keeps audit independent of wallet builders
                raw=b58decode(ix['data'])
                if raw.startswith(b'ASQ8'):terminals+=1
                if keys[ix['programIdIndex']]=='9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5':
                    if raw[0]==2:closes+=1
            for sign,field in [(-1,'preTokenBalances'),(1,'postTokenBalances')]:
                for b in tx['meta'][field]:
                    a=keys[b['accountIndex']];token_deltas[a]=token_deltas.get(a,0)+sign*int(b['uiTokenAmount']['amount'])
            assert tx['meta']['computeUnitsConsumed']<=1400000
            transactions.append(dict(signature=sig,compute_units=tx['meta']['computeUnitsConsumed'],fee=tx['meta']['fee'],account_keys=keys,required_signatures=n,pre_balances=pre,post_balances=post,instructions=message['instructions']))
        assert balance(user)==before['user'], 'user SOL changed'
        assert len(bases)==1 and terminals==1 and closes==1
        base=next(iter(bases));assert balance(base)==0
        assert before['funding']-balance(funding)==-funding_delta
        # Overall delta across all accounts is exactly network fees. The
        # retained increase outside the funding wallet is unrefunded rent.
        assert -funding_delta==fees+unrefunded
        assert tokens(key('payout').pubkey())-before['payout']==v['fee']
        assert token_deltas[str(key('payout').pubkey())]==v['fee']
        expected_withdrawal=250 if v['kind']=='withdrawal' else 0
        assert token_deltas.get(str(key('destination').pubkey()),0)==expected_withdrawal
        identities=json.loads((records/'setup-identities.json').read_text())
        config=json.loads((private/'relay-config.json').read_text())
        vault=Pubkey.find_program_address([b'aspis-pool-vault-token-v1',bytes(Pubkey.from_string(identities['master']))],Pubkey.from_string(config['pool']))[0]
        assert token_deltas[str(vault)]==-(expected_withdrawal+v['fee'])
        # All controlled create-with-seed accounts have zero finalized balance.
        for plan in recovery.glob('*.accounts'):
            data=plan.read_bytes()
            for i in range(0,len(data),32):
                account=str(Pubkey.from_bytes(data[i:i+32]))
                if account!=funding:assert balance(account)==0
        result=dict(kind=v['kind'],fee=v['fee'],payout_delta=v['fee'],refund_destination=funding,base=base,transactions=transactions,
            token_deltas=token_deltas,total_transaction_fees=fees,unrefunded_rent=unrefunded,funding_net_change=funding_delta,user_absent=True,abandoned_started_uploads=0)
        durable(records/('relay-'+v['kind']+'.json'),json.dumps(result,indent=2).encode())
        return True
    if op=='retry_evidence':
        first=bytes.fromhex(v['first']);second=bytes.fromhex(v['second']);assert first[:356]==second[:356];assert first[356:388]!=second[356:388];assert first[388:388+56503]!=second[388:388+56503];assert first[388+56503:]!=second[388+56503:]
        retry_count+=1
        durable(records/('retry-'+v['reason']+'.json'),json.dumps(dict(reason=v['reason'],fresh_proof=True,canonical_request_sha256=hashlib.sha256(first[:356]).hexdigest(),first_sha256=hashlib.sha256(first).hexdigest(),second_sha256=hashlib.sha256(second).hexdigest(),first_proof=first[388:388+56503].hex(),second_proof=second[388:388+56503].hex(),first_delivery_digest=first[356:388].hex(),second_delivery_digest=second[356:388].hex(),abandoned_started_uploads=0)).encode())
        return True
    return dispatch(v)

def b58decode(s):
    n=0
    for c in s:n=n*58+'123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'.index(c)
    return b'\0'*(len(s)-len(s.lstrip('1')))+(n.to_bytes((n.bit_length()+7)//8,'big') if n else b'')

for line in sys.stdin:
    try:
        result=relay_dispatch(json.loads(line))
        print(json.dumps(dict(ok=result)),flush=True)
    except Exception as e:
        # Error text from network libraries may contain URLs: never serialize it.
        # Simulation details contain only the already public transaction.
        message=str(e)
        if not message.startswith('simulation rejected:'): message=type(e).__name__+': local transport failed; retain keys: '+(str(e) if isinstance(e,AssertionError) else '')
        print(json.dumps(dict(error=message)),flush=True)

# The harness retains all recovery state even if its native parent exits.
if service is not None and service.poll() is None:
    service.terminate()
    service.wait(timeout=10)
