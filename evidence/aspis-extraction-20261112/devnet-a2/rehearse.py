#!/usr/bin/env python3
"""Status: target not yet established. Local validator only; retained local keys.
Expected work: loader writes, validator execution and two real proofs.
Never opens Solana CLI configuration or an environment file.
"""
import base64, hashlib, importlib.util, json, os, pathlib, struct, subprocess, sys, time
from solders.keypair import Keypair
from solders.pubkey import Pubkey
from solders.hash import Hash
from solders.instruction import Instruction, AccountMeta
from solders.transaction import Transaction, VersionedTransaction
from solders.system_program import create_account, CreateAccountParams
W=pathlib.Path.home()/'project-offloads/future-version-20261111'
ROOT=W/'devnet-a2'; RUN=ROOT/'local-03'; RUN.mkdir(mode=0o700)
PRIVATE=RUN/'loader-keys';PRIVATE.mkdir(mode=0o700)
SRC=ROOT/'src/crates/aspis-wallet/examples'
BIN=ROOT/'target/release/examples/devnet_a2'
HELPER=SRC/'devnet_a2_rpc.py'
# The only endpoint used by this rehearsal is constructed in process memory.
os.environ['ASPIS_RPC_URL']='http'+':'+'/'*2+'127.0.0.1:'+str(19899)
os.environ['RAYON_NUM_THREADS']='2';os.environ['SOLANA_RAYON_THREADS']='2'
PAYER=Keypair();PAYER_PATH=PRIVATE/'payer.json'
PAYER_PATH.write_text(json.dumps(list(bytes(PAYER))));PAYER_PATH.chmod(0o600)
sys.argv=[str(HELPER),str(PRIVATE),str(RUN/'loader-public'),str(PAYER_PATH),'run']
spec=importlib.util.spec_from_file_location('adapter',HELPER);a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
LOADER=Pubkey.from_string('BPFLoaderUpgradeab1e11111111111111111111111')
POOL=Pubkey.from_string(a.POOL);OLD_VERIFIER=Pubkey.from_string('8EEVxFAXz9BSg5LKaBxRfTbSK5xZyFrshLfKQRASvvNC')
SYSTEM=Pubkey.default();RENT=Pubkey.from_string('SysvarRent111111111111111111111111111111111')
CLOCK=Pubkey.from_string('SysvarC1ock11111111111111111111111111111111')
def save(path,value):a.durable(path,json.dumps(value,indent=2).encode())
def meta(k,w=False,s=False):return AccountMeta(k,s,w)
def loader(tag,accounts,tail=b''):return Instruction(LOADER,struct.pack('<I',tag)+tail,accounts)
def pd(k):return Pubkey.find_program_address([bytes(k)],LOADER)[0]
def signed(ixs,keys):
    block=a.rpc('getLatestBlockhash',[dict(commitment='confirmed')])['value']['blockhash']
    return bytes(Transaction.new_signed_with_payer(ixs,PAYER.pubkey(),keys,Hash.from_string(block))).hex()
def send(label,ixs,keys=None):return a.send_many([signed(ixs,keys or [PAYER])],label)
def rent(size):return a.rpc('getMinimumBalanceForRentExemption',[size])
def create(k,size):return create_account(CreateAccountParams(from_pubkey=PAYER.pubkey(),to_pubkey=k.pubkey(),lamports=rent(size),space=size,owner=LOADER))
def elf(path,expected):
    raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==expected;return raw
OLD_POOL=elf(W/'x7/runs/frz-3d700effcabe/sbf/pool/artifacts/aspis_pool.so','0553a8bd5ef5c5ff93023b1923f96f9651a23f5aa4e50855baebe29109799cec')
OLD_V=elf(W/'out/frz-b-dev/artifacts/aspis_r1_cost_probe_program.so','6f53dc5a923ad2beecc9ee11f59ce2f1c16ac388a82a5cfcd7855f31994d5890')
NEW_POOL=elf(W/'out/LEAD-pin-25693841f3e-pool-1/artifacts/aspis_pool.so','9bfa408ab9f819cd75ce765921fda4adc25015d7850588665235207c8728c873')
NEW_V=elf(W/'wallet-4/artifacts/verifier.so','ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9')
GEN=RUN/'genesis';GEN.mkdir()
def genesis(address,raw,authority=None,capacity=None):
    dataaddr=pd(address)
    program=struct.pack('<I',2)+bytes(dataaddr)
    data=struct.pack('<IQB',3,0,authority is not None)+(bytes(authority) if authority is not None else bytes(32))+raw
    if capacity is not None:data+=bytes(capacity-len(raw))
    for key,content,executable in [(address,program,True),(dataaddr,data,False)]:
        save(GEN/(str(key)+'.json'),dict(pubkey=str(key),account=dict(lamports=(len(content)+128)*6960,data=[base64.b64encode(content).decode(),'base64'],owner=str(LOADER),executable=executable,rentEpoch=0,space=len(content))))
genesis(POOL,OLD_POOL,PAYER.pubkey(),340320);genesis(OLD_VERIFIER,OLD_V)
for name,address,expected in [('registry.so',a.REGISTRY,'7ad46f0d4b102a7c9699149d23bf6e065b6151feeaca95977d0a3146167d01ab'),('upload.so',a.UPLOAD,'9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874'),('noop/spl_noop.so','noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV','79ece80b350da5e04b53288585a3b5ba662019227d52f443c716c4c0b94387c9')]:
    genesis(Pubkey.from_string(address),elf(W/'wallet-4/artifacts'/name,expected))
env=dict(os.environ,RUST_LOG='off')
validator=subprocess.Popen([str(pathlib.Path.home()/'.local/share/solana/install/active_release/bin/solana-test-validator'),'--log','--ledger',str(RUN/'ledger'),'--bind-address','127.0.0.1','--rpc-port','19899','--faucet-port','19901','--gossip-port','19902','--dynamic-port-range','19910-19950','--ticks-per-slot','8','--limit-ledger-size','50000','--mint',str(PAYER.pubkey()),'--account-dir',str(GEN)],env=env,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
try:
    for _ in range(90):
        try:
            if a.rpc('getHealth',[])=='ok':break
        except Exception:pass
        time.sleep(1)
    else:raise RuntimeError('local validator unavailable')
    save(RUN/'initial-programs.json',dict(status='Status: target not yet established',pool_sha256=hashlib.sha256(OLD_POOL).hexdigest(),pool_capacity=340320,verifier_sha256=hashlib.sha256(OLD_V).hexdigest(),payer=str(PAYER.pubkey())))
    # All writes are simulated before send. Independent loader writes are pipelined
    # in groups of 16, then every result is finalized before the next group.
    def buffer(raw,name):
        k=Keypair();path=PRIVATE/(name+'.json');path.write_text(json.dumps(list(bytes(k))));path.chmod(0o600)
        send(name+'-create',[create(k,37+len(raw)),loader(0,[meta(k.pubkey(),True),meta(PAYER.pubkey())])],[PAYER,k])
        for start in range(0,len(raw),900*16):
            pending=[]
            for offset in range(start,min(start+900*16,len(raw)),900):
                chunk=raw[offset:offset+900]
                instruction=loader(1,[meta(k.pubkey(),True),meta(PAYER.pubkey(),False,True)],struct.pack('<IQ',offset,len(chunk))+chunk)
                wire=signed([instruction],[PAYER]);data=bytes.fromhex(wire);encoded=base64.b64encode(data).decode();sig=str(VersionedTransaction.from_bytes(data).signatures[0])
                row=dict(status='Status: target not yet established',label=name+'-write-'+str(offset),signature=sig,signed_bytes_sha256=hashlib.sha256(data).hexdigest(),slot=None,compute_units=None)
                sim=a.rpc('simulateTransaction',[encoded,dict(encoding='base64',sigVerify=True,commitment='confirmed')])['value']
                row.update(simulation_error=sim['err'],simulation_compute_units=sim.get('unitsConsumed'));assert sim['err'] is None
                assert a.rpc('sendTransaction',[encoded,dict(encoding='base64',skipPreflight=False,preflightCommitment='confirmed',maxRetries=3)])==sig
                pending.append(row)
            deadline=time.monotonic()+150
            while True:
                states=a.rpc('getSignatureStatuses',[[r['signature'] for r in pending],dict(searchTransactionHistory=True)])['value']
                assert all(not s or s['err'] is None for s in states)
                if all(s and s['confirmationStatus']=='finalized' for s in states):break
                assert time.monotonic()<deadline;time.sleep(.2)
            for row in pending:
                tx=a.rpc('getTransaction',[row['signature'],dict(encoding='json',commitment='finalized',maxSupportedTransactionVersion=0)])
                row.update(slot=tx['slot'],compute_units=tx['meta'].get('computeUnitsConsumed'),fee=tx['meta']['fee'],outcome='finalized')
            path=a.records/'loader-writes.json';rows=json.loads(path.read_text()) if path.exists() else []
            tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(rows+pending,indent=2));os.replace(tmp,path)
            print(name,'written',min(start+900*16,len(raw)),flush=True)
        return k
    # Prepare a pre-upgrade pool with the real old verifier and retain a valid,
    # simulated (unsent) old spend as the migration negative control.
    original=HELPER.read_text()
    old=original.replace("size=346992 if address==POOL else None","size=340320 if address==POOL else None")
    old=old.replace('9bfa408ab9f819cd75ce765921fda4adc25015d7850588665235207c8728c873',hashlib.sha256(OLD_POOL).hexdigest()).replace('ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9',hashlib.sha256(OLD_V).hexdigest())
    marker="if __name__ == '__main__':"
    old=old.replace(marker,'''_key=key
from types import SimpleNamespace
def key(name):
    if name=='verifier':return SimpleNamespace(pubkey=lambda:Pubkey.from_string('8EEVxFAXz9BSg5LKaBxRfTbSK5xZyFrshLfKQRASvvNC'))
    return _key(name)
_send=send_many
def send_many(wires,label,negative=False):
    for wire in wires:
        tx=VersionedTransaction.from_bytes(bytes.fromhex(wire))
        if any(bytes(i.data).startswith(b'ASQ8') for i in tx.message.instructions):
            sim=rpc('simulateTransaction',[base64.b64encode(bytes(tx)).decode(),dict(encoding='base64',sigVerify=True,commitment='confirmed')])
            durable(records/'old-spend-before.json',json.dumps(dict(status='Status: target not yet established',simulation=sim,wire=wire)).encode())
            assert sim['value']['err'] is None
            raise RuntimeError('intentional local pause before old spend; no send')
    return _send(wires,label,negative)
''' +marker)
    def replace_helper(text):
        tmp=HELPER.with_suffix('.new');tmp.write_text(text);os.replace(tmp,HELPER)
    def run(mode,directory,log,old=False):
        with open(log,'x') as out:return subprocess.run([str(BIN)+("_old" if old else ""),mode,str(PAYER_PATH),str(directory)],stdout=out,stderr=subprocess.STDOUT).returncode
    try:
        replace_helper(old)
        assert run('--plan',RUN/'old-pool',RUN/'old-plan.log',True)==0
        old_status=run('--run',RUN/'old-pool',RUN/'old-run.log',True)
        before=json.loads((RUN/'old-pool/public/old-spend-before.json').read_text());assert before['simulation']['value']['err'] is None
        save(RUN/'old-pause.json',dict(status='Status: target not yet established',exit=old_status,reason='intentional pause after successful old spend simulation, before broadcast'))
    finally:replace_helper(original)
    send('pool-extend',[loader(9,[meta(pd(POOL),True),meta(POOL,True),meta(PAYER.pubkey(),True,True),meta(SYSTEM),meta(PAYER.pubkey(),True,True)],struct.pack('<I',len(NEW_POOL)-340320))])
    pool_buffer=buffer(NEW_POOL,'pool-buffer')
    send('pool-upgrade',[loader(3,[meta(pd(POOL),True),meta(POOL,True),meta(pool_buffer.pubkey(),True),meta(PAYER.pubkey(),True),meta(RENT),meta(CLOCK),meta(PAYER.pubkey(),False,True)])])
    assert run('--plan',RUN/'new-pool',RUN/'plan.log')==0
    verifier_key=Keypair.from_bytes(bytes(json.loads((RUN/'new-pool/private/verifier.json').read_text())))
    verifier=verifier_key.pubkey()
    verifier_buffer=buffer(NEW_V,'verifier-buffer')
    send('verifier-deploy',[create(verifier_key,36),loader(2,[meta(PAYER.pubkey(),True,True),meta(pd(verifier),True),meta(verifier,True),meta(verifier_buffer.pubkey(),True),meta(RENT),meta(CLOCK),meta(SYSTEM),meta(PAYER.pubkey(),False,True)],struct.pack('<Q',len(NEW_V)))],[PAYER,verifier_key])
    send('verifier-finalize',[loader(4,[meta(pd(verifier),True),meta(PAYER.pubkey(),False,True)])])
    # Refresh blockhash, re-sign using only keys created in the explicit old-pool directory.
    tx=VersionedTransaction.from_bytes(bytes.fromhex(before['wire']))
    old_private=RUN/'old-pool/private'
    keys=[PAYER]+[Keypair.from_seed(p.read_bytes()) for p in old_private.glob('*.key')]
    required=list(tx.message.account_keys[:tx.message.header.num_required_signatures])
    selected=[next(k for k in keys if k.pubkey()==public) for public in required]
    from solders.message import Message, MessageV0
    block=Hash.from_string(a.rpc('getLatestBlockhash',[dict(commitment='confirmed')])['value']['blockhash'])
    if isinstance(tx.message,MessageV0):
        message=MessageV0(tx.message.header,tx.message.account_keys,block,tx.message.instructions,tx.message.address_table_lookups)
    else:
        message=Message.new_with_compiled_instructions(tx.message.header.num_required_signatures,tx.message.header.num_readonly_signed_accounts,tx.message.header.num_readonly_unsigned_accounts,tx.message.account_keys,block,tx.message.instructions)
    fresh=VersionedTransaction(message,selected)
    after=a.rpc('simulateTransaction',[base64.b64encode(bytes(fresh)).decode(),dict(encoding='base64',sigVerify=True,commitment='confirmed')])
    save(RUN/'old-spend-after.json',dict(status='Status: target not yet established',simulation=after,signed_bytes_sha256=hashlib.sha256(bytes(fresh)).hexdigest(),sent=False))
    assert after['value']['err'] is not None,'old pool spend unexpectedly still accepted'
    assert run('--run',RUN/'new-pool',RUN/'run.log')==0
    save(RUN/'rehearsal.json',dict(status='Status: target not yet established',result='completed',old_spend_before=before['simulation']['value']['err'],old_spend_after=after['value']['err'],payer=str(PAYER.pubkey()),retained_keys=str(PRIVATE)))
finally:
    validator.terminate()
    try:validator.wait(timeout=30)
    except subprocess.TimeoutExpired:validator.kill();validator.wait()
