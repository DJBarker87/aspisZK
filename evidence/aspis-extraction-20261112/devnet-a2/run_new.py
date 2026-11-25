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
ROOT=W/'devnet-a2'; RUN=ROOT/'local-03'; assert RUN.is_dir()
PRIVATE=RUN/'loader-keys';assert PRIVATE.is_dir()
SRC=ROOT/'src/crates/aspis-wallet/examples'
BIN=ROOT/'target/release/examples/devnet_a2'
HELPER=SRC/'devnet_a2_rpc.py'
# The only endpoint used by this rehearsal is constructed in process memory.
os.environ['ASPIS_RPC_URL']='http'+':'+'/'*2+'127.0.0.1:'+str(19899)
os.environ['RAYON_NUM_THREADS']='2';os.environ['SOLANA_RAYON_THREADS']='2'
PAYER_PATH=PRIVATE/'payer.json'
PAYER=Keypair.from_bytes(bytes(json.loads(PAYER_PATH.read_text())))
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
GEN=RUN/'genesis'
env=dict(os.environ,RUST_LOG='off')
validator=subprocess.Popen([str(pathlib.Path.home()/'.local/share/solana/install/active_release/bin/solana-test-validator'),'--log','--ledger',str(RUN/'ledger'),'--bind-address','127.0.0.1','--rpc-port','19899','--faucet-port','19901','--gossip-port','19902','--dynamic-port-range','19910-19950','--ticks-per-slot','8','--limit-ledger-size','50000','--mint',str(PAYER.pubkey()),'--account-dir',str(GEN)],env=env,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
try:
    for _ in range(90):
        try:
            if a.rpc('getHealth',[])=='ok':break
        except Exception:pass
        time.sleep(1)
    else:raise RuntimeError('local validator unavailable')
    save(RUN/'new-run06-initial-programs.json',dict(status='Status: target not yet established',pool_sha256=hashlib.sha256(OLD_POOL).hexdigest(),pool_capacity=340320,verifier_sha256=hashlib.sha256(OLD_V).hexdigest(),payer=str(PAYER.pubkey())))
    before=json.loads((RUN/'old-pool/public/old-spend-before.json').read_text())
    assert before['simulation']['value']['err'] is None
    def run(mode,directory,log):
        with open(log,'x') as out:return subprocess.run([str(BIN),mode,str(PAYER_PATH),str(directory)],stdout=out,stderr=subprocess.STDOUT).returncode
    verifier_key=Keypair.from_bytes(bytes(json.loads((RUN/'new-pool/private/verifier.json').read_text())))
    verifier=verifier_key.pubkey()
    target=max(row.get('slot') or 0 for row in json.loads((RUN/'loader-public/transactions.json').read_text()))
    startup=[];deadline=time.monotonic()+90
    while True:
        slot=a.rpc('getSlot',[dict(commitment='finalized')])
        account=a.rpc('getAccountInfo',[str(verifier),dict(encoding='base64',commitment='finalized')])
        startup.append(dict(slot=slot,verifier_present=account['value'] is not None))
        if slot>=target and account['value'] is not None:break
        if time.monotonic()>deadline:
            save(RUN/'startup-diagnostic.json',dict(status='Status: target not yet established',target_slot=target,observations=startup))
            raise RuntimeError('restart did not restore finalized verifier account')
        time.sleep(1)
    save(RUN/'startup-diagnostic.json',dict(status='Status: target not yet established',target_slot=target,observations=startup))
    hashes=[a.program_hash(a.POOL,'9bfa408ab9f819cd75ce765921fda4adc25015d7850588665235207c8728c873'),a.program_hash(str(verifier),'ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9',True)]
    save(RUN/'post-upgrade-readback.json',dict(status='Status: target not yet established',programs=hashes))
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
    save(RUN/'old-spend-after-restart.json',dict(status='Status: target not yet established',simulation=after,signed_bytes_sha256=hashlib.sha256(bytes(fresh)).hexdigest(),sent=False))
    old_rejected=after['value']['err'] is not None
    print('Old spend rejection after validator restart:',old_rejected,flush=True)
    assert run('--run',RUN/'new-pool',RUN/'new-run.log')==0
    save(RUN/'rehearsal.json',dict(status='Status: target not yet established',result='new pool completed; old-spend rejection established' if old_rejected else 'new pool completed; old-spend rejection NOT established',old_spend_before=before['simulation']['value']['err'],old_spend_after=after['value']['err'],payer=str(PAYER.pubkey()),retained_keys=str(PRIVATE)))
finally:
    validator.terminate()
    try:validator.wait(timeout=30)
    except subprocess.TimeoutExpired:validator.kill();validator.wait()
