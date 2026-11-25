#!/usr/bin/env python3
"""Status: target not yet established. Restore retained local ledger for missing read-only inventory."""
import importlib.util,json,os,pathlib,subprocess,sys,time
from solders.keypair import Keypair
W=pathlib.Path.home()/'project-offloads/future-version-20261111';ROOT=W/'devnet-a2';RUN=ROOT/'local-03'
os.environ['ASPIS_RPC_URL']='http'+':'+'/'*2+'127.0.0.1:'+str(19899)
os.environ['RAYON_NUM_THREADS']='2';os.environ['SOLANA_RAYON_THREADS']='2'
payer_path=RUN/'loader-keys/payer.json';payer=Keypair.from_bytes(bytes(json.loads(payer_path.read_text())))
helper=ROOT/'src/crates/aspis-wallet/examples/devnet_a2_rpc.py'
sys.argv=[str(helper),str(RUN/'loader-keys'),str(RUN/'audit-public'),str(payer_path),'run']
spec=importlib.util.spec_from_file_location('adapter',helper);a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
validator=subprocess.Popen([str(pathlib.Path.home()/'.local/share/solana/install/active_release/bin/solana-test-validator'),'--log','--ledger',str(RUN/'ledger'),'--bind-address','127.0.0.1','--rpc-port','19899','--faucet-port','19901','--gossip-port','19902','--dynamic-port-range','19910-19950','--ticks-per-slot','8','--limit-ledger-size','50000','--mint',str(payer.pubkey())],env=dict(os.environ,RUST_LOG='off'),stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
try:
    rows=json.loads((RUN/'new-pool/public/transactions.json').read_text())
    target=max(row['slot'] for row in rows)
    deadline=time.monotonic()+90
    while True:
        try:
            if a.rpc('getSlot',[dict(commitment='finalized')])>=target:break
        except Exception:pass
        if time.monotonic()>deadline:raise RuntimeError('finalized ledger not restored')
        time.sleep(1)
    # The sidecar missed the short interval between result creation and shutdown.
    # No transaction is rerun: only finalized accounts and ELF bytes are read.
    exec(compile((ROOT/'audit.py').read_text(),str(ROOT/'audit.py'),'exec'),{'__name__':'__main__'})
except Exception:
    print('Read-only inventory failed; details redacted; retain keys',file=sys.stderr)
    raise SystemExit(1)
finally:
    validator.terminate()
    try:validator.wait(timeout=30)
    except subprocess.TimeoutExpired:validator.kill();validator.wait()
