#!/usr/bin/env python3
"""Devnet RPC adapter for relayer_devnet.rs (setup and checkpoints of the hosted demo; not a gate).
The endpoint is read from the file named by ASPIS_DEVNET_RPC_FILE (it may carry a provider key) and is never written
to any record, log or error. Private keys stay in private/ (0600); signed bytes are retained in public/ before send.
Same line protocol as relayer_local_rpc.py, restricted to the operations setup and checkpoints use."""
import base64, hashlib, json, os, pathlib, sys, time, urllib.parse, urllib.request
from solders.keypair import Keypair
from solders.pubkey import Pubkey
from solders.hash import Hash
from solders.instruction import Instruction, AccountMeta
from solders.transaction import Transaction, VersionedTransaction

url = pathlib.Path(os.environ['ASPIS_DEVNET_RPC_FILE']).read_text().strip()
assert urllib.parse.urlsplit(url).scheme == 'https'
# Optional loopback keep-alive forwarder to that same endpoint (rpc_forwarder.py): identical bodies and results, without
# a new TLS handshake per call. Only a 127.0.0.1 address is accepted.
forward = os.environ.get('ASPIS_DEVNET_RPC_FORWARD')
if forward:
    assert forward.startswith('127.0.0.1:') and forward.split(':')[1].isdigit()
    url = 'http://' + forward + '/'
GENESIS_DEVNET = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG'
opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
private, records = map(pathlib.Path, sys.argv[1:3])
private.mkdir(mode=0o700, parents=True, exist_ok=True)
assert private.stat().st_mode & 0o077 == 0
records.mkdir(parents=True, exist_ok=True)

def durable(path, data, secret=False):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600 if secret else 0o644)
    with os.fdopen(fd, 'wb') as f:
        f.write(data); f.flush(); os.fsync(f.fileno())
    fd = os.open(path.parent, os.O_RDONLY); os.fsync(fd); os.close(fd)

def rpc(method, params):
    request = urllib.request.Request(url, json.dumps(dict(jsonrpc='2.0', id=1, method=method, params=params)).encode(), {'Content-Type': 'application/json'})
    for attempt in range(5):
        try:
            with opener.open(request, timeout=30) as r: out = json.load(r)
            break
        except Exception:
            if attempt == 4: raise RuntimeError('RPC transport failed')
            time.sleep(2)
    if 'error' in out: raise RuntimeError('RPC rejected request')
    return out['result']

# Devnet only: refuse any other cluster before anything is signed.
assert rpc('getGenesisHash', []) == GENESIS_DEVNET, 'not devnet'

def key(name):
    path = private / (name + '.key')
    if not path.exists(): durable(path, os.urandom(32), True)
    assert path.stat().st_mode & 0o077 == 0
    return Keypair.from_seed(path.read_bytes())

def ix(v):
    return Instruction(Pubkey.from_string(v['program']), bytes.fromhex(v['data']),
        [AccountMeta(Pubkey.from_string(a[0]), a[1], a[2]) for a in v['accounts']])

def send_one(wire, label):
    data = bytes.fromhex(wire)
    signature = str(VersionedTransaction.from_bytes(data).signatures[0])
    path = records / (signature + '.json')
    durable(path, json.dumps(dict(label=label, signature=signature, bytes_sha256=hashlib.sha256(data).hexdigest(), wire_hex=wire)).encode())
    b64 = base64.b64encode(data).decode()
    simulation = rpc('simulateTransaction', [b64, dict(encoding='base64', sigVerify=True, commitment='confirmed')])
    if simulation['value']['err'] is not None:
        raise RuntimeError('simulation rejected: ' + json.dumps(simulation['value']))
    assert rpc('sendTransaction', [b64, dict(encoding='base64', skipPreflight=True, maxRetries=10)]) == signature
    deadline = time.monotonic() + 150
    while time.monotonic() < deadline:
        s = rpc('getSignatureStatuses', [[signature], dict(searchTransactionHistory=True)])['value'][0]
        if s and s['confirmationStatus'] == 'finalized': break
        time.sleep(0.25)
    else: raise RuntimeError('unknown transaction outcome; retain keys')
    metadata = rpc('getTransaction', [signature, dict(encoding='json', commitment='finalized', maxSupportedTransactionVersion=1)])
    durable(path.with_suffix('.finalized.json'), json.dumps(dict(transaction=metadata)).encode())
    return 'Success' if s['err'] is None else 'Rejected'

def named(v):
    keys = [key(n) for n in v['keys']]
    # Resume an exact already-finalized setup step by label (a rerun after an interruption repeats nothing).
    for path in records.glob('*.finalized.json'):
        raw = path.with_name(path.name.replace('.finalized.json', '.json'))
        if not raw.exists(): continue
        previous = json.loads(raw.read_text())
        if previous.get('label') != v.get('label'): continue
        if json.loads(path.read_text())['transaction']['meta']['err'] is None: return 'Success'
    block = rpc('getLatestBlockhash', [dict(commitment='finalized')])['value']['blockhash']
    t = Transaction.new_signed_with_payer([ix(i) for i in v['instructions']], keys[0].pubkey(), keys, Hash.from_string(block))
    return send_one(bytes(t).hex(), v.get('label', 'setup'))

def dispatch(v):
    op = v['op']
    if op == 'rpc':
        assert v['method'] in ('getAccountInfo', 'getMinimumBalanceForRentExemption', 'getLatestBlockhash', 'getBalance', 'getSlot', 'getFeeForMessage', 'getSignatureStatuses', 'getTransaction')
        return rpc(v['method'], v['params'])
    if op == 'keys': return {n: str(key(n).pubkey()) for n in ['payer', 'governance', 'user', 'payout', 'funding']}
    if op == 'named': return named(v)
    if op == 'wait':
        end = time.monotonic() + 600
        while rpc('getSlot', [dict(commitment='finalized')]) < v['slot']:
            if time.monotonic() > end: raise RuntimeError('slot wait timeout')
            time.sleep(2)
        return True
    raise RuntimeError('operation not offered by the devnet adapter')

for line in sys.stdin:
    try:
        print(json.dumps(dict(ok=dispatch(json.loads(line)))), flush=True)
    except Exception as e:
        # Network errors may carry the endpoint URL: never serialize them. Simulation text holds only public bytes.
        message = str(e)
        if not message.startswith('simulation rejected:'): message = type(e).__name__ + ': devnet transport failed; retain keys: ' + (str(e) if isinstance(e, AssertionError) else '')
        print(json.dumps(dict(error=message)), flush=True)
