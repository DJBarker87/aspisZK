#!/usr/bin/env python3
"""Devnet demo front server (hosted at /demo, relayer at /relay). Not a gate; tool code, nothing proved.

Serves the page under /demo/, its runtime config, a method-allowlisted devnet RPC proxy (/demo/rpc: the provider key stays
server-side), flow configuration with a checkpoint that covers every finalized leaf (published in the background after
each deposit or payment, reused when nothing changed), and receipt retention; proxies /relay/* to the
relayer service on loopback. Every spending route has per-IP and global hourly limits here; the relayer adds its own
global limits and an hourly SOL spend cap. No request bodies, peer addresses or the RPC URL are logged.
Usage: demo_server.py CONFIG.json   (see devnet/README in DEVNET.md for the fields)
"""
import gzip, base64, hashlib, hmac, http.client, http.server, json, os, pathlib, struct, subprocess, sys, threading, time, urllib.parse, urllib.request
from collections import defaultdict, deque
from solders.pubkey import Pubkey

C = json.loads(pathlib.Path(sys.argv[1]).read_text())
WEB = pathlib.Path(C['web']).resolve()
RUN = pathlib.Path(C['run'])
RPC = pathlib.Path(C['rpc_url_file']).read_text().strip()
DEMO = json.loads((RUN / 'public/demo.json').read_text())
RECEIPTS = pathlib.Path(C['receipts']); RECEIPTS.mkdir(mode=0o700, parents=True, exist_ok=True)
RELAYER = C['relayer']            # "127.0.0.1:24881"
HOSTS = set(C['public_hosts'])    # host names allowed to appear in the published RPC endpoint
POOL, MASTER = DEMO['pool'], DEMO['pool_account']
opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))

# ---- limits: (route) -> (per IP per hour, global per hour) ----
LIMITS = {k: tuple(v) for k, v in C['limits'].items()}
hits = defaultdict(deque); lock = threading.Lock()
def allow(route, ip):
    per_ip, total = LIMITS[route]
    now = time.monotonic()
    with lock:
        for key, cap in (((route, ip), per_ip), ((route, '*'), total)):
            q = hits[key]
            while q and now - q[0] > 3600: q.popleft()
            if len(q) >= cap: return False
        hits[(route, ip)].append(now); hits[(route, '*')].append(now)
        return True

RPC_METHODS = {'getAccountInfo', 'getBalance', 'getLatestBlockhash', 'getSlot', 'getSignatureStatuses', 'getTransaction',
               'getFeeForMessage', 'getMinimumBalanceForRentExemption', 'getProgramAccounts', 'getSignaturesForAddress',
               'sendTransaction', 'simulateTransaction', 'getGenesisHash', 'getHealth'}
# The server's own reads go through the loopback keep-alive forwarder when one is configured (`rpc_forward`, the
# relayer's `aspis-devnet-rpc` service): same bodies and results, without a new TLS handshake per call.
FORWARD = C.get('rpc_forward')    # "127.0.0.1:8791" or absent
def rpc(method, params):
    body = json.dumps(dict(jsonrpc='2.0', id=1, method=method, params=params)).encode()
    if FORWARD:
        c = http.client.HTTPConnection(*FORWARD.split(':'), timeout=60)
        try:
            c.request('POST', '/', body, {'Content-Type': 'application/json', 'Content-Length': str(len(body))})
            r = c.getresponse()
            if r.status != 200: raise RuntimeError('rpc forward')
            v = json.loads(r.read())
        finally: c.close()
    else:
        with opener.open(urllib.request.Request(RPC, body, {'Content-Type': 'application/json'}), timeout=60) as r: v = json.load(r)
    if 'error' in v: raise RuntimeError('rpc error')
    return v['result']

tx_cache = {}; events_lock = threading.Lock()
def un58(s):
    a = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'; n = 0
    for c in s: n = n * 58 + a.index(c)
    return b'\0' * (len(s) - len(s.lstrip('1'))) + (n.to_bytes((n.bit_length() + 7) // 8, 'big') if n else b'')
def pool_events():
    """Pool deposit and terminal instruction data in chain order, and the master account's creation signature."""
    with events_lock:
        rows, before = [], None
        while True:
            opts = dict(limit=1000, commitment='finalized')
            if before: opts['before'] = before
            page = rpc('getSignaturesForAddress', [MASTER, opts]); rows += page
            if len(page) < 1000: break
            before = page[-1]['signature']
        events, created = [], None
        for row in reversed(rows):
            if row['err'] is not None: continue
            created = created or row['signature']
            sig = row['signature']
            if sig not in tx_cache:
                t = rpc('getTransaction', [sig, dict(encoding='json', commitment='finalized', maxSupportedTransactionVersion=1)])
                m = t['transaction']['message']; keys = m['accountKeys']; found = []
                for i in m['instructions']:
                    if keys[i['programIdIndex']] != POOL: continue
                    d = un58(i['data'])
                    if d[:4] in (b'AS8D', b'ASQ8'): found.append(d.hex())
                tx_cache[sig] = found
            events += tx_cache[sig]
        return events, created

# ---- pool index ----
# One public list of every finalized Pool-program transaction (the same getTransaction JSON a browser would fetch itself),
# kept current in the background. It is handed back identically to every visitor; the only parameter is `after`, a public
# transaction signature the visitor already holds. Nothing about keys, owners or addresses ever reaches this server, and
# all decryption stays in the browser.
idx_lock = threading.RLock(); idx_sigs = []; idx_json = {}; idx_creation = {}; idx_state = {'at': 0.0}
TXOPTS = dict(encoding='json', commitment='finalized', maxSupportedTransactionVersion=1)
def index_update():
    from concurrent.futures import ThreadPoolExecutor
    with idx_lock:
        # Only this Pool's lifetime: from its creation slot (the program also served older deployments).
        lower = json.loads(index_creation(created_sig()))['slot']
        until, before, rows = (idx_sigs[0] if idx_sigs else None), None, []
        while True:
            opts = dict(limit=1000, commitment='finalized')
            if until: opts['until'] = until
            if before: opts['before'] = before
            page = rpc('getSignaturesForAddress', [POOL, opts]); rows += [r for r in page if r['slot'] >= lower]
            if len(page) < 1000 or any(r['slot'] < lower for r in page): break
            before = page[-1]['signature']
        new = [r['signature'] for r in rows if r['signature'] not in idx_json]
        if new:
            with ThreadPoolExecutor(8) as ex: got = list(ex.map(lambda s: rpc('getTransaction', [s, TXOPTS]), new))
            if any(t is None for t in got): raise RuntimeError('index: transaction unavailable')
            for s, t in zip(new, got): idx_json[s] = json.dumps(t, separators=(',', ':'))
        idx_sigs[:0] = new
        idx_state['at'] = time.monotonic()
def index_creation(sig):
    with idx_lock:
        if sig not in idx_creation: idx_creation[sig] = json.dumps(rpc('getTransaction', [sig, TXOPTS]), separators=(',', ':'))
        return idx_creation[sig]
def index_body(after, created):
    if not idx_state['at']: index_update()
    with idx_lock:
        sigs = list(idx_sigs); n = sigs.index(after) if after in sigs else len(sigs)
        txs = ','.join(idx_json[s] for s in reversed(sigs[:n]))
    return ('{"count":%d,"found":%s,"newest":%s,"creation":{"signature":%s,"tx":%s},"txs":[%s]}' % (len(sigs), 'true' if (not after or after in sigs) else 'false', json.dumps(sigs[0] if sigs else None), json.dumps(created), index_creation(created), txs)).encode()
def indexer():
    while True:
        try: index_update()
        except Exception as e: print('index update failed', type(e).__name__, flush=True)
        time.sleep(4)
threading.Thread(target=indexer, daemon=True).start()
CREATED = []
def created_sig():
    if not CREATED: CREATED.append(pool_events()[1])
    return CREATED[0]

# ---- checkpoints ----
# A payment proves against a checkpoint (the Pool's snapshot of the eight lane roots). The page reads the checkpoint and
# the pool's events at `finalized` and refuses unless the events' roots equal the checkpoint's root, so the server must
# hand it a finalized checkpoint that covers exactly the finalized events. Any checkpoint does: the Pool keeps every
# checkpoint and imposes no age limit on the anchor. So a new one is needed only when a lane has grown since the last
# one, and it is published in the background as soon as that happens (after a deposit or payment), not when the next
# payment is clicked. The Pool itself refuses a checkpoint when no lane has grown (DuplicateCheckpoint).
cp_lock = threading.Lock()
LANES = DEMO['lanes']; MASTER_BYTES = bytes(Pubkey.from_string(MASTER))
def lanes_state():
    """(next checkpoint sequence, has a checkpoint, lane sequences recorded by the last checkpoint, current lane
    sequences), all from one finalized getMultipleAccounts (one slot). Offsets are the Pool's account layout
    (aspis-statement pair_forest_accounts.rs: master next sequence @40, has-checkpoint @49, last lane sequences @320;
    lane id @5, master @40, tree @80 with next_leaf_index @88)."""
    v = rpc('getMultipleAccounts', [[MASTER] + LANES, dict(encoding='base64', commitment='finalized')])['value']
    if len(v) != 9 or any(a is None or a['owner'] != POOL for a in v): raise RuntimeError('pool accounts')
    m = base64.b64decode(v[0]['data'][0])
    if len(m) != 384 or m[:4] != b'ASM8' or m[49] not in (0, 1): raise RuntimeError('master layout')
    seqs = []
    for i, a in enumerate(v[1:]):
        b = base64.b64decode(a['data'][0])
        if b[:4] != b'ASL8' or b[5] != i or b[40:72] != MASTER_BYTES or b[80:84] != b'ASPT': raise RuntimeError('lane layout')
        seqs.append(struct.unpack_from('<Q', b, 88)[0])
    return struct.unpack_from('<Q', m, 40)[0], m[49] == 1, list(struct.unpack_from('<8Q', m, 320)), seqs

def publish_checkpoint():
    rpc_arg = f'http://{FORWARD}' if FORWARD else RPC
    cmd = [C['setup_binary'], 'checkpoint', '--rpc', rpc_arg, '--key-dir', str(RUN / 'private'),
           '--pool', POOL, '--registry', DEMO['registry'], '--verifier', DEMO['verifier'],
           '--expected-genesis', DEMO['genesis_hash']]
    out = subprocess.run(cmd, check=True, capture_output=True, text=True, timeout=300).stdout.split()
    return int(out[0])

def ensure_checkpoint():
    """(sequence, number of lane leaves it covers, published now?) of a finalized checkpoint that covers every
    finalized lane leaf: the last checkpoint when no lane has grown since it, otherwise a new one (published and
    awaited to finalized by `relayer_devnet checkpoint`, as before)."""
    with cp_lock:
        nxt, has, last, seqs = lanes_state()
        if has and seqs == last: return nxt - 1, sum(last), False
        seq = publish_checkpoint()
        for _ in range(20):   # the finalized read may come from a node a moment behind
            nxt, has, last, _ = lanes_state()
            if nxt == seq + 1 and has: return seq, sum(last), True
            time.sleep(0.25)
        raise RuntimeError('checkpoint not visible')

def payment_anchor():
    """Checkpoint and events for a payment step: the events must be exactly the leaves the checkpoint covers (each
    successful deposit or payment appends one leaf), otherwise a leaf landed between the two reads; then re-check."""
    for _ in range(4):
        seq, covered, _ = ensure_checkpoint(); ev, _ = pool_events()
        if len(ev) == covered: return seq, ev
        time.sleep(0.5)
    raise RuntimeError('anchor not stable')

# Background publisher: woken by relay/send activity, it checks every few seconds for a lane that has grown and
# publishes the checkpoint then, until the activity has been quiet for three minutes.
activity = threading.Event(); last_activity = [0.0]
def poke():
    last_activity[0] = time.monotonic(); activity.set()
def publisher():
    while True:
        activity.wait(); activity.clear()
        while time.monotonic() - last_activity[0] < 180:
            try:
                seq, _, published = ensure_checkpoint()
                if published: print('checkpoint', seq, 'published in the background', flush=True)
            except Exception as e:
                print('background checkpoint failed', type(e).__name__, flush=True)
            time.sleep(2)
threading.Thread(target=publisher, daemon=True).start(); poke()

def ip_of(h):
    # cloudflared is the only non-loopback route to this listener; it sets CF-Connecting-IP.
    return h.headers.get('CF-Connecting-IP') or h.client_address[0]

TYPES = {'.js': 'text/javascript', '.wasm': 'application/wasm', '.html': 'text/html; charset=utf-8', '.css': 'text/css',
         '.json': 'application/json', '.svg': 'image/svg+xml', '.png': 'image/png'}

class H(http.server.BaseHTTPRequestHandler):
    protocol_version = 'HTTP/1.1'
    def log_message(self, *a): pass
    def send(self, code, body, ctype='application/json', extra=()):
        self.send_response(code); self.send_header('Content-Type', ctype); self.send_header('Content-Length', str(len(body)))
        self.send_header('Cache-Control', 'no-store'); self.send_header('X-Content-Type-Options', 'nosniff')
        self.send_header('Referrer-Policy', 'no-referrer'); self.send_header('X-Frame-Options', 'DENY')
        for k, v in extra: self.send_header(k, v)
        self.end_headers(); self.wfile.write(body)
    def j(self, v, code=200): self.send(code, json.dumps(v).encode())
    def body(self, cap):
        n = int(self.headers.get('Content-Length', '0'))
        if n > cap or self.headers.get('Transfer-Encoding'): raise ValueError('body')
        return self.rfile.read(n)
    def relay(self, path, body):
        c = http.client.HTTPConnection(*RELAYER.split(':'), timeout=900)
        c.request(self.command, path, body, {'Content-Length': str(len(body))})
        r = c.getresponse(); b = r.read(); c.close()
        self.send(r.status, b, r.getheader('Content-Type', 'application/octet-stream'))
    def static(self, rel):
        p = (WEB / rel).resolve()
        if WEB not in p.parents and p != WEB or not p.is_file(): return self.send(404, b'not found', 'text/plain')
        self.send(200, p.read_bytes(), TYPES.get(p.suffix, 'application/octet-stream'))
    def do_GET(self):
        u = urllib.parse.urlsplit(self.path); q = urllib.parse.parse_qs(u.query); ip = ip_of(self)
        try:
            if u.path == '/demo': return self.send(301, b'', 'text/plain', [('Location', '/demo/')])
            if u.path.startswith('/relay/'):
                if not allow('relay_read', ip): return self.send(429, b'rate limit', 'text/plain')
                poke()
                return self.relay(u.path[len('/relay'):] + (('?' + u.query) if u.query else ''), b'')
            if not u.path.startswith('/demo/'): return self.send(404, b'not found', 'text/plain')
            sub = u.path[len('/demo/'):]
            if sub == 'config.json':
                host = (self.headers.get('Host') or '').split(':')[0]
                endpoint = f'http://{self.headers["Host"]}/demo/rpc' if host == '127.0.0.1' else (f'https://{host}/demo/rpc' if host in HOSTS else None)
                if not endpoint: return self.send(400, b'host', 'text/plain')
                created = created_sig()
                d = dict(pool=POOL, mint=DEMO['mint'], token_program=DEMO['token_program'], vault=DEMO['vault'],
                         registry_program=DEMO['registry'], verifier=DEMO['verifier'], upload=DEMO['upload'],
                         pool_account=MASTER, pool_creation_signature=created)
                return self.j(dict(endpoint=endpoint, provider='test', relayer='/relay', cluster=C.get('cluster', 'devnet'),
                                   display=dict(symbol='SOL', per=1000, unit=1000000, decimals=3), deployment=d))
            if sub == 'test-provider.json':
                key_file = RUN / 'private/test-provider.enabled'
                given = (q.get('key') or [''])[0].encode()
                if not key_file.exists() or not hmac.compare_digest(given, key_file.read_bytes().strip()): return self.send(404, b'not found', 'text/plain')
                return self.j(dict(seed=(RUN / 'private/user.key').read_bytes().hex()))
            if sub == 'pool-index':
                if not allow('rpc', ip): return self.send(429, b'rate limit', 'text/plain')
                body = index_body((q.get('after') or [''])[0], created_sig()); extra = ()
                if 'gzip' in (self.headers.get('Accept-Encoding') or ''): body = gzip.compress(body, 3); extra = (('Content-Encoding', 'gzip'),)
                return self.send(200, body, 'application/json', extra)
            if sub == 'flow-config':
                wallet = Pubkey.from_string((q.get('wallet') or [''])[0])
                step = (q.get('step') or [''])[0]; v = dict(source=str(wallet))
                if step in ('payment', 'withdrawal'):
                    if not allow('checkpoint', ip): return self.send(429, b'rate limit', 'text/plain')
                    poke(); v['checkpoint'], ev = payment_anchor(); v['events'] = ev; v['anchor_events'] = ev
                return self.j(v)
            if sub == '' : sub = 'index.html'
            return self.static(sub)
        except Exception as e:
            print('GET failed', type(e).__name__, flush=True); self.send(500, b'error', 'text/plain')
    def do_POST(self):
        u = urllib.parse.urlsplit(self.path); ip = ip_of(self)
        try:
            if u.path.startswith('/relay/'):
                path = u.path[len('/relay'):]
                route = {'/submit': 'submit', '/submit/async': 'submit'}.get(path)
                if not route: return self.send(404, b'not found', 'text/plain')
                # 58259 = 388 + 56,503 + 1,232 + 136 (private transfer): must equal aspis_wallet::relayer::MAX_REQUEST_BYTES
                body = self.body(58259)
                if not allow(route, ip): return self.send(429, b'rate limit', 'text/plain')
                poke(); return self.relay(path, body)
            if u.path == '/demo/rpc':
                body = self.body(65536); v = json.loads(body)
                if not isinstance(v, dict) or v.get('method') not in RPC_METHODS: return self.j(dict(jsonrpc='2.0', id=None, error=dict(code=-32601, message='method not offered')), 400)
                if v['method'] == 'getProgramAccounts' and (v.get('params') or [None])[0] != POOL: return self.j(dict(jsonrpc='2.0', id=v.get('id'), error=dict(code=-32602, message='program not offered')), 400)
                if not allow('send' if v['method'] in ('sendTransaction', 'simulateTransaction') else 'rpc', ip): return self.send(429, b'rate limit', 'text/plain')
                if v['method'] == 'sendTransaction': poke()
                req = urllib.request.Request(RPC, json.dumps(dict(jsonrpc='2.0', id=v.get('id', 1), method=v['method'], params=v.get('params', []))).encode(), {'Content-Type': 'application/json'})
                with opener.open(req, timeout=60) as r: out = r.read()
                return self.send(200, out)
            if u.path in ('/demo/flow-receipt', '/demo/receipt', '/demo/guard-journal'):
                body = self.body(262144)
                if not allow('receipt', ip): return self.send(429, b'rate limit', 'text/plain')
                if len(list(RECEIPTS.iterdir())) < 5000:
                    name = f'{time.time_ns()}-{u.path.rsplit("/", 1)[1]}-{hashlib.sha256(body).hexdigest()[:12]}.json'
                    fd = os.open(RECEIPTS / name, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
                    with os.fdopen(fd, 'wb') as f: f.write(body)
                return self.j(dict(retained=True))
            self.send(404, b'not found', 'text/plain')
        except Exception as e:
            print('POST failed', type(e).__name__, flush=True)
            try: self.send(500, b'error', 'text/plain')
            except Exception: pass

srv = http.server.ThreadingHTTPServer(('127.0.0.1', int(C['port'])), H)
print('demo server ready', flush=True)
srv.serve_forever()
