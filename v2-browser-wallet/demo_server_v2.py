#!/usr/bin/env python3
"""Local front server for the Aspis V2 browser wallet (SOL and SPL pools).

Serves /demo/ static files, /demo/config.json, allowlisted /demo/rpc proxy,
/demo/pool-index, /demo/flow-config (reading ASM8 master + 928-byte ASPF24L1 lanes
and publishing AS2C checkpoints via setup_v2), /demo/flow-receipt, and proxies
/relay/* to relayer_v2 on loopback (body cap 72,000 bytes for 65,372 B V2 proofs).
"""
import base64, gzip, hashlib, hmac, http.client, http.server, json, os, pathlib, ssl, struct, subprocess, sys, threading, time, urllib.parse, urllib.request
from collections import defaultdict, deque
from solders.pubkey import Pubkey

C = json.loads(pathlib.Path(sys.argv[1]).read_text())
WEB = pathlib.Path(C['web']).resolve()
RUN = pathlib.Path(C['run'])
RPC = pathlib.Path(C['rpc_url_file']).read_text().strip()
DEMO = json.loads((RUN / 'public/demo.json').read_text())
RECEIPTS = pathlib.Path(C['receipts']); RECEIPTS.mkdir(mode=0o700, parents=True, exist_ok=True)
RELAYER = C.get('relayer')
HAS_EXPLICIT_RELAYERS = ('relayers' in C) or bool(RELAYER)
RELAYERS_CFG = C.get('relayers')
if RELAYERS_CFG is None:
    RELAYERS_CFG = [RELAYER] if RELAYER else []
LOCAL_RELAYER_TARGETS = []
PUBLIC_RELAYERS = []
for _entry in RELAYERS_CFG:
    if not _entry:
        continue
    if isinstance(_entry, str) and (_entry.startswith('http://') or _entry.startswith('https://') or _entry.startswith('/')):
        PUBLIC_RELAYERS.append(_entry.rstrip('/') or '/')
    else:
        _idx = len(LOCAL_RELAYER_TARGETS)
        LOCAL_RELAYER_TARGETS.append(_entry)
        PUBLIC_RELAYERS.append('/relay' if _idx == 0 and len(RELAYERS_CFG) == 1 else f'/relay/{_idx}')
COSIGNER = C.get('cosigner')
HOSTS = set(C['public_hosts'])
POOL, MASTER = DEMO['pool'], DEMO['pool_account']
MINT = DEMO['mint']
# Test-only: V2_DEMO_RPC_TRACE=<file> appends every /demo/rpc request body to that file (0600) so a test can
# check what the RPC provider receives. Unset in every deployment.
RPC_TRACE = os.environ.get('V2_DEMO_RPC_TRACE')

LIMITS = {k: tuple(v) for k, v in C['limits'].items()}
LIMITS.setdefault('facts', (120, 5000))  # per hour: per client address, all clients; /relay/account-facts only
LIMITS.setdefault('prepare', (600, 10000))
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

RPC_METHODS = {
    'getAccountInfo', 'getMultipleAccounts', 'getBalance', 'getLatestBlockhash', 'getSlot', 'getBlockHeight', 'isBlockhashValid',
    'getSignatureStatuses', 'getTransaction', 'getFeeForMessage', 'getMinimumBalanceForRentExemption',
    'getProgramAccounts', 'getSignaturesForAddress', 'sendTransaction', 'simulateTransaction',
    'getGenesisHash', 'getHealth', 'getTokenAccountBalance',
}

class _RpcPool:
    """Thread-safe HTTP/1.1 keep-alive connection pool for the upstream Solana RPC."""
    def __init__(self, url, max_idle=16):
        u = urllib.parse.urlsplit(url)
        self.scheme = u.scheme
        self.host = u.hostname
        self.port = u.port or (443 if u.scheme == 'https' else 80)
        self.path = (u.path or '/') + (('?' + u.query) if u.query else '')
        self.ssl_ctx = ssl.create_default_context() if u.scheme == 'https' else None
        self.max_idle = max_idle
        self._lock = threading.Lock()
        self._idle = deque()

    def _new_conn(self, timeout):
        if self.scheme == 'https':
            return http.client.HTTPSConnection(self.host, self.port, timeout=timeout, context=self.ssl_ctx)
        return http.client.HTTPConnection(self.host, self.port, timeout=timeout)

    def _acquire(self, timeout):
        with self._lock:
            if self._idle:
                conn = self._idle.pop()
                if conn.sock is not None:
                    conn.timeout = timeout
                    return conn
        return self._new_conn(timeout)

    def _release(self, conn):
        with self._lock:
            if len(self._idle) < self.max_idle and conn.sock is not None:
                self._idle.append(conn)
                return
        try:
            conn.close()
        except Exception:
            pass

    def post(self, body, timeout=60):
        headers = {'Content-Type': 'application/json', 'Connection': 'keep-alive', 'Content-Length': str(len(body))}
        for attempt in range(2):
            conn = self._acquire(timeout) if attempt == 0 else self._new_conn(timeout)
            try:
                conn.request('POST', self.path, body=body, headers=headers)
                resp = conn.getresponse()
                data = resp.read()
                if resp.status >= 500 or resp.will_close:
                    try:
                        conn.close()
                    except Exception:
                        pass
                else:
                    self._release(conn)
                if resp.status != 200:
                    raise RuntimeError(f'upstream RPC HTTP {resp.status}')
                return data
            except Exception:
                try:
                    conn.close()
                except Exception:
                    pass
                if attempt == 1:
                    raise

_rpc_pool = _RpcPool(RPC)

def rpc_raw(body, timeout=60):
    return _rpc_pool.post(body, timeout=timeout)

def rpc(method, params):
    body = json.dumps(dict(jsonrpc='2.0', id=1, method=method, params=params)).encode()
    v = json.loads(rpc_raw(body, timeout=60))
    if 'error' in v:
        raise RuntimeError(f'rpc error {method}: {v["error"]}')
    return v['result']

tx_cache = {}; events_lock = threading.Lock()
events_list = []; events_seen = set(); events_newest = None; events_created = None
def un58(s):
    a = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'; n = 0
    for c in s: n = n * 58 + a.index(c)
    return b'\0' * (len(s) - len(s.lstrip('1'))) + (n.to_bytes((n.bit_length() + 7) // 8, 'big') if n else b'')

def pool_events(expected_count=None):
    """Width-24 Pool deposit (AS2D) and terminal (ASQ24V01) instructions in chain order, plus creation sig."""
    global events_newest, events_created
    with events_lock:
        if expected_count is not None and events_created is not None and len(events_list) == expected_count:
            return list(events_list), events_created
        rows, before = [], None
        until = events_newest
        while True:
            opts = dict(limit=1000, commitment='confirmed')
            if until: opts['until'] = until
            if before: opts['before'] = before
            page = rpc('getSignaturesForAddress', [MASTER, opts]); rows += page
            if len(page) < 1000: break
            before = page[-1]['signature']
        for row in reversed(rows):
            if row['err'] is not None: continue
            sig = row['signature']
            if events_created is None:
                events_created = sig
            if sig in events_seen:
                continue
            if sig not in tx_cache:
                t = rpc('getTransaction', [sig, dict(encoding='json', commitment='confirmed', maxSupportedTransactionVersion=1)])
                if t is None:
                    continue
                m = t['transaction']['message']; keys = list(m['accountKeys'])
                for grp in ('writable', 'readonly'):
                    keys.extend(t['meta'].get('loadedAddresses', {}).get(grp, []))
                found = []
                for i in m['instructions']:
                    if keys[i['programIdIndex']] != POOL: continue
                    if keys[i['accounts'][0]] != MASTER: continue
                    d = un58(i['data'])
                    if d[:4] == b'AS2D' or (len(d) == 433 and d[:8] == b'ASQ24V01'):
                        found.append(d.hex())
                tx_cache[sig] = found
            events_seen.add(sig)
            events_list.extend(tx_cache[sig])
            events_newest = sig
        return list(events_list), events_created

idx_lock = threading.RLock(); idx_sigs = []; idx_json = {}; idx_creation = {}; idx_state = {'at': 0.0}
TXOPTS = dict(encoding='json', commitment='finalized', maxSupportedTransactionVersion=1)
CREATED = []
def created_sig():
    if not CREATED: CREATED.append(pool_events()[1])
    return CREATED[0]

def index_creation(sig):
    with idx_lock:
        if sig not in idx_creation:
            idx_creation[sig] = json.dumps(rpc('getTransaction', [sig, TXOPTS]), separators=(',', ':'))
        return idx_creation[sig]

def index_update():
    with idx_lock:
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
        for s in new:
            t = rpc('getTransaction', [s, TXOPTS])
            if t is None: raise RuntimeError('index: tx unavailable')
            idx_json[s] = json.dumps(t, separators=(',', ':'))
        idx_sigs[:0] = new
        idx_state['at'] = time.monotonic()

def index_body(after, created):
    index_update()
    with idx_lock:
        sigs = list(idx_sigs); n = sigs.index(after) if after in sigs else len(sigs)
        txs = ','.join(idx_json[s] for s in reversed(sigs[:n]))
    return ('{"count":%d,"found":%s,"newest":%s,"creation":{"signature":%s,"tx":%s},"txs":[%s]}' % (
        len(sigs), 'true' if (not after or after in sigs) else 'false',
        json.dumps(sigs[0] if sigs else None), json.dumps(created), index_creation(created), txs
    )).encode()

cp_lock = threading.Lock()
bg_cp_lock = threading.Lock()
bg_cp_running = False
LANES = DEMO['lanes']; MASTER_BYTES = bytes(Pubkey.from_string(MASTER))
def lanes_state():
    """Read ASM8 v5 master (384 B) and eight ASPF24L1 v3 lanes (928 B, next_leaf_index @80) at confirmed commitment."""
    res = rpc('getMultipleAccounts', [[MASTER] + LANES, dict(encoding='base64', commitment='confirmed')])
    slot = int(res.get('context', {}).get('slot', 0))
    v = res['value']
    if len(v) != 9 or any(a is None or a['owner'] != POOL for a in v):
        raise RuntimeError('pool accounts missing')
    m = base64.b64decode(v[0]['data'][0])
    if len(m) != 384 or m[:4] != b'ASM8' or m[4] != 5 or m[49] not in (0, 1):
        raise RuntimeError('master layout')
    seqs = []
    for i, a in enumerate(v[1:]):
        b = base64.b64decode(a['data'][0])
        if len(b) != 928 or b[:8] != b'ASPF24L1' or b[8] != 3 or b[9] != i or b[40:72] != MASTER_BYTES:
            raise RuntimeError(f'lane {i} layout len={len(b)} magic={b[:8]!r} ver={b[8] if len(b) > 8 else None}')
        seqs.append(struct.unpack_from('<Q', b, 80)[0])
    return struct.unpack_from('<Q', m, 40)[0], m[49] == 1, list(struct.unpack_from('<8Q', m, 320)), seqs, slot

def publish_checkpoint():
    keeper_bin = C.get('keeper_binary')
    if keeper_bin:
        priv = RUN / 'private'
        priv.mkdir(mode=0o700, parents=True, exist_ok=True)
        cfg_path = priv / f'keeper-{MASTER[:8]}.json'
        journal_path = priv / f'keeper-{MASTER[:8]}-journal.json'
        cfg = {
            'rpc_url': RPC,
            'pool': POOL,
            'mint': MINT,
            'payer_key_path': str(priv / 'payer.key'),
            'journal_path': str(journal_path),
            'expected_genesis': DEMO['genesis_hash'],
            'cu_limit': 1_299_999,
            'cu_price_micro_lamports': 0,
            'confirm_timeout_ms': 60_000,
        }
        fd = os.open(cfg_path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        with os.fdopen(fd, 'w') as f:
            json.dump(cfg, f)
        res = subprocess.run([keeper_bin, 'once', str(cfg_path)], check=True, capture_output=True, text=True, timeout=180)
        data = json.loads(res.stdout.strip().splitlines()[-1])
        if data['outcome'] == 'finalized':
            return int(data['sequence'])
        if data['outcome'] == 'no_progress':
            nxt = int(data['next_sequence'])
            if nxt == 0:
                raise RuntimeError('keeper reported no_progress with next_sequence=0')
            return nxt - 1
        if data['outcome'] == 'superseded':
            return lanes_state()[0] - 1
        raise RuntimeError(f'keeper returned non-final outcome: {data}')
    cmd = [
        C['setup_binary'], 'checkpoint',
        '--rpc', RPC, '--key-dir', str(RUN / 'private'),
        '--pool', POOL, '--mint', MINT,
        '--expected-genesis', DEMO['genesis_hash'],
    ]
    out = subprocess.run(cmd, check=True, capture_output=True, text=True, timeout=180).stdout.split()
    return int(out[0])

def ensure_checkpoint():
    with cp_lock:
        nxt, has, last, seqs, slot = lanes_state()
        if has and seqs == last:
            return nxt - 1, sum(last), False, slot
        seq = publish_checkpoint()
        for _ in range(30):
            nxt, has, last, _, slot = lanes_state()
            if nxt == seq + 1 and has:
                return seq, sum(last), True, slot
            time.sleep(0.15)
        raise RuntimeError('checkpoint not visible')

def trigger_bg_checkpoint():
    global bg_cp_running
    with bg_cp_lock:
        if bg_cp_running:
            return
        bg_cp_running = True
    def _run():
        global bg_cp_running
        try:
            seq, covered, _, _ = ensure_checkpoint()
            pool_events(expected_count=covered)
        except Exception:
            pass
        finally:
            with bg_cp_lock:
                bg_cp_running = False
    threading.Thread(target=_run, daemon=True).start()

def payment_anchor():
    for _ in range(6):
        seq, covered, _, slot = ensure_checkpoint()
        ev, _ = pool_events(expected_count=covered)
        if len(ev) == covered:
            return seq, ev, slot
        time.sleep(0.25)
    raise RuntimeError(f'anchor not stable: len(ev)={len(ev)} covered={covered}')

TYPES = {'.js': 'text/javascript', '.wasm': 'application/wasm', '.html': 'text/html; charset=utf-8', '.css': 'text/css',
         '.json': 'application/json', '.svg': 'image/svg+xml', '.png': 'image/png'}

class BodyTooLarge(ValueError):
    pass


class BadRequest(ValueError):
    pass


class H(http.server.BaseHTTPRequestHandler):
    protocol_version = 'HTTP/1.1'
    def log_message(self, *a): pass
    def send(self, code, body, ctype='application/json', extra=()):
        self.send_response(code); self.send_header('Content-Type', ctype); self.send_header('Content-Length', str(len(body)))
        self.send_header('Cache-Control', 'no-store'); self.send_header('X-Content-Type-Options', 'nosniff')
        self.send_header('Referrer-Policy', 'no-referrer'); self.send_header('X-Frame-Options', 'DENY')
        if C.get('coop_coep', True):
            self.send_header('Cross-Origin-Opener-Policy', 'same-origin')
            self.send_header('Cross-Origin-Embedder-Policy', 'require-corp')
            self.send_header('Cross-Origin-Resource-Policy', 'same-origin')
        for k, v in extra: self.send_header(k, v)
        self.end_headers(); self.wfile.write(body)
    def j(self, v, code=200): self.send(code, json.dumps(v).encode())
    def body(self, cap):
        if self.headers.get('Transfer-Encoding'):
            raise BadRequest('transfer-encoding not supported')
        raw_cl = self.headers.get('Content-Length', '0')
        try:
            n = int(raw_cl)
        except ValueError:
            raise BadRequest('invalid content-length')
        if n < 0:
            raise BadRequest('invalid content-length')
        if n > cap:
            raise BodyTooLarge('body too large')
        return self.rfile.read(n)
    def relay(self, path, body, target_override=None):
        base_path = path.split('?', 1)[0]
        default_target = LOCAL_RELAYER_TARGETS[0] if LOCAL_RELAYER_TARGETS else RELAYER
        target = COSIGNER if (COSIGNER and base_path == '/cosign-deposit') else (target_override or default_target)
        if not target:
            return self.send(404, b'relayer disabled', 'text/plain')
        c = http.client.HTTPConnection(*target.split(':'), timeout=900)
        c.request(self.command, path, body, {'Content-Length': str(len(body))})
        r = c.getresponse(); b = r.read(); c.close()
        if self.command == 'GET' and base_path == '/fees' and r.status == 200 and COSIGNER:
            try:
                cc = http.client.HTTPConnection(*COSIGNER.split(':'), timeout=30)
                cc.request('GET', '/fees', b'', {'Content-Length': '0'})
                cr = cc.getresponse(); cb = cr.read(); cc.close()
                if cr.status == 200:
                    data = json.loads(b)
                    cdata = json.loads(cb)
                    if 'deposit_sponsor' in cdata:
                        data['deposit_sponsor'] = cdata['deposit_sponsor']
                    b = json.dumps(data).encode()
            except Exception:
                pass
        if self.command == 'GET' and base_path.startswith('/status/') and r.status == 200:
            if b'"outcome":"settled"' in b or b'"outcome": "settled"' in b:
                trigger_bg_checkpoint()
        self.send(r.status, b, r.getheader('Content-Type', 'application/octet-stream'))
    def static(self, rel):
        p = (WEB / rel).resolve()
        if WEB not in p.parents and p != WEB or not p.is_file():
            return self.send(404, b'not found', 'text/plain')
        self.send(200, p.read_bytes(), TYPES.get(p.suffix, 'application/octet-stream'))
    def do_GET(self):
        u = urllib.parse.urlsplit(self.path); q = urllib.parse.parse_qs(u.query); ip = self.client_address[0]
        try:
            if u.path == '/demo': return self.send(301, b'', 'text/plain', [('Location', '/demo/')])
            if u.path.startswith('/relay/'):
                if not allow('relay_read', ip): return self.send(429, b'rate limit', 'text/plain')
                sub_r = u.path[len('/relay'):]
                target_ov = None
                m_idx = sub_r.split('/', 2)
                if len(m_idx) >= 3 and m_idx[1].isdigit():
                    ri = int(m_idx[1])
                    if ri >= len(LOCAL_RELAYER_TARGETS):
                        return self.send(404, b'relayer index not found', 'text/plain')
                    target_ov = LOCAL_RELAYER_TARGETS[ri]
                    sub_r = '/' + m_idx[2]
                return self.relay(sub_r + (('?' + u.query) if u.query else ''), b'', target_override=target_ov)
            if not u.path.startswith('/demo/'): return self.send(404, b'not found', 'text/plain')
            sub = u.path[len('/demo/'):]
            if sub == 'config.json':
                host = (self.headers.get('Host') or '').split(':')[0]
                endpoint = f'http://{self.headers["Host"]}/demo/rpc' if host in HOSTS else None
                if not endpoint: return self.send(400, b'host', 'text/plain')
                created = created_sig()
                d = dict(
                    pool=POOL, mint=MINT, token_program=DEMO['token_program'], vault=DEMO['vault'],
                    registry_program=DEMO['registry'], verifier=DEMO['verifier'], upload=DEMO['upload'],
                    pool_account=MASTER, pool_creation_signature=created,
                    asset_id=DEMO['asset_id'], unit=DEMO['unit'], domain=DEMO['domain'],
                )
                if DEMO.get('source_token_account'):
                    d['source_token_account'] = DEMO['source_token_account']
                return self.j(dict(
                    endpoint=endpoint, provider='test', relayer=(PUBLIC_RELAYERS[0] if PUBLIC_RELAYERS else None), relayers=(PUBLIC_RELAYERS if HAS_EXPLICIT_RELAYERS else None), cluster=C.get('cluster', 'localnet'),
                    display=DEMO['display'], deployment=d,
                ))
            if sub == 'test-provider.json':
                key_file = RUN / 'private/test-provider.enabled'
                given = (q.get('key') or [''])[0].encode()
                if not key_file.exists() or not hmac.compare_digest(given, key_file.read_bytes().strip()):
                    return self.send(404, b'not found', 'text/plain')
                out_tp = dict(seed=(RUN / 'private/user.key').read_bytes().hex())
                dp = RUN / 'private/destination.key'
                if dp.exists():
                    out_tp['destination_seed'] = dp.read_bytes().hex()
                return self.j(out_tp)
            if sub == 'pool-index':
                if not allow('rpc', ip): return self.send(429, b'rate limit', 'text/plain')
                body = index_body((q.get('after') or [''])[0], created_sig()); extra = ()
                if 'gzip' in (self.headers.get('Accept-Encoding') or ''):
                    body = gzip.compress(body, 3); extra = (('Content-Encoding', 'gzip'),)
                return self.send(200, body, 'application/json', extra)
            if sub == 'flow-config':
                wallet = Pubkey.from_string((q.get('wallet') or [''])[0])
                step = (q.get('step') or [''])[0]; v = dict(source=str(wallet))
                if DEMO.get('source_token_account'):
                    v['source_token_account'] = DEMO['source_token_account']
                if step in ('payment', 'withdrawal'):
                    if not allow('checkpoint', ip): return self.send(429, b'rate limit', 'text/plain')
                    v['checkpoint'], ev, slot = payment_anchor(); v['events'] = ev; v['anchor_events'] = ev
                    if slot > 0:
                        v['current_slot'] = slot
                return self.j(v)
            if sub == '': sub = 'index.html'
            return self.static(sub)
        except Exception as e:
            print('GET failed', type(e).__name__, e, flush=True); self.send(500, b'error', 'text/plain')
    def do_POST(self):
        u = urllib.parse.urlsplit(self.path); ip = self.client_address[0]
        try:
            if u.path.startswith('/relay/'):
                path = u.path[len('/relay'):]
                target_ov = None
                m_idx = path.split('/', 2)
                if len(m_idx) >= 3 and m_idx[1].isdigit():
                    ri = int(m_idx[1])
                    if ri >= len(LOCAL_RELAYER_TARGETS):
                        return self.send(404, b'relayer index not found', 'text/plain')
                    target_ov = LOCAL_RELAYER_TARGETS[ri]
                    path = '/' + m_idx[2]
                route = {'/submit': 'submit', '/submit/async': 'submit', '/prepare': 'prepare', '/cosign-deposit': 'submit', '/account-facts': 'facts'}.get(path)
                if not route: return self.send(404, b'not found', 'text/plain')
                # 72,000 B covers 8 + 429 + 848 + 65,372 + 4 + 2 + 1,608 = 68,271 B V2 transfer
                body = self.body(256 if path in ('/account-facts', '/prepare') else 72000)
                if not allow(route, ip): return self.send(429, b'rate limit', 'text/plain')
                target_path = path + (('?' + u.query) if u.query else '')
                return self.relay(target_path, body, target_override=target_ov)
            if u.path == '/demo/warm-checkpoint':
                _ = self.body(256)
                if not allow('checkpoint', ip): return self.send(429, b'rate limit', 'text/plain')
                trigger_bg_checkpoint()
                return self.j(dict(warming=True))
            if u.path == '/demo/rpc':
                body = self.body(65536); v = json.loads(body)
                if RPC_TRACE:
                    fd = os.open(RPC_TRACE, os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o600)
                    with os.fdopen(fd, 'ab') as tf: tf.write(body + b'\n')
                if not isinstance(v, dict) or v.get('method') not in RPC_METHODS:
                    return self.j(dict(jsonrpc='2.0', id=None, error=dict(code=-32601, message='method not offered')), 400)
                if v['method'] == 'getProgramAccounts' and (v.get('params') or [None])[0] != POOL:
                    return self.j(dict(jsonrpc='2.0', id=v.get('id'), error=dict(code=-32602, message='program not offered')), 400)
                if not allow('send' if v['method'] in ('sendTransaction', 'simulateTransaction') else 'rpc', ip):
                    return self.send(429, b'rate limit', 'text/plain')
                payload = json.dumps(dict(jsonrpc='2.0', id=v.get('id', 1), method=v['method'], params=v.get('params', []))).encode()
                out = rpc_raw(payload, timeout=60)
                return self.send(200, out)
            if u.path in ('/demo/flow-receipt', '/demo/receipt', '/demo/guard-journal'):
                if not C.get('retain_receipts', False):
                    return self.send(404, b'not found', 'text/plain')
                body = self.body(262144)
                if not allow('receipt', ip): return self.send(429, b'rate limit', 'text/plain')
                if len(list(RECEIPTS.iterdir())) < 5000:
                    name = f'{time.time_ns()}-{u.path.rsplit("/", 1)[1]}-{hashlib.sha256(body).hexdigest()[:12]}.json'
                    fd = os.open(RECEIPTS / name, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
                    with os.fdopen(fd, 'wb') as f: f.write(body)
                return self.j(dict(retained=True))
            self.send(404, b'not found', 'text/plain')
        except BodyTooLarge:
            try: self.send(413, b'payload too large', 'text/plain')
            except Exception: pass
        except BadRequest as e:
            try: self.send(400, str(e).encode(), 'text/plain')
            except Exception: pass
        except Exception as e:
            print('POST failed', type(e).__name__, e, flush=True)
            try: self.send(500, b'error', 'text/plain')
            except Exception: pass

srv = http.server.ThreadingHTTPServer(('127.0.0.1', int(C['port'])), H)
print('demo_server_v2 ready', flush=True)
srv.serve_forever()
