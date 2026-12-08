#!/usr/bin/env python3
"""One devnet payment through the hosted demo page in headless Chromium (test provider = the retained demo wallet):
sign in, add DEPOSIT USDC, send PRIVATE privately to Wallet 3, scan as Wallet 3, send PUBLIC publicly to a pasted
address. Then every relayer-side transaction of the run is read back (finalized) and audited for the demo wallet and its
token account. Tool code, nothing proved.
Usage: devnet_e2e.py BASE_URL OUT_DIR   (env DEMO_KEY: the test-provider key; RUN: the run directory; RPC_FILE)"""
import base64, json, os, pathlib, subprocess, sys, time, urllib.request
import websocket
BASE, OUT = sys.argv[1], pathlib.Path(sys.argv[2]); OUT.mkdir(parents=True, exist_ok=True)
RUN = pathlib.Path(os.environ['RUN']); RPC = pathlib.Path(os.environ['RPC_FILE']).read_text().strip()
DEMO = json.loads((RUN / 'public/demo.json').read_text())
DEPOSIT, PRIVATE, PUBLIC = os.environ.get('DEMO_DEPOSIT', '5'), os.environ.get('DEMO_PRIVATE', '2'), '1'   # USDC; unit 1: 1 USDC = 1,000,000 units
ONLY_PRIVATE = os.environ.get('DEMO_STEPS') == 'private'   # stop after the private send (timing reruns)
PORT = 23000 + os.getpid() % 900
def rpc(m, p):
    req = urllib.request.Request(RPC, json.dumps(dict(jsonrpc='2.0', id=1, method=m, params=p)).encode(), {'Content-Type': 'application/json'})
    v = json.load(urllib.request.urlopen(req, timeout=60)); assert 'error' not in v; return v['result']
recovery = RUN / 'private/relay-recovery'
before = set(p.stem for p in recovery.glob('*.finalized'))
balances0 = {k: rpc('getBalance', [DEMO[k], dict(commitment='finalized')])['value'] for k in ('funding', 'payer', 'user')}
chrome = pathlib.Path.home() / '.cache/ms-playwright/chromium_headless_shell-1228/chrome-headless-shell-linux64/chrome-headless-shell'
prof = OUT / 'chromium-profile'
p = subprocess.Popen([str(chrome), '--no-sandbox', '--disable-gpu', '--no-first-run', '--disable-background-networking', '--renderer-process-limit=1',
                      '--num-raster-threads=1', '--disable-software-rasterizer', '--disable-dev-shm-usage', f'--user-data-dir={prof}', f'--remote-debugging-port={PORT}', 'about:blank'],
                     stdout=open(OUT / 'chrome.log', 'w'), stderr=subprocess.STDOUT)
import atexit; atexit.register(p.terminate)
for _ in range(300):
    try: tab = next(t for t in json.load(urllib.request.urlopen(f'http://127.0.0.1:{PORT}/json')) if t['type'] == 'page'); break
    except Exception: time.sleep(.1)
ws = websocket.create_connection(tab['webSocketDebuggerUrl'], timeout=900, suppress_origin=True); seq = 0
def call(m, pr={}):
    global seq; seq += 1; ws.send(json.dumps(dict(id=seq, method=m, params=pr)))
    while True:
        v = json.loads(ws.recv())
        if v.get('method') == 'Runtime.exceptionThrown': print('PAGE EXCEPTION', json.dumps(v['params']['exceptionDetails'])[:400], flush=True)
        if v.get('id') == seq:
            if 'error' in v: raise RuntimeError(v['error'])
            return v['result']
def ev(js):
    r = call('Runtime.evaluate', dict(expression=js, returnByValue=True))
    if 'exceptionDetails' in r: raise RuntimeError(r['exceptionDetails'])
    return r['result'].get('value')
def shot(n): (OUT / f'{n}.png').write_bytes(base64.b64decode(call('Page.captureScreenshot', dict(format='png'))['data']))
def setv(sel, v, e='input'): ev("(()=>{const x=document.querySelector('%s');x.value='%s';x.dispatchEvent(new Event('%s'))})()" % (sel, v, e)); time.sleep(.4)
def clk(sel): ev("document.querySelector('%s').click()" % sel)
def wait_result(label, timeout=900):
    t = time.time()
    while time.time() - t < timeout:
        r = ev('window.demoResult')
        if r:
            assert not r.get('error'), (label, r); return r
        time.sleep(.3)
    raise RuntimeError('timeout ' + label + ' ' + str(ev("document.querySelector('#status').textContent")))
def done():
    for _ in range(600):
        if ev("['done','error'].includes(document.querySelector('#progress').dataset.state)"): break
        time.sleep(.2)
    time.sleep(1.5)
call('Page.enable'); call('Runtime.enable'); call('Emulation.setDeviceMetricsOverride', dict(width=390, height=844, deviceScaleFactor=1, mobile=True))
call('Page.navigate', dict(url=f"{BASE}/demo/index.html?run=1&provider=test&role=sender&key={os.environ['DEMO_KEY']}"))
for _ in range(200):
    if ev("!!document.querySelector('#connect')&&document.readyState==='complete'"): break
    time.sleep(.1)
result = dict(base=BASE, started_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()))
wall0 = time.time()
try:
    ev("window.demoResult=null"); clk('#connect'); ident = wait_result('sign in'); result['identity'] = dict(owner=ident['owner'], seconds=ident.get('click_seconds')); time.sleep(1.5); shot('01-home')
    ev("window.demoResult=null"); clk('#open-shield'); setv('#deposit-amount', DEPOSIT); t = time.time(); clk('#deposit'); dep = wait_result('add'); done()
    result['deposit'] = dict(step_seconds=dep['step_seconds'], click_seconds=time.time() - t, signature=dep['signature']); shot('02-added')
    clk('#receipt-done'); time.sleep(3)
    ev("window.demoResult=null"); clk('#open-send'); setv('#recipient-select', 'acct:2', 'change'); setv('#pay-amount', PRIVATE); shot('03-send')
    t = time.time(); clk('#prove'); pay = wait_result('send privately'); done()
    result['private_send'] = dict(step_seconds=pay['step_seconds'], click_seconds=time.time() - t, proof_seconds=pay.get('proof_seconds'), settlement=pay.get('settlement'), ui_log=ev('window.uiLog')); shot('04-sent')
    if ONLY_PRIVATE: raise StopIteration
    clk('#receipt-done'); time.sleep(3)
    ev("window.demoResult=null"); t = time.time(); setv('#scan-select', 'acct:2'); clk('#scan'); sc = wait_result('scan wallet 3')
    result['wallet3_scan'] = dict(value=sc.get('value'), step_seconds=sc.get('step_seconds'), click_seconds=time.time() - t); assert sc.get('value') == 2_000_000, sc.get('value'); time.sleep(1.5); shot('05-wallet3')
    setv('#scan-select', 'acct:0'); time.sleep(.5)
    from solders.keypair import Keypair
    pasted = str(Keypair().pubkey())
    ev("window.demoResult=null"); clk('#open-send'); setv('#pay-type', 'wallet', 'change'); setv('#destination-select', 'paste', 'change'); setv('#paste-address', pasted); setv('#pay-amount', PUBLIC)
    t = time.time(); clk('#withdraw'); pub = wait_result('send publicly'); done()
    result['public_send'] = dict(pasted=pasted, step_seconds=pub['step_seconds'], click_seconds=time.time() - t, proof_seconds=pub.get('proof_seconds'), settlement=pub.get('settlement'), ui_log=ev('window.uiLog')); shot('06-public')
    st = pub['settlement']; assert st['withdrawn'] == 1_000_000 and st['balance_after'] == 1_000_000, st
except StopIteration:
    pass
except Exception as e:
    result['error'] = repr(e)[:800]
    try: result['status'] = ev("document.querySelector('#status').textContent"); result['ui_log'] = ev('window.uiLog'); shot('99-error')
    except Exception: pass
finally:
    ws.close(); p.terminate()
result['wall_seconds'] = time.time() - wall0
# Relayer-side transactions of this run: wait for background reconciliation, then audit each finalized one.
for _ in range(240):
    if not list(recovery.glob('*.wire')): break
    time.sleep(1)
sigs = sorted(set(p.stem for p in recovery.glob('*.finalized')) - before)
user, source = DEMO['user'], DEMO['source']; txs = []
for s in sigs:
    t = rpc('getTransaction', [s, dict(encoding='json', commitment='finalized', maxSupportedTransactionVersion=1)])
    keys = t['transaction']['message']['accountKeys']
    txs.append(dict(sig=s, slot=t['slot'], err=t['meta']['err'], fee=t['meta']['fee'], cu=t['meta'].get('computeUnitsConsumed'), user_present=user in keys or source in keys))
result['relayer_transactions'] = txs
result['audit'] = dict(count=len(txs), user_present_in=[t['sig'] for t in txs if t['user_present']], errors=[t['sig'] for t in txs if t['err'] is not None],
                       unreconciled=[p.stem for p in recovery.glob('*.wire')], mismatch=[p.stem for p in recovery.glob('*.mismatch')])
result['balances_before'] = balances0
result['balances_after'] = {k: rpc('getBalance', [DEMO[k], dict(commitment='finalized')])['value'] for k in ('funding', 'payer', 'user')}
(OUT / 'e2e.json').write_text(json.dumps(result, indent=1))
print(json.dumps(dict(error=result.get('error'), audit=result['audit'], wall=result['wall_seconds'])))
sys.exit(1 if result.get('error') or result['audit']['user_present_in'] or result['audit']['unreconciled'] else 0)
