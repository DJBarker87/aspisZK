#!/usr/bin/env python3
"""One intended devnet run of the hosted demo page on a Mac, in headless Google Chrome with a temporary profile
(test provider = the retained demo wallet): sign in, shield DEPOSIT USDC, send PRIVATE privately to Wallet 3, scan as
Wallet 3, send PUBLIC publicly to a freshly generated pasted address. Same page steps as devnet_e2e.py; the relayer-side
audit runs separately on the host (it needs the relayer's recovery directory). Tool code, nothing proved.
Usage: mac_e2e.py CHROME BASE_URL KEY_FILE OUT_DIR   (KEY_FILE: the per-run test-provider key from the host)"""
import base64, json, os, pathlib, shutil, subprocess, sys, tempfile, time, urllib.request
import websocket
CHROME, BASE, KEYF, OUT = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3]), pathlib.Path(sys.argv[4]); OUT.mkdir(parents=True, exist_ok=True)
KEY = KEYF.read_text().strip()
DEPOSIT, PRIVATE, PUBLIC = os.environ.get('DEMO_DEPOSIT', '1'), os.environ.get('DEMO_PRIVATE', '0.5'), os.environ.get('DEMO_PUBLIC', '0.2')
PORT = 29400 + os.getpid() % 500
prof = pathlib.Path(tempfile.mkdtemp(prefix='aspis-chrome-'))
p = subprocess.Popen([CHROME, '--headless=new', '--no-first-run', '--no-default-browser-check', '--disable-background-networking', '--disable-sync',
                      '--disable-extensions', f'--user-data-dir={prof}', f'--remote-debugging-port={PORT}', 'about:blank'],
                     stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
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
        time.sleep(.1)
    raise RuntimeError('timeout ' + label + ' ' + str(ev("document.querySelector('#status').textContent")))
def done():
    for _ in range(600):
        if ev("['done','error'].includes(document.querySelector('#progress').dataset.state)"): break
        time.sleep(.2)
    time.sleep(1.5)
result = dict(base=BASE, started_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()), amounts=dict(deposit=DEPOSIT, private=PRIVATE, public=PUBLIC))
wall0 = time.time()
try:
    call('Page.enable'); call('Runtime.enable'); call('Emulation.setDeviceMetricsOverride', dict(width=390, height=844, deviceScaleFactor=1, mobile=True))
    call('Page.navigate', dict(url=f"{BASE}/demo/index.html?run=1&provider=test&role=sender&key={KEY}"))
    for _ in range(200):
        if ev("!!document.querySelector('#connect')&&document.readyState==='complete'"): break
        time.sleep(.1)
    result.update(user_agent=ev('navigator.userAgent'), hardware_concurrency=ev('navigator.hardwareConcurrency'))
    ev("window.demoResult=null"); clk('#connect'); ident = wait_result('sign in'); result['identity'] = dict(owner=ident['owner'], seconds=ident.get('click_seconds')); time.sleep(1.5); shot('01-home')
    ev("window.demoResult=null"); clk('#open-shield'); setv('#deposit-amount', DEPOSIT); t = time.time(); clk('#deposit'); dep = wait_result('add')
    c = time.time() - t; done()
    result['deposit'] = dict(step_seconds=dep['step_seconds'], click_seconds=c, signature=dep['signature']); shot('02-added')
    clk('#receipt-done'); time.sleep(3)
    ev("window.demoResult=null"); clk('#open-send'); setv('#recipient-select', 'acct:2', 'change'); setv('#pay-amount', PRIVATE); shot('03-send')
    t = time.time(); clk('#prove'); pay = wait_result('send privately'); c = time.time() - t; done()
    result['private_send'] = dict(step_seconds=pay['step_seconds'], click_seconds=c, proof_seconds=pay.get('proof_seconds'), settlement=pay.get('settlement'), ui_log=ev('window.uiLog')); shot('04-sent')
    clk('#receipt-done'); time.sleep(3)
    ev("window.demoResult=null"); t = time.time(); setv('#scan-select', 'acct:2'); clk('#scan'); sc = wait_result('scan wallet 3')
    result['wallet3_scan'] = dict(value=sc.get('value'), step_seconds=sc.get('step_seconds'), click_seconds=time.time() - t); time.sleep(1.5); shot('05-wallet3')
    setv('#scan-select', 'acct:0'); time.sleep(.5)
    from solders.keypair import Keypair
    pasted = str(Keypair().pubkey())
    ev("window.demoResult=null"); clk('#open-send'); setv('#pay-type', 'wallet', 'change'); setv('#destination-select', 'paste', 'change'); setv('#paste-address', pasted); setv('#pay-amount', PUBLIC)
    t = time.time(); clk('#withdraw'); pub = wait_result('send publicly'); c = time.time() - t; done()
    result['public_send'] = dict(pasted=pasted, step_seconds=pub['step_seconds'], click_seconds=c, proof_seconds=pub.get('proof_seconds'), settlement=pub.get('settlement'), ui_log=ev('window.uiLog')); shot('06-public')
    st = pub['settlement']; want = round(float(PUBLIC) * 1_000_000); assert st['withdrawn'] == want and st['balance_after'] == want, st
except Exception as e:
    result['error'] = repr(e)[:800]
    try: result['status'] = ev("document.querySelector('#status').textContent"); result['ui_log'] = ev('window.uiLog'); shot('99-error')
    except Exception: pass
finally:
    try: ws.close()
    except Exception: pass
    p.terminate()
    try: p.wait(10)
    except Exception: p.kill()
    shutil.rmtree(prof, ignore_errors=True)
result['wall_seconds'] = time.time() - wall0
(OUT / 'e2e.json').write_text(json.dumps(result, indent=1))
print(json.dumps(dict(error=result.get('error'), wall=result['wall_seconds'])))
sys.exit(1 if result.get('error') else 0)
