#!/usr/bin/env python3
"""Sign-in and scan timing only (NO payments) of the demo page in headless Chrome with a temporary profile and the test
provider: load 1 = fresh wallet (empty profile), load 2 = revisit (same profile). Records when the wallet view appears
after the click on Connect and when the balance lands. Tool code, nothing proved.
Usage: scan_timing.py CHROME BASE_URL KEY_FILE OUT.json"""
import json, pathlib, shutil, subprocess, sys, tempfile, time, urllib.request
import websocket
CHROME, BASE, KEY, OUT = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3]).read_text().strip(), pathlib.Path(sys.argv[4])
PORT = 29900 + int(time.time()) % 90
prof = pathlib.Path(tempfile.mkdtemp(prefix='aspis-chrome-'))
p = subprocess.Popen([CHROME, '--headless=new', '--no-first-run', '--no-default-browser-check', '--disable-background-networking', '--disable-sync',
                      '--disable-extensions', f'--user-data-dir={prof}', f'--remote-debugging-port={PORT}', 'about:blank'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
for _ in range(300):
    try: tab = next(t for t in json.load(urllib.request.urlopen(f'http://127.0.0.1:{PORT}/json')) if t['type'] == 'page'); break
    except Exception: time.sleep(.1)
ws = websocket.create_connection(tab['webSocketDebuggerUrl'], timeout=300, suppress_origin=True); seq = 0
def call(m, pr={}):
    global seq; seq += 1; ws.send(json.dumps(dict(id=seq, method=m, params=pr)))
    while True:
        v = json.loads(ws.recv())
        if v.get('id') == seq:
            if 'error' in v: raise RuntimeError(v['error'])
            return v['result']
def ev(js):
    r = call('Runtime.evaluate', dict(expression=js, returnByValue=True))
    if 'exceptionDetails' in r: raise RuntimeError(r['exceptionDetails'])
    return r['result'].get('value')
out = dict(base=BASE, loads=[])
try:
    call('Page.enable'); call('Runtime.enable'); call('Emulation.setDeviceMetricsOverride', dict(width=390, height=844, deviceScaleFactor=1, mobile=True))
    for label in ('fresh', 'revisit'):
        call('Page.navigate', dict(url=f"{BASE}/demo/index.html?run=1&provider=test&role=sender&key={KEY}"))
        time.sleep(1)
        for _ in range(200):
            if ev("!!document.querySelector('#connect')&&document.readyState==='complete'"): break
            time.sleep(.1)
        ev("document.querySelector('#connect').click()"); t0 = time.time(); home = bal = None
        while time.time() - t0 < 240:
            if home is None and ev("!document.querySelector('#v-home').hidden"): home = time.time() - t0
            txt = ev("document.querySelector('#balance-total').textContent")
            if bal is None and ev("!!document.querySelector('#balance-total .amt')"): bal = time.time() - t0; out_txt = txt; break
            if ev("(document.querySelector('#status').textContent||'').startsWith('Stopped')||(document.querySelector('#status').textContent||'').startsWith('Failed')"): break
            time.sleep(.05)
        out['loads'].append(dict(load=label, home_view_s=home, balance_s=bal, balance_text=ev("document.querySelector('#balance-total').textContent"),
                                 status=ev("document.querySelector('#status').textContent"), sync_seconds=ev('window.syncSeconds'),
                                 sync_calls=ev("(window.syncResult&&window.syncResult.balance&&window.syncResult.balance.rpc_calls||[]).map(c=>c.method).join(',')") ,
                                 pay_cap=(ev("document.querySelector('#open-send').click()"), time.sleep(.3), ev("document.querySelector('#pay-cap').textContent"))[2], old_demo_result=ev("window.demoResult&&{click:window.demoResult.click_seconds,err:window.demoResult.error}")))
        print(json.dumps(out['loads'][-1]), flush=True)
finally:
    try: ws.close()
    except Exception: pass
    p.terminate()
    try: p.wait(10)
    except Exception: p.kill()
    shutil.rmtree(prof, ignore_errors=True)
OUT.write_text(json.dumps(out, indent=1))
