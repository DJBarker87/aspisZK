#!/usr/bin/env python3
"""Two 0.1 shields in a row (intended payments) of the demo page in headless Chrome with a temporary profile and the test
provider: load 1 = fresh wallet (empty profile), load 2 = revisit (same profile). Records when the wallet view appears
after the click on Connect and when the balance lands. Tool code, nothing proved.
Usage: two_shields.py CHROME BASE_URL KEY_FILE OUT.json"""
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
out = dict(base=BASE, shields=[])
def wait_result(label, timeout=300):
    t = time.time()
    while time.time() - t < timeout:
        r = ev('window.demoResult')
        if r:
            return r
        time.sleep(.1)
    raise RuntimeError('timeout ' + label)
try:
    call('Page.enable'); call('Runtime.enable'); call('Emulation.setDeviceMetricsOverride', dict(width=390, height=844, deviceScaleFactor=1, mobile=True))
    call('Page.navigate', dict(url=f"{BASE}/demo/index.html?run=1&provider=test&role=sender&key={KEY}"))
    for _ in range(200):
        if ev("!!document.querySelector('#connect')&&document.readyState==='complete'"): break
        time.sleep(.1)
    ev("document.querySelector('#connect').click()"); wait_result('sign in')
    for i in (1,):
        ev("window.demoResult=null"); ev("document.querySelector('#open-shield').click()")
        ev("(()=>{const x=document.querySelector('#deposit-amount');x.value='0.1';x.dispatchEvent(new Event('input'))})()"); 
        for _ in range(300):
            if ev("!document.querySelector('#deposit').disabled"): break
            time.sleep(.1)
        t = time.time(); ev("document.querySelector('#deposit').click()"); r = wait_result('shield %d' % i)
        for _ in range(600):
            if ev("['done','error'].includes(document.querySelector('#progress').dataset.state)"): break
            time.sleep(.2)
        out['shields'].append(dict(n=i, error=r.get('error'), signature=r.get('signature'), seconds=time.time() - t, status=ev("document.querySelector('#status').textContent"),
                                   receipt=ev("document.querySelector('#receipt-text').textContent+' | '+document.querySelector('#receipt-sigs').innerText+' | open='+document.querySelector('#receipt-details').open+' | mint='+document.querySelector('.token-line').innerText+' | '+document.querySelector('#v-shield h2').textContent")))
        print(json.dumps(out['shields'][-1]), flush=True)
        time.sleep(1.5); ev("document.querySelector('#receipt-done')&&document.querySelector('#receipt-done').click()"); time.sleep(4)
finally:
    try: ws.close()
    except Exception: pass
    p.terminate()
    try: p.wait(10)
    except Exception: p.kill()
    shutil.rmtree(prof, ignore_errors=True)
OUT.write_text(json.dumps(out, indent=1))
