#!/usr/bin/env python3
"""Proof-only timing of the hosted demo page on another machine (here: the Mac). Tool code, nothing proved.

The page proves only inside a payment, so this driver opens the page with a copy of a browser profile whose ledger
already holds an unspent note (copied from a host run), starts a private send, and makes the page's request to the
relayer fail in the browser (CDP Fetch on the worker that sends it), so nothing is submitted and no payment happens.
The proving time is the page's own `prove` stage event. The only chain write is the checkpoint the page server
publishes for every payment step (from the server, not from this machine).
Usage: proof_only_timing.py CHROME PROFILE_DIR BASE_URL KEY OUT_JSON [AMOUNT]"""
import json, subprocess, sys, time, urllib.request, websocket
CHROME, PROFILE, BASE, KEY, OUT = sys.argv[1:6]; AMOUNT = sys.argv[6] if len(sys.argv) > 6 else '0.1'
PORT = 29333
p = subprocess.Popen([CHROME, '--headless=new', '--no-first-run', '--no-default-browser-check', '--disable-background-networking',
                      '--disable-sync', '--disable-extensions', f'--user-data-dir={PROFILE}', f'--remote-debugging-port={PORT}', 'about:blank'],
                     stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
try:
    for _ in range(300):
        try: tab = next(t for t in json.load(urllib.request.urlopen(f'http://127.0.0.1:{PORT}/json')) if t['type'] == 'page'); break
        except Exception: time.sleep(.1)
    ws = websocket.create_connection(tab['webSocketDebuggerUrl'], timeout=600, suppress_origin=True); seq = 0; blocked = []
    def handle(v):
        # A new worker: intercept its requests to the relayer's submit endpoints, then let it run.
        if v.get('method') == 'Target.attachedToTarget':
            sid = v['params']['sessionId']
            send('Fetch.enable', dict(patterns=[dict(urlPattern='*/relay/submit*'), dict(urlPattern='*/relay/ata*')]), sid, wait=False)
            send('Target.setAutoAttach', dict(autoAttach=True, waitForDebuggerOnStart=True, flatten=True), sid, wait=False)
            send('Runtime.runIfWaitingForDebugger', {}, sid, wait=False)
        if v.get('method') == 'Fetch.requestPaused':
            blocked.append(v['params']['request']['url'])
            send('Fetch.failRequest', dict(requestId=v['params']['requestId'], errorReason='BlockedByClient'), v.get('sessionId'), wait=False)
    def send(m, pr={}, sid=None, wait=True):
        global seq; seq += 1; my = seq; msg = dict(id=my, method=m, params=pr)
        if sid: msg['sessionId'] = sid
        ws.send(json.dumps(msg))
        while wait:
            v = json.loads(ws.recv()); handle(v)
            if v.get('id') == my:
                if 'error' in v: raise RuntimeError(v['error'])
                return v.get('result')
    def ev(js):
        r = send('Runtime.evaluate', dict(expression=js, returnByValue=True))
        if 'exceptionDetails' in r: raise RuntimeError(r['exceptionDetails'])
        return r['result'].get('value')
    def pump(seconds):
        end = time.time() + seconds; ws.settimeout(0.2)
        while time.time() < end:
            try: handle(json.loads(ws.recv()))
            except websocket.WebSocketTimeoutException: pass
        ws.settimeout(600)
    send('Page.enable'); send('Runtime.enable')
    send('Target.setAutoAttach', dict(autoAttach=True, waitForDebuggerOnStart=True, flatten=True))
    send('Emulation.setDeviceMetricsOverride', dict(width=390, height=844, deviceScaleFactor=1, mobile=True))
    send('Page.navigate', dict(url=f'{BASE}/demo/index.html?run=1&provider=test&role=sender&key={KEY}'))
    for _ in range(200):
        if ev("!!document.querySelector('#connect')&&document.readyState==='complete'"): break
        time.sleep(.1)
    ev("window.demoResult=null"); ev("document.querySelector('#connect').click()")
    for _ in range(300):
        pump(.3)
        r = ev('window.demoResult')
        if r: break
    result = dict(sign_in=r)
    def setv(sel, v, e='input'): ev("(()=>{const x=document.querySelector('%s');x.value='%s';x.dispatchEvent(new Event('%s'))})()" % (sel, v, e)); pump(.4)
    ev("window.demoResult=null"); ev("document.querySelector('#open-send').click()"); setv('#recipient-select', 'acct:2', 'change'); setv('#pay-amount', AMOUNT)
    t = time.time(); ev("document.querySelector('#prove').click()")
    while time.time() - t < 600:
        pump(.3)
        if ev('window.demoResult'): break
    log = ev('window.uiLog') or []
    prove = [e for e in log if e['e'].get('t') == 'stage' and e['e'].get('id') == 'prove']
    result.update(click_to_result_s=time.time() - t, prove_events=prove, outcome=ev('window.demoResult'), blocked_requests=blocked,
                  user_agent=ev('navigator.userAgent'), hardware_concurrency=ev('navigator.hardwareConcurrency'))
    open(OUT, 'w').write(json.dumps(result, indent=1))
    print(json.dumps(dict(prove=prove, blocked=blocked, outcome=str(result['outcome'])[:200])))
finally:
    p.terminate()
