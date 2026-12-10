#!/usr/bin/env python3
"""Headless-Chromium driver for the rehearsal (CDP, ?provider=test stand-in wallet). Tool code, nothing proved.
Usage: drive.py SCENARIO [args]   (run inside a capped scope; see scenarios at the bottom). Environment: W = work folder."""
import base64, json, os, pathlib, shutil, subprocess, sys, time, urllib.request
import websocket

W = pathlib.Path(os.environ["W"])
DEMO = "http://127.0.0.1:18790"
RPC = "http://127.0.0.1:18899"
CHROME = pathlib.Path.home() / ".cache/ms-playwright/chromium_headless_shell-1228/chrome-headless-shell-linux64/chrome-headless-shell"
PROCS = []
SAFE = ("error", "step_seconds", "click_seconds", "value", "provider_signatures", "empty", "signature", "signatures", "sig", "tx", "txs",
        "relayer_signature", "transfer_signature", "deposit_signature", "marker", "stage_seconds", "fee")

def rpc(method, params=None):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    with urllib.request.urlopen(urllib.request.Request(RPC, body, {"Content-Type": "application/json"}), timeout=60) as r:
        return json.load(r)["result"]
def bal(a): return rpc("getBalance", [a, {"commitment": "finalized"}])["value"]
def log(*a): print(time.strftime("%H:%M:%S"), *a, flush=True)

class Tab:
    def __init__(self, ws_url):
        self.ws = websocket.create_connection(ws_url, timeout=900, suppress_origin=True); self.seq = 0; self.exceptions = []
        self.call("Runtime.enable"); self.call("Page.enable")
    def call(self, method, params=None):
        self.seq += 1; sid = self.seq
        self.ws.send(json.dumps({"id": sid, "method": method, "params": params or {}}))
        while True:
            v = json.loads(self.ws.recv())
            if v.get("method") == "Runtime.exceptionThrown":
                self.exceptions.append(v["params"]["exceptionDetails"]); log("PAGE EXCEPTION", json.dumps(v["params"]["exceptionDetails"])[:300])
            if v.get("id") == sid:
                if "error" in v: raise RuntimeError(f"CDP {method}: {v['error']}")
                return v["result"]
    def eval(self, expr):
        r = self.call("Runtime.evaluate", {"expression": expr, "awaitPromise": True, "returnByValue": True})
        if "exceptionDetails" in r: raise RuntimeError(f"JS exception: {json.dumps(r['exceptionDetails'])[:400]}")
        return r.get("result", {}).get("value")
    def wait_for(self, expr, timeout=180, label="condition"):
        end = time.monotonic() + timeout
        while time.monotonic() < end:
            v = self.eval(expr)
            if v: return v
            time.sleep(0.25)
        raise RuntimeError(f"timeout waiting for {label}")
    def close(self):
        try: self.ws.close()
        except Exception: pass

def start_chrome(tag, port):
    prof = W / "run" / f"chromium-profile-{tag}"; shutil.rmtree(prof, ignore_errors=True)
    PROCS.append(subprocess.Popen([str(CHROME), "--no-sandbox", "--disable-gpu", "--no-first-run", "--disable-background-networking",
        "--disable-software-rasterizer", "--disable-dev-shm-usage", f"--user-data-dir={prof}", f"--remote-debugging-port={port}", "about:blank"],
        stdout=open(W / f"logs/chrome-{tag}.log", "w"), stderr=subprocess.STDOUT))
    for _ in range(100):
        try:
            tabs = json.load(urllib.request.urlopen(f"http://127.0.0.1:{port}/json"))
            return Tab(next(t for t in tabs if t["type"] == "page")["webSocketDebuggerUrl"])
        except Exception: time.sleep(0.2)
    raise RuntimeError("chrome did not open CDP")

def open_wallet(user, tag, port=23100):
    """user = name of a seed file in run/private (user, user2, ...). Copies it to user.key (read by the demo server's test provider)."""
    shutil.copyfile(W / f"run/private/{user}.key", W / "run/private/user.key.tmp"); os.chmod(W / "run/private/user.key.tmp", 0o600)
    os.replace(W / "run/private/user.key.tmp", W / "run/private/user.key")
    key = (W / "run/private/test-provider.enabled").read_text().strip()
    tab = start_chrome(tag, port)
    tab.call("Page.navigate", {"url": f"{DEMO}/demo/?provider=test&key={key}&run={tag}"})
    tab.wait_for("document.querySelector('#connect') !== null", 30, "connect button")
    t0 = time.monotonic()
    tab.eval("document.querySelector('#connect').click()")
    tab.wait_for("window.syncResult && !window.syncResult.error && document.querySelector('#open-shield') && !document.querySelector('#v-home').hidden", 300, "connect + sync")
    log(f"connected {user} ({tag}) in {time.monotonic()-t0:.1f}s; balance text:", tab.eval("document.querySelector('#balance-total').textContent"))
    return tab

def show(res):
    return {k: res[k] for k in SAFE if k in res} | {"_keys": sorted(res.keys())}

def finish_receipt(tab):
    tab.wait_for("!document.querySelector('#v-receipt').hidden", 60, "receipt")
    txt = tab.eval("document.querySelector('#receipt-text').textContent")
    tab.eval("document.querySelector('#receipt-done').click()")
    tab.wait_for("!document.querySelector('#v-home').hidden && !window.__dbg().busy", 120, "home")
    return txt

def shield(tab, amount):
    t0 = time.monotonic()
    tab.eval("document.querySelector('#open-shield').click()")
    tab.eval(f"{{const el=document.querySelector('#deposit-amount'); el.value='{amount}'; el.dispatchEvent(new Event('input'));}}")
    tab.wait_for("!document.querySelector('#deposit').disabled", 15, "shield enabled")
    tab.eval("window.demoResult=null; document.querySelector('#deposit').click()")
    res = tab.wait_for("window.demoResult", 300, f"shield {amount}")
    if res.get("error"): raise RuntimeError(f"shield failed: {res}")
    txt = finish_receipt(tab)
    log(f"SHIELD {amount} OK {time.monotonic()-t0:.1f}s", show(res), "|", txt)
    return res

def send_private(tab, amount, recipient):
    """recipient: 'acct:N' (profile) or an aspis1... address string."""
    t0 = time.monotonic()
    tab.eval("document.querySelector('#open-send').click(); document.querySelector('#seg-private').click();")
    if recipient.startswith("aspis1"):
        tab.eval("{const r=document.querySelector('#recipient-select'); r.value='address'; r.dispatchEvent(new Event('change'));}")
        tab.eval(f"{{const p=document.querySelector('#pq-address'); p.value='{recipient}'; p.dispatchEvent(new Event('input'));}}")
        time.sleep(1.0)
    else:
        tab.eval(f"{{const r=document.querySelector('#recipient-select'); r.value='{recipient}'; r.dispatchEvent(new Event('change'));}}")
    tab.eval(f"{{const el=document.querySelector('#pay-amount'); el.value='{amount}'; el.dispatchEvent(new Event('input'));}}")
    tab.wait_for("!document.querySelector('#prove').disabled", 30, "prove enabled; hint=" + str(tab.eval("document.querySelector('#pay-hint').textContent")))
    for attempt in range(1, 5):
        tab.wait_for("!document.querySelector('#prove').disabled", 30, "prove enabled before click")
        tab.eval("window.demoResult=null; document.querySelector('#prove').click()")
        res = tab.wait_for("window.demoResult", 180, f"private send {amount}")
        if res.get("error") and "Try again" in res["error"] and attempt < 4:
            log(f"private send attempt {attempt}: page said {res.get('error')!r}; retrying")
            tab.wait_for("!window.__dbg().busy && !document.querySelector('#v-send').hidden", 60, "back to send view")
            tab.eval("{const el=document.querySelector('#pay-amount'); el.dispatchEvent(new Event('input'));}")
            time.sleep(1.0); continue
        break
    if res.get("error"): raise RuntimeError(f"private send failed: {res}")
    txt = finish_receipt(tab)
    log(f"PRIVATE SEND {amount} to {recipient[:12]}.. OK {time.monotonic()-t0:.1f}s", show(res), "|", txt)
    return res

def send_public(tab, amount, dest):
    t0 = time.monotonic()
    tab.eval("document.querySelector('#open-send').click(); document.querySelector('#seg-public').click();")
    tab.eval("{const ds=document.querySelector('#destination-select'); ds.value='paste'; ds.dispatchEvent(new Event('change'));}")
    tab.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{dest}'; pa.dispatchEvent(new Event('input'));}}")
    tab.eval(f"{{const el=document.querySelector('#pay-amount'); el.value='{amount}'; el.dispatchEvent(new Event('input'));}}")
    tab.wait_for("!document.querySelector('#withdraw').disabled", 30, "withdraw enabled")
    for attempt in range(1, 5):
        tab.wait_for("!document.querySelector('#withdraw').disabled", 30, "withdraw enabled before click")
        tab.eval("window.demoResult=null; document.querySelector('#withdraw').click()")
        res = tab.wait_for("window.demoResult", 180, f"public send {amount}")
        if res.get("error") and "Try again" in res["error"] and attempt < 4:
            log(f"public send attempt {attempt}: page said {res.get('error')!r}; retrying")
            tab.wait_for("!window.__dbg().busy && !document.querySelector('#v-send').hidden", 60, "back to send view")
            tab.eval("{const el=document.querySelector('#pay-amount'); el.dispatchEvent(new Event('input'));}")
            time.sleep(1.0); continue
        break
    if res.get("error"): raise RuntimeError(f"public send failed: {res}")
    txt = finish_receipt(tab)
    log(f"PUBLIC SEND {amount} OK {time.monotonic()-t0:.1f}s", show(res), "|", txt)
    return res

def scan(tab, acct):
    t0 = time.monotonic()
    tab.eval(f"{{window.demoResult=null; const sc=document.querySelector('#scan-select'); sc.value='{acct}'; sc.dispatchEvent(new Event('change'));}}")
    res = tab.wait_for("window.demoResult", 300, f"scan {acct}")
    log(f"SCAN {acct} {time.monotonic()-t0:.1f}s", show(res), "| received banner:", tab.eval("document.querySelector('#received').textContent"),
        "| balance:", tab.eval("document.querySelector('#balance-total').textContent"))
    return res

ADDR_JS = """(async()=>{const k=await import('./keys.js'); const m=await import('./pkg/demo_solflare_browser.js'); await m.default();
 const key=new URL(location.href).searchParams.get('key');
 const r=await (await fetch('test-provider.json?role=sender&key='+encodeURIComponent(key))).json();
 const seed=Uint8Array.from(r.seed.match(/../g).map(h=>parseInt(h,16)));
 const sig=m.bridge_sign(seed,new TextEncoder().encode(k.MESSAGE));
 const id=JSON.parse(m.flow_identity_from_seed(await k.hkdf(sig,'account/%d')));
 return id.address||null;})()"""

def own_address(tab, n):
    return tab.eval(ADDR_JS % n)

def vault():
    d = json.load(open(W / "run/public/demo.json"))["vault"]; return bal(d)

# ---------------- scenarios ----------------
def sc_old():
    """Step 2: OLD stack. One deposit and one v1 private payment; the sender keeps one unspent v1 note (the change)."""
    log("vault lamports before:", vault())
    tab = open_wallet("user", "r1old")
    shield(tab, "0.050")
    log("vault after deposit:", vault())
    send_private(tab, "0.010", "acct:1")
    log("vault after payment:", vault())
    scan(tab, "acct:1"); scan(tab, "acct:0")
    log("vault final:", vault())

def sc_new():
    """Step 4: NEW stack. v2 deposit, transfer to a 2,011-character address, recipient scan, withdrawal, then spend the pre-upgrade v1 note."""
    fresh1 = json.load(open(W / "state/test_pubkeys2.json"))["fresh1"]
    log("vault lamports before:", vault())
    tab = open_wallet("user", "r1new")
    shield(tab, "0.100"); log("vault after v2 deposit:", vault())
    addr = own_address(tab, 1); log("recipient address length:", len(addr), "prefix", addr[:6])
    assert len(addr) == 2011 and addr.startswith("aspis1")
    send_private(tab, "0.050", addr); log("vault after v2 transfer:", vault())
    scan(tab, "acct:1")
    scan(tab, "acct:0")
    assert bal(fresh1) == 0
    send_public(tab, "0.010", fresh1); log("fresh1 balance:", bal(fresh1), "vault:", vault())
    scan(tab, "acct:0")
    send_private(tab, "0.010", addr); log("vault after v1-note spend:", vault())
    scan(tab, "acct:1"); scan(tab, "acct:0")
    log("vault final:", vault())

def try_open(user, tag):
    """Like open_wallet but reports (instead of raising) a page that cannot sync, with the visible page text."""
    shutil.copyfile(W / f"run/private/{user}.key", W / "run/private/user.key.tmp"); os.replace(W / "run/private/user.key.tmp", W / "run/private/user.key")
    key = (W / "run/private/test-provider.enabled").read_text().strip()
    tab = start_chrome(tag, 23100)
    tab.call("Page.navigate", {"url": f"{DEMO}/demo/?provider=test&key={key}&run={tag}"})
    tab.wait_for("document.querySelector('#connect') !== null", 30, "connect button")
    tab.eval("document.querySelector('#connect').click()")
    try: tab.wait_for("window.syncResult", 120, "sync result")
    except Exception as e: log("no sync result in 120s", repr(e)[:100])
    sr = tab.eval("window.syncResult") or {}
    log(f"{tag}: sync error={sr.get('error')!r} status={tab.eval(chr(100)+'ocument.querySelector(\'#status\').textContent')!r} balance={tab.eval('document.querySelector(\'#balance-total\').textContent')!r}")
    if sr.get("error"): log(f"{tag}: page cannot reach a usable state; vault:", vault()); return None
    return tab

def sc_cap():
    """FINDING 1 check: a v2 private transfer through the PATCHED demo server and the FROZEN (unpatched) relayer binary; print where it fails."""
    tab = try_open("user", "r1cap")
    if tab is None: return
    try:
        send_private(tab, "0.005", "acct:1"); log("UNEXPECTED: transfer succeeded")
    except Exception as e: log("v2 transfer through the frozen relayer binary failed as follows:", repr(e)[:300])

def sc_diag():
    """Read-only: connect and print the balance/ledger summary the page reports for acct:0 and acct:1 (no secrets expected; keys only if long)."""
    tab = try_open("user", "r1diag")
    if tab is None: return
    for a in ("acct:0", "acct:1", "acct:2"):
        tab.eval(f"{{window.demoResult=null; const sc=document.querySelector('#scan-select'); sc.value='{a}'; sc.dispatchEvent(new Event('change'));}}")
        res = tab.wait_for("window.demoResult", 300, "scan " + a)
        b = res.get("balance"); l = res.get("ledger")
        notes = [(n.get("value"), "spent" if n.get("spent") else "UNSPENT", n.get("slot")) for n in (b or {}).get("notes", [])]
        log("DIAG", a, "value", res.get("value"), "notes(value,state,slot):", notes, "totals", json.dumps((b or {}).get("totals")), "txs", (b or {}).get("transactions"))

def sc_oldpage():
    """Step 5: OLD page (+ old relayer) against the upgraded Pool: a payment attempt must be refused without a state change.
    Two cases are reported: (a) a fresh load of the old page after v2 transactions exist (cannot sync); (b) a payment attempt when sync is possible."""
    log("vault before:", vault())
    shutil.copyfile(W / "run/private/user.key", W / "run/private/user.key.tmp"); os.replace(W / "run/private/user.key.tmp", W / "run/private/user.key")
    key = (W / "run/private/test-provider.enabled").read_text().strip()
    tab = start_chrome("r1oldpage", 23100)
    tab.call("Page.navigate", {"url": f"{DEMO}/demo/?provider=test&key={key}&run=r1oldpage"})
    tab.wait_for("document.querySelector('#connect') !== null", 30, "connect button")
    tab.eval("document.querySelector('#connect').click()")
    t0 = time.monotonic()
    try:
        tab.wait_for("window.syncResult", 120, "sync result")
        sr = tab.eval("window.syncResult")
        log("OLD PAGE sync result after %.1fs: error=%r" % (time.monotonic() - t0, (sr or {}).get("error")))
    except Exception as e:
        log("OLD PAGE sync produced no result in 120s:", repr(e)[:200])
    log("OLD PAGE visible status text:", repr(tab.eval("document.querySelector('#status').textContent")), "| balance text:", repr(tab.eval("document.querySelector('#balance-total').textContent")),
        "| home visible:", tab.eval("!document.querySelector('#v-home').hidden"), "| connect view visible:", tab.eval("!document.querySelector('#v-connect').hidden"))
    if not tab.eval("window.syncResult && !window.syncResult.error"):
        log("OLD PAGE cannot reach its home view; no payment can be attempted from it. vault after:", vault()); return
    try: send_private(tab, "0.010", "acct:1"); log("UNEXPECTED: old page payment succeeded")
    except Exception as e: log("OLD PAGE payment refused:", repr(e)[:400], "| status text:", tab.eval("document.querySelector('#status').textContent"))
    log("vault after:", vault())

def sc_rollback():
    """Step 6: after rollback to the old ELF, old stack: one payment from the old page; the v2 notes remain in the tree."""
    log("vault before:", vault())
    tab = try_open("user", "r1rollback")
    if tab is None: return
    shield(tab, "0.020")
    send_private(tab, "0.005", "acct:1")
    log("vault after:", vault())


def sc_reenable():
    """Verify page.js fix: after a failed payment and a failed withdrawal, #prove and #withdraw re-enable without any new input event."""
    import subprocess
    fresh1 = json.load(open(W / "state/test_pubkeys2.json"))["fresh1"]
    tab = open_wallet("user", "r1reenable")
    # Stop relayer so submit fails deterministically without any on-chain tx
    subprocess.run(["systemctl", "--user", "stop", "dp-relayer-new.scope"], check=False)
    time.sleep(1)

    # 1. Failed private payment -> #prove must re-enable without firing input
    tab.eval("""(()=>{
      document.querySelector('#open-send').click();
      const s=document.querySelector('#recipient-select'); s.value='acct:1'; s.dispatchEvent(new Event('change'));
      const a=document.querySelector('#pay-amount'); a.value='0.005'; a.dispatchEvent(new Event('input'));
    })()""")
    tab.wait_for("!document.querySelector('#prove').disabled", 15, "prove enabled before failed send")
    tab.eval("window.demoResult=null; document.querySelector('#prove').click()")
    res = tab.wait_for("window.demoResult", 120, "failed payment result")
    log("FAILED PAYMENT demoResult.error:", repr(res.get("error")))
    assert res.get("error"), f"expected payment error with relayer down, got {res}"
    time.sleep(2.0)  # wait past 1500ms view('send') timer
    state_pay = tab.eval("({viewSendVisible: !document.querySelector('#v-send').hidden, proveDisabled: document.querySelector('#prove').disabled, ariaBusy: document.querySelector('#prove').getAttribute('aria-busy')})")
    log("POST-FAILED-PAYMENT UI STATE (no new input):", state_pay)
    assert state_pay["viewSendVisible"] and not state_pay["proveDisabled"] and state_pay["ariaBusy"] is None, f"prove did not re-enable: {state_pay}"

    # 2. Failed public withdrawal -> #withdraw must re-enable without firing input
    tab.eval(f"""(()=>{{
      document.querySelector('#seg-public').click();
      const ds=document.querySelector('#destination-select'); ds.value='paste'; ds.dispatchEvent(new Event('change'));
      const pa=document.querySelector('#paste-address'); pa.value={json.dumps(fresh1)}; pa.dispatchEvent(new Event('input'));
      const a=document.querySelector('#pay-amount'); a.value='0.005'; a.dispatchEvent(new Event('input'));
    }})()""")
    tab.wait_for("!document.querySelector('#withdraw').disabled", 15, "withdraw enabled before failed send")
    tab.eval("window.demoResult=null; document.querySelector('#withdraw').click()")
    res2 = tab.wait_for("window.demoResult", 120, "failed withdrawal result")
    log("FAILED WITHDRAWAL demoResult.error:", repr(res2.get("error")))
    assert res2.get("error"), f"expected withdrawal error with relayer down, got {res2}"
    time.sleep(2.0)
    state_wd = tab.eval("({viewSendVisible: !document.querySelector('#v-send').hidden, withdrawDisabled: document.querySelector('#withdraw').disabled, ariaBusy: document.querySelector('#withdraw').getAttribute('aria-busy')})")
    log("POST-FAILED-WITHDRAWAL UI STATE (no new input):", state_wd)
    assert state_wd["viewSendVisible"] and not state_wd["withdrawDisabled"] and state_wd["ariaBusy"] is None, f"withdraw did not re-enable: {state_wd}"
    log("PAGE_REENABLE_PASS")


def sc_hvzk():
    """devnet-hvzk rehearsal: deposit, two private sends (the second spends the change of the first), recipient scan,
    two equal public withdrawals to two empty accounts, final scans and vault."""
    pk = json.load(open(W / "state/test_pubkeys2.json")); fresh1, fresh2 = pk["fresh1"], pk["fresh2"]
    log("vault lamports before:", vault())
    tab = open_wallet("user", "hvzk")
    shield(tab, "0.100"); log("vault after deposit:", vault())
    send_private(tab, "0.030", "acct:1"); log("vault after private send 1:", vault())
    send_private(tab, "0.020", "acct:1"); log("vault after private send 2:", vault())
    scan(tab, "acct:1"); scan(tab, "acct:0")
    assert bal(fresh1) == 0 and bal(fresh2) == 0
    send_public(tab, "0.010", fresh1); log("fresh1:", bal(fresh1), "vault:", vault())
    send_public(tab, "0.010", fresh2); log("fresh2:", bal(fresh2), "vault:", vault())
    assert bal(fresh1) == 10_000_000 and bal(fresh2) == 10_000_000
    scan(tab, "acct:0"); scan(tab, "acct:1")
    log("balance text:", tab.eval("document.querySelector('#balance-total').textContent"))
    log("vault final:", vault())
    log("HVZK_DRIVE_PASS")

if __name__ == "__main__":
    try:
        globals()["sc_" + sys.argv[1]](*sys.argv[2:])
    finally:
        for p in PROCS:
            try: p.terminate()
            except Exception: pass
