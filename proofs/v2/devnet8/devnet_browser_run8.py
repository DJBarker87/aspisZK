#!/usr/bin/env python3
"""Headless-Chromium run of the Aspis V2 browser wallet (client R16) against the live
V2-PIN-8 devnet pools. Adapted from v2-browser-wallet/v2_wallet_e2e.py, which is not edited.

Uses the wallet's own test signer (the page signs with a throwaway key supplied by the local
demo server) instead of a Solflare extension. Every RPC call of the services and of the page's
/demo/rpc proxy goes through rpc_throttle.py, which forwards to the public devnet endpoint only.

Usage: DEVNET_IDS=ids.json DEVNET_PROXY=http://127.0.0.1:PORT devnet_browser_run8.py <run_dir> <bin_dir> <web_dir> <server_py> <phase> [phase ...]
phases: sol37 sol0 rescan spl37 spl0 drain_sol drain_spl scan_spl
"""
import atexit, json, os, pathlib, subprocess, sys, time, urllib.parse, urllib.request
import websocket

RUN = pathlib.Path(sys.argv[1]).resolve()
BIN = pathlib.Path(sys.argv[2]).resolve()
WEB = pathlib.Path(sys.argv[3]).resolve()
SERVER_PY = pathlib.Path(sys.argv[4]).resolve()
PHASES = sys.argv[5:]
PROXY = os.environ.get("DEVNET_PROXY", "http://127.0.0.1:28999")
CHROME = pathlib.Path.home() / ".cache/ms-playwright/chromium_headless_shell-1228/chrome-headless-shell-linux64/chrome-headless-shell"
IDS = json.loads(pathlib.Path(os.environ["DEVNET_IDS"]).read_text())
POOL_ID, REGISTRY_ID, VERIFIER_ID, UPLOAD_ID = IDS["pool"], IDS["registry"], IDS["verifier"], IDS["upload"]
PUB = json.loads((RUN / "pubkeys.json").read_text())
LOG = RUN / "logs"; LOG.mkdir(exist_ok=True)
OUT = RUN / "results"; OUT.mkdir(exist_ok=True)
(RUN / "rpc-endpoint.txt").write_text(PROXY + "\n")

PROCS = []
def cleanup():
    for p in reversed(PROCS):
        try: p.terminate(); p.wait(timeout=5)
        except Exception:
            try: p.kill()
            except Exception: pass
atexit.register(cleanup)
def stop_proc(p):
    if p in PROCS: PROCS.remove(p)
    try: p.terminate(); p.wait(timeout=8)
    except Exception:
        try: p.kill()
        except Exception: pass

def rpc(method, params=None):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    with urllib.request.urlopen(urllib.request.Request(PROXY, body, {"Content-Type": "application/json"}), timeout=120) as r:
        v = json.load(r)
    if "error" in v: raise RuntimeError(f"RPC {method} error: {v['error']}")
    return v["result"]

B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
def b58dec(s):
    n = 0
    for ch in s: n = n * 58 + B58.index(ch)
    raw = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return b"\0" * (len(s) - len(s.lstrip("1"))) + raw

def expiry_of(t):
    """expiry_slot of the ASQ2 instruction (u32 at statement bytes 312..315, data offset 113+312), or None."""
    try:
        msg = t["transaction"]["message"]
        keys = msg["accountKeys"]
        for ix in msg["instructions"]:
            if keys[ix["programIdIndex"]] == POOL_ID:
                d = b58dec(ix["data"])
                if d[:4] == b"ASQ2":
                    return int.from_bytes(d[425:429], "little")
    except Exception:
        return None
    return None

def tx_info(sig):
    for _ in range(20):
        t = rpc("getTransaction", [sig, {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}])
        if t:
            info = {"slot": t["slot"], "err": t["meta"]["err"], "cu": t["meta"].get("computeUnitsConsumed"), "fee": t["meta"]["fee"]}
            e = expiry_of(t)
            if e is not None:
                info["expiry_slot"] = e; info["slots_before_expiry"] = e - t["slot"]
            return info
        time.sleep(2)
    return None

class CdpTab:
    def __init__(self, ws_url):
        self.ws = websocket.create_connection(ws_url, timeout=1800, suppress_origin=True)
        self.seq = 0; self.exceptions = []
        self.call("Runtime.enable"); self.call("Page.enable")
    def call(self, method, params=None):
        self.seq += 1; sid = self.seq
        self.ws.send(json.dumps({"id": sid, "method": method, "params": params or {}}))
        while True:
            v = json.loads(self.ws.recv())
            if v.get("method") == "Runtime.exceptionThrown":
                self.exceptions.append(v["params"]["exceptionDetails"])
                print("PAGE EXCEPTION:", json.dumps(v["params"]["exceptionDetails"])[:400], flush=True)
            if v.get("id") == sid:
                if "error" in v: raise RuntimeError(f"CDP {method} error: {v['error']}")
                return v["result"]
    def eval(self, expr):
        r = self.call("Runtime.evaluate", {"expression": expr, "awaitPromise": True, "returnByValue": True})
        if "exceptionDetails" in r: raise RuntimeError(f"JS exception: {r['exceptionDetails']}")
        return r.get("result", {}).get("value")
    def wait_for(self, expr, timeout=240, label="condition"):
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline:
            v = self.eval(expr)
            if v: return v
            time.sleep(0.5)
        raise RuntimeError(f"timeout waiting for {label}")
    def close(self):
        try: self.ws.close()
        except Exception: pass

def launch_chrome(prof_dir, cdp_port, log_path):
    proc = subprocess.Popen([str(CHROME), "--no-sandbox", "--disable-gpu", "--no-first-run", "--disable-background-networking",
        "--disable-software-rasterizer", "--disable-dev-shm-usage", f"--user-data-dir={prof_dir}",
        f"--remote-debugging-port={cdp_port}", "about:blank"], stdout=open(log_path, "w"), stderr=subprocess.STDOUT)
    PROCS.append(proc)
    for _ in range(100):
        try:
            tabs = json.load(urllib.request.urlopen(f"http://127.0.0.1:{cdp_port}/json"))
            return proc, CdpTab(next(t for t in tabs if t["type"] == "page")["webSocketDebuggerUrl"])
        except Exception: time.sleep(0.2)
    raise RuntimeError("chrome did not open CDP")

def start_stack(tag, side, fee, port_offset):
    demo = json.loads((RUN / side / "public/demo.json").read_text())
    run_dir = RUN / side
    priv = run_dir / "private"
    is_spl = side == "spl"
    rport, dport = 28791 + port_offset, 28790 + port_offset
    payout = demo["payout_token_account"] if is_spl else PUB["payout"]
    rcfg = RUN / f"relayer-{tag}.json"
    rcfg.write_text(json.dumps({
        "listen": f"127.0.0.1:{rport}", "rpc_url": PROXY, "allow_loopback_http": True,
        "funding_key_path": str(priv / "funding.key"), "pool": POOL_ID, "mint": demo["mint"], "unit": demo["unit"],
        "registry_program": REGISTRY_ID, "verifier": VERIFIER_ID, "upload_program": UPLOAD_ID,
        "payout_account": payout, "fee_table": [[demo["asset_id"], fee, fee]],
        "recovery_directory": str(RUN / "recovery"),
    }, indent=2))
    rproc = subprocess.Popen([str(BIN / "relayer_v2"), str(rcfg)], stdout=open(LOG / f"relayer-{tag}.log", "w"), stderr=subprocess.STDOUT)
    PROCS.append(rproc)
    for _ in range(60):
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{rport}/fees", timeout=2) as r:
                fees = json.load(r)
                assert fees["fee_table"] == [[demo["asset_id"], fee, fee]]; break
        except Exception: time.sleep(0.3)
    else: raise RuntimeError("relayer failed to start")
    procs = [rproc]; cosigner_addr = None
    if is_spl:
        cport = rport + 20
        ccfg = RUN / f"cosigner-{tag}.json"
        ccfg.write_text(json.dumps({"listen": f"127.0.0.1:{cport}", "rpc_url": PROXY, "allow_loopback_http": True,
            "deposit_sponsor_key_path": str(priv / "payer.key"), "pool": POOL_ID, "mint": demo["mint"],
            "asset_id": demo["asset_id"], "unit": demo["unit"]}, indent=2))
        cproc = subprocess.Popen([str(BIN / "cosigner_v2"), str(ccfg)], stdout=open(LOG / f"cosigner-{tag}.log", "w"), stderr=subprocess.STDOUT)
        PROCS.append(cproc); procs.append(cproc)
        for _ in range(60):
            try:
                with urllib.request.urlopen(f"http://127.0.0.1:{cport}/fees", timeout=2) as r:
                    assert "deposit_sponsor" in json.load(r); break
            except Exception: time.sleep(0.3)
        else: raise RuntimeError("cosigner failed to start")
        cosigner_addr = f"127.0.0.1:{cport}"
    rec = RUN / f"receipts-{tag}"; rec.mkdir(mode=0o700, exist_ok=True)
    scfg_obj = {"port": dport, "web": str(WEB), "run": str(run_dir), "rpc_url_file": str(RUN / "rpc-endpoint.txt"),
        "receipts": str(rec), "retain_receipts": True, "relayer": f"127.0.0.1:{rport}", "public_hosts": ["127.0.0.1"],
        "setup_binary": str(BIN / "setup_v2"), "keeper_binary": str(BIN / "keeper_v2"), "cluster": "devnet",
        "limits": {"relay_read": [20000, 40000], "submit": [200, 400], "checkpoint": [200, 400],
                   "rpc": [40000, 80000], "send": [400, 800], "receipt": [1000, 2000]}}
    if cosigner_addr: scfg_obj["cosigner"] = cosigner_addr
    scfg = RUN / f"server-{tag}.json"; scfg.write_text(json.dumps(scfg_obj, indent=2))
    sproc = subprocess.Popen([sys.executable, str(SERVER_PY), str(scfg)], stdout=open(LOG / f"server-{tag}.log", "w"), stderr=subprocess.STDOUT)
    PROCS.append(sproc); procs.append(sproc)
    for _ in range(300):
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{dport}/demo/config.json", timeout=60) as r:
                json.load(r); break
        except Exception: time.sleep(0.5)
    else: raise RuntimeError("demo server failed to start")
    return procs, f"http://127.0.0.1:{dport}", demo

def key_of(side): return (RUN / side / "private/test-provider.enabled").read_bytes().decode().strip()

def connect_tab(tab, base_url, side, run_tag, timeout=900):
    """Phrase (random-seed) key mode: the first connection of a side creates the wallet and stores the 24-word
    phrase in a 0600 file under the run directory; later connections (each stack has its own origin, and the
    fresh-profile rescan has no saved wallet) restore it from that file. The phrase is never printed or logged."""
    t0 = time.monotonic()
    pf = RUN / "keys" / f"phrase-{side}.txt"
    if pf.exists():
        extra = "&keymode=restore&kphrase=" + "+".join(pf.read_text().split())
    else:
        extra = "&keymode=random"
    tab.call("Page.navigate", {"url": f"{base_url}/demo/?provider=test&key={key_of(side)}&run={run_tag}&threads=8&coin=largest{extra}"})
    tab.wait_for("document.querySelector('#connect') !== null", 60, "connect button")
    tab.eval("document.querySelector('#connect').click()")
    try:
        tab.wait_for("window.syncResult && !window.syncResult.error && !document.querySelector('#v-home').hidden", timeout, "connect + initial sync")
    except RuntimeError:
        raise RuntimeError("connect failed: " + json.dumps(tab.eval("({s: window.syncResult, st: document.querySelector('#status')?.textContent})")))
    if not pf.exists():
        ph = tab.eval("window.v2TestPhrase")
        assert ph and len(ph.split()) == 24, "recovery phrase not available"
        fd = os.open(pf, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        with os.fdopen(fd, "w") as f: f.write(ph + "\n")
    assert tab.eval("window.v2KeyMode") == "phrase", "wallet is not in phrase mode"
    return time.monotonic() - t0

def receipt_links(tab):
    return tab.eval("[...document.querySelectorAll('#receipt-sigs a')].map(a=>({label:a.textContent,href:a.href}))") or []

def sig_of(href):
    return href.split("/tx/")[1].split("?")[0]

def finish_op(tab, res, rec):
    links = receipt_links(tab)
    rec["receipt_signatures"] = [{"label": l["label"], "signature": sig_of(l["href"])} for l in links]
    main = next((l for l in links if "Proof verified" in l["label"] or l["label"].startswith("Shield")), None) or (links[0] if links else None)
    if main:
        rec["main_signature"] = sig_of(main["href"]); rec["main_tx"] = tx_info(rec["main_signature"])
    tab.eval("document.querySelector('#receipt-done').click()")
    tab.wait_for("!document.querySelector('#v-home').hidden && !window.__dbg().busy", 120, "home after op")

def pick(res, *keys): return {k: res[k] for k in keys if k in res}

def do_shield(tab, amt, rec):
    tab.eval("document.querySelector('#open-shield').click()")
    tab.eval(f"{{const el=document.querySelector('#deposit-amount'); el.value='{amt}'; el.dispatchEvent(new Event('input'));}}")
    tab.wait_for("!document.querySelector('#deposit').disabled", 30, "shield enabled")
    tab.eval("window.demoResult=null; document.querySelector('#deposit').click()")
    res = tab.wait_for("window.demoResult", 900, f"shield {amt}")
    assert not res.get("error"), f"shield failed: {res}"
    tab.wait_for("!document.querySelector('#v-receipt').hidden", 60, "shield receipt")
    rec.update(pick(res, "compute_units", "step_seconds", "click_seconds", "provider_signatures"))
    finish_op(tab, res, rec); return res

def do_private_send(tab, amt, rec, recipient_value=None, pq_addr=None):
    tab.eval("document.querySelector('#open-send').click()")
    tab.eval("document.querySelector('#seg-private').click()")
    if pq_addr is not None:
        tab.eval("{const rs=document.querySelector('#recipient-select'); rs.value='address'; rs.dispatchEvent(new Event('change'));}")
        tab.eval(f"{{const pa=document.querySelector('#pq-address'); pa.value={json.dumps(pq_addr)}; pa.dispatchEvent(new Event('input'));}}")
        tab.wait_for("!document.querySelector('#pq-fingerprint').hidden", 30, "pq fingerprint")
    else:
        tab.eval(f"{{const rs=document.querySelector('#recipient-select'); rs.value='{recipient_value}'; rs.dispatchEvent(new Event('change'));}}")
    tab.eval(f"{{const el=document.querySelector('#pay-amount'); el.value='{amt}'; el.dispatchEvent(new Event('input'));}}")
    tab.wait_for("!document.querySelector('#prove').disabled", 30, "prove enabled")
    tab.eval("window.demoResult=null; document.querySelector('#prove').click()")
    res = tab.wait_for("window.demoResult", 1500, f"private send {amt}")
    assert not res.get("error"), f"private send failed: {res}"
    assert res["proof_bytes"] == 65372 and res["verify_cu"] <= 1299999
    tab.wait_for("!document.querySelector('#v-receipt').hidden", 60, "private receipt")
    rec.update(pick(res, "proof_seconds", "step_seconds", "click_seconds", "verify_cu", "proof_bytes", "prover_threads", "prover_mode", "rpc_call_methods"))
    finish_op(tab, res, rec); return res

def do_withdraw(tab, amt, dest, rec):
    tab.eval("document.querySelector('#open-send').click()")
    tab.eval("document.querySelector('#seg-public').click()")
    tab.eval("{const ds=document.querySelector('#destination-select'); ds.value='paste'; ds.dispatchEvent(new Event('change'));}")
    tab.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{dest}'; pa.dispatchEvent(new Event('input'));}}")
    tab.eval(f"{{const el=document.querySelector('#pay-amount'); el.value='{amt}'; el.dispatchEvent(new Event('input'));}}")
    tab.wait_for("!document.querySelector('#withdraw').disabled", 30, "withdraw enabled")
    tab.eval("window.demoResult=null; document.querySelector('#withdraw').click()")
    res = tab.wait_for("window.demoResult", 1500, f"withdraw {amt}")
    assert not res.get("error"), f"withdraw failed: {res}"
    assert res["proof_bytes"] == 65372 and res["verify_cu"] <= 1299999
    tab.wait_for("!document.querySelector('#v-receipt').hidden", 60, "withdraw receipt")
    rec.update(pick(res, "proof_seconds", "step_seconds", "click_seconds", "verify_cu", "proof_bytes", "prover_threads", "prover_mode"))
    finish_op(tab, res, rec); return res

def unspent(tab):
    return tab.eval("window.hiddenBalance.notes.filter(n => n.status === 'unspent').map(n => n.value).sort((a,b)=>b-a)")

def scan_account(tab, idx):
    tab.eval(f"{{window.demoResult=null; const sc=document.querySelector('#scan-select'); sc.value='acct:{idx}'; sc.dispatchEvent(new Event('change'));}}")
    return tab.wait_for("window.demoResult", 600, f"scan acct {idx}")

class Report:
    def __init__(self, name):
        self.path = OUT / f"{name}.json"
        self.d = json.loads(self.path.read_text()) if self.path.exists() else {"ops": [], "audits": {}}
    def op(self, **kw):
        kw["utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()); self.d["ops"].append(kw); self.save(); return kw
    def save(self): self.path.write_text(json.dumps(self.d, indent=2))

def lamports(a): return rpc("getBalance", [a, {"commitment": "finalized"}])["value"]
def token_amount(a): return int(rpc("getTokenAccountBalance", [a, {"commitment": "finalized"}])["value"]["amount"])

def phase_sol37():
    rep = Report("sol37"); side = "sol"
    print("load", open("/proc/loadavg").read().strip(), flush=True)
    procs, url, demo = start_stack("sol37", side, 37, 0)
    cproc, tab = launch_chrome(RUN / "prof-sol", 24400, LOG / "chrome-sol.log")
    sync_s = connect_tab(tab, url, side, "sol1"); rep.d["audits"]["first_sync_seconds"] = round(sync_s, 2); rep.save()
    accts = tab.eval("window.v2Accounts"); w2_addr = accts[1]["address"]
    assert w2_addr.startswith("aspis1") and len(w2_addr) == 2024
    rep.d["audits"]["initial_unspent"] = unspent(tab)
    vault0 = lamports(demo["vault"])
    r = rep.op(op="shield_sol", asset="SOL", fee=None, amount_ui="0.3"); do_shield(tab, "0.3", r); rep.save()
    r = rep.op(op="transfer_sol_fee37", asset="SOL", fee=37, amount_ui="0.1", recipient="wallet 2 via aspis1 PQ address"); do_private_send(tab, "0.1", r, pq_addr=w2_addr); rep.save()
    s2 = scan_account(tab, 1)
    rep.d["audits"]["wallet2_scan_after_transfer"] = pick(s2, "value", "error")
    rep.d["audits"]["wallet2_received_text"] = tab.eval("document.querySelector('#received').textContent")
    assert s2.get("value") == 100 and "0.100" in rep.d["audits"]["wallet2_received_text"], s2
    scan_account(tab, 0)
    fresh1 = PUB["fresh1"]
    r = rep.op(op="withdraw_sol_fee37", asset="SOL", fee=37, amount_ui="0.05", destination=fresh1); do_withdraw(tab, "0.05", fresh1, r)
    r["destination_lamports_after"] = lamports(fresh1); assert r["destination_lamports_after"] >= 50_000_000; rep.save()
    tab.eval("document.querySelector('#export-fvk').click()")
    fvk_val = tab.eval("document.querySelector('#keys-out').value")
    assert fvk_val and fvk_val.startswith("aspisfvk2:"), f"bad fvk export: {str(fvk_val)[:30]}"
    fvk_p = RUN / "keys" / "fvk-sol.txt"
    fd = os.open(fvk_p, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w") as f: f.write(fvk_val.strip() + "\n")
    rep.d["audits"]["fvk_exported_prefix"] = fvk_val[:12]
    rep.d["audits"]["unspent_after_sol37"] = unspent(tab)
    rep.d["audits"]["vault_lamports"] = {"before": vault0, "after": lamports(demo["vault"])}
    rep.d["audits"]["rpc_proxy"] = json.load(urllib.request.urlopen(PROXY)); rep.save()
    tab.close(); stop_proc(cproc)
    for p in procs: stop_proc(p)

def phase_sol0():
    rep = Report("sol0"); side = "sol"
    print("load", open("/proc/loadavg").read().strip(), flush=True)
    procs, url, demo = start_stack("sol0", side, 0, 2)
    cproc, tab = launch_chrome(RUN / "prof-sol", 24401, LOG / "chrome-sol0.log")
    connect_tab(tab, url, side, "sol0")
    before = unspent(tab)
    r = rep.op(op="shield_sol_2", asset="SOL", fee=None, amount_ui="0.1"); do_shield(tab, "0.1", r); rep.save()
    r = rep.op(op="transfer_sol_fee0", asset="SOL", fee=0, amount_ui="0.02", recipient="wallet 2 (account 1)"); do_private_send(tab, "0.02", r, recipient_value="acct:1"); rep.save()
    fresh2 = PUB["fresh2"]
    r = rep.op(op="withdraw_sol_fee0", asset="SOL", fee=0, amount_ui="0.03", destination=fresh2); do_withdraw(tab, "0.03", fresh2, r)
    r["destination_lamports_after"] = lamports(fresh2); assert r["destination_lamports_after"] >= 30_000_000; rep.save()
    final = unspent(tab)
    rep.d["audits"]["unspent_before"] = before; rep.d["audits"]["unspent_final_main"] = final
    # received notes of wallet 2 for the rescan comparison
    s2 = scan_account(tab, 1)
    rep.d["audits"]["wallet2_unspent_final"] = unspent(tab)
    rep.d["audits"]["wallet2_scan"] = pick(s2, "value", "error")
    scan_account(tab, 0)
    rep.d["audits"]["opfs"] = tab.eval("""(async()=>{const root=await navigator.storage.getDirectory();let hasV1=false;try{await root.getDirectoryHandle('aspis-rpc-bridge');hasV1=true}catch{}
      const dir=await root.getDirectoryHandle('aspis-v2-rpc-bridge');const text=await(await(await dir.getFileHandle('ledger.jsonl')).getFile()).text();
      let session=0,pk=0,ps=0,enc=0;for(const line of text.split('\\n').filter(Boolean)){const row=JSON.parse(line);if(row.entry?.kind==='session')session++;if(row.entry?.kind==='enc-data')enc++;
      if(row.entry?.kind==='data'){const s=JSON.stringify(row.entry.value||'');if(s.includes('"key":'))pk++;if(s.includes('"salt":'))ps++;}}
      return {hasV1,sessionRows:session,plaintextKey:pk,plaintextSalt:ps,encRows:enc};})()""")
    rep.save()
    tab.close(); stop_proc(cproc)
    for p in procs: stop_proc(p)

def phase_rescan():
    rep = Report("rescan"); side = "sol"
    prev = json.loads((OUT / "sol0.json").read_text())["audits"]
    procs, url, demo = start_stack("rescan", side, 0, 4)
    shutil_prof = RUN / f"prof-fresh-{int(time.time())}"
    cproc, tab = launch_chrome(shutil_prof, 24402, LOG / "chrome-fresh.log")
    secs = connect_tab(tab, url, side, "fresh")
    got = unspent(tab)
    rep.d["audits"]["fresh_profile"] = True
    rep.d["audits"]["rescan_seconds_connect_and_sync"] = round(secs, 2)
    rep.d["audits"]["main_unspent_rescan"] = got
    rep.d["audits"]["main_unspent_expected"] = prev["unspent_final_main"]
    rep.d["audits"]["main_match"] = sorted(got) == sorted(prev["unspent_final_main"])
    t0 = time.monotonic(); s2 = scan_account(tab, 1)
    rep.d["audits"]["wallet2_scan_seconds"] = round(time.monotonic() - t0, 2)
    rep.d["audits"]["wallet2_unspent_rescan"] = unspent(tab)
    rep.d["audits"]["wallet2_match"] = sorted(unspent(tab)) == sorted(prev["wallet2_unspent_final"])
    rep.d["audits"]["dupnf_warning_hidden"] = tab.eval("document.querySelector('#dupnf-warning').hidden")
    rep.save()
    tab.close(); stop_proc(cproc)
    for p in procs: stop_proc(p)
    assert rep.d["audits"]["main_match"] and rep.d["audits"]["wallet2_match"], rep.d["audits"]

def phase_spl(tag, fee, offset, ops):
    rep = Report(tag); side = "spl"
    print("load", open("/proc/loadavg").read().strip(), flush=True)
    procs, url, demo = start_stack(tag, side, fee, offset)
    cproc, tab = launch_chrome(RUN / "prof-spl", 24410 + offset, LOG / f"chrome-{tag}.log")
    connect_tab(tab, url, side, tag)
    vault0 = token_amount(demo["vault"])
    for o in ops:
        if o[0] == "shield":
            r = rep.op(op="shield_spl", asset="SPL", fee=None, amount_ui=o[1]); do_shield(tab, o[1], r)
        elif o[0] == "transfer":
            r = rep.op(op=f"transfer_spl_fee{fee}", asset="SPL", fee=fee, amount_ui=o[1], recipient="wallet 2 (account 1)"); do_private_send(tab, o[1], r, recipient_value="acct:1")
        elif o[0] == "withdraw":
            dest = demo[o[2]]
            r = rep.op(op=f"withdraw_spl_fee{fee}", asset="SPL", fee=fee, amount_ui=o[1], destination=dest); before = token_amount(dest)
            do_withdraw(tab, o[1], dest, r); r["destination_raw_delta"] = token_amount(dest) - before
        rep.save()
    if tag == "spl37":
        tab.eval("document.querySelector('#export-fvk').click()")
        fvk_val = tab.eval("document.querySelector('#keys-out').value")
        assert fvk_val and fvk_val.startswith("aspisfvk2:"), f"bad spl fvk export: {str(fvk_val)[:30]}"
        fvk_p = RUN / "keys" / "fvk-spl.txt"
        fd = os.open(fvk_p, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        with os.fdopen(fd, "w") as f: f.write(fvk_val.strip() + "\n")
        rep.d["audits"]["fvk_exported_prefix"] = fvk_val[:12]
    rep.d["audits"]["unspent_final_main"] = unspent(tab)
    rep.d["audits"]["vault_raw"] = {"before": vault0, "after": token_amount(demo["vault"])}
    rep.save()
    tab.close(); stop_proc(cproc)
    for p in procs: stop_proc(p)

def phase_drain(side, tag, offset, dest_key):
    """Withdraw every remaining unspent note of account 0 at fee 0 so the pool does not keep run funds."""
    rep = Report(tag)
    procs, url, demo = start_stack(tag, side, 0, offset)
    cproc, tab = launch_chrome(RUN / f"prof-{side}", 24420 + offset, LOG / f"chrome-{tag}.log")
    connect_tab(tab, url, side, tag)
    notes = unspent(tab); rep.d["audits"]["unspent_before_drain"] = notes; rep.save()
    dest = demo[dest_key] if side == "spl" else PUB[dest_key]
    for v in notes:
        amt = f"{v / 1000:.3f}"
        r = rep.op(op=f"drain_{side}_fee0", asset=side.upper(), fee=0, amount_ui=amt, destination=dest)
        try:
            do_withdraw(tab, amt, dest, r)
        except Exception as e:
            r["error"] = str(e)[:500]; rep.save(); break
        rep.save()
    rep.d["audits"]["unspent_after_drain"] = unspent(tab); rep.save()
    tab.close(); stop_proc(cproc)
    for p in procs: stop_proc(p)

def phase_scan_spl():
    """Scan the SPL pool from a fresh Chromium profile and read the note delivered to account 1."""
    rep = Report("scan_spl")
    procs, url, demo = start_stack("scan_spl", "spl", 0, 14)
    cproc, tab = launch_chrome(RUN / f"prof-spl-fresh-{int(time.time())}", 24440, LOG / "chrome-scan-spl.log")
    secs = connect_tab(tab, url, "spl", "scanspl")
    rep.d["audits"]["main_unspent"] = unspent(tab); rep.d["audits"]["connect_seconds"] = round(secs, 2)
    t0 = time.monotonic(); s2 = scan_account(tab, 1)
    rep.d["audits"]["wallet2_scan"] = pick(s2, "value", "error"); rep.d["audits"]["wallet2_scan_seconds"] = round(time.monotonic() - t0, 2)
    rep.d["audits"]["wallet2_received_text"] = tab.eval("document.querySelector('#received').textContent")
    rep.d["audits"]["wallet2_unspent"] = unspent(tab); rep.save()
    tab.close(); stop_proc(cproc)
    for p in procs: stop_proc(p)


def phase_watch_fvk(side, tag, offset, prev_file):
    """Fresh Chromium profile opened in watch-only mode from an exported aspisfvk2: viewing key.
    Verifies payment visibility, nullifier-based spend detection, v4 address issuing, and spend refusal."""
    rep = Report(tag)
    prev = json.loads((OUT / prev_file).read_text())["audits"]
    fvk_str = (RUN / "keys" / f"fvk-{side}.txt").read_text().strip()
    assert fvk_str.startswith("aspisfvk2:")
    procs, url, demo = start_stack(tag, side, 0, offset)
    prof = RUN / f"prof-watch-{side}-{int(time.time())}"
    cproc, tab = launch_chrome(prof, 24450 + offset, LOG / f"chrome-{tag}.log")
    t0 = time.monotonic()
    q = urllib.parse.quote(fvk_str, safe="")
    tab.call("Page.navigate", {"url": f"{url}/demo/?provider=test&key={key_of(side)}&run=watch{side}&threads=8&coin=largest&keymode=watch&kivk={q}"})
    tab.wait_for("document.querySelector('#connect') !== null", 60, "connect button")
    tab.eval("document.querySelector('#connect').click()")
    try:
        tab.wait_for("window.syncResult && !window.syncResult.error && !document.querySelector('#v-home').hidden", 900, "watch connect + sync")
    except RuntimeError:
        raise RuntimeError("watch connect failed: " + json.dumps(tab.eval("({s: window.syncResult, st: document.querySelector('#status')?.textContent})")))
    sync_s = round(time.monotonic() - t0, 2)
    mode = tab.eval("window.v2KeyMode")
    assert mode == "watch", f"expected watch mode, got {mode}"
    got_unspent = unspent(tab)
    got_spent = tab.eval("window.hiddenBalance.notes.filter(n => n.status === 'spent' || n.spent).map(n => n.value).sort((a,b)=>b-a)")
    spent_status = tab.eval("window.hiddenBalance.spent_status || null")
    bal_text = tab.eval("document.querySelector('#balance-total').textContent")
    open_shield_hidden = tab.eval("document.querySelector('#open-shield').hidden")
    open_send_hidden = tab.eval("document.querySelector('#open-send').hidden")
    keys_note = tab.eval("document.querySelector('#keys-note').textContent")
    # Issue a receiving address k=0 from watch-only FVK
    tab.eval("document.querySelector('#issue-address').click()")
    issued = tab.eval("window.v2Issued")
    assert issued and len(issued) >= 1 and issued[0]["address"].startswith("aspis1") and len(issued[0]["address"]) == 2024, issued
    # Attempt to spend from watch-only profile (must be rejected; vault unchanged)
    vault_before = lamports(demo["vault"]) if side == "sol" else token_amount(demo["vault"])
    refusals = {}
    for btn_id, label in (("#deposit", "deposit"), ("#prove", "payment"), ("#withdraw", "withdrawal")):
        tab.eval(f"{{window.demoResult = null; const b = document.querySelector('{btn_id}'); b.disabled = false; b.click();}}")
        time.sleep(0.3)
        res = tab.eval("window.demoResult")
        assert res and res.get("error") == "watch-only wallet cannot spend", f"watch-only {label} not refused: {res}"
        refusals[label] = res
    vault_after = lamports(demo["vault"]) if side == "sol" else token_amount(demo["vault"])
    assert vault_after == vault_before, f"vault changed during watch-only spend attempts: {vault_before} -> {vault_after}"
    expected_unspent = sorted(prev["unspent_final_main"])
    unspent_match = sorted(got_unspent) == expected_unspent
    rep.d["audits"] = {
        "fresh_profile": True,
        "key_mode": mode,
        "sync_seconds": sync_s,
        "balance_text": bal_text,
        "unspent_notes": got_unspent,
        "expected_unspent_notes": prev["unspent_final_main"],
        "unspent_match": unspent_match,
        "spent_notes": got_spent,
        "spent_notes_count": len(got_spent),
        "spent_status": spent_status,
        "open_shield_hidden": open_shield_hidden,
        "open_send_hidden": open_send_hidden,
        "keys_note": keys_note,
        "issued_address_prefix": issued[0]["address"][:16],
        "issued_address_len": len(issued[0]["address"]),
        "spend_refusals": refusals,
        "vault_unchanged": vault_after == vault_before,
        "page_exceptions": len(tab.exceptions),
    }
    rep.save()
    tab.close(); stop_proc(cproc)
    for p in procs: stop_proc(p)
    assert unspent_match, f"watch-only unspent mismatch: {got_unspent} vs {expected_unspent}"
    assert len(got_spent) > 0, "watch-only FVK must detect spent notes by nullifier"
    assert open_shield_hidden and open_send_hidden, "send/shield buttons must be hidden in watch-only mode"

for ph in PHASES:
    print("=== PHASE", ph, flush=True); t0 = time.monotonic()
    if ph == "sol37": phase_sol37()
    elif ph == "sol0": phase_sol0()
    elif ph == "rescan": phase_rescan()
    elif ph == "spl37": phase_spl("spl37", 37, 6, [("shield", "1"), ("transfer", "0.3"), ("withdraw", "0.2", "dest1_token_account")])
    elif ph == "spl0": phase_spl("spl0", 0, 8, [("withdraw", "0.1", "dest2_token_account")])
    elif ph == "scan_spl": phase_scan_spl()
    elif ph == "drain_sol": phase_drain("sol", "drain_sol", 10, "fresh2")
    elif ph == "drain_spl": phase_drain("spl", "drain_spl", 12, "dest2_token_account")
    elif ph == "watch_fvk": phase_watch_fvk("sol", "watch_fvk", 16, "sol0.json")
    elif ph == "watch_fvk_spl": phase_watch_fvk("spl", "watch_fvk_spl", 18, "spl0.json")
    else: raise SystemExit("unknown phase " + ph)
    print(f"=== PHASE {ph} done in {time.monotonic()-t0:.1f}s", flush=True)
