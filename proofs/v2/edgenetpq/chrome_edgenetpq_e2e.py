#!/usr/bin/env python3
"""Headless Chromium end-to-end ML-DSA-44 browser wallet payment on Edgenet.

Drives the overlaid V2-PIN-8 / R16 browser WebAssembly wallet (`v2-browser-wallet`)
against the all-ML-DSA-44 SOL pool on Edgenet through `demo_server_v2.py`, ML-DSA-44
`relayer_v2`, and ML-DSA-44 `keeper_v2`:
  1. Connects the ML-DSA-44 test provider (fee payer = ML-DSA-44 user wallet) in recovery-phrase mode.
  2. Executes a browser-signed ML-DSA-44 Solana v2 deposit (500 units = 0.5 SOL).
  3. Verifies WASM ML-DSA-44 staging-chunk signing (`bridge_sign_staging_chunk`, 4,200 B chunk).
  4. Executes a browser WASM-proved private transfer (150 units, fee 37) with SharedArrayBuffer
     multi-threaded proving, 16-chunk ML-DSA-44 v2 staging, and atomic `[ASC8, ASQ2]` settlement.
  5. Wire-audits every finalized transaction on Edgenet at `maxSupportedTransactionVersion: 2`,
     asserting version == 2, 100% scheme 0x01 (ML-DSA-44), and zero Ed25519 signers.

Usage:
  chrome_edgenetpq_e2e.py WORK_DIR BIN_DIR PQ_OPS_BIN CHROME_BIN WEB_DIR DEMO_SERVER_PY RPC_URL_FILE GENESIS POOL REGISTRY VERIFIER UPLOAD CARRIER OUT_JSON
"""
import atexit, base64, hashlib, json, os, pathlib, shutil, struct, subprocess, sys, time, urllib.request
import websocket

W = pathlib.Path(sys.argv[1]).resolve()
BIN = pathlib.Path(sys.argv[2]).resolve()
PQ_OPS = pathlib.Path(sys.argv[3]).resolve()
CHROME = pathlib.Path(sys.argv[4]).resolve()
WEB_DIR = pathlib.Path(sys.argv[5]).resolve()
DEMO_SERVER = pathlib.Path(sys.argv[6]).resolve()
RPC_FILE = pathlib.Path(sys.argv[7]).resolve()
GENESIS, POOL, REGISTRY, VERIFIER, UPLOAD, CARRIER = sys.argv[8:14]
OUT = pathlib.Path(sys.argv[14]).resolve()
RPC_URL = RPC_FILE.read_text().strip()

RUN = W / "browser_e2e"
PRIV = W / "private"
PROCS = []


def cleanup():
    for p in reversed(PROCS):
        try:
            p.terminate()
            p.wait(timeout=5)
        except Exception:
            try:
                p.kill()
            except Exception:
                pass


atexit.register(cleanup)


def rpc(method, params=None):
    for k in range(6):
        try:
            body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
            req = urllib.request.Request(RPC_URL, body, {"Content-Type": "application/json"})
            with urllib.request.urlopen(req, timeout=60) as r:
                v = json.load(r)
            if "error" in v:
                raise RuntimeError(f"RPC {method}: {v['error']}")
            return v["result"]
        except RuntimeError:
            raise
        except Exception:
            time.sleep(1 + k)
    raise RuntimeError(f"RPC {method} failed")


def pq_pubkey(name):
    return subprocess.run(
        [str(PQ_OPS), "pubkey", str(PRIV / f"{name}.key")],
        capture_output=True, text=True, check=True,
    ).stdout.strip()


def parse_v2_wire(raw: bytes):
    assert raw[0] == 0x82, f"not v2 tx: prefix=0x{raw[0]:02x}"
    num_req, num_ro_s, num_ro_u = raw[1], raw[2], raw[3]
    mask = struct.unpack_from("<I", raw, 4)[0]
    pos = 4 + 4 + 32
    ix_count, key_count = raw[pos], raw[pos + 1]
    pos += 2 + key_count * 32
    if (mask & 0x03) == 0x03:
        pos += 8
    if mask & 0x04:
        pos += 4
    if mask & 0x08:
        pos += 4
    if mask & 0x10:
        pos += 4
    hdrs = []
    for _ in range(ix_count):
        pidx, acnt, dlen = struct.unpack_from("<BBH", raw, pos)
        pos += 4
        hdrs.append((pidx, acnt, dlen))
    for _, acnt, dlen in hdrs:
        pos += acnt + dlen
    msg_len = pos
    schemes = []
    for _ in range(num_req):
        sc = raw[pos]
        pos += 1
        schemes.append(sc)
        if sc == 0x00:
            pos += 64
        elif sc == 0x01:
            pos += 1 + 1312 + 2420
        else:
            raise AssertionError(f"unknown scheme 0x{sc:02x}")
    assert pos == len(raw), f"wire trailing bytes: {pos} != {len(raw)}"
    return {
        "version": 2,
        "wire_bytes": len(raw),
        "message_bytes": msg_len,
        "signature_bytes": len(raw) - msg_len,
        "signer_count": num_req,
        "schemes": schemes,
        "all_mldsa44": all(s == 0x01 for s in schemes),
        "ed25519_signers": sum(1 for s in schemes if s == 0x00),
    }


def inspect_tx(sig: str):
    for _ in range(40):
        txj = rpc("getTransaction", [sig, {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 2}])
        txb = rpc("getTransaction", [sig, {"encoding": "base64", "commitment": "finalized", "maxSupportedTransactionVersion": 2}])
        if txj and txb and txj.get("meta") is not None:
            assert txj["meta"]["err"] is None, f"tx err {sig}: {txj['meta']['err']}"
            assert txj["version"] == 2, f"tx {sig} version={txj['version']}"
            raw = base64.b64decode(txb["transaction"][0])
            w = parse_v2_wire(raw)
            assert w["all_mldsa44"] and w["ed25519_signers"] == 0, f"non-ML-DSA-44 signer in {sig}: {w}"
            return txj, w
        time.sleep(1.5)
    raise RuntimeError(f"tx {sig} not finalized")


B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def un58(s):
    n = 0
    for c in s:
        n = n * 58 + B58.index(c)
    raw = n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b""
    return b"\0" * (len(s) - len(s.lstrip("1"))) + raw


class CdpTab:
    def __init__(self, ws_url):
        self.ws = websocket.create_connection(ws_url, timeout=900, suppress_origin=True)
        self.seq = 0
        self.exceptions = []
        self.console = []
        self.call("Runtime.enable")
        self.call("Page.enable")

    def call(self, method, params=None):
        self.seq += 1
        sid = self.seq
        self.ws.send(json.dumps({"id": sid, "method": method, "params": params or {}}))
        while True:
            v = json.loads(self.ws.recv())
            if v.get("method") == "Runtime.exceptionThrown":
                self.exceptions.append(v["params"]["exceptionDetails"])
                print("PAGE EXCEPTION:", json.dumps(v["params"]["exceptionDetails"])[:400], flush=True)
            elif v.get("method") == "Runtime.consoleAPICalled":
                args = [a.get("value", a.get("description", "")) for a in v["params"].get("args", [])]
                self.console.append(" ".join(str(x) for x in args))
            if v.get("id") == sid:
                if "error" in v:
                    raise RuntimeError(f"CDP {method} error: {v['error']}")
                return v["result"]

    def eval(self, expr):
        r = self.call("Runtime.evaluate", {"expression": expr, "awaitPromise": True, "returnByValue": True})
        if "exceptionDetails" in r:
            raise RuntimeError(f"JS exception: {r['exceptionDetails']}")
        return r.get("result", {}).get("value")

    def wait_for(self, expr, timeout=240, label="condition"):
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline:
            v = self.eval(expr)
            if v:
                return v
            time.sleep(0.3)
        st = self.eval("document.querySelector('#status')?.textContent || ''")
        raise RuntimeError(f"timeout waiting for {label}; status={st!r} exceptions={self.exceptions[-2:]}")

    def close(self):
        try:
            self.ws.close()
        except Exception:
            pass


def main():
    if RUN.exists():
        shutil.rmtree(RUN)
    (RUN / "public").mkdir(parents=True)
    (RUN / "private").mkdir(mode=0o700, parents=True)
    (RUN / "receipts").mkdir(mode=0o700, parents=True)

    # Prepare demo.json & private keys for demo_server_v2.py
    demo = json.loads((W / "rec-sol/demo.json").read_text())
    demo.setdefault("display", {"symbol": "SOL", "per": 1000, "unit": demo["unit"], "decimals": 3})
    demo.setdefault("domain", "8200b5a37070e66283f8e05197534257ec9abe2c80b761bb1b6167e681ed9d64")
    demo.setdefault("genesis_hash", GENESIS)
    (RUN / "public/demo.json").write_text(json.dumps(demo, indent=2))
    for k in ("payer", "funding", "user"):
        shutil.copy2(PRIV / f"{k}.key", RUN / f"private/{k}.key")
    test_key = base64.urlsafe_b64encode(os.urandom(18)).decode().rstrip("=")
    fd = os.open(RUN / "private/test-provider.enabled", os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(test_key.encode())

    payout = pq_pubkey("payout")
    user_pk = pq_pubkey("user")

    relayer_port = 29481
    demo_port = 29480
    cdp_port = 29485

    # 1. Start ML-DSA-44 relayer_v2
    rcfg = RUN / "relayer.json"
    rcfg.write_text(json.dumps({
        "listen": f"127.0.0.1:{relayer_port}",
        "rpc_url": RPC_URL,
        "allow_loopback_http": True,
        "funding_key_path": str(PRIV / "funding.key"),
        "pool": POOL,
        "mint": demo["mint"],
        "unit": demo["unit"],
        "registry_program": REGISTRY,
        "verifier": VERIFIER,
        "upload_program": UPLOAD,
        "payout_account": payout,
        "fee_table": [[demo["asset_id"], 37, 37]],
    }))
    rlog = open(RUN / "relayer.log", "w")
    PROCS.append(subprocess.Popen([str(BIN / "relayer_v2"), str(rcfg)], stdout=rlog, stderr=subprocess.STDOUT))
    for _ in range(60):
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{relayer_port}/fees", timeout=2) as r:
                json.load(r)
                break
        except Exception:
            time.sleep(0.3)
    else:
        raise RuntimeError("relayer_v2 did not start")

    # 2. Start demo_server_v2.py
    scfg = RUN / "server.json"
    scfg.write_text(json.dumps({
        "port": demo_port,
        "web": str(WEB_DIR),
        "run": str(RUN),
        "rpc_url_file": str(RPC_FILE),
        "receipts": str(RUN / "receipts"),
        "relayer": f"127.0.0.1:{relayer_port}",
        "keeper_binary": str(BIN / "keeper_v2"),
        "setup_binary": str(BIN / "setup_v2"),
        "public_hosts": ["127.0.0.1", "localhost"],
        "cluster": "edgenet",
        "coop_coep": True,
        "retain_receipts": True,
        "limits": {
            "rpc": [10000, 10000],
            "send": [500, 500],
            "submit": [500, 500],
            "prepare": [500, 500],
            "facts": [500, 500],
            "relay_read": [5000, 5000],
            "checkpoint": [500, 500],
            "receipt": [500, 500],
        },
    }))
    slog = open(RUN / "server.log", "w")
    PROCS.append(subprocess.Popen([sys.executable, "-B", str(DEMO_SERVER), str(scfg)], stdout=slog, stderr=subprocess.STDOUT))
    for _ in range(60):
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{demo_port}/demo/config.json", timeout=5) as r:
                cfg_chk = json.load(r)
                assert cfg_chk["deployment"]["pool"] == POOL
                break
        except Exception:
            time.sleep(0.5)
    else:
        raise RuntimeError("demo_server_v2 did not start")

    # 3. Launch headless Chromium
    prof = RUN / "chrome_profile"
    prof.mkdir(parents=True, exist_ok=True)
    clog = open(RUN / "chrome.log", "w")
    PROCS.append(subprocess.Popen([
        str(CHROME),
        "--headless=new",
        "--no-sandbox",
        "--disable-gpu",
        "--no-first-run",
        "--disable-background-networking",
        "--disable-software-rasterizer",
        "--disable-dev-shm-usage",
        f"--user-data-dir={prof}",
        f"--remote-debugging-port={cdp_port}",
        "about:blank",
    ], stdout=clog, stderr=subprocess.STDOUT))
    tab = None
    for _ in range(100):
        try:
            tabs = json.load(urllib.request.urlopen(f"http://127.0.0.1:{cdp_port}/json"))
            tab_info = next(t for t in tabs if t["type"] == "page")
            tab = CdpTab(tab_info["webSocketDebuggerUrl"])
            break
        except Exception:
            time.sleep(0.25)
    assert tab is not None, "chrome did not open CDP"

    try:
        url = f"http://127.0.0.1:{demo_port}/demo/?provider=test&key={test_key}&keymode=random&run=pqbrowser1&threads=8"
        tab.call("Page.navigate", {"url": url})
        tab.wait_for("!!document.querySelector('#connect') && typeof window.__dbg === 'function'", timeout=30, label="page load")
        cross_isolated = tab.eval("self.crossOriginIsolated === true && typeof SharedArrayBuffer === 'function'")
        ua = tab.eval("navigator.userAgent")
        print(f"Chrome ready: crossOriginIsolated={cross_isolated} ua={ua}", flush=True)

        # Connect ML-DSA-44 test wallet
        tab.eval("document.querySelector('#connect').click()")
        tab.wait_for("Array.isArray(window.v2Accounts) && window.v2Accounts.length >= 2", timeout=90, label="connect")
        tab.wait_for("!document.querySelector('#balance-total').dataset.syncing", timeout=120, label="initial balance sync")
        print("Connected ML-DSA-44 wallet & synced balance", flush=True)

        # Check WASM ML-DSA-44 staging-chunk signing in browser context
        staging_self_test = tab.eval(f"""(async () => {{
          const mod = await import('./pkg/v2_browser_wallet.js');
          const { '{' } getWasmModule { '}' } = await import('./flow-worker.js');
          await mod.default({{ module_or_path: await getWasmModule() }});
          const seed = new Uint8Array(32).fill(0x42);
          const pseed = new Uint8Array(32).fill(0x33);
          const chunk = new Uint8Array(4200).fill(0xab);
          const res = JSON.parse(mod.bridge_sign_staging_chunk(
            seed, {json.dumps(UPLOAD)}, {json.dumps(demo["pool_account"])}, pseed, 0, chunk,
            "11111111111111111111111111111111"
          ));
          const wire = Uint8Array.from(res.wire.match(/../g), h => parseInt(h, 16));
          const msg = wire.subarray(0, res.message_bytes);
          const sig = wire.subarray(res.message_bytes);
          res.verified = mod.bridge_verify(res.signer, msg, sig);
          res.prefix_hex = '0x' + msg[0].toString(16);
          res.scheme_hex = '0x' + sig[0].toString(16);
          delete res.wire;
          return res;
        }})()""")
        print("Browser WASM staging self-test:", json.dumps(staging_self_test), flush=True)
        assert staging_self_test["verified"] is True
        assert staging_self_test["wire_bytes"] <= 8192
        assert staging_self_test["signature_bytes"] == 3734

        # Step A: Browser-signed ML-DSA-44 v2 Deposit (500 units = 0.500 SOL)
        tab.eval("""(() => {
          document.querySelector('#open-shield').click();
          const inp = document.querySelector('#deposit-amount');
          inp.value = '0.500';
          inp.dispatchEvent(new Event('input', {bubbles: true}));
        })()""")
        tab.wait_for("!document.querySelector('#deposit').disabled", timeout=15, label="deposit enabled")
        t_dep0 = time.monotonic()
        tab.eval("document.querySelector('#deposit').click()")
        dep_res = tab.wait_for("window.flowResults && window.flowResults.deposit", timeout=180, label="browser deposit")
        dep_wall = round(time.monotonic() - t_dep0, 3)
        print("Browser deposit result:", json.dumps(dep_res)[:500], flush=True)
        assert not dep_res.get("error"), dep_res
        assert dep_res.get("format") == "v2", dep_res

        # Dismiss receipt back to home and wait for balance sync
        tab.eval("document.querySelector('#receipt-done').click()")
        time.sleep(2)
        tab.wait_for("!window.__dbg().busy && window.hiddenBalance && window.hiddenBalance.notes && window.hiddenBalance.notes.length > 0", timeout=120, label="post-deposit balance")

        # Step B: Browser WASM-proved Private Transfer (150 units = 0.150 SOL, fee 37 = 0.037 SOL)
        tab.eval("""(() => {
          document.querySelector('#open-send').click();
          const inp = document.querySelector('#pay-amount');
          inp.value = '0.150';
          inp.dispatchEvent(new Event('input', {bubbles: true}));
        })()""")
        tab.wait_for("!document.querySelector('#prove').disabled", timeout=15, label="prove enabled")
        t_pay0 = time.monotonic()
        tab.eval("document.querySelector('#prove').click()")
        pay_res = tab.wait_for("window.flowResults && window.flowResults.payment", timeout=240, label="browser payment")
        pay_wall = round(time.monotonic() - t_pay0, 3)
        print("Browser payment result:", json.dumps(pay_res)[:600], flush=True)
        assert not pay_res.get("error"), pay_res
        assert pay_res.get("proof_bytes") == 65372, pay_res

        # Give relayer Stage 4 close + sweep a few seconds to finalize
        time.sleep(10)

        # Wire-audit every finalized transaction on Edgenet
        dep_sig = dep_res["signature"]
        dep_txj, dep_w = inspect_tx(dep_sig)
        verify_sig = pay_res["verify_sig"]
        if not verify_sig:
            marker = pay_res["settlement"]["marker"]
            sigs = [s for s in rpc("getSignaturesForAddress", [marker, {"commitment": "finalized"}]) if s["err"] is None]
            verify_sig = sigs[0]["signature"]
        ver_txj, ver_w = inspect_tx(verify_sig)
        vkeys = ver_txj["transaction"]["message"]["accountKeys"]
        vixs = ver_txj["transaction"]["message"]["instructions"]
        carrier_pos = [i for i, ix in enumerate(vixs) if vkeys[ix["programIdIndex"]] == CARRIER]
        assert len(carrier_pos) == 1
        cdata = un58(vixs[carrier_pos[0]]["data"])

        # Audit all relayer lifecycle txs via ephemeral base_pk (vkeys[0])
        base_pk = vkeys[0]
        base_sigs = rpc("getSignaturesForAddress", [base_pk, {"commitment": "finalized"}])
        upload_txs = []
        fund_tx = None
        close_tx = None
        sweep_tx = None
        for bs in base_sigs:
            bsig = bs["signature"]
            if bsig == verify_sig or bs["err"] is not None:
                continue
            btxj, bw = inspect_tx(bsig)
            bkeys = btxj["transaction"]["message"]["accountKeys"]
            bixs = btxj["transaction"]["message"]["instructions"]
            progs = [bkeys[x["programIdIndex"]] for x in bixs]
            entry = {
                "signature": bsig,
                "slot": btxj["slot"],
                "cu": btxj["meta"]["computeUnitsConsumed"],
                "fee": btxj["meta"]["fee"],
                **bw,
            }
            if len(bixs) == 1 and progs[0] == UPLOAD:
                ixd = un58(bixs[0]["data"])
                if ixd and ixd[0] == 1:
                    upload_txs.append(entry)
                else:
                    close_tx = entry
            elif UPLOAD in progs:
                close_tx = entry
            elif bw["signer_count"] == 2:
                fund_tx = entry
            else:
                sweep_tx = entry

        all_txs = [dep_w, ver_w] + ([fund_tx] if fund_tx else []) + upload_txs + ([close_tx] if close_tx else []) + ([sweep_tx] if sweep_tx else [])
        assert all(x["all_mldsa44"] and x["ed25519_signers"] == 0 and x["version"] == 2 for x in all_txs)

        report = {
            "label": "V2-PIN-8-EDGENET-PQ2 browser WebAssembly headless Chromium payment",
            "user_agent": ua,
            "cross_origin_isolated": cross_isolated,
            "connected_mldsa44_address": user_pk,
            "wasm_staging_chunk_4200_test": staging_self_test,
            "deposit": {
                "signature": dep_sig,
                "wall_s": dep_wall,
                "cu": dep_txj["meta"]["computeUnitsConsumed"],
                "fee": dep_txj["meta"]["fee"],
                "slot": dep_txj["slot"],
                "value_units": dep_res["value"],
                "lane": dep_res["lane"],
                "index": dep_res["index"],
                **dep_w,
            },
            "payment": {
                "signature": verify_sig,
                "wall_s": pay_wall,
                "proof_seconds": round(float(pay_res["proof_seconds"]), 3),
                "prover_mode": pay_res.get("prover_mode"),
                "prover_threads": pay_res.get("prover_threads"),
                "attempt": pay_res.get("attempt"),
                "proof_bytes": pay_res.get("proof_bytes"),
                "phase_ms": pay_res.get("phase_ms"),
                "profile": pay_res.get("profile"),
                "cu_chain": ver_txj["meta"]["computeUnitsConsumed"],
                "cu_relayer": pay_res.get("verify_cu"),
                "fee": ver_txj["meta"]["fee"],
                "slot": ver_txj["slot"],
                "carrier_data_bytes": len(cdata),
                "carrier_magic": cdata[:4].decode(),
                **ver_w,
                "staging": {
                    "fund_tx": fund_tx,
                    "upload_tx_count": len(upload_txs),
                    "upload_wire_bytes_min": min((u["wire_bytes"] for u in upload_txs), default=0),
                    "upload_wire_bytes_max": max((u["wire_bytes"] for u in upload_txs), default=0),
                    "upload_cu_max": max((u["cu"] for u in upload_txs), default=0),
                    "upload_first_sig": upload_txs[-1]["signature"] if upload_txs else None,
                    "upload_last_sig": upload_txs[0]["signature"] if upload_txs else None,
                    "close_tx": close_tx,
                    "sweep_tx": sweep_tx,
                },
            },
            "audit_totals": {
                "transactions_verified_on_chain": len(all_txs),
                "all_version_2": True,
                "all_mldsa44": True,
                "ed25519_signers_found": 0,
                "max_wire_bytes_observed": max(x["wire_bytes"] for x in all_txs),
            },
            "page_exceptions": len(tab.exceptions),
        }
        OUT.write_text(json.dumps(report, indent=2))
        print("=== BROWSER E2E AUDIT PASSED ===")
        print(json.dumps(report["audit_totals"], indent=2))
    finally:
        tab.close()


if __name__ == "__main__":
    main()
