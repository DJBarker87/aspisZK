#!/usr/bin/env python3
"""Headless-Chromium Edgenet ML-DSA-44 test of Client R17 Automatic mode through PUBLIC HTTPS
https://aspis.djbmaths.uk/relay/edgenet, plus relayer-down ML-DSA-44 transfer fallback and
withdrawal fallback dialog.

Wire-audits every Edgenet settlement and self-submit transaction at maxSupportedTransactionVersion: 2,
confirming version == 2, 100% ML-DSA-44 scheme 0x01, and zero Ed25519 signers.
"""
from __future__ import annotations

import argparse
import atexit
import base64
import json
import os
import pathlib
import struct
import subprocess
import sys
import time
import urllib.request
import websocket

PUBLIC_EDGENET_RELAY = "https://aspis.djbmaths.uk/relay/edgenet"
EDGENET_RPC = "https://edgenet.solana.com"
EDGENET_GENESIS = "AE5oKD8UMTERYvmqBFaUepp6YFXUHzaeZfsxm4swKqFC"
EDGENET_POOL = "A1QBiZMfVyj2WuV3PmCHzEhASujSoAhsiojM19a8yZcg"
EDGENET_REGISTRY = "68yiDoLEye3WwbNfqscsMimdLEyDrDsUB91skkUZ2jxU"
EDGENET_VERIFIER = "J9VGSXvAC1t5XgtJHEj5rsBfgQQvfNEm5FS1Q6neXk4T"
EDGENET_UPLOAD = "HdF6SrqhJLyDqFo82GjjYL7s9jVNoYCQPY2VENNrFhoo"
EDGENET_CARRIER = "BnhsW8pPs7ueDwo3z2dKvPyUxSDyuzn1bD326F2Tdrh1"
EDGENET_MASTER = "F8fePinsHVFuivrX4BEfA2FemmGCunih3BZby7C5k8UR"
EDGENET_VAULT = "2yBA9WwM5oz5stx6yTN2QXbu8T87fCnvxvfKgAYMBRzn"
EDGENET_DOMAIN = "8200b5a37070e66283f8e05197534257ec9abe2c80b761bb1b6167e681ed9d64"
NATIVE_MINT = "7ZQeDPznstdEYyPSnJAcZ8euB6jPoPFKMmsQFQXZyYZd"
NATIVE_PROG = "7ZQeDPznstdEYyPSnJAcZ8euB6jPoPFKMmsQFQXZyYZd"
CHROME = pathlib.Path.home() / ".cache/ms-playwright/chromium_headless_shell-1228/chrome-headless-shell-linux64/chrome-headless-shell"
PROCS: list[subprocess.Popen] = []


def cleanup() -> None:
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


def rpc(method: str, params=None):
    for k in range(6):
        try:
            body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
            with urllib.request.urlopen(urllib.request.Request(EDGENET_RPC, body, {"Content-Type": "application/json"}), timeout=60) as r:
                v = json.load(r)
            if v.get("error"):
                raise RuntimeError(f"RPC {method}: {v['error']}")
            return v["result"]
        except RuntimeError:
            raise
        except Exception:
            time.sleep(1 + k)
    raise RuntimeError(f"RPC {method} failed")


def bal(pk: str) -> int:
    return int(rpc("getBalance", [pk, {"commitment": "confirmed"}])["value"])


def parse_v2_wire(raw: bytes) -> dict:
    assert raw[0] == 0x82, f"not v2 tx: 0x{raw[0]:02x}"
    num_req = raw[1]
    mask = struct.unpack_from("<I", raw, 4)[0]
    pos = 40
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
    assert pos == len(raw), f"wire length mismatch: {pos} != {len(raw)}"
    return {
        "version": 2,
        "wire_bytes": len(raw),
        "message_bytes": msg_len,
        "signer_count": num_req,
        "all_mldsa44": all(s == 0x01 for s in schemes),
        "ed25519_signers": sum(1 for s in schemes if s == 0x00),
    }


def inspect_v2_tx(sig: str) -> dict:
    for _ in range(40):
        txj = rpc("getTransaction", [sig, {"encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": 2}])
        txb = rpc("getTransaction", [sig, {"encoding": "base64", "commitment": "confirmed", "maxSupportedTransactionVersion": 2}])
        if txj and txb and txj.get("meta") is not None:
            assert txj["meta"]["err"] is None, f"tx err {sig}: {txj['meta']['err']}"
            assert txj["version"] == 2, f"tx {sig} version={txj['version']}"
            w = parse_v2_wire(base64.b64decode(txb["transaction"][0]))
            assert w["all_mldsa44"] and w["ed25519_signers"] == 0, w
            keys = list(txj["transaction"]["message"]["accountKeys"])
            return {
                "signature": sig,
                "slot": txj["slot"],
                "version": 2,
                "err": None,
                "cu": txj["meta"].get("computeUnitsConsumed"),
                "fee_payer": keys[0],
                "wire_bytes": w["wire_bytes"],
                "all_mldsa44": w["all_mldsa44"],
                "ed25519_signers": w["ed25519_signers"],
            }
        time.sleep(1.0)
    raise RuntimeError(f"Edgenet tx {sig} not confirmed")


class CdpTab:
    def __init__(self, ws_url: str) -> None:
        self.ws = websocket.create_connection(ws_url, timeout=1800, suppress_origin=True)
        self.seq = 0
        self.exceptions: list = []
        self.call("Runtime.enable")
        self.call("Page.enable")

    def call(self, method: str, params=None):
        self.seq += 1
        sid = self.seq
        self.ws.send(json.dumps({"id": sid, "method": method, "params": params or {}}))
        while True:
            v = json.loads(self.ws.recv())
            if v.get("method") == "Runtime.exceptionThrown":
                self.exceptions.append(v["params"]["exceptionDetails"])
                print("PAGE EXCEPTION:", json.dumps(v["params"]["exceptionDetails"])[:400], flush=True)
            if v.get("id") == sid:
                if "error" in v:
                    raise RuntimeError(f"CDP {method} error: {v['error']}")
                return v["result"]

    def eval(self, expr: str):
        r = self.call("Runtime.evaluate", {"expression": expr, "awaitPromise": True, "returnByValue": True})
        if "exceptionDetails" in r:
            raise RuntimeError(f"JS exception: {r['exceptionDetails']}")
        return r.get("result", {}).get("value")

    def wait_for(self, expr: str, timeout: float = 300, label: str = "condition"):
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline:
            v = self.eval(expr)
            if v:
                return v
            time.sleep(0.5)
        diag = self.eval("({view: document.querySelector('main')?.dataset?.view, status: document.querySelector('#status')?.textContent, busy: window.__dbg?.()?.busy, demoResult: window.demoResult, dlg: window.v2WithdrawalDialog})")
        raise RuntimeError(f"timeout waiting for {label}; diag={diag}; exceptions={self.exceptions}")

    def close(self) -> None:
        try:
            self.ws.close()
        except Exception:
            pass


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--run-dir", required=True, type=pathlib.Path)
    ap.add_argument("--pq-ops", required=True, type=pathlib.Path)
    ap.add_argument("--keeper-bin", required=True, type=pathlib.Path)
    ap.add_argument("--web-dir", required=True, type=pathlib.Path)
    ap.add_argument("--server-py", required=True, type=pathlib.Path)
    ap.add_argument("--payer-key", required=True, type=pathlib.Path)
    ap.add_argument("--out-json", required=True, type=pathlib.Path)
    args = ap.parse_args()

    from solders.pubkey import Pubkey
    run = args.run_dir.resolve()
    run.mkdir(mode=0o700, parents=True, exist_ok=True)
    priv = run / "sol/private"
    pub = run / "sol/public"
    priv.mkdir(mode=0o700, parents=True, exist_ok=True)
    pub.mkdir(parents=True, exist_ok=True)
    logs = run / "logs"
    logs.mkdir(mode=0o700, exist_ok=True)

    genesis = rpc("getGenesisHash")
    assert genesis == EDGENET_GENESIS, genesis

    rpc_file = run / "edgenet-rpc.txt"
    rpc_file.write_text(EDGENET_RPC + "\n")

    def pq_keygen(path: pathlib.Path) -> str:
        subprocess.run([str(args.pq_ops), "keygen", str(path)], check=True, stdout=subprocess.DEVNULL)
        os.chmod(path, 0o600)
        return subprocess.run([str(args.pq_ops), "pubkey", str(path)], capture_output=True, text=True, check=True).stdout.strip()

    def pq_transfer(from_key: pathlib.Path, to_pk: str, lamports: int, tag: str) -> None:
        subprocess.run(
            [str(args.pq_ops), "transfer", str(rpc_file), str(from_key), to_pk, str(lamports), str(logs / f"xfer_{tag}.json")],
            check=True, stdout=subprocess.DEVNULL,
        )

    user_key = priv / "user.key"
    keeper_key = priv / "payer.key"
    empty_dest_key = priv / "empty_dest.key"
    user_pk = pq_keygen(user_key)
    keeper_pk = pq_keygen(keeper_key)
    empty_dest_pk = pq_keygen(empty_dest_key)
    payer_pk = subprocess.run([str(args.pq_ops), "pubkey", str(args.payer_key)], capture_output=True, text=True, check=True).stdout.strip()

    token = base64.urlsafe_b64encode(os.urandom(18)).rstrip(b"=")
    fd = os.open(priv / "test-provider.enabled", os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(token)

    pool_pk = Pubkey.from_string(EDGENET_POOL)
    master_pk = Pubkey.from_string(EDGENET_MASTER)
    lanes = [str(Pubkey.find_program_address([b"aspis-pair-forest-lane-v1", bytes(master_pk), bytes([i])], pool_pk)[0]) for i in range(8)]

    (pub / "demo.json").write_text(json.dumps({
        "pool": EDGENET_POOL, "pool_account": EDGENET_MASTER, "vault": EDGENET_VAULT, "lanes": lanes,
        "registry": EDGENET_REGISTRY, "verifier": EDGENET_VERIFIER, "upload": EDGENET_UPLOAD,
        "domain": EDGENET_DOMAIN, "genesis_hash": EDGENET_GENESIS,
        "mint": NATIVE_MINT, "token_program": NATIVE_PROG,
        "asset_id": 1, "unit": 1_000_000,
        "display": {"symbol": "SOL", "per": 1000, "unit": 1_000_000, "decimals": 3},
    }, indent=2) + "\n")

    report: dict = {
        "cluster": "edgenet",
        "genesis": EDGENET_GENESIS,
        "public_relay": PUBLIC_EDGENET_RELAY,
        "user_mldsa44_pubkey": user_pk,
        "empty_dest_mldsa44_pubkey": empty_dest_pk,
    }

    try:
        print(f"Edgenet browser: funding ML-DSA-44 user={user_pk} and keeper={keeper_pk}...", flush=True)
        pq_transfer(args.payer_key, user_pk, 750_000_000, "user")
        pq_transfer(args.payer_key, keeper_pk, 100_000_000, "keeper")
        assert bal(empty_dest_pk) == 0

        dport = 29660
        rec_dir = run / "receipts"
        rec_dir.mkdir(mode=0o700, exist_ok=True)
        scfg = run / "server.json"
        # Omit "relayers" so browser wallet loads built-in Edgenet default https://aspis.djbmaths.uk/relay/edgenet
        scfg.write_text(json.dumps({
            "port": dport,
            "web": str(args.web_dir.resolve()),
            "run": str((run / "sol").resolve()),
            "rpc_url_file": str(rpc_file.resolve()),
            "receipts": str(rec_dir),
            "retain_receipts": True,
            "public_hosts": ["127.0.0.1"],
            "keeper_binary": str(args.keeper_bin.resolve()),
            "cluster": "edgenet",
            "limits": {
                "relay_read": [20000, 40000], "submit": [200, 400], "checkpoint": [200, 400],
                "rpc": [40000, 80000], "send": [400, 800], "receipt": [1000, 2000],
            },
        }, indent=2))
        sproc = subprocess.Popen(
            [sys.executable, str(args.server_py.resolve()), str(scfg)],
            stdout=open(logs / "server.log", "w"),
            stderr=subprocess.STDOUT,
        )
        PROCS.append(sproc)
        base_url = f"http://127.0.0.1:{dport}"
        for _ in range(120):
            try:
                with urllib.request.urlopen(f"{base_url}/demo/config.json", timeout=5) as r:
                    cfg_doc = json.load(r)
                    assert cfg_doc["relayers"] is None, cfg_doc
                    break
            except Exception:
                time.sleep(0.5)

        prof = run / "chrome-profile"
        prof.mkdir(mode=0o700, exist_ok=True)
        cdp_port = 29665
        cproc = subprocess.Popen(
            [
                str(CHROME), "--no-sandbox", "--disable-gpu", "--no-first-run",
                "--disable-background-networking", "--disable-software-rasterizer",
                "--disable-dev-shm-usage", f"--user-data-dir={prof}",
                f"--remote-debugging-port={cdp_port}", "about:blank",
            ],
            stdout=open(logs / "chrome.log", "w"),
            stderr=subprocess.STDOUT,
        )
        PROCS.append(cproc)
        tab = None
        for _ in range(100):
            try:
                tabs = json.load(urllib.request.urlopen(f"http://127.0.0.1:{cdp_port}/json"))
                tab = CdpTab(next(t for t in tabs if t["type"] == "page")["webSocketDebuggerUrl"])
                break
            except Exception:
                time.sleep(0.3)
        assert tab is not None

        url = f"{base_url}/demo/?provider=test&key={token.decode()}&run=r17pubedge&role=sender&keymode=random&threads=8&coin=largest"
        tab.call("Page.navigate", {"url": url})
        tab.wait_for("typeof window.__dbg === 'function' && !!document.querySelector('#connect') && !document.querySelector('#connect').disabled", 60, "connect")
        tab.eval("document.querySelector('#connect').click()")
        tab.wait_for("window.syncResult && !window.syncResult.error && !document.querySelector('#v-home').hidden", 180, "home synced")

        st_auto = tab.eval("window.v2SubmissionState")
        assert st_auto["mode"] == "auto" and st_auto["relayer"] == PUBLIC_EDGENET_RELAY and st_auto["relayer_protocol"] == "kora", st_auto
        report["automatic_initial_state"] = st_auto

        # Shield 0.250 SOL (ML-DSA-44 v2 deposit)
        print("Edgenet browser: shielding 0.250 SOL (ML-DSA-44 v2)...", flush=True)
        tab.eval("document.querySelector('#open-shield').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'shield'", 10, "shield view")
        tab.eval("{const el=document.querySelector('#deposit-amount'); el.value='0.250'; el.dispatchEvent(new Event('input',{bubbles:true}));}")
        tab.wait_for("!document.querySelector('#deposit').disabled", 15, "deposit enabled")
        tab.eval("document.querySelector('#deposit').click()")
        dep = tab.wait_for("window.flowResults && window.flowResults.deposit ? window.flowResults.deposit : null", 180, "edgenet deposit")
        assert not dep.get("error"), dep
        report["deposit_tx"] = inspect_v2_tx(dep["signature"])
        tab.wait_for("document.querySelector('main').dataset.view === 'receipt'", 30, "deposit receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'home' && !window.__dbg().busy && window.hiddenBalance && Number(window.hiddenBalance.totals?.[0]?.value) >= 250", 120, "home balance")

        # 1. Browser Automatic Transfer on Edgenet via PUBLIC https://aspis.djbmaths.uk/relay/edgenet
        print("Edgenet browser: Automatic transfer via public https://aspis.djbmaths.uk/relay/edgenet...", flush=True)
        tab.eval("window.flowResults.payment = null; document.querySelector('#open-send').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'send'", 10, "send view")
        tab.eval("document.querySelector('#seg-private').click()")
        tab.eval("{const rs=document.querySelector('#recipient-select'); rs.value='acct:1'; rs.dispatchEvent(new Event('change',{bubbles:true}));}")
        tab.eval("{const el=document.querySelector('#pay-amount'); el.value='0.040'; el.dispatchEvent(new Event('input',{bubbles:true}));}")
        tab.wait_for("!document.querySelector('#prove').disabled", 30, "prove enabled")
        t0 = time.monotonic()
        tab.eval("document.querySelector('#prove').click()")
        pay1 = tab.wait_for("window.flowResults && window.flowResults.payment ? window.flowResults.payment : null", 240, "edgenet auto transfer")
        w1 = round(time.monotonic() - t0, 3)
        assert not pay1.get("error") and pay1.get("kora_submitted") is True and pay1.get("kora_relayer") == PUBLIC_EDGENET_RELAY, pay1
        tx1 = inspect_v2_tx(pay1["verify_sig"])
        assert tx1["cu"] < 1_300_000 and tx1["all_mldsa44"] is True, tx1
        report["auto_transfer_public_kora"] = {
            "wall_s": w1, "kora_relayer": pay1["kora_relayer"], "kora_signer": pay1["kora_signer"],
            "upload_count": pay1.get("upload_count"), "verify_tx": tx1,
            "open_sig": pay1.get("open_sig"), "close_sig": pay1.get("close_sig"),
        }
        print(f"   PASS Edgenet Automatic transfer CU={tx1['cu']} wire={tx1['wire_bytes']}B sig={tx1['signature'][:16]}...", flush=True)
        tab.wait_for("document.querySelector('main').dataset.view === 'receipt'", 30, "tr receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'home' && !window.__dbg().busy", 120, "home after tr")

        # 2. Browser Automatic Withdrawal on Edgenet via PUBLIC https://aspis.djbmaths.uk/relay/edgenet
        print("Edgenet browser: Automatic withdrawal via public https://aspis.djbmaths.uk/relay/edgenet...", flush=True)
        tab.eval("window.flowResults.withdrawal = null; document.querySelector('#open-send').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'send'", 10, "send view wd")
        tab.eval("document.querySelector('#seg-public').click()")
        tab.eval("{const ds=document.querySelector('#destination-select'); ds.value='paste'; ds.dispatchEvent(new Event('change',{bubbles:true}));}")
        tab.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{empty_dest_pk}'; pa.dispatchEvent(new Event('input',{{bubbles:true}}));}}")
        tab.eval("{const el=document.querySelector('#pay-amount'); el.value='0.030'; el.dispatchEvent(new Event('input',{bubbles:true}));}")
        tab.wait_for("!document.querySelector('#withdraw').disabled", 30, "withdraw enabled")
        t0 = time.monotonic()
        tab.eval("document.querySelector('#withdraw').click()")
        wd1 = tab.wait_for("window.flowResults && window.flowResults.withdrawal ? window.flowResults.withdrawal : null", 240, "edgenet auto withdrawal")
        w2 = round(time.monotonic() - t0, 3)
        assert not wd1.get("error") and wd1.get("kora_submitted") is True and wd1.get("kora_relayer") == PUBLIC_EDGENET_RELAY, wd1
        tx2 = inspect_v2_tx(wd1["verify_sig"])
        empty_after = bal(empty_dest_pk)
        assert tx2["cu"] < 1_300_000 and tx2["all_mldsa44"] is True and empty_after == 30_000_000, (tx2, empty_after)
        report["auto_withdrawal_public_kora"] = {
            "wall_s": w2, "kora_relayer": wd1["kora_relayer"], "dest_after_lamports": empty_after,
            "verify_tx": tx2, "open_sig": wd1.get("open_sig"), "close_sig": wd1.get("close_sig"),
        }
        print(f"   PASS Edgenet Automatic withdrawal CU={tx2['cu']} wire={tx2['wire_bytes']}B dest=0->30,000,000", flush=True)
        tab.wait_for("document.querySelector('main').dataset.view === 'receipt'", 30, "wd receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'home' && !window.__dbg().busy", 120, "home after wd")

        # 3. Relayer-down on Edgenet: transfer falls back to ML-DSA-44 v2 self-submit; withdrawal opens dialog!
        print("Edgenet browser: testing relayer-down ML-DSA-44 transfer fallback...", flush=True)
        tab.eval("document.querySelector('#relayer-box').open = true; document.querySelector('#relayer-list').value = 'http://127.0.0.1:29699'; document.querySelector('#relayer-save').click();")
        tab.wait_for("window.v2SubmissionState && window.v2SubmissionState.fallback === true", 30, "edgenet fallback")
        tab.eval("window.flowResults.payment = null; document.querySelector('#open-send').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'send'", 10, "send view fb")
        tab.eval("document.querySelector('#seg-private').click()")
        tab.eval("{const rs=document.querySelector('#recipient-select'); rs.value='acct:1'; rs.dispatchEvent(new Event('change',{bubbles:true}));}")
        tab.eval("{const el=document.querySelector('#pay-amount'); el.value='0.020'; el.dispatchEvent(new Event('input',{bubbles:true}));}")
        tab.wait_for("!document.querySelector('#prove').disabled", 30, "prove enabled fb")
        t0 = time.monotonic()
        tab.eval("document.querySelector('#prove').click()")
        pay_fb = tab.wait_for("window.flowResults && window.flowResults.payment ? window.flowResults.payment : null", 240, "edgenet fb transfer")
        w3 = round(time.monotonic() - t0, 3)
        assert not pay_fb.get("error") and pay_fb.get("self_submitted") is True and pay_fb.get("provider_signatures") == 1, pay_fb
        tx3 = inspect_v2_tx(pay_fb["verify_sig"])
        fund3 = inspect_v2_tx(pay_fb["fund_sig"])
        assert tx3["cu"] < 1_300_000 and tx3["all_mldsa44"] is True and fund3["all_mldsa44"] is True, (tx3, fund3)
        report["relayer_down_transfer_fallback"] = {
            "wall_s": w3, "fund_tx": fund3, "verify_tx": tx3,
            "close_sig": pay_fb.get("close_sig"), "sweep_sig": pay_fb.get("sweep_sig"),
        }
        print(f"   PASS Edgenet relayer-down ML-DSA-44 transfer fallback CU={tx3['cu']} wire={tx3['wire_bytes']}B", flush=True)
        tab.wait_for("document.querySelector('main').dataset.view === 'receipt'", 30, "fb receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'home' && !window.__dbg().busy", 120, "home after fb")

        # 4. Relayer-down withdrawal dialog on Edgenet (never self-submits silently!)
        print("Edgenet browser: testing relayer-down withdrawal dialog...", flush=True)
        tab.eval("window.v2WithdrawalDialog = null; document.querySelector('#open-send').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'send'", 10, "send view wd dlg")
        tab.eval("document.querySelector('#seg-public').click()")
        tab.eval("{const ds=document.querySelector('#destination-select'); ds.value='paste'; ds.dispatchEvent(new Event('change',{bubbles:true}));}")
        tab.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{empty_dest_pk}'; pa.dispatchEvent(new Event('input',{{bubbles:true}}));}}")
        tab.eval("{const el=document.querySelector('#pay-amount'); el.value='0.020'; el.dispatchEvent(new Event('input',{bubbles:true}));}")
        tab.wait_for("!document.querySelector('#withdraw').disabled", 30, "withdraw enabled dlg")
        tab.eval("document.querySelector('#withdraw').click()")
        dlg_state = tab.wait_for("window.v2WithdrawalDialog && window.v2WithdrawalDialog.open === true ? window.v2WithdrawalDialog : null", 30, "edgenet wd dialog")
        dlg_dom = tab.eval("""({
            hidden: document.querySelector('#withdrawal-fallback-dialog').hidden,
            warningHidden: document.querySelector('#wd-dlg-warning').hidden,
            warningText: document.querySelector('#wd-dlg-warning').textContent,
            retryHidden: document.querySelector('#wd-dlg-retry').hidden,
            destHidden: document.querySelector('#wd-dlg-dest').hidden,
            connText: document.querySelector('#wd-dlg-connected').textContent,
        })""")
        assert dlg_dom["hidden"] is False and dlg_dom["warningHidden"] is False and dlg_dom["retryHidden"] is False, dlg_dom
        # empty_dest only has 0.030 SOL (< 0.18 SOL required), so dest-pays button should be hidden!
        assert dlg_dom["destHidden"] is True, dlg_dom
        tab.eval("document.querySelector('#wd-dlg-cancel').click()")
        report["relayer_down_withdrawal_dialog"] = {"dialog_state": dlg_state, "dialog_dom": dlg_dom}
        print("   PASS Edgenet relayer-down withdrawal dialog shown (never silently self-submitted)", flush=True)

        assert len(tab.exceptions) == 0, f"page exceptions: {tab.exceptions}"
        report["page_exceptions"] = 0
        tab.close()
    finally:
        cleanup()
        time.sleep(1.0)
        swept = {}
        for name, kf, pk in (("user", user_key, user_pk), ("keeper", keeper_key, keeper_pk), ("empty_dest", empty_dest_key, empty_dest_pk)):
            try:
                b = bal(pk)
                if b > 5_000:
                    pq_transfer(kf, payer_pk, b - 5_000, f"sweep_{name}")
                    swept[name] = b - 5_000
            except Exception as e:
                print(f"edgenet sweep warning ({name}): {e}", flush=True)
        report["swept_lamports"] = swept
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(report, indent=2) + "\n")
        print(f"Wrote {args.out_json}", flush=True)


if __name__ == "__main__":
    main()
