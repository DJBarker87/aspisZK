#!/usr/bin/env python3
"""Headless-Chromium devnet test of Client R17 browser wallet (self-submit + relayer list fallback).

Verifies on live Solana devnet (V2-PIN-9 SOL pool, zero on-chain change):
  1. `demo_server_v2.py` configured with empty `"relayers": []` (no owner relayer, `/relay/fees` 404).
  2. Browser opens with NO `?relayer=0` query override and resolves empty default list to self-submit.
  3. User edits `#relayer-list` in the UI with a dead relayer (`http://127.0.0.1:29699`), clicks
     `#relayer-save`, and observes automatic fallback to self-submit (`fallback === true`) with the
     explicit one-sentence privacy notice visible in the DOM.
  4. User toggles `#send-self-submit` ("Submit it myself"), shields 0.150 SOL, and sends 0.050 SOL
     privately to Account 2 in one atomic Transaction V1 below 1,300,000 CU with 1 provider signature
     and 0 page exceptions.
  5. Receipt text confirms the paying address visibility trade-off; Account 2 scans 50 units (0.050 SOL).
"""
from __future__ import annotations

import argparse
import atexit
import base64
import json
import os
import pathlib
import subprocess
import sys
import time
import urllib.error
import urllib.request
import websocket
from solders.hash import Hash
from solders.keypair import Keypair
from solders.message import Message
from solders.pubkey import Pubkey
from solders.system_program import TransferParams, transfer
from solders.transaction import Transaction

MAINNET_GENESIS = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d"
NATIVE_MINT = Pubkey.from_bytes(b"aspis-pool-native-sol-asset-v1\0\0")
NATIVE_PROG = Pubkey.from_bytes(b"aspis-pool-native-sol-program-v1")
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


def write_secret(path: pathlib.Path, data: bytes) -> None:
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)


def rpc(url: str, method: str, params=None):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    with urllib.request.urlopen(urllib.request.Request(url, body, {"Content-Type": "application/json"}), timeout=120) as r:
        v = json.load(r)
    if "error" in v and v["error"] is not None:
        raise RuntimeError(f"RPC {method}: {v['error']}")
    return v["result"]


def bal(url: str, pk: str) -> int:
    return int(rpc(url, "getBalance", [pk, {"commitment": "confirmed"}])["value"])


def send_sol(url: str, src: Keypair, dst: Pubkey, lamports: int) -> str:
    bh = Hash.from_string(rpc(url, "getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"])
    tx = Transaction([src], Message([transfer(TransferParams(from_pubkey=src.pubkey(), to_pubkey=dst, lamports=lamports))], src.pubkey()), bh)
    sig = rpc(url, "sendTransaction", [base64.b64encode(bytes(tx)).decode(), {"encoding": "base64", "preflightCommitment": "confirmed"}])
    for _ in range(120):
        st = rpc(url, "getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st and st.get("confirmationStatus") in ("confirmed", "finalized"):
            assert st["err"] is None, st
            return sig
        time.sleep(0.5)
    raise RuntimeError(f"transfer confirm timeout {sig}")


def fetch_tx_summary(url: str, sig: str) -> dict:
    for _ in range(30):
        tx = rpc(url, "getTransaction", [sig, {"encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": 1}])
        if tx is not None:
            msg = tx["transaction"]["message"]
            meta = tx["meta"]
            hdr = msg["header"]
            keys = list(msg["accountKeys"])
            n_sig = int(hdr["numRequiredSignatures"])
            return {
                "signature": sig,
                "slot": tx["slot"],
                "version": tx.get("version"),
                "err": meta["err"],
                "cu": meta.get("computeUnitsConsumed"),
                "fee_lamports": meta["fee"],
                "fee_payer": keys[0],
                "signers": keys[:n_sig],
                "account_count": len(keys),
            }
        time.sleep(0.5)
    raise RuntimeError(f"getTransaction unavailable for {sig}")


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
        raise RuntimeError(f"timeout waiting for {label}")

    def close(self) -> None:
        try:
            self.ws.close()
        except Exception:
            pass


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--ids", required=True, type=pathlib.Path)
    ap.add_argument("--run-dir", required=True, type=pathlib.Path)
    ap.add_argument("--bin-dir", required=True, type=pathlib.Path)
    ap.add_argument("--web-dir", required=True, type=pathlib.Path)
    ap.add_argument("--server-py", required=True, type=pathlib.Path)
    ap.add_argument("--rpc-url", required=True)
    ap.add_argument("--payer-keyfile", required=True, type=pathlib.Path)
    ap.add_argument("--out-json", required=True, type=pathlib.Path)
    args = ap.parse_args()

    ids = json.loads(args.ids.read_text())
    run = args.run_dir.resolve()
    run.mkdir(mode=0o700, parents=True, exist_ok=True)
    priv = run / "sol/private"
    pub = run / "sol/public"
    priv.mkdir(mode=0o700, parents=True, exist_ok=True)
    pub.mkdir(parents=True, exist_ok=True)
    logs = run / "logs"
    logs.mkdir(mode=0o700, exist_ok=True)

    genesis = rpc(args.rpc_url, "getGenesisHash")
    assert genesis != MAINNET_GENESIS and genesis == ids["genesis"]

    payer = Keypair.from_bytes(bytes(json.loads(args.payer_keyfile.read_text())))
    start_payer = bal(args.rpc_url, str(payer.pubkey()))

    keys: dict[str, Keypair] = {}
    for name in ("user", "payer"):
        f = priv / f"{name}.key"
        seed = f.read_bytes() if f.exists() else os.urandom(32)
        if not f.exists():
            write_secret(f, seed)
        keys[name] = Keypair.from_seed(seed)
    token = base64.urlsafe_b64encode(os.urandom(18)).rstrip(b"=")
    write_secret(priv / "test-provider.enabled", token)

    pool_pk = Pubkey.from_string(ids["pool"])
    master = Pubkey.find_program_address([b"aspis-pair-forest-master-v1", bytes(NATIVE_MINT)], pool_pk)[0]
    vault = Pubkey.find_program_address([b"aspis-pool-native-vault-v1", bytes(master)], pool_pk)[0]
    lanes = [str(Pubkey.find_program_address([b"aspis-pair-forest-lane-v1", bytes(master), bytes([i])], pool_pk)[0]) for i in range(8)]

    (pub / "demo.json").write_text(json.dumps({
        "pool": ids["pool"], "pool_account": str(master), "vault": str(vault), "lanes": lanes,
        "registry": ids["registry"], "verifier": ids["verifier"], "upload": ids["upload"],
        "domain": ids["domain_hex"], "genesis_hash": genesis,
        "mint": str(NATIVE_MINT), "token_program": str(NATIVE_PROG),
        "asset_id": 1, "unit": 1_000_000,
        "display": {"symbol": "SOL", "per": 1000, "unit": 1_000_000, "decimals": 3},
    }, indent=2) + "\n")
    (run / "rpc-endpoint.txt").write_text(args.rpc_url + "\n")

    report: dict = {
        "genesis": genesis,
        "programs": {k: ids[k] for k in ("pool", "verifier", "registry", "upload")},
        "user_pubkey": str(keys["user"].pubkey()),
        "keeper_pubkey": str(keys["payer"].pubkey()),
    }

    try:
        for name, lam in (("user", 800_000_000), ("payer", 100_000_000)):
            if bal(args.rpc_url, str(keys[name].pubkey())) < lam // 2:
                send_sol(args.rpc_url, payer, keys[name].pubkey(), lam)

        dport = 29640
        rec_dir = run / "receipts"
        rec_dir.mkdir(mode=0o700, exist_ok=True)
        scfg = run / "server.json"
        scfg.write_text(json.dumps({
            "port": dport,
            "web": str(args.web_dir.resolve()),
            "run": str((run / "sol").resolve()),
            "rpc_url_file": str((run / "rpc-endpoint.txt").resolve()),
            "receipts": str(rec_dir),
            "retain_receipts": True,
            "relayers": [],
            "public_hosts": ["127.0.0.1"],
            "keeper_binary": str((args.bin_dir / "keeper_v2").resolve()),
            "cluster": "devnet",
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
        cfg_doc = None
        for _ in range(120):
            try:
                with urllib.request.urlopen(f"{base_url}/demo/config.json", timeout=10) as r:
                    cfg_doc = json.load(r)
                    break
            except Exception:
                time.sleep(0.5)
        assert cfg_doc is not None and cfg_doc["relayer"] is None and cfg_doc["relayers"] == [], cfg_doc
        try:
            urllib.request.urlopen(f"{base_url}/relay/fees", timeout=5)
            relay_status = 200
        except urllib.error.HTTPError as e:
            relay_status = e.code
        assert relay_status == 404
        report["config_relayers"] = cfg_doc["relayers"]
        report["relay_fees_http_status"] = relay_status

        prof = run / "chrome-profile"
        prof.mkdir(mode=0o700, exist_ok=True)
        cdp_port = 29645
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

        # Open with NO ?relayer=0 override to verify empty default list -> self-submit!
        url = f"{base_url}/demo/?provider=test&key={token.decode()}&run=r17b&role=sender&keymode=random&threads=8&coin=largest"
        tab.call("Page.navigate", {"url": url})
        tab.wait_for("typeof window.__dbg === 'function' && !!document.querySelector('#connect') && !document.querySelector('#connect').disabled", 60, "connect button")
        tab.eval("document.querySelector('#connect').click()")
        try:
            tab.wait_for("window.syncResult && !window.syncResult.error && !document.querySelector('#v-home').hidden", 180, "home synced")
        except RuntimeError:
            diag = tab.eval("({syncResult: window.syncResult, status: document.querySelector('#status')?.textContent, homeHidden: document.querySelector('#v-home')?.hidden})")
            raise RuntimeError(f"connect + sync failed: {diag}; exceptions={tab.exceptions}")

        # Check empty default resolved to self-submit with visible privacy notice
        st_default = tab.eval("window.v2SubmissionState")
        assert st_default["mode"] == "self" and st_default["fallback"] is False, st_default
        assert "paying address" in (st_default.get("privacy_note") or "").lower()

        # Test user-editable relayer list fallback: enter dead relayer URL and click Save and check
        tab.eval("document.querySelector('#relayer-box').open = true; document.querySelector('#relayer-list').value = 'http://127.0.0.1:29699'; document.querySelector('#relayer-save').click();")
        st_fb = tab.wait_for("window.v2SubmissionState && window.v2SubmissionState.fallback === true ? window.v2SubmissionState : null", 30, "relayer fallback")
        assert st_fb["mode"] == "self" and len(st_fb["tried"]) == 1 and st_fb["tried"][0]["ok"] is False, st_fb
        priv_visible_home = tab.eval("({hidden: document.querySelector('#relayer-privacy').hidden, text: document.querySelector('#relayer-privacy').textContent})")
        assert priv_visible_home["hidden"] is False and "paying address" in priv_visible_home["text"].lower()

        # Shield 0.150 SOL
        tab.eval("document.querySelector('#open-shield').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'shield'", 10, "shield view")
        tab.eval("{const el=document.querySelector('#deposit-amount'); el.value='0.150'; el.dispatchEvent(new Event('input',{bubbles:true}));}")
        tab.wait_for("!document.querySelector('#deposit').disabled", 15, "deposit enabled")
        tab.eval("document.querySelector('#deposit').click()")
        dep_res = tab.wait_for("window.flowResults && window.flowResults.deposit ? window.flowResults.deposit : null", 180, "deposit done")
        assert not dep_res.get("error"), dep_res
        tab.wait_for("document.querySelector('main').dataset.view === 'receipt'", 30, "deposit receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'home' && !window.__dbg().busy && window.hiddenBalance && Number(window.hiddenBalance.totals?.[0]?.value) >= 150", 120, "shield balance")

        # Open Send view, toggle built-in "Submit it myself", confirm privacy sentence visible, and send 0.050 SOL
        tab.eval("document.querySelector('#open-send').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'send'", 10, "send view")
        tab.eval("document.querySelector('#seg-private').click()")
        tab.eval("{const cb=document.querySelector('#send-self-submit'); cb.checked=true; cb.dispatchEvent(new Event('change',{bubbles:true}));}")
        time.sleep(0.5)
        priv_visible_send = tab.eval("({hidden: document.querySelector('#send-self-privacy').hidden, text: document.querySelector('#send-self-privacy').textContent})")
        assert priv_visible_send["hidden"] is False and "paying address" in priv_visible_send["text"].lower(), priv_visible_send

        u_before = bal(args.rpc_url, str(keys["user"].pubkey()))
        tab.eval("{const rs=document.querySelector('#recipient-select'); rs.value='acct:1'; rs.dispatchEvent(new Event('change',{bubbles:true}));}")
        tab.eval("{const el=document.querySelector('#pay-amount'); el.value='0.050'; el.dispatchEvent(new Event('input',{bubbles:true}));}")
        tab.wait_for("!document.querySelector('#prove').disabled", 30, "send enabled")
        t_pay = time.monotonic()
        tab.eval("document.querySelector('#prove').click()")
        pay_res = tab.wait_for("window.flowResults && window.flowResults.payment ? window.flowResults.payment : null", 240, "payment done")
        pay_wall = round(time.monotonic() - t_pay, 3)
        assert not pay_res.get("error"), pay_res
        assert pay_res.get("self_submitted") is True and pay_res.get("provider_signatures") == 1
        u_after = bal(args.rpc_url, str(keys["user"].pubkey()))

        tab.wait_for("document.querySelector('main').dataset.view === 'receipt'", 30, "payment receipt")
        receipt_see = tab.eval("document.querySelector('#receipt-see').textContent")
        assert "paying address" in receipt_see.lower(), receipt_see

        # Switch to Account 2 and verify exact receipt of 50 units (0.050 SOL)
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'home' && !window.__dbg().busy", 120, "home after send")
        tab.eval("{window.demoResult=null; const s=document.querySelector('#scan-select'); s.value='acct:1'; s.dispatchEvent(new Event('change',{bubbles:true}));}")
        scan_res = tab.wait_for("window.demoResult", 180, "account 2 scan")
        assert not scan_res.get("error") and scan_res.get("value") == 50, scan_res
        acct2_bal = [{"asset": 1, "value": str(scan_res.get("value"))}]

        tx_v = fetch_tx_summary(args.rpc_url, pay_res["verify_sig"])
        assert tx_v["cu"] < 1_300_000 and len(tab.exceptions) == 0
        report["browser_r17"] = {
            "default_submission_state": st_default,
            "fallback_submission_state": st_fb,
            "send_privacy_notice": priv_visible_send,
            "receipt_see": receipt_see,
            "deposit_sig": dep_res.get("signature"),
            "wall_s": pay_wall,
            "proof_seconds": pay_res.get("prove_seconds") or pay_res.get("proof_seconds"),
            "provider_signatures": pay_res.get("provider_signatures"),
            "page_exceptions": len(tab.exceptions),
            "user_net_lamports_spent": u_before - u_after,
            "fund_sig": pay_res.get("fund_sig"),
            "open_sig": pay_res.get("open_sig"),
            "verify_tx": tx_v,
            "close_sig": pay_res.get("close_sig"),
            "sweep_sig": pay_res.get("sweep_sig"),
            "recipient_acct2_balance": acct2_bal,
        }
        tab.close()
        print(f"Browser R17 PASS: sig={tx_v['signature']} cu={tx_v['cu']} net_spent={u_before - u_after} exceptions={len(tab.exceptions)}", flush=True)
    finally:
        cleanup()
        time.sleep(1.0)
        swept = {}
        for name, kp in keys.items():
            try:
                b = bal(args.rpc_url, str(kp.pubkey()))
                if b > 5000:
                    send_sol(args.rpc_url, kp, payer.pubkey(), b - 5000)
                    swept[name] = b - 5000
            except Exception as e:
                print(f"sweep warning ({name}): {e}", flush=True)
        end_payer = bal(args.rpc_url, str(payer.pubkey()))
        report["sweep"] = {"swept_lamports": swept, "payer_before": start_payer, "payer_after": end_payer, "payer_net_cost_lamports": start_payer - end_payer}
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(report, indent=2) + "\n")
        print(f"Browser R17 DONE. Payer net cost={start_payer - end_payer} lamports", flush=True)


if __name__ == "__main__":
    main()
