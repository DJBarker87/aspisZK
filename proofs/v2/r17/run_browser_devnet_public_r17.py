#!/usr/bin/env python3
"""Headless-Chromium devnet test of Client R17 Automatic mode through PUBLIC HTTPS
https://aspis.djbmaths.uk/relay/devnet, plus relayer-down transfer fallback and
withdrawal fallback dialog (destination pays its own fee).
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
import urllib.request
import websocket
from solders.hash import Hash
from solders.keypair import Keypair
from solders.message import Message
from solders.pubkey import Pubkey
from solders.system_program import TransferParams, transfer
from solders.transaction import Transaction

PUBLIC_DEVNET_RELAY = "https://aspis.djbmaths.uk/relay/devnet"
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
    last_err: Exception | None = None
    for attempt in range(5):
        try:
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
        except Exception as e:
            last_err = e
            if attempt + 1 < 5:
                time.sleep(1.0 + attempt)
    raise RuntimeError(f"send_sol failed after retries: {last_err}")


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
        diag = self.eval("({view: document.querySelector('main')?.dataset?.view, status: document.querySelector('#status')?.textContent, busy: window.__dbg?.()?.busy, demoResult: window.demoResult, dlg: window.v2WithdrawalDialog})")
        raise RuntimeError(f"timeout waiting for {label}; diag={diag}; exceptions={self.exceptions}")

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
    ap.add_argument("--rpc-url-file", required=True, type=pathlib.Path)
    ap.add_argument("--payer-keyfile", required=True, type=pathlib.Path)
    ap.add_argument("--out-json", required=True, type=pathlib.Path)
    args = ap.parse_args()

    rpc_url = args.rpc_url_file.read_text().strip()
    ids = json.loads(args.ids.read_text())
    run = args.run_dir.resolve()
    run.mkdir(mode=0o700, parents=True, exist_ok=True)
    priv = run / "sol/private"
    pub = run / "sol/public"
    priv.mkdir(mode=0o700, parents=True, exist_ok=True)
    pub.mkdir(parents=True, exist_ok=True)
    logs = run / "logs"
    logs.mkdir(mode=0o700, exist_ok=True)

    genesis = rpc(rpc_url, "getGenesisHash")
    assert genesis != MAINNET_GENESIS and genesis == ids["genesis"]
    payer = Keypair.from_bytes(bytes(json.loads(args.payer_keyfile.read_text())))

    keys: dict[str, Keypair] = {}
    for name in ("user", "payer", "destination", "empty_dest"):
        f = priv / f"{name}.key"
        seed = os.urandom(32)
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

    report: dict = {
        "cluster": "devnet",
        "genesis": genesis,
        "public_relay": PUBLIC_DEVNET_RELAY,
        "user_pubkey": str(keys["user"].pubkey()),
        "empty_dest_pubkey": str(keys["empty_dest"].pubkey()),
        "dest_pays_pubkey": str(keys["destination"].pubkey()),
    }

    try:
        # Fund user (depositor), keeper payer, and unrelated funded destination B
        send_sol(rpc_url, payer, keys["user"].pubkey(), 750_000_000)
        send_sol(rpc_url, payer, keys["payer"].pubkey(), 100_000_000)
        send_sol(rpc_url, payer, keys["destination"].pubkey(), 600_000_000)
        assert bal(rpc_url, str(keys["empty_dest"].pubkey())) == 0

        dport = 29650
        rec_dir = run / "receipts"
        rec_dir.mkdir(mode=0o700, exist_ok=True)
        scfg = run / "server.json"
        # Omit "relayers" so browser wallet loads built-in devnet default https://aspis.djbmaths.uk/relay/devnet
        scfg.write_text(json.dumps({
            "port": dport,
            "web": str(args.web_dir.resolve()),
            "run": str((run / "sol").resolve()),
            "rpc_url_file": str(args.rpc_url_file.resolve()),
            "receipts": str(rec_dir),
            "retain_receipts": True,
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
        cdp_port = 29655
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

        url = f"{base_url}/demo/?provider=test&key={token.decode()}&run=r17pubdev&role=sender&keymode=random&threads=8&coin=largest"
        tab.call("Page.navigate", {"url": url})
        tab.wait_for("typeof window.__dbg === 'function' && !!document.querySelector('#connect') && !document.querySelector('#connect').disabled", 60, "connect")
        tab.eval("document.querySelector('#connect').click()")
        tab.wait_for("window.syncResult && !window.syncResult.error && !document.querySelector('#v-home').hidden", 180, "home synced")

        # 1. Verify built-in Automatic default resolved to PUBLIC https://aspis.djbmaths.uk/relay/devnet (Kora!)
        st_auto = tab.eval("window.v2SubmissionState")
        assert st_auto["mode"] == "auto" and st_auto["relayer"] == PUBLIC_DEVNET_RELAY and st_auto["relayer_protocol"] == "kora", st_auto
        # Verify send screen has NO cluttered checkboxes by default
        has_send_cb = tab.eval("!!document.querySelector('#send-self-submit')")
        assert has_send_cb is False, "send screen should not show self-submit checkbox in Automatic mode"
        report["automatic_initial_state"] = st_auto

        # Shield 0.250 SOL (records user wallet as known depositor!)
        print("Devnet browser: shielding 0.250 SOL...", flush=True)
        tab.eval("document.querySelector('#open-shield').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'shield'", 10, "shield view")
        tab.eval("{const el=document.querySelector('#deposit-amount'); el.value='0.250'; el.dispatchEvent(new Event('input',{bubbles:true}));}")
        tab.wait_for("!document.querySelector('#deposit').disabled", 15, "deposit enabled")
        tab.eval("document.querySelector('#deposit').click()")
        dep = tab.wait_for("window.flowResults && window.flowResults.deposit ? window.flowResults.deposit : null", 180, "deposit")
        assert not dep.get("error"), dep
        tab.wait_for("document.querySelector('main').dataset.view === 'receipt'", 30, "deposit receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'home' && !window.__dbg().busy && window.hiddenBalance && Number(window.hiddenBalance.totals?.[0]?.value) >= 250", 120, "home balance")
        report["deposit_sig"] = dep.get("signature")

        # 2. Browser Automatic Transfer via PUBLIC https://aspis.djbmaths.uk/relay/devnet
        print("Devnet browser: Automatic transfer via public https://aspis.djbmaths.uk/relay/devnet...", flush=True)
        tab.eval("window.flowResults.payment = null; document.querySelector('#open-send').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'send'", 10, "send view")
        tab.eval("document.querySelector('#seg-private').click()")
        tab.eval("{const rs=document.querySelector('#recipient-select'); rs.value='acct:1'; rs.dispatchEvent(new Event('change',{bubbles:true}));}")
        tab.eval("{const el=document.querySelector('#pay-amount'); el.value='0.040'; el.dispatchEvent(new Event('input',{bubbles:true}));}")
        tab.wait_for("!document.querySelector('#prove').disabled", 30, "prove enabled")
        t0 = time.monotonic()
        tab.eval("document.querySelector('#prove').click()")
        pay1 = tab.wait_for("window.flowResults && window.flowResults.payment ? window.flowResults.payment : null", 240, "auto transfer")
        w1 = round(time.monotonic() - t0, 3)
        assert not pay1.get("error") and pay1.get("kora_submitted") is True and pay1.get("kora_relayer") == PUBLIC_DEVNET_RELAY, pay1
        tx1 = fetch_tx_summary(rpc_url, pay1["verify_sig"])
        assert tx1["err"] is None and tx1["cu"] < 1_300_000, tx1
        report["auto_transfer_public_kora"] = {
            "wall_s": w1, "kora_relayer": pay1["kora_relayer"], "kora_signer": pay1["kora_signer"],
            "proof_seconds": pay1.get("prove_seconds") or pay1.get("proof_seconds"),
            "verify_tx": tx1, "open_sig": pay1.get("open_sig"), "close_sig": pay1.get("close_sig"),
        }
        print(f"   PASS browser Automatic transfer CU={tx1['cu']} sig={tx1['signature']}", flush=True)
        tab.wait_for("document.querySelector('main').dataset.view === 'receipt'", 30, "tr receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'home' && !window.__dbg().busy", 120, "home after tr")

        # 3. Browser Automatic Withdrawal to an EMPTY (0 SOL) destination via PUBLIC https://aspis.djbmaths.uk/relay/devnet
        print("Devnet browser: Automatic withdrawal to empty destination via public Kora...", flush=True)
        tab.eval("window.flowResults.withdrawal = null; document.querySelector('#open-send').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'send'", 10, "send view wd")
        tab.eval("document.querySelector('#seg-public').click()")
        tab.eval("{const ds=document.querySelector('#destination-select'); ds.value='paste'; ds.dispatchEvent(new Event('change',{bubbles:true}));}")
        tab.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{keys['empty_dest'].pubkey()}'; pa.dispatchEvent(new Event('input',{{bubbles:true}}));}}")
        tab.eval("{const el=document.querySelector('#pay-amount'); el.value='0.030'; el.dispatchEvent(new Event('input',{bubbles:true}));}")
        tab.wait_for("!document.querySelector('#withdraw').disabled", 30, "withdraw enabled")
        t0 = time.monotonic()
        tab.eval("document.querySelector('#withdraw').click()")
        wd1 = tab.wait_for("window.flowResults && window.flowResults.withdrawal ? window.flowResults.withdrawal : null", 240, "auto withdrawal")
        w2 = round(time.monotonic() - t0, 3)
        assert not wd1.get("error") and wd1.get("kora_submitted") is True and wd1.get("kora_relayer") == PUBLIC_DEVNET_RELAY, wd1
        tx2 = fetch_tx_summary(rpc_url, wd1["verify_sig"])
        empty_after = bal(rpc_url, str(keys["empty_dest"].pubkey()))
        assert tx2["err"] is None and tx2["cu"] < 1_300_000 and empty_after == 30_000_000, (tx2, empty_after)
        report["auto_withdrawal_public_kora"] = {
            "wall_s": w2, "kora_relayer": wd1["kora_relayer"], "dest_after_lamports": empty_after,
            "verify_tx": tx2, "open_sig": wd1.get("open_sig"), "close_sig": wd1.get("close_sig"),
        }
        print(f"   PASS browser Automatic withdrawal CU={tx2['cu']} sig={tx2['signature']} dest=0->30,000,000", flush=True)
        tab.wait_for("document.querySelector('main').dataset.view === 'receipt'", 30, "wd receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'home' && !window.__dbg().busy", 120, "home after wd")

        # 4. Relayer-down: set dead relayer in Advanced settings
        print("Devnet browser: testing relayer-down Automatic transfer fallback...", flush=True)
        tab.eval("document.querySelector('#relayer-box').open = true; document.querySelector('#relayer-list').value = 'http://127.0.0.1:29699'; document.querySelector('#relayer-save').click();")
        tab.wait_for("window.v2SubmissionState && window.v2SubmissionState.fallback === true", 30, "relayer fallback")
        tab.eval("window.flowResults.payment = null; document.querySelector('#open-send').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'send'", 10, "send view fb")
        tab.eval("document.querySelector('#seg-private').click()")
        priv_note = tab.eval("({hidden: document.querySelector('#send-self-privacy').hidden, text: document.querySelector('#send-self-privacy').textContent})")
        assert priv_note["hidden"] is False and "paying address is visible on chain" in priv_note["text"].lower(), priv_note
        tab.eval("{const rs=document.querySelector('#recipient-select'); rs.value='acct:1'; rs.dispatchEvent(new Event('change',{bubbles:true}));}")
        tab.eval("{const el=document.querySelector('#pay-amount'); el.value='0.020'; el.dispatchEvent(new Event('input',{bubbles:true}));}")
        tab.wait_for("!document.querySelector('#prove').disabled", 30, "prove enabled fb")
        t0 = time.monotonic()
        tab.eval("document.querySelector('#prove').click()")
        pay_fb = tab.wait_for("window.flowResults && window.flowResults.payment ? window.flowResults.payment : null", 240, "fb transfer")
        w3 = round(time.monotonic() - t0, 3)
        assert not pay_fb.get("error") and pay_fb.get("self_submitted") is True and pay_fb.get("provider_signatures") == 1, pay_fb
        tx3 = fetch_tx_summary(rpc_url, pay_fb["verify_sig"])
        assert tx3["err"] is None and tx3["cu"] < 1_300_000, tx3
        report["relayer_down_transfer_fallback"] = {
            "wall_s": w3, "privacy_note": priv_note, "verify_tx": tx3,
            "fund_sig": pay_fb.get("fund_sig"), "close_sig": pay_fb.get("close_sig"), "sweep_sig": pay_fb.get("sweep_sig"),
        }
        print(f"   PASS browser relayer-down transfer fallback CU={tx3['cu']} sig={tx3['signature']}", flush=True)
        tab.wait_for("document.querySelector('main').dataset.view === 'receipt'", 30, "fb tr receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'home' && !window.__dbg().busy", 120, "home after fb tr")

        # 5. Relayer-down Withdrawal: NEVER self-submits silently -> opens modal dialog -> click "Destination pays its own fee"!
        print("Devnet browser: testing relayer-down withdrawal dialog + Destination pays its own fee...", flush=True)
        dest_before = bal(rpc_url, str(keys["destination"].pubkey()))
        tab.eval("window.flowResults.withdrawal = null; window.v2WithdrawalDialog = null; document.querySelector('#open-send').click()")
        tab.wait_for("document.querySelector('main').dataset.view === 'send'", 10, "send view wd fb")
        tab.eval("document.querySelector('#seg-public').click()")
        tab.eval("{const ds=document.querySelector('#destination-select'); ds.value='paste'; ds.dispatchEvent(new Event('change',{bubbles:true}));}")
        tab.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{keys['destination'].pubkey()}'; pa.dispatchEvent(new Event('input',{{bubbles:true}}));}}")
        tab.eval("{const el=document.querySelector('#pay-amount'); el.value='0.020'; el.dispatchEvent(new Event('input',{bubbles:true}));}")
        tab.wait_for("!document.querySelector('#withdraw').disabled", 30, "withdraw enabled fb")
        tab.eval("document.querySelector('#withdraw').click()")
        dlg_state = tab.wait_for("window.v2WithdrawalDialog && window.v2WithdrawalDialog.open === true ? window.v2WithdrawalDialog : null", 30, "withdrawal fallback dialog")
        dlg_dom = tab.eval("""({
            hidden: document.querySelector('#withdrawal-fallback-dialog').hidden,
            warningHidden: document.querySelector('#wd-dlg-warning').hidden,
            warningText: document.querySelector('#wd-dlg-warning').textContent,
            retryHidden: document.querySelector('#wd-dlg-retry').hidden,
            destHidden: document.querySelector('#wd-dlg-dest').hidden,
            connText: document.querySelector('#wd-dlg-connected').textContent,
        })""")
        assert dlg_dom["hidden"] is False and dlg_dom["warningHidden"] is False, dlg_dom
        assert "publicly linked to the address you withdraw to" in dlg_dom["warningText"], dlg_dom
        assert dlg_dom["retryHidden"] is False and dlg_dom["destHidden"] is False, dlg_dom
        assert "links it to the destination" in dlg_dom["connText"], dlg_dom

        # Click "Destination pays its own fee"
        t0 = time.monotonic()
        tab.eval("document.querySelector('#wd-dlg-dest').click()")
        wd_dest = tab.wait_for("window.flowResults && window.flowResults.withdrawal ? window.flowResults.withdrawal : null", 240, "dest-pays withdrawal")
        w4 = round(time.monotonic() - t0, 3)
        assert not wd_dest.get("error") and wd_dest.get("self_submitted") is True and wd_dest.get("destination_pays") is True, wd_dest
        assert wd_dest.get("funding_payer") == str(keys["destination"].pubkey()), wd_dest
        tx4 = fetch_tx_summary(rpc_url, wd_dest["verify_sig"])
        fund4 = fetch_tx_summary(rpc_url, wd_dest["fund_sig"])
        assert tx4["err"] is None and tx4["cu"] < 1_300_000, tx4
        assert fund4["fee_payer"] == str(keys["destination"].pubkey()), fund4
        assert str(keys["user"].pubkey()) not in fund4["signers"] and str(keys["user"].pubkey()) not in tx4["signers"], "depositor leaked into dest-pays withdrawal!"
        dest_after = bal(rpc_url, str(keys["destination"].pubkey()))
        report["relayer_down_withdrawal_dest_pays"] = {
            "wall_s": w4,
            "dialog_state": dlg_state,
            "dialog_dom": dlg_dom,
            "funding_payer": wd_dest["funding_payer"],
            "depositor_absent": str(keys["user"].pubkey()) not in fund4["signers"] and str(keys["user"].pubkey()) not in tx4["signers"],
            "dest_net_delta_lamports": dest_after - dest_before,
            "fund_tx": fund4,
            "verify_tx": tx4,
            "close_sig": wd_dest.get("close_sig"),
            "sweep_sig": wd_dest.get("sweep_sig"),
        }
        print(f"   PASS browser destination-pays withdrawal CU={tx4['cu']} sig={tx4['signature']} delta={dest_after - dest_before}", flush=True)

        assert len(tab.exceptions) == 0, f"page exceptions: {tab.exceptions}"
        report["page_exceptions"] = 0
        tab.close()
    finally:
        cleanup()
        time.sleep(1.0)
        swept = {}
        for name, kp in keys.items():
            try:
                b = bal(rpc_url, str(kp.pubkey()))
                if b > 5000:
                    send_sol(rpc_url, kp, payer.pubkey(), b - 5000)
                    swept[name] = b - 5000
            except Exception as e:
                print(f"sweep warning ({name}): {e}", flush=True)
        report["swept_lamports"] = swept
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(report, indent=2) + "\n")
        print(f"Wrote {args.out_json}", flush=True)


if __name__ == "__main__":
    main()
