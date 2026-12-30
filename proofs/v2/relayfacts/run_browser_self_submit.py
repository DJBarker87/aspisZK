#!/usr/bin/env python3
"""Headless-Chromium devnet test of Aspis V2 browser wallet self-submission (NO relayer).

Starts demo_server_v2.py with `relayer: null` (no relayer_v2 process running at all, `/relay/*`
returns HTTP 404), opens the browser wallet with `?relayer=0`, shields 0.150 SOL, and sends a
0.050 SOL private payment with the user's own connected wallet funding an in-browser ephemeral
session keypair (one v0 provider signature) that stages, settles (one atomic Transaction V1
under 1,299,999 CU), closes staging accounts, and sweeps remaining lamports back to the user.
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
    if "error" in v:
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
            n_ro_sig = int(hdr["numReadonlySignedAccounts"])
            n_ro_unsig = int(hdr["numReadonlyUnsignedAccounts"])
            acct_rows = []
            for idx, k in enumerate(keys):
                is_sig = idx < n_sig
                is_rw = (idx < n_sig - n_ro_sig) if is_sig else (idx < len(keys) - n_ro_unsig)
                acct_rows.append({"index": idx, "pubkey": k, "signer": is_sig, "writable": is_rw})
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
                "accounts": acct_rows,
                "programs_invoked": sorted({keys[ix["programIdIndex"]] for ix in msg["instructions"]}),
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
    assert genesis != MAINNET_GENESIS, "refusing mainnet"
    assert genesis == ids["genesis"], genesis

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
    assert str(master) == ids["sol"]["master"] and str(vault) == ids["sol"]["vault"]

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
        # Fund user (0.150 deposit + ~0.48 temporary staging rent + fees) and keeper
        for name, lam in (("user", 800_000_000), ("payer", 100_000_000)):
            if bal(args.rpc_url, str(keys[name].pubkey())) < lam // 2:
                sig = send_sol(args.rpc_url, payer, keys[name].pubkey(), lam)
                print(f"Funded browser {name} ({keys[name].pubkey()}) {lam} sig={sig}", flush=True)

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
            "relayer": None,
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
        assert cfg_doc is not None and cfg_doc["relayer"] is None, cfg_doc

        # Verify /relay/fees returns HTTP 404 (no relayer running)
        relay_status = None
        try:
            urllib.request.urlopen(f"{base_url}/relay/fees", timeout=5)
            relay_status = 200
        except urllib.error.HTTPError as e:
            relay_status = e.code
        assert relay_status == 404, f"expected 404 on /relay/fees, got {relay_status}"
        report["relay_fees_http_status"] = relay_status
        report["config_relayer"] = cfg_doc["relayer"]
        print(f"demo_server_v2 ready (relayer=None, /relay/fees={relay_status})", flush=True)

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
                time.sleep(0.2)
        assert tab is not None, "chrome did not open CDP"

        # Connect in zero-relayer self-submit mode
        nav_url = f"{base_url}/demo/?provider=test&key={token.decode()}&run=selfsub&threads=8&coin=largest&keymode=random&relayer=0"
        tab.call("Page.navigate", {"url": nav_url})
        tab.wait_for("typeof window.__dbg === 'function' && document.querySelector('#connect') !== null && !document.querySelector('#connect').disabled", 60, "connect button ready")
        tab.eval("document.querySelector('#connect').click()")
        try:
            tab.wait_for("window.syncResult && !window.syncResult.error && !document.querySelector('#v-home').hidden", 180, "connect + sync")
        except RuntimeError:
            diag = tab.eval("({syncResult: window.syncResult, status: document.querySelector('#status')?.textContent, homeHidden: document.querySelector('#v-home')?.hidden})")
            raise RuntimeError(f"connect + sync failed: {diag}; exceptions={tab.exceptions}")
        print("Browser connected and synced (relayer=0)", flush=True)

        # Shield 0.150 SOL
        tab.eval("document.querySelector('#open-shield').click()")
        tab.eval("{const el=document.querySelector('#deposit-amount'); el.value='0.150'; el.dispatchEvent(new Event('input'));}")
        tab.wait_for("!document.querySelector('#deposit').disabled", 30, "shield enabled")
        tab.eval("window.demoResult=null; document.querySelector('#deposit').click()")
        sh_res = tab.wait_for("window.demoResult", 300, "shield 0.150")
        assert not sh_res.get("error"), f"shield failed: {sh_res}"
        tab.wait_for("!document.querySelector('#v-receipt').hidden", 60, "shield receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("!document.querySelector('#v-home').hidden && !window.__dbg().busy", 120, "home after shield")
        report["shield"] = {"signature": sh_res.get("signature"), "cu": sh_res.get("compute_units"), "step_seconds": sh_res.get("step_seconds")}
        print(f"Browser shield OK: sig={sh_res.get('signature')} cu={sh_res.get('compute_units')}", flush=True)

        # Private SOL payment 0.050 SOL to Account 2 with NO relayer!
        u_before = bal(args.rpc_url, str(keys["user"].pubkey()))
        tab.eval("document.querySelector('#open-send').click()")
        tab.eval("document.querySelector('#seg-private').click()")
        tab.eval("{const rs=document.querySelector('#recipient-select'); rs.value='acct:1'; rs.dispatchEvent(new Event('change'));}")
        tab.eval("{const el=document.querySelector('#pay-amount'); el.value='0.050'; el.dispatchEvent(new Event('input'));}")
        tab.wait_for("!document.querySelector('#prove').disabled", 30, "prove enabled")
        tab.eval("window.demoResult=null; document.querySelector('#prove').click()")
        pay_res = tab.wait_for("window.demoResult", 600, "browser self-submit payment")
        assert not pay_res.get("error"), f"browser self-submit failed: {pay_res}"
        assert pay_res.get("self_submitted") is True, pay_res
        tab.wait_for("!document.querySelector('#v-receipt').hidden", 60, "payment receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("!document.querySelector('#v-home').hidden && !window.__dbg().busy", 120, "home after payment")
        u_after = bal(args.rpc_url, str(keys["user"].pubkey()))

        # Switch to Account 2 and scan to verify receipt of 0.050 SOL
        tab.eval("{window.demoResult=null; const ss=document.querySelector('#scan-select'); ss.value='acct:1'; ss.dispatchEvent(new Event('change'));}")
        scan_res = tab.wait_for("window.demoResult", 180, "account 2 scan")
        assert not scan_res.get("error") and scan_res.get("value") == 50, scan_res
        tab.close()

        tx_fund = fetch_tx_summary(args.rpc_url, pay_res["fund_sig"])
        tx_open = fetch_tx_summary(args.rpc_url, pay_res["open_sig"])
        tx_verify = fetch_tx_summary(args.rpc_url, pay_res["verify_sig"])
        tx_close = fetch_tx_summary(args.rpc_url, pay_res["close_sig"]) if pay_res.get("close_sig") else None
        tx_sweep = fetch_tx_summary(args.rpc_url, pay_res["sweep_sig"]) if pay_res.get("sweep_sig") else None
        assert tx_fund["fee_payer"] == str(keys["user"].pubkey())
        assert tx_verify["fee_payer"] == pay_res["session_payer"]
        assert tx_verify["cu"] < 1_300_000
        assert len(tab.exceptions) == 0, tab.exceptions

        report["browser_self_submit"] = {
            "proof_seconds": pay_res.get("proof_seconds"),
            "step_seconds": pay_res.get("step_seconds"),
            "prover_mode": pay_res.get("prover_mode"),
            "prover_threads": pay_res.get("prover_threads"),
            "provider_signatures": pay_res.get("provider_signatures"),
            "upload_count": pay_res.get("upload_count"),
            "funding_payer": pay_res.get("funding_payer"),
            "session_payer": pay_res.get("session_payer"),
            "user_lamports_before": u_before,
            "user_lamports_after": u_after,
            "user_net_lamports_spent": u_before - u_after,
            "fund_tx": tx_fund,
            "open_tx": tx_open,
            "verify_tx": tx_verify,
            "close_tx": tx_close,
            "sweep_tx": tx_sweep,
            "recipient_account2_scan_value": scan_res.get("value"),
            "page_exceptions": len(tab.exceptions),
        }
        print(f"Browser self-submit PASS: verify_sig={pay_res['verify_sig']} cu={tx_verify['cu']} funding_payer={tx_fund['fee_payer']} session_payer={tx_verify['fee_payer']} net_spent={u_before - u_after}", flush=True)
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
        report["sweep"] = {
            "swept_lamports": swept,
            "payer_before": start_payer,
            "payer_after": end_payer,
            "payer_net_cost_lamports": start_payer - end_payer,
        }
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(report, indent=2) + "\n")
        print(f"Done. Wrote {args.out_json}; payer net cost={start_payer - end_payer} lamports", flush=True)


if __name__ == "__main__":
    main()
