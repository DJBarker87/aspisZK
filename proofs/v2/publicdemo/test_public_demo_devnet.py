#!/usr/bin/env python3
"""Headless Chromium visitor test against the staged Devnet public V2 demo.

Runs against the staged loopback server (http://127.0.0.1:29730/demo/) through the
PUBLIC Devnet relayer (https://aspis.djbmaths.uk/relay/devnet) and the always-on
Devnet checkpoint keeper. Injects a standard Wallet-Standard browser wallet via CDP
(zero test-provider hooks on the server) and runs:
  1. Connect Wallet-Standard wallet -> create 24-word recovery phrase wallet
  2. Verify UI amount cap (0.600 SOL rejected, Max 0.500 SOL)
  3. Shield 0.080 SOL
  4. Immediately send 0.030 SOL privately (observing Waiting for checkpoint -> always-on keeper -> Kora)
  5. Withdraw 0.020 SOL to a brand-new 0 SOL address through the public relayer
  6. Return leftover test SOL to the funding wallet

Usage:
  test_public_demo_devnet.py --demo-url http://127.0.0.1:29730/demo/ \
    --rpc-url http://127.0.0.1:29731 --payer-keyfile KEY.json --out-json REPORT.json
"""
from __future__ import annotations

import argparse
import atexit
import base64
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time
import urllib.parse
import urllib.request
import websocket

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from timing_gate import analyze_and_gate_payment, parse_rpc_post
from solders.hash import Hash
from solders.keypair import Keypair
from solders.message import Message
from solders.pubkey import Pubkey
from solders.system_program import TransferParams, transfer
from solders.transaction import Transaction

CHROME = pathlib.Path.home() / ".cache/ms-playwright/chromium_headless_shell-1228/chrome-headless-shell-linux64/chrome-headless-shell"
DEVNET_POOL_MASTER = "9CFPBaMvnLsZwaThsAH44PMZ39RCJqGmTSF5jXvqpxJG"
PUBLIC_DEVNET_RELAY = "https://aspis.djbmaths.uk/relay/devnet"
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


def rpc(url: str, method: str, params=None):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    with urllib.request.urlopen(urllib.request.Request(url, body, {"Content-Type": "application/json"}), timeout=120) as r:
        v = json.load(r)
    if v.get("error"):
        raise RuntimeError(f"RPC {method}: {v['error']}")
    return v["result"]


def bal(url: str, pk: str) -> int:
    return int(rpc(url, "getBalance", [pk, {"commitment": "confirmed"}])["value"])


def send_sol(url: str, src: Keypair, dst: Pubkey, lamports: int) -> str:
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
        except Exception:
            if attempt == 4:
                raise
            time.sleep(1 + attempt)
    raise RuntimeError("unreachable")


def fetch_tx_summary(url: str, sig: str) -> dict:
    for _ in range(40):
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
            }
        time.sleep(0.5)
    raise RuntimeError(f"getTransaction unavailable for {sig}")


def find_keeper_checkpoint_after(url: str, min_slot: int) -> dict | None:
    rows = rpc(url, "getSignaturesForAddress", [DEVNET_POOL_MASTER, {"limit": 20, "commitment": "finalized"}])
    for r in reversed(rows):
        if r["err"] is not None or r["slot"] < min_slot:
            continue
        tx = rpc(url, "getTransaction", [r["signature"], {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}])
        if not tx:
            continue
        msg = tx["transaction"]["message"]
        keys = msg["accountKeys"]
        for ix in msg["instructions"]:
            # AS2C magic in base58 starts with 4w...; decode cleanly
            raw = base58_decode(ix["data"])
            if raw[:4] == b"AS2C":
                return {
                    "signature": r["signature"],
                    "slot": tx["slot"],
                    "cu": tx["meta"].get("computeUnitsConsumed"),
                    "fee_payer": keys[0],
                }
    return None


def base58_decode(s: str) -> bytes:
    a = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
    n = 0
    for c in s:
        n = n * 58 + a.index(c)
    return b"\x00" * (len(s) - len(s.lstrip("1"))) + (n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b"")


WALLET_STANDARD_SHIM_TEMPLATE = r"""
(() => {
  const ADDR = __ADDR__;
  const PUBBYTES = new Uint8Array(__PUBBYTES__);
  let reqId = 0;
  const pending = new Map();
  window.__wsResolve = (id, hexResult, errMsg) => {
    const p = pending.get(id);
    if (!p) return;
    pending.delete(id);
    if (errMsg) p.reject(new Error(errMsg));
    else p.resolve(hexResult);
  };
  const hex = b => Array.from(b, x => x.toString(16).padStart(2, '0')).join('');
  const unhex = s => Uint8Array.from(s.match(/../g) || [], x => parseInt(x, 16));
  const callHost = (op, payloadHex) => new Promise((resolve, reject) => {
    const id = ++reqId;
    pending.set(id, {resolve, reject});
    window.__wsHostSign(JSON.stringify({id, op, payloadHex}));
  });
  const account = Object.freeze({
    address: ADDR,
    publicKey: PUBBYTES,
    chains: ['solana:devnet'],
    features: ['solana:signTransaction', 'solana:signMessage'],
  });
  const wallet = Object.freeze({
    version: '1.0.0',
    name: 'Test Standard Wallet',
    icon: 'data:image/svg+xml,<svg xmlns="http://www.w3.org/2000/svg"/>',
    chains: ['solana:devnet'],
    accounts: [account],
    features: {
      'standard:connect': {
        version: '1.0.0',
        async connect() { return {accounts: [account]}; },
      },
      'solana:signTransaction': {
        version: '1.0.0',
        supportedTransactionVersions: ['legacy', 0],
        async signTransaction(...inputs) {
          const out = [];
          for (const inp of inputs) {
            const signedHex = await callHost('signTx', hex(Uint8Array.from(inp.transaction)));
            out.push({signedTransaction: unhex(signedHex)});
          }
          return out;
        },
      },
      'solana:signMessage': {
        version: '1.0.0',
        async signMessage(...inputs) {
          const out = [];
          for (const inp of inputs) {
            const sigHex = await callHost('signMsg', hex(Uint8Array.from(inp.message)));
            out.push({signedMessage: Uint8Array.from(inp.message), signature: unhex(sigHex)});
          }
          return out;
        },
      },
    },
  });
  const reg = (api) => { try { api.register(wallet); } catch {} };
  window.addEventListener('wallet-standard:app-ready', (e) => reg(e.detail));
  window.dispatchEvent(new CustomEvent('wallet-standard:register-wallet', {detail: reg}));
})();
"""


class CdpTab:
    def __init__(self, ws_url: str, signer: Keypair) -> None:
        self.ws = websocket.create_connection(ws_url, timeout=1800, suppress_origin=True)
        self.signer = signer
        self.seq = 0
        self.exceptions: list = []
        self.phase = "init"
        self.sessions: dict[str, dict] = {}
        self.requests: dict[tuple[str, str], dict] = {}
        self.ordered_requests: list[dict] = []
        self.call("Runtime.enable")
        self.call("Page.enable")
        self.call("Network.enable")
        self.call(
            "Target.setAutoAttach",
            {"autoAttach": True, "waitForDebuggerOnStart": True, "flatten": True},
        )
        self.call("Runtime.addBinding", {"name": "__wsHostSign"})

    def _send_no_wait(self, method: str, params=None, session_id: str | None = None) -> int:
        self.seq += 1
        sid = self.seq
        msg: dict = {"id": sid, "method": method, "params": params or {}}
        if session_id:
            msg["sessionId"] = session_id
        self.ws.send(json.dumps(msg))
        return sid

    def _handle_event(self, v: dict) -> None:
        m = v.get("method")
        sid = v.get("sessionId") or "page"
        params = v.get("params") or {}
        if m == "Target.attachedToTarget":
            child_sid = params.get("sessionId")
            info = params.get("targetInfo") or {}
            url = info.get("url") or ""
            self.sessions[child_sid] = {"type": info.get("type") or "", "url": url}
            if child_sid:
                if "prove-subworker" not in url:
                    self._send_no_wait("Network.enable", {}, session_id=child_sid)
                self._send_no_wait("Runtime.runIfWaitingForDebugger", {}, session_id=child_sid)
        elif m == "Network.requestWillBeSent":
            req_id = params.get("requestId")
            req = params.get("request") or {}
            url = req.get("url") or ""
            rpc_method, rpc_meta = parse_rpc_post(url, req.get("postData"))
            rec = {
                "phase": self.phase,
                "url": url,
                "path": urllib.parse.urlsplit(url).path,
                "http_method": req.get("method") or "",
                "rpc_method": rpc_method,
                "rpc_meta": rpc_meta,
                "start_ts": params.get("timestamp"),
                "end_ts": None,
                "duration_ms": None,
            }
            self.requests[(sid, req_id)] = rec
            self.ordered_requests.append(rec)
        elif m == "Network.loadingFinished":
            rec = self.requests.get((sid, params.get("requestId")))
            if rec is not None:
                rec["end_ts"] = params.get("timestamp")
                if rec["start_ts"] is not None and rec["end_ts"] is not None:
                    rec["duration_ms"] = round((rec["end_ts"] - rec["start_ts"]) * 1000.0, 2)
        elif m == "Network.loadingFailed":
            rec = self.requests.get((sid, params.get("requestId")))
            if rec is not None:
                rec["end_ts"] = params.get("timestamp")
                if rec["start_ts"] is not None and rec["end_ts"] is not None:
                    rec["duration_ms"] = round((rec["end_ts"] - rec["start_ts"]) * 1000.0, 2)
        elif m == "Runtime.exceptionThrown":
            self.exceptions.append(params["exceptionDetails"])
            print("PAGE EXCEPTION:", json.dumps(params["exceptionDetails"])[:400], flush=True)
        elif m == "Runtime.bindingCalled" and params.get("name") == "__wsHostSign":
            req = json.loads(params["payload"])
            rid = req["id"]
            op = req["op"]
            raw = bytes.fromhex(req["payloadHex"])
            try:
                if op == "signTx":
                    # raw is [numSigs, ...emptySigs(64*n), ...messageBytes]
                    n = raw[0]
                    assert n == 1, f"expected 1 signer, got {n}"
                    msg = raw[1 + 64:]
                    sig = bytes(self.signer.sign_message(msg))
                    signed_wire = bytes([1]) + sig + msg
                    out_hex = signed_wire.hex()
                elif op == "signMsg":
                    sig = bytes(self.signer.sign_message(raw))
                    out_hex = sig.hex()
                else:
                    raise ValueError(f"unknown op {op}")
                js = f"window.__wsResolve({rid}, {json.dumps(out_hex)}, null)"
            except Exception as e:
                js = f"window.__wsResolve({rid}, null, {json.dumps(str(e))})"
            self._send_no_wait("Runtime.evaluate", {"expression": js})

    def call(self, method: str, params=None):
        sid = self._send_no_wait(method, params)
        while True:
            v = json.loads(self.ws.recv())
            if "method" in v:
                self._handle_event(v)
                continue
            if v.get("id") == sid:
                if "error" in v:
                    raise RuntimeError(f"CDP {method} error: {v['error']}")
                return v["result"]

    def eval(self, expr: str):
        r = self.call("Runtime.evaluate", {"expression": expr, "awaitPromise": True, "returnByValue": True})
        if "exceptionDetails" in r:
            raise RuntimeError(f"JS exception: {r['exceptionDetails']}")
        return r.get("result", {}).get("value")

    def wait_for(self, expr: str, timeout: float = 300, label: str = "condition", poll: float = 0.5):
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline:
            v = self.eval(expr)
            if v:
                return v
            time.sleep(poll)
        diag = self.eval(
            "({view: document.querySelector('main')?.dataset?.view, status: document.querySelector('#status')?.textContent, "
            "busy: window.__dbg?.()?.busy, demoResult: window.demoResult, ckpt: window.v2CheckpointWait})"
        )
        raise RuntimeError(f"timeout waiting for {label}; diag={diag}; exceptions={self.exceptions}")

    def close(self) -> None:
        try:
            self.ws.close()
        except Exception:
            pass


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--demo-url", default="http://127.0.0.1:29730/demo/")
    ap.add_argument("--rpc-url", default="http://127.0.0.1:29731")
    ap.add_argument("--expected-relay", default=PUBLIC_DEVNET_RELAY)
    ap.add_argument("--max-post-proving-ms", type=float, default=12000.0)
    ap.add_argument("--payer-keyfile", required=True, type=pathlib.Path)
    ap.add_argument("--out-json", required=True, type=pathlib.Path)
    args = ap.parse_args()

    payer = Keypair.from_bytes(bytes(json.loads(args.payer_keyfile.read_text())))
    user = Keypair()
    empty_dest = Keypair()
    assert bal(args.rpc_url, str(empty_dest.pubkey())) == 0

    report: dict = {
        "cluster": "devnet",
        "demo_url": args.demo_url,
        "public_relay": args.expected_relay,
        "max_post_proving_ms": args.max_post_proving_ms,
        "user_pubkey": str(user.pubkey()),
        "empty_dest_pubkey": str(empty_dest.pubkey()),
    }

    profile_dir = pathlib.Path(tempfile.mkdtemp(prefix="v2-demo-devnet-chrome-"))
    cdp_port = 29741
    try:
        fund_sig = send_sol(args.rpc_url, payer, user.pubkey(), 600_000_000)
        report["test_user_fund_sig"] = fund_sig

        chrome = subprocess.Popen(
            [
                str(CHROME),
                f"--remote-debugging-port={cdp_port}",
                f"--user-data-dir={profile_dir}",
                "--no-sandbox",
                "--disable-gpu",
                "--disable-dev-shm-usage",
                "about:blank",
            ],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        PROCS.append(chrome)

        ws_url = None
        for _ in range(40):
            try:
                with urllib.request.urlopen(f"http://127.0.0.1:{cdp_port}/json/list", timeout=2) as r:
                    tabs = json.load(r)
                page_tabs = [t for t in tabs if t.get("type") == "page" and t.get("webSocketDebuggerUrl")]
                if page_tabs:
                    ws_url = page_tabs[0]["webSocketDebuggerUrl"]
                    break
            except Exception:
                time.sleep(0.25)
        assert ws_url, "headless Chrome CDP did not start"

        tab = CdpTab(ws_url, user)
        shim = WALLET_STANDARD_SHIM_TEMPLATE.replace("__ADDR__", json.dumps(str(user.pubkey()))).replace(
            "__PUBBYTES__", json.dumps(list(bytes(user.pubkey())))
        )
        tab.call("Page.addScriptToEvaluateOnNewDocument", {"source": shim})
        tab.call("Page.navigate", {"url": args.demo_url})

        tab.wait_for("document.querySelector('#connect') && /Test Standard Wallet/.test(document.querySelector('#wallet-detect-note')?.textContent || '')", 30, "wallet-standard detection")
        report["wallet_detected_text"] = tab.eval("document.querySelector('#wallet-detect-note').textContent")
        report["cross_origin_isolated"] = tab.eval("window.crossOriginIsolated")

        # Click Connect -> create 24-word recovery phrase wallet like a visitor
        tab.eval("document.querySelector('#connect').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'mode' && document.querySelectorAll('#v-mode button').length >= 2", 30, "mode selection")
        tab.eval("Array.from(document.querySelectorAll('#v-mode button')).find(b => b.textContent.includes('New wallet with a recovery phrase')).click()")
        tab.wait_for("document.querySelectorAll('.phrase li').length === 24", 30, "24-word phrase display")
        words = tab.eval("Array.from(document.querySelectorAll('.phrase li')).map(li => li.textContent)")
        assert len(words) == 24
        # Fill the 3 confirmation word inputs
        tab.eval(f"""(() => {{
          const words = {json.dumps(words)};
          const inputs = Array.from(document.querySelectorAll('#v-mode input'));
          for (const inp of inputs) {{
            const m = /Word (\\d+)/.exec(inp.placeholder || inp.ariaLabel || '');
            if (!m) throw Error('missing word position');
            inp.value = words[Number(m[1]) - 1];
          }}
          Array.from(document.querySelectorAll('#v-mode button')).find(b => b.textContent.includes('I have written it down')).click();
        }})()""")

        tab.wait_for("document.querySelector('main')?.dataset?.view === 'home' && window.syncResult && !window.syncResult.error", 120, "home view & initial balance sync")
        sub_state = tab.eval("window.v2SubmissionState")
        report["automatic_initial_state"] = sub_state
        assert sub_state["mode"] == "auto" and sub_state["relayer"] == args.expected_relay, sub_state

        # Verify deposit amount cap (0.600 SOL disabled with Max 0.500 SOL)
        tab.eval("document.querySelector('#open-shield').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'shield'", 10, "shield view")
        tab.eval("(() => { const i = document.querySelector('#deposit-amount'); i.value = '0.600'; i.dispatchEvent(new Event('input')); })()")
        cap_check = tab.eval("({disabled: document.querySelector('#deposit').disabled, hint: document.querySelector('#deposit-hint').textContent})")
        report["deposit_cap_check"] = cap_check
        assert cap_check["disabled"] is True and cap_check["hint"] == "Max 0.500 SOL", cap_check

        # 1. Shield 0.080 SOL
        t0 = time.monotonic()
        tab.eval("(() => { const i = document.querySelector('#deposit-amount'); i.value = '0.080'; i.dispatchEvent(new Event('input')); document.querySelector('#deposit').click(); })()")
        tab.wait_for("window.flowResults?.deposit && !window.__dbg().busy", 240, "devnet deposit")
        dep_wall = round(time.monotonic() - t0, 3)
        dep_res = tab.eval("window.flowResults.deposit")
        assert not dep_res.get("error"), dep_res
        dep_tx = fetch_tx_summary(args.rpc_url, dep_res["signature"])
        report["deposit"] = {"wall_s": dep_wall, "tx": dep_tx}
        print("DEVNET DEPOSIT OK:", dep_tx["signature"], "cu=", dep_tx["cu"], "wall=", dep_wall, flush=True)

        tab.wait_for("document.querySelector('main')?.dataset?.view === 'receipt'", 30, "deposit receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'home' && !window.__dbg().busy && window.hiddenBalance?.totals?.[0]?.value === '80'", 120, "post-deposit balance")

        # 2. Private transfer 0.030 SOL through configured relay + always-on keeper
        tab.eval("document.querySelector('#open-send').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'send'", 10, "send view")
        tab.phase = "transfer"
        t0 = time.monotonic()
        tab.eval("(() => { const i = document.querySelector('#pay-amount'); i.value = '0.030'; i.dispatchEvent(new Event('input')); document.querySelector('#prove').click(); })()")
        tab.wait_for("window.flowResults?.payment && !window.__dbg().busy", 240, "devnet private transfer", poll=0.05)
        pay_wall = round(time.monotonic() - t0, 3)
        tab.phase = "between"
        pay_res = tab.eval("window.flowResults.payment")
        ckpt_wait_pay = tab.eval("window.v2CheckpointWait")
        assert not pay_res.get("error"), pay_res
        pay_timing = analyze_and_gate_payment(
            tab.ordered_requests,
            phase="transfer",
            wall_ms=pay_wall * 1000.0,
            proof_seconds=float(pay_res.get("proof_seconds", 0)),
            proof_pk=pay_res.get("proof_pk"),
            max_post_proving_ms=args.max_post_proving_ms,
            min_upload_txs=19,
            min_concurrent_sends=4,
        )
        pay_tx = fetch_tx_summary(args.rpc_url, pay_res["verify_sig"])
        keeper_ckpt_1 = find_keeper_checkpoint_after(args.rpc_url, dep_tx["slot"])
        report["private_transfer"] = {
            "wall_s": pay_wall,
            "proof_seconds": round(float(pay_res.get("proof_seconds", 0)), 3),
            "prover_mode": pay_res.get("prover_mode"),
            "prover_threads": pay_res.get("prover_threads"),
            "checkpoint_wait": ckpt_wait_pay,
            "keeper_checkpoint": keeper_ckpt_1,
            "kora_relayer": pay_res.get("kora_relayer"),
            "timing": pay_timing,
            "tx": pay_tx,
        }
        print("DEVNET TRANSFER OK:", pay_tx["signature"], "cu=", pay_tx["cu"], "wall=", pay_wall, "post_prove_ms=", pay_timing["post_proving_ms"], "max_conc_sends=", pay_timing["concurrency"]["max_concurrent_sends"], flush=True)

        # 3. Withdraw 0.020 SOL to brand-new 0 SOL address through configured relay + always-on keeper
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'receipt'", 30, "transfer receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'home' && !window.__dbg().busy", 120, "home after transfer")
        tab.eval("document.querySelector('#open-send').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'send'", 10, "send view for withdrawal")
        tab.phase = "withdrawal"
        t0 = time.monotonic()
        tab.eval(f"""(() => {{
          document.querySelector('#seg-public').click();
          const ds = document.querySelector('#destination-select');
          ds.value = 'paste';
          ds.dispatchEvent(new Event('change'));
          const pa = document.querySelector('#paste-address');
          pa.value = {json.dumps(str(empty_dest.pubkey()))};
          pa.dispatchEvent(new Event('input'));
          const amt = document.querySelector('#pay-amount');
          amt.value = '0.020';
          amt.dispatchEvent(new Event('input'));
          document.querySelector('#withdraw').click();
        }})()""")
        tab.wait_for("window.flowResults?.withdrawal && !window.__dbg().busy", 240, "devnet withdrawal to empty address", poll=0.05)
        wd_wall = round(time.monotonic() - t0, 3)
        tab.phase = "done"
        wd_res = tab.eval("window.flowResults.withdrawal")
        ckpt_wait_wd = tab.eval("window.v2CheckpointWait")
        assert not wd_res.get("error"), wd_res
        wd_timing = analyze_and_gate_payment(
            tab.ordered_requests,
            phase="withdrawal",
            wall_ms=wd_wall * 1000.0,
            proof_seconds=float(wd_res.get("proof_seconds", 0)),
            proof_pk=wd_res.get("proof_pk"),
            max_post_proving_ms=args.max_post_proving_ms,
            min_upload_txs=19,
            min_concurrent_sends=4,
        )
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'receipt'", 30, "withdrawal receipt")
        wd_tx = fetch_tx_summary(args.rpc_url, wd_res["verify_sig"])
        keeper_ckpt_2 = find_keeper_checkpoint_after(args.rpc_url, pay_tx["slot"])
        dest_after = bal(args.rpc_url, str(empty_dest.pubkey()))
        assert dest_after == 20_000_000, f"expected 20000000, got {dest_after}"
        explorer_href = tab.eval("document.querySelector('#receipt-link a')?.href || ''")
        report["withdrawal_to_empty"] = {
            "wall_s": wd_wall,
            "proof_seconds": round(float(wd_res.get("proof_seconds", 0)), 3),
            "prover_mode": wd_res.get("prover_mode"),
            "prover_threads": wd_res.get("prover_threads"),
            "checkpoint_wait": ckpt_wait_wd,
            "keeper_checkpoint": keeper_ckpt_2,
            "kora_relayer": wd_res.get("kora_relayer"),
            "dest_before_lamports": 0,
            "dest_after_lamports": dest_after,
            "explorer_href": explorer_href,
            "timing": wd_timing,
            "tx": wd_tx,
        }
        report["page_exceptions"] = tab.exceptions
        report["ok"] = True
        print("DEVNET WITHDRAWAL OK:", wd_tx["signature"], "cu=", wd_tx["cu"], "dest_after=", dest_after, "wall=", wd_wall, "post_prove_ms=", wd_timing["post_proving_ms"], "max_conc_sends=", wd_timing["concurrency"]["max_concurrent_sends"], flush=True)
        tab.close()
    finally:
        # Return leftover SOL from ephemeral test wallets back to payer
        for kp in (user, empty_dest):
            try:
                rem = bal(args.rpc_url, str(kp.pubkey()))
                if rem > 10_000:
                    send_sol(args.rpc_url, kp, payer.pubkey(), rem - 5_000)
            except Exception:
                pass
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(report, indent=2) + "\n")
        try:
            import shutil
            shutil.rmtree(profile_dir, ignore_errors=True)
        except Exception:
            pass


if __name__ == "__main__":
    main()
