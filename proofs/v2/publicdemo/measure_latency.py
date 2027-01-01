#!/usr/bin/env python3
"""Per-stage latency and RPC measurement harness for the public Aspis V2 demos.

Runs against the live public URLs (https://aspis.djbmaths.uk/demo/ and
https://aspis.djbmaths.uk/demo/edgenet/) without modifying any running service
or injecting any client timing hacks into the Edgenet page. Uses Chrome DevTools
Protocol (CDP) Target.setAutoAttach + Network.enable across the main page and
flow Web Workers to capture every fetch and synchronous XMLHttpRequest with
millisecond timestamps, plus a standalone cluster-probe mode for RPC RTT and
slot/confirmation/finalisation measurements.
"""
from __future__ import annotations

import argparse
import atexit
import base64
import json
import os
import pathlib
import re
import shutil
import statistics
import subprocess
import tempfile
import time
import urllib.parse
import urllib.request
import websocket

CHROME = pathlib.Path.home() / ".cache/ms-playwright/chromium_headless_shell-1228/chrome-headless-shell-linux64/chrome-headless-shell"
DEVNET_POOL_PROGRAM = "HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4"
DEVNET_POOL_MASTER = "9CFPBaMvnLsZwaThsAH44PMZ39RCJqGmTSF5jXvqpxJG"
DEVNET_LANES = [
    "8VKoHydxpUNfHoMM5Sq91yNwZ7w3M7YbVxpk9tuK21Ey",
    "DrYBo5kSFAcvAa3Te2fK5DkYnnCdSUnu1dfiJ7q3C6HK",
    "BtpNoGxrjdjzuaBUr8etBpbnvA7Ch7kAtTktFeMV3J3D",
    "9ow1CFjEjDeL7mUt7m84XABxcTKQnkeq8m7ytd9EgEo3",
    "7C4852j9R6zrp5iZukBAMqTSdjNTPCp8PB46grJykZX5",
    "EwSnnnFyYwkenjF1S77qVEyzV4KraKEhan3HMVoCNUYH",
    "Fr1deJB7i1BnzAtpVVTJtM2FEm2CjpWgftcKpV46WbD4",
    "FVg5r4SeU7m1cYkRqmJLmSsCGBn9utsj16fFGcP3UvFX",
]
EDGENET_POOL_PROGRAM = "A1QBiZMfVyj2WuV3PmCHzEhASujSoAhsiojM19a8yZcg"
EDGENET_POOL_MASTER = "F8fePinsHVFuivrX4BEfA2FemmGCunih3BZby7C5k8UR"
EDGENET_POOL_VAULT = "2yBA9WwM5oz5stx6yTN2QXbu8T87fCnvxvfKgAYMBRzn"
EDGENET_LANES = [
    "97xDo4Xcgy4mqjQaMiHLYoQzR2945LUHy9nTCGw91ydf",
    "CdUAMgS23ScQFL2x9NND4CZhiWScA89egGs3k7qRRRSm",
    "AS8gTJMW6nCaq4uZ11hQD2wZwmLB9DJxCabS1V7V5F8G",
    "EMjHWkpcrYhaXkRWVYtCwTQnucsGfe7nGo4w3rw275T1",
    "48XFrqxDnmVHLXKN2J9CM42eqJCM2Y28toLTJFkHJSeW",
    "6ENxTCudzvLKNKcMf9ibteTXkRn22LMJ5VmNBZPEatcg",
    "HLgXUzdZefgZNy6QmjzsWmh9vnTfvtk7aXj6djPwH6Gj",
    "6DiGWE4UJR9RrBrBX97G41xrAfHJGYJfm88wxvcCxLB",
]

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


def rpc_call(url: str, method: str, params=None, headers: dict | None = None, timeout: float = 60.0):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    hdrs = {"Content-Type": "application/json"}
    if headers:
        hdrs.update(headers)
    req = urllib.request.Request(url, body, hdrs)
    t0 = time.monotonic()
    with urllib.request.urlopen(req, timeout=timeout) as r:
        raw = r.read()
    ms = round((time.monotonic() - t0) * 1000.0, 2)
    v = json.loads(raw)
    if v.get("error"):
        raise RuntimeError(f"RPC {method}: {v['error']}")
    return v["result"], ms, len(raw)


def bal(url: str, pk: str) -> int:
    res, _, _ = rpc_call(url, "getBalance", [pk, {"commitment": "confirmed"}])
    return int(res["value"])


def parse_post_metadata(url: str, post_data: str | None) -> tuple[str | None, dict]:
    path = urllib.parse.urlsplit(url).path
    meta: dict = {}
    if not post_data:
        return None, meta
    meta["post_bytes"] = len(post_data)
    try:
        j = json.loads(post_data)
    except Exception:
        return None, meta
    if not isinstance(j, dict):
        return None, meta
    method = j.get("method")
    if isinstance(method, str):
        params = j.get("params")
        if isinstance(params, list):
            if method == "getLatestBlockhash" and params and isinstance(params[0], dict):
                meta["commitment"] = params[0].get("commitment")
            elif method == "getSlot" and params and isinstance(params[0], dict):
                meta["commitment"] = params[0].get("commitment")
            elif method == "getAccountInfo" and len(params) >= 2 and isinstance(params[1], dict):
                meta["commitment"] = params[1].get("commitment")
                meta["account"] = str(params[0])[:10]
            elif method == "getMultipleAccounts" and len(params) >= 2 and isinstance(params[1], dict):
                meta["commitment"] = params[1].get("commitment")
                meta["count"] = len(params[0]) if isinstance(params[0], list) else None
            elif method == "getProgramAccounts" and len(params) >= 2 and isinstance(params[1], dict):
                meta["commitment"] = params[1].get("commitment")
            elif method == "getMinimumBalanceForRentExemption" and params:
                meta["space"] = params[0]
            elif method == "sendTransaction" and len(params) >= 2 and isinstance(params[1], dict):
                meta["skipPreflight"] = params[1].get("skipPreflight")
                meta["preflightCommitment"] = params[1].get("preflightCommitment")
                meta["tx_b64_len"] = len(params[0]) if isinstance(params[0], str) else None
            elif method == "getSignatureStatuses" and params:
                meta["sig_count"] = len(params[0]) if isinstance(params[0], list) else None
                if len(params) >= 2 and isinstance(params[1], dict):
                    meta["searchTransactionHistory"] = params[1].get("searchTransactionHistory")
            elif method == "getTransaction" and len(params) >= 2 and isinstance(params[1], dict):
                meta["commitment"] = params[1].get("commitment")
                meta["maxVer"] = params[1].get("maxSupportedTransactionVersion")
            elif method == "getBalance" and len(params) >= 2 and isinstance(params[1], dict):
                meta["commitment"] = params[1].get("commitment")
        elif isinstance(params, dict):
            if "respond_after" in params:
                meta["respond_after"] = params["respond_after"]
            if "transaction" in params and isinstance(params["transaction"], str):
                meta["tx_b64_len"] = len(params["transaction"])
        return method, meta
    if path.endswith("/aspis/session"):
        return "aspis/session", meta
    if path.endswith("/account-facts"):
        return "account-facts", meta
    if path.endswith("/flow-receipt"):
        return "flow-receipt", meta
    return None, meta


class TracingCdpTab:
    def __init__(self, ws_url: str, signer=None) -> None:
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
        if signer is not None:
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
            ttype = info.get("type") or ""
            self.sessions[child_sid] = {"type": ttype, "url": url}
            if child_sid:
                if "prove-subworker" not in url:
                    self._send_no_wait("Network.enable", {}, session_id=child_sid)
                self._send_no_wait("Runtime.runIfWaitingForDebugger", {}, session_id=child_sid)
        elif m == "Network.requestWillBeSent":
            req_id = params.get("requestId")
            req = params.get("request") or {}
            url = req.get("url") or ""
            http_method = req.get("method") or ""
            post_data = req.get("postData")
            rpc_method, rpc_meta = parse_post_metadata(url, post_data)
            target_info = self.sessions.get(sid, {"type": "page", "url": "page"})
            rec = {
                "phase": self.phase,
                "session": "page" if sid == "page" else target_info["type"] + ":" + pathlib.Path(urllib.parse.urlsplit(target_info["url"]).path).name,
                "url": url,
                "path": urllib.parse.urlsplit(url).path,
                "http_method": http_method,
                "rpc_method": rpc_method,
                "rpc_meta": rpc_meta,
                "start_ts": params.get("timestamp"),
                "wall_time": params.get("wallTime"),
                "host_mono_start": time.monotonic(),
                "response_ts": None,
                "end_ts": None,
                "status": None,
                "encoded_len": None,
                "timing": None,
                "error": None,
            }
            self.requests[(sid, req_id)] = rec
            self.ordered_requests.append(rec)
        elif m == "Network.responseReceived":
            req_id = params.get("requestId")
            rec = self.requests.get((sid, req_id))
            if rec is not None:
                resp = params.get("response") or {}
                rec["response_ts"] = params.get("timestamp")
                rec["status"] = resp.get("status")
                t = resp.get("timing")
                if isinstance(t, dict):
                    rec["timing"] = {
                        k: round(float(t[k]), 2)
                        for k in ("dnsStart", "dnsEnd", "connectStart", "connectEnd", "sslStart", "sslEnd", "sendStart", "sendEnd", "receiveHeadersStart", "receiveHeadersEnd")
                        if k in t and t[k] is not None
                    }
        elif m == "Network.loadingFinished":
            req_id = params.get("requestId")
            rec = self.requests.get((sid, req_id))
            if rec is not None:
                rec["end_ts"] = params.get("timestamp")
                rec["host_mono_end"] = time.monotonic()
                rec["encoded_len"] = params.get("encodedDataLength")
                if rec["start_ts"] is not None and rec["end_ts"] is not None:
                    rec["duration_ms"] = round((rec["end_ts"] - rec["start_ts"]) * 1000.0, 2)
        elif m == "Network.loadingFailed":
            req_id = params.get("requestId")
            rec = self.requests.get((sid, req_id))
            if rec is not None:
                rec["end_ts"] = params.get("timestamp")
                rec["host_mono_end"] = time.monotonic()
                rec["error"] = params.get("errorText")
                if rec["start_ts"] is not None and rec["end_ts"] is not None:
                    rec["duration_ms"] = round((rec["end_ts"] - rec["start_ts"]) * 1000.0, 2)
        elif m == "Runtime.exceptionThrown":
            self.exceptions.append(params.get("exceptionDetails"))
            print("PAGE EXCEPTION:", json.dumps(params.get("exceptionDetails"))[:300], flush=True)
        elif m == "Runtime.bindingCalled" and params.get("name") == "__wsHostSign" and self.signer is not None:
            req = json.loads(params["payload"])
            rid = req["id"]
            op = req["op"]
            raw = bytes.fromhex(req["payloadHex"])
            try:
                if op == "signTx":
                    n = raw[0]
                    assert n == 1, f"expected 1 signer, got {n}"
                    msg = raw[1 + 64 :]
                    sig = bytes(self.signer.sign_message(msg))
                    out_hex = (bytes([1]) + sig + msg).hex()
                elif op == "signMsg":
                    out_hex = bytes(self.signer.sign_message(raw)).hex()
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

    def wait_for(self, expr: str, timeout: float = 300, label: str = "condition", poll: float = 0.1):
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline:
            v = self.eval(expr)
            if v:
                return v
            time.sleep(poll)
        raise RuntimeError(f"timeout waiting for {label}; exceptions={self.exceptions}")

    def close(self) -> None:
        try:
            self.ws.close()
        except Exception:
            pass


def start_chrome(profile_dir: pathlib.Path, cdp_port: int) -> str:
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
    for _ in range(40):
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{cdp_port}/json/list", timeout=2) as r:
                tabs = json.load(r)
            page_tabs = [t for t in tabs if t.get("type") == "page" and t.get("webSocketDebuggerUrl")]
            if page_tabs:
                return page_tabs[0]["webSocketDebuggerUrl"]
        except Exception:
            time.sleep(0.25)
    raise RuntimeError("headless Chrome CDP did not start")


def extract_kora_devnet_journal(since_epoch: float, until_epoch: float) -> list[dict]:
    since_str = time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(since_epoch - 2))
    until_str = time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(until_epoch + 2))
    proc = subprocess.run(
        [
            "journalctl",
            "--user",
            "-u",
            "aspis-v2-kora-devnet.service",
            "--since",
            since_str,
            "--until",
            until_str,
            "--no-pager",
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    events = []
    pat = re.compile(r"(202\d-\d\d-\d\dT\d\d:\d\d:\d\d\.\d+Z)\s+INFO\s+.*?: (Sign(?: and send)? transaction (?:request|response))")
    for line in proc.stdout.splitlines():
        m = pat.search(line)
        if m:
            events.append({"utc": m.group(1), "event": m.group(2)})
    return events


def measure_finalisation_after_confirm(rpc_url: str, sig: str) -> dict:
    """Measure time from now (already confirmed) until finalized."""
    t0 = time.monotonic()
    first_st, _, _ = rpc_call(rpc_url, "getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])
    row0 = (first_st.get("value") or [None])[0]
    already_fin = bool(row0 and row0.get("confirmationStatus") == "finalized")
    slot = row0.get("slot") if row0 else None
    polls = 1
    if not already_fin:
        dl = time.monotonic() + 60.0
        while time.monotonic() < dl:
            time.sleep(0.15)
            polls += 1
            st, _, _ = rpc_call(rpc_url, "getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])
            row = (st.get("value") or [None])[0]
            if row and row.get("confirmationStatus") == "finalized":
                slot = row.get("slot") or slot
                break
    return {
        "sig": sig,
        "slot": slot,
        "already_finalized_at_check": already_fin,
        "wait_to_finalized_ms": round((time.monotonic() - t0) * 1000.0, 1),
        "polls": polls,
    }


def summarize_phase_requests(all_reqs: list[dict], phase: str, t0_mono: float) -> list[dict]:
    out = []
    for r in all_reqs:
        if r["phase"] != phase:
            continue
        item = {
            "session": r["session"],
            "http_method": r["http_method"],
            "path": r["path"],
            "rpc_method": r["rpc_method"],
            "rpc_meta": r["rpc_meta"],
            "status": r["status"],
            "rel_start_ms": round((r["host_mono_start"] - t0_mono) * 1000.0, 1),
            "rel_end_ms": round(((r.get("host_mono_end") or r["host_mono_start"]) - t0_mono) * 1000.0, 1),
            "duration_ms": r.get("duration_ms"),
            "wall_time": round(r["wall_time"], 4) if r.get("wall_time") else None,
            "encoded_len": r.get("encoded_len"),
            "timing": r.get("timing"),
            "error": r.get("error"),
        }
        out.append(item)
    return out


def run_browser_devnet(args) -> None:
    from solders.hash import Hash
    from solders.keypair import Keypair
    from solders.message import Message
    from solders.pubkey import Pubkey
    from solders.system_program import TransferParams, transfer
    from solders.transaction import Transaction
    from test_public_demo_devnet import WALLET_STANDARD_SHIM_TEMPLATE, send_sol

    payer = Keypair.from_bytes(bytes(json.loads(args.payer_keyfile.read_text())))
    user = Keypair()
    empty_dest = Keypair()
    assert bal(args.rpc_url, str(empty_dest.pubkey())) == 0

    profile_dir = pathlib.Path(tempfile.mkdtemp(prefix="v2-meas-devnet-"))
    report: dict = {"cluster": "devnet", "demo_url": args.demo_url}
    t_epoch_start = time.time()
    try:
        send_sol(args.rpc_url, payer, user.pubkey(), 200_000_000)
        ws_url = start_chrome(profile_dir, 29751)
        tab = TracingCdpTab(ws_url, signer=user)
        shim = WALLET_STANDARD_SHIM_TEMPLATE.replace("__ADDR__", json.dumps(str(user.pubkey()))).replace(
            "__PUBBYTES__", json.dumps(list(bytes(user.pubkey())))
        )
        tab.call("Page.addScriptToEvaluateOnNewDocument", {"source": shim})
        tab.call("Page.navigate", {"url": args.demo_url})
        tab.wait_for("document.querySelector('#connect') && /Test Standard Wallet/.test(document.querySelector('#wallet-detect-note')?.textContent || '')", 30, "wallet detect")
        tab.eval("document.querySelector('#connect').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'mode' && document.querySelectorAll('#v-mode button').length >= 2", 30, "mode")
        tab.eval("Array.from(document.querySelectorAll('#v-mode button')).find(b => b.textContent.includes('New wallet with a recovery phrase')).click()")
        tab.wait_for("document.querySelectorAll('.phrase li').length === 24", 30, "phrase")
        words = tab.eval("Array.from(document.querySelectorAll('.phrase li')).map(li => li.textContent)")
        tab.eval(f"""(() => {{
          const words = {json.dumps(words)};
          for (const inp of document.querySelectorAll('#v-mode input')) {{
            const m = /Word (\\d+)/.exec(inp.placeholder || inp.ariaLabel || '');
            inp.value = words[Number(m[1]) - 1];
          }}
          Array.from(document.querySelectorAll('#v-mode button')).find(b => b.textContent.includes('I have written it down')).click();
        }})()""")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'home' && window.syncResult && !window.syncResult.error", 120, "home sync")

        # Deposit 0.080 SOL
        tab.phase = "deposit"
        tab.eval("document.querySelector('#open-shield').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'shield'", 10, "shield")
        tab.eval("(() => { const i = document.querySelector('#deposit-amount'); i.value = '0.080'; i.dispatchEvent(new Event('input')); document.querySelector('#deposit').click(); })()")
        tab.wait_for("window.flowResults?.deposit && !window.__dbg().busy", 240, "deposit")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'receipt'", 30, "dep receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'home' && !window.__dbg().busy && window.hiddenBalance?.totals?.[0]?.value === '80'", 120, "post-dep home")

        # Transfer 0.030 SOL
        tab.eval("document.querySelector('#open-send').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'send'", 10, "send")
        tab.phase = "transfer"
        t0_tr = time.monotonic()
        t0_tr_epoch = time.time()
        tab.eval("(() => { const i = document.querySelector('#pay-amount'); i.value = '0.030'; i.dispatchEvent(new Event('input')); document.querySelector('#prove').click(); })()")
        tab.wait_for("window.flowResults?.payment && !window.__dbg().busy", 240, "transfer", poll=0.05)
        tr_wall_ms = round((time.monotonic() - t0_tr) * 1000.0, 1)
        tr_res = tab.eval("window.flowResults.payment")
        tr_ckpt = tab.eval("window.v2CheckpointWait")
        assert not tr_res.get("error"), tr_res
        tr_fin = measure_finalisation_after_confirm(args.rpc_url, tr_res["verify_sig"])
        report["transfer"] = {
            "wall_ms": tr_wall_ms,
            "start_epoch": round(t0_tr_epoch, 4),
            "flow_result": tr_res,
            "checkpoint_wait": tr_ckpt,
            "post_confirm_finalisation": tr_fin,
            "requests": summarize_phase_requests(tab.ordered_requests, "transfer", t0_tr),
        }
        print(f"DEVNET TRANSFER: wall={tr_wall_ms} ms, profile={tr_res.get('profile')}, ckpt={tr_ckpt}, reqs={len(report['transfer']['requests'])}", flush=True)

        tab.phase = "between"
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'receipt'", 30, "tr receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'home' && !window.__dbg().busy", 120, "home after tr")

        # Withdrawal 0.020 SOL to empty dest
        tab.eval("document.querySelector('#open-send').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'send'", 10, "send wd")
        tab.phase = "withdrawal"
        t0_wd = time.monotonic()
        t0_wd_epoch = time.time()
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
        tab.wait_for("window.flowResults?.withdrawal && !window.__dbg().busy", 240, "withdrawal", poll=0.05)
        wd_wall_ms = round((time.monotonic() - t0_wd) * 1000.0, 1)
        wd_res = tab.eval("window.flowResults.withdrawal")
        wd_ckpt = tab.eval("window.v2CheckpointWait")
        assert not wd_res.get("error"), wd_res
        wd_fin = measure_finalisation_after_confirm(args.rpc_url, wd_res["verify_sig"])
        report["withdrawal"] = {
            "wall_ms": wd_wall_ms,
            "start_epoch": round(t0_wd_epoch, 4),
            "flow_result": wd_res,
            "checkpoint_wait": wd_ckpt,
            "post_confirm_finalisation": wd_fin,
            "requests": summarize_phase_requests(tab.ordered_requests, "withdrawal", t0_wd),
        }
        print(f"DEVNET WITHDRAWAL: wall={wd_wall_ms} ms, profile={wd_res.get('profile')}, ckpt={wd_ckpt}, reqs={len(report['withdrawal']['requests'])}", flush=True)
        report["kora_devnet_journal"] = extract_kora_devnet_journal(t_epoch_start, time.time())
        report["page_exceptions"] = tab.exceptions
        tab.close()
    finally:
        for kp in (user, empty_dest):
            try:
                rem = bal(args.rpc_url, str(kp.pubkey()))
                if rem > 10_000:
                    send_sol(args.rpc_url, kp, payer.pubkey(), rem - 5_000)
            except Exception:
                pass
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(report, indent=2) + "\n")
        shutil.rmtree(profile_dir, ignore_errors=True)


def run_browser_edgenet(args) -> None:
    tmp_dir = pathlib.Path(tempfile.mkdtemp(prefix="v2-meas-edgenet-"))
    empty_key = tmp_dir / "empty_dest.key"
    subprocess.run([str(args.pq_ops), "keygen", str(empty_key)], check=True, stdout=subprocess.DEVNULL)
    os.chmod(empty_key, 0o600)
    empty_dest_pk = subprocess.run([str(args.pq_ops), "pubkey", str(empty_key)], capture_output=True, text=True, check=True).stdout.strip()
    assert bal(args.rpc_url, empty_dest_pk) == 0
    vault_before = bal(args.rpc_url, EDGENET_POOL_VAULT)

    rpc_file = tmp_dir / "rpc_url.txt"
    rpc_file.write_text(args.rpc_url + "\n")

    profile_dir = tmp_dir / "chrome-profile"
    report: dict = {"cluster": "edgenet", "demo_url": args.demo_url, "vault_before": vault_before}
    try:
        ws_url = start_chrome(profile_dir, 29752)
        tab = TracingCdpTab(ws_url, signer=None)
        tab.call("Page.navigate", {"url": args.demo_url})
        tab.wait_for("typeof window.__dbg === 'function' && document.querySelector('#connect') && /Open Edgenet wallet/.test(document.querySelector('#connect').textContent)", 30, "connect")
        tab.eval("document.querySelector('#connect').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'mode' && document.querySelectorAll('#v-mode button').length >= 2", 30, "mode")
        user_pk = tab.eval("document.querySelector('#edgenet-addr').textContent")
        assert user_pk and len(user_pk) >= 32, f"missing edgenet-addr: {user_pk!r}"

        # Fund the in-page ML-DSA-44 address with 0.100 SOL directly via pq_ops before completing onboarding
        # so depositLimit() immediately sees the finalized balance (preserves faucet IP quota, zero reload).
        fund_out = tmp_dir / "fund.json"
        subprocess.run(
            [str(args.pq_ops), "transfer", str(rpc_file), str(args.edgenet_payer_key), user_pk, "100000000", str(fund_out)],
            check=True,
            stdout=subprocess.DEVNULL,
        )
        dl = time.monotonic() + 40
        while time.monotonic() < dl:
            res, _, _ = rpc_call(args.rpc_url, "getBalance", [user_pk, {"commitment": "finalized"}])
            if int(res["value"]) >= 100_000_000:
                break
            time.sleep(0.3)

        tab.eval("Array.from(document.querySelectorAll('#v-mode button')).find(b => b.textContent.includes('New wallet with a recovery phrase')).click()")
        tab.wait_for("document.querySelectorAll('.phrase li').length === 24", 30, "phrase")
        words = tab.eval("Array.from(document.querySelectorAll('.phrase li')).map(li => li.textContent)")
        tab.eval(f"""(() => {{
          const words = {json.dumps(words)};
          for (const inp of document.querySelectorAll('#v-mode input')) {{
            const m = /Word (\\d+)/.exec(inp.placeholder || inp.ariaLabel || '');
            inp.value = words[Number(m[1]) - 1];
          }}
          Array.from(document.querySelectorAll('#v-mode button')).find(b => b.textContent.includes('I have written it down')).click();
        }})()""")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'home' && window.syncResult && !window.syncResult.error && /0\\.100 SOL/.test(document.querySelector('#public-balance')?.textContent || '')", 120, "funded home")

        # Deposit 0.080 SOL
        tab.phase = "deposit"
        tab.eval("document.querySelector('#open-shield').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'shield'", 10, "shield2")
        tab.eval("(() => { const i = document.querySelector('#deposit-amount'); i.value = '0.080'; i.dispatchEvent(new Event('input')); document.querySelector('#deposit').click(); })()")
        tab.wait_for("window.flowResults?.deposit && !window.__dbg().busy", 240, "deposit")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'receipt'", 30, "dep receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'home' && !window.__dbg().busy && window.hiddenBalance?.totals?.[0]?.value === '80'", 120, "post-dep home")

        # Transfer 0.030 SOL
        tab.eval("document.querySelector('#open-send').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'send'", 10, "send")
        tab.phase = "transfer"
        t0_tr = time.monotonic()
        t0_tr_epoch = time.time()
        tab.eval("(() => { const i = document.querySelector('#pay-amount'); i.value = '0.030'; i.dispatchEvent(new Event('input')); document.querySelector('#prove').click(); })()")
        tab.wait_for("window.flowResults?.payment && !window.__dbg().busy", 240, "transfer", poll=0.05)
        tr_wall_ms = round((time.monotonic() - t0_tr) * 1000.0, 1)
        tr_res = tab.eval("window.flowResults.payment")
        tr_ckpt = tab.eval("window.v2CheckpointWait")
        assert not tr_res.get("error"), tr_res
        tr_fin = measure_finalisation_after_confirm(args.rpc_url, tr_res["verify_sig"])
        report["transfer"] = {
            "wall_ms": tr_wall_ms,
            "start_epoch": round(t0_tr_epoch, 4),
            "flow_result": tr_res,
            "checkpoint_wait": tr_ckpt,
            "post_confirm_finalisation": tr_fin,
            "requests": summarize_phase_requests(tab.ordered_requests, "transfer", t0_tr),
        }
        print(f"EDGENET TRANSFER: wall={tr_wall_ms} ms, profile={tr_res.get('profile')}, ckpt={tr_ckpt}, reqs={len(report['transfer']['requests'])}", flush=True)

        tab.phase = "between"
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'receipt'", 30, "tr receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'home' && !window.__dbg().busy", 120, "home after tr")

        # Withdrawal 0.020 SOL to empty ML-DSA-44 dest
        tab.eval("document.querySelector('#open-send').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'send'", 10, "send wd")
        tab.phase = "withdrawal"
        t0_wd = time.monotonic()
        t0_wd_epoch = time.time()
        tab.eval(f"""(() => {{
          document.querySelector('#seg-public').click();
          const ds = document.querySelector('#destination-select');
          ds.value = 'paste';
          ds.dispatchEvent(new Event('change'));
          const pa = document.querySelector('#paste-address');
          pa.value = {json.dumps(empty_dest_pk)};
          pa.dispatchEvent(new Event('input'));
          const amt = document.querySelector('#pay-amount');
          amt.value = '0.020';
          amt.dispatchEvent(new Event('input'));
          document.querySelector('#withdraw').click();
        }})()""")
        tab.wait_for("window.flowResults?.withdrawal && !window.__dbg().busy", 240, "withdrawal", poll=0.05)
        wd_wall_ms = round((time.monotonic() - t0_wd) * 1000.0, 1)
        wd_res = tab.eval("window.flowResults.withdrawal")
        wd_ckpt = tab.eval("window.v2CheckpointWait")
        assert not wd_res.get("error"), wd_res
        wd_fin = measure_finalisation_after_confirm(args.rpc_url, wd_res["verify_sig"])
        vault_after = bal(args.rpc_url, EDGENET_POOL_VAULT)
        assert vault_after >= vault_before
        report["vault_after"] = vault_after
        report["vault_delta"] = vault_after - vault_before
        report["withdrawal"] = {
            "wall_ms": wd_wall_ms,
            "start_epoch": round(t0_wd_epoch, 4),
            "flow_result": wd_res,
            "checkpoint_wait": wd_ckpt,
            "post_confirm_finalisation": wd_fin,
            "requests": summarize_phase_requests(tab.ordered_requests, "withdrawal", t0_wd),
        }
        print(f"EDGENET WITHDRAWAL: wall={wd_wall_ms} ms, profile={wd_res.get('profile')}, ckpt={wd_ckpt}, reqs={len(report['withdrawal']['requests'])}", flush=True)
        report["page_exceptions"] = tab.exceptions
        tab.close()
    finally:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(report, indent=2) + "\n")
        shutil.rmtree(tmp_dir, ignore_errors=True)


def run_cluster_probe(args) -> None:
    """Measure per-method RPC RTT (loopback and public), slot cadence, and tx confirmation/finalisation."""
    from solders.hash import Hash
    from solders.keypair import Keypair
    from solders.message import Message
    from solders.system_program import TransferParams, transfer
    from solders.transaction import Transaction

    out: dict = {"rpc_rtt_ms": {}, "http_relay_rtt_ms": {}, "slot_cadence": {}, "tx_lifecycle": {}}

    def stats(xs: list[float]) -> dict:
        return {
            "n": len(xs),
            "min": round(min(xs), 1),
            "median": round(statistics.median(xs), 1),
            "mean": round(statistics.mean(xs), 1),
            "max": round(max(xs), 1),
        }

    # 1. Per-method RPC RTT on loopback forwarders (10 samples) and public URLs (5 samples)
    clusters = {
        "devnet": {
            "loopback": "http://127.0.0.1:29731",
            "public": "https://aspis.djbmaths.uk/demo/rpc",
            "relay": "https://aspis.djbmaths.uk/relay/devnet",
            "pool": DEVNET_POOL_PROGRAM,
            "master": DEVNET_POOL_MASTER,
            "lanes": DEVNET_LANES,
        },
        "edgenet": {
            "loopback": "http://127.0.0.1:29732",
            "public": "https://aspis.djbmaths.uk/demo/edgenet/rpc",
            "relay": "https://aspis.djbmaths.uk/relay/edgenet",
            "pool": EDGENET_POOL_PROGRAM,
            "master": EDGENET_POOL_MASTER,
            "lanes": EDGENET_LANES,
        },
    }
    pub_hdrs = {"Origin": "https://aspis.djbmaths.uk", "User-Agent": "curl/8.5.0"}
    for name, c in clusters.items():
        # Fetch one recent sig for getTransaction/getSignatureStatuses probes
        sigs_res, _, _ = rpc_call(c["loopback"], "getSignaturesForAddress", [c["master"], {"limit": 1, "commitment": "finalized"}])
        sample_sig = sigs_res[0]["signature"]
        max_ver = 1 if name == "devnet" else 2
        methods = [
            ("getSlot(confirmed)", "getSlot", [{"commitment": "confirmed"}]),
            ("getLatestBlockhash(confirmed)", "getLatestBlockhash", [{"commitment": "confirmed"}]),
            ("getMinimumBalanceForRentExemption(66220)", "getMinimumBalanceForRentExemption", [66220]),
            ("getAccountInfo(master,confirmed)", "getAccountInfo", [c["master"], {"encoding": "base64", "commitment": "confirmed"}]),
            ("getMultipleAccounts(8_lanes,confirmed)", "getMultipleAccounts", [c["lanes"], {"encoding": "base64", "commitment": "confirmed"}]),
            ("getProgramAccounts(markers,confirmed)", "getProgramAccounts", [c["pool"], {"encoding": "base64", "commitment": "confirmed", "filters": [{"dataSize": 48}]}]),
            ("getSignatureStatuses(1)", "getSignatureStatuses", [[sample_sig], {"searchTransactionHistory": True}]),
            ("getTransaction(confirmed)", "getTransaction", [sample_sig, {"encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": max_ver}]),
        ]
        out["rpc_rtt_ms"][name] = {"loopback": {}, "public": {}}
        for label, meth, params in methods:
            lb_ms, lb_bytes = [], 0
            unsupported = None
            for _ in range(8):
                try:
                    _, ms, nb = rpc_call(c["loopback"], meth, params)
                    lb_ms.append(ms)
                    lb_bytes = nb
                except RuntimeError as e:
                    unsupported = str(e)
                    break
            if unsupported is not None:
                out["rpc_rtt_ms"][name]["loopback"][label] = {"unsupported": unsupported}
                out["rpc_rtt_ms"][name]["public"][label] = {"unsupported": unsupported}
                continue
            out["rpc_rtt_ms"][name]["loopback"][label] = {**stats(lb_ms), "resp_bytes": lb_bytes}

            pub_ms = []
            for _ in range(4):
                _, ms, _ = rpc_call(c["public"], meth, params, headers=pub_hdrs)
                pub_ms.append(ms)
            out["rpc_rtt_ms"][name]["public"][label] = stats(pub_ms)

        # Relay endpoints: GET /fees and POST /account-facts
        fees_ms = []
        for _ in range(5):
            t0 = time.monotonic()
            with urllib.request.urlopen(urllib.request.Request(c["relay"] + "/fees", headers=pub_hdrs), timeout=30) as r:
                r.read()
            fees_ms.append((time.monotonic() - t0) * 1000.0)
        facts_ms = []
        facts_body = json.dumps({"address": c["master"]}).encode()
        for _ in range(5):
            t0 = time.monotonic()
            req = urllib.request.Request(c["relay"] + "/account-facts", facts_body, {"Content-Type": "application/json", **pub_hdrs})
            with urllib.request.urlopen(req, timeout=30) as r:
                r.read()
            facts_ms.append((time.monotonic() - t0) * 1000.0)
        out["http_relay_rtt_ms"][name] = {"GET /fees": stats(fees_ms), "POST /account-facts": stats(facts_ms)}

        # 2. Slot cadence and commitment lag (sample 10 s every 0.5 s)
        t_start = time.monotonic()
        s0_p, _, _ = rpc_call(c["loopback"], "getSlot", [{"commitment": "processed"}])
        lags_pc, lags_cf = [], []
        for _ in range(12):
            sp, _, _ = rpc_call(c["loopback"], "getSlot", [{"commitment": "processed"}])
            sc, _, _ = rpc_call(c["loopback"], "getSlot", [{"commitment": "confirmed"}])
            sf, _, _ = rpc_call(c["loopback"], "getSlot", [{"commitment": "finalized"}])
            lags_pc.append(int(sp) - int(sc))
            lags_cf.append(int(sc) - int(sf))
            time.sleep(0.5)
        dt = time.monotonic() - t_start
        s1_p, _, _ = rpc_call(c["loopback"], "getSlot", [{"commitment": "processed"}])
        d_slots = int(s1_p) - int(s0_p)
        ms_per_slot = round((dt * 1000.0) / max(d_slots, 1), 1)
        out["slot_cadence"][name] = {
            "elapsed_s": round(dt, 2),
            "slots_advanced": d_slots,
            "ms_per_slot": ms_per_slot,
            "processed_minus_confirmed_slots": stats([float(x) for x in lags_pc]),
            "confirmed_minus_finalized_slots": stats([float(x) for x in lags_cf]),
            "est_confirmed_to_finalized_ms": round(statistics.median(lags_cf) * ms_per_slot, 0),
        }
        print(f"PROBE {name}: ms/slot={ms_per_slot}, p-c={statistics.median(lags_pc)} slots, c-f={statistics.median(lags_cf)} slots (~{round(statistics.median(lags_cf)*ms_per_slot)} ms)", flush=True)

    # 3. Devnet transaction lifecycle (send -> processed -> confirmed -> getTransaction -> finalized)
    payer = Keypair.from_bytes(bytes(json.loads(args.payer_keyfile.read_text())))
    dev_runs = []
    for _ in range(3):
        bh_res, _, _ = rpc_call("http://127.0.0.1:29731", "getLatestBlockhash", [{"commitment": "confirmed"}])
        bh = Hash.from_string(bh_res["value"]["blockhash"])
        tx = Transaction([payer], Message([transfer(TransferParams(from_pubkey=payer.pubkey(), to_pubkey=payer.pubkey(), lamports=1))], payer.pubkey()), bh)
        t_send = time.monotonic()
        sig, send_ms, _ = rpc_call("http://127.0.0.1:29731", "sendTransaction", [base64.b64encode(bytes(tx)).decode(), {"encoding": "base64", "skipPreflight": True, "maxRetries": 5}])
        t_proc = t_conf = t_tx = t_fin = None
        dl = time.monotonic() + 45.0
        while time.monotonic() < dl:
            st, _, _ = rpc_call("http://127.0.0.1:29731", "getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])
            row = (st.get("value") or [None])[0]
            if row:
                cs = row.get("confirmationStatus")
                now_ms = round((time.monotonic() - t_send) * 1000.0, 1)
                if t_proc is None and cs in ("processed", "confirmed", "finalized"):
                    t_proc = now_ms
                if t_conf is None and cs in ("confirmed", "finalized"):
                    t_conf = now_ms
                    # Time getTransaction(confirmed) immediately
                    t_gt0 = time.monotonic()
                    for _ in range(20):
                        gtx, _, _ = rpc_call("http://127.0.0.1:29731", "getTransaction", [sig, {"encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": 1}])
                        if gtx is not None:
                            t_tx = round((time.monotonic() - t_gt0) * 1000.0, 1)
                            break
                        time.sleep(0.05)
                if cs == "finalized":
                    t_fin = round((time.monotonic() - t_send) * 1000.0, 1)
                    break
            time.sleep(0.05)
        dev_runs.append({"sig": sig, "send_rtt_ms": send_ms, "to_processed_ms": t_proc, "to_confirmed_ms": t_conf, "get_tx_after_confirm_ms": t_tx, "to_finalized_ms": t_fin})
    out["tx_lifecycle"]["devnet"] = dev_runs
    print("DEVNET TX LIFECYCLE:", json.dumps(dev_runs), flush=True)

    # 4. Edgenet transaction lifecycle via pq_ops transfer (also measures send->finalized via pq_ops wall + getSignatureStatuses)
    tmp_dir = pathlib.Path(tempfile.mkdtemp(prefix="v2-probe-edgenet-"))
    try:
        rpc_file = tmp_dir / "rpc.txt"
        rpc_file.write_text("http://127.0.0.1:29732\n")
        payer_pk = subprocess.run([str(args.pq_ops), "pubkey", str(args.edgenet_payer_key)], capture_output=True, text=True, check=True).stdout.strip()
        edge_runs = []
        for k in range(3):
            out_f = tmp_dir / f"tx{k}.json"
            t0 = time.monotonic()
            subprocess.run([str(args.pq_ops), "transfer", str(rpc_file), str(args.edgenet_payer_key), payer_pk, "1", str(out_f)], check=True, stdout=subprocess.DEVNULL)
            pq_ms = round((time.monotonic() - t0) * 1000.0, 1)
            rec = json.loads(out_f.read_text())
            sig = rec["signature"]
            fin = measure_finalisation_after_confirm("http://127.0.0.1:29732", sig)
            edge_runs.append({"sig": sig, "pq_ops_transfer_ms": pq_ms, "after_pq_ops_finalisation": fin})
        out["tx_lifecycle"]["edgenet"] = edge_runs
        print("EDGENET TX LIFECYCLE:", json.dumps(edge_runs), flush=True)
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)

    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    args.out_json.write_text(json.dumps(out, indent=2) + "\n")


def main() -> None:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_dev = sub.add_parser("browser-devnet")
    p_dev.add_argument("--demo-url", default="https://aspis.djbmaths.uk/demo/")
    p_dev.add_argument("--rpc-url", default="http://127.0.0.1:29731")
    p_dev.add_argument("--payer-keyfile", required=True, type=pathlib.Path)
    p_dev.add_argument("--out-json", required=True, type=pathlib.Path)

    p_edge = sub.add_parser("browser-edgenet")
    p_edge.add_argument("--demo-url", default="https://aspis.djbmaths.uk/demo/edgenet/")
    p_edge.add_argument("--rpc-url", default="http://127.0.0.1:29732")
    p_edge.add_argument("--pq-ops", required=True, type=pathlib.Path)
    p_edge.add_argument("--edgenet-payer-key", required=True, type=pathlib.Path)
    p_edge.add_argument("--out-json", required=True, type=pathlib.Path)

    p_probe = sub.add_parser("cluster-probe")
    p_probe.add_argument("--payer-keyfile", required=True, type=pathlib.Path)
    p_probe.add_argument("--pq-ops", required=True, type=pathlib.Path)
    p_probe.add_argument("--edgenet-payer-key", required=True, type=pathlib.Path)
    p_probe.add_argument("--out-json", required=True, type=pathlib.Path)

    args = ap.parse_args()
    if args.cmd == "browser-devnet":
        run_browser_devnet(args)
    elif args.cmd == "browser-edgenet":
        run_browser_edgenet(args)
    else:
        run_cluster_probe(args)


if __name__ == "__main__":
    main()
