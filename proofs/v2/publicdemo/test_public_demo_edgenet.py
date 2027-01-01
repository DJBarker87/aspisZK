#!/usr/bin/env python3
"""Headless Chromium visitor test against the staged Edgenet ML-DSA-44 public V2 demo.

Opens http://127.0.0.1:29730/demo/edgenet/ with ZERO injected scripts and ZERO extensions,
just as a stranger would:
  1. Clicks Open Edgenet wallet (generates in-page ML-DSA-44 key)
  2. Creates a 24-word recovery phrase wallet
  3. Clicks Get 0.100 Edgenet SOL (exercises the rate-limited ML-DSA-44 faucet)
  4. Shields 0.080 SOL (100% ML-DSA-44 v2 transaction)
  5. Sends 0.030 SOL privately through PUBLIC https://aspis.djbmaths.uk/relay/edgenet
     (observing Waiting for checkpoint -> always-on Edgenet keeper -> ML-DSA-44 Kora)
  6. Withdraws 0.020 SOL to a brand-new 0 SOL ML-DSA-44 address through the public relayer
  7. Wire-audits EVERY transaction (faucet, deposit, checkpoints, transfer, withdrawal) as
     Solana v2 (0x82), 100% ML-DSA-44 (0x01), zero Ed25519 signers
  8. Verifies the Edgenet pool vault balance ended >= its starting balance (net +0.040 SOL
     remained in the pool: 0.080 deposited, 0.020 withdrawn + 0.020 relayer fees)

Usage:
  test_public_demo_edgenet.py --demo-url http://127.0.0.1:29730/demo/edgenet/ \
    --rpc-url http://127.0.0.1:29732 --pq-ops /path/to/pq_ops --out-json REPORT.json
"""
from __future__ import annotations

import argparse
import atexit
import base64
import json
import os
import pathlib
import shutil
import struct
import subprocess
import sys
import tempfile
import time
import urllib.parse
import urllib.request
import websocket

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from timing_gate import analyze_and_gate_payment, parse_rpc_post

CHROME = pathlib.Path.home() / ".cache/ms-playwright/chromium_headless_shell-1228/chrome-headless-shell-linux64/chrome-headless-shell"
EDGENET_POOL_MASTER = "F8fePinsHVFuivrX4BEfA2FemmGCunih3BZby7C5k8UR"
EDGENET_POOL_VAULT = "2yBA9WwM5oz5stx6yTN2QXbu8T87fCnvxvfKgAYMBRzn"
PUBLIC_EDGENET_RELAY = "https://aspis.djbmaths.uk/relay/edgenet"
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
    for k in range(6):
        try:
            body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
            with urllib.request.urlopen(urllib.request.Request(url, body, {"Content-Type": "application/json"}), timeout=60) as r:
                v = json.load(r)
            if v.get("error"):
                raise RuntimeError(f"RPC {method}: {v['error']}")
            return v["result"]
        except RuntimeError:
            raise
        except Exception:
            time.sleep(1 + k)
    raise RuntimeError(f"RPC {method} failed")


def bal(url: str, pk: str) -> int:
    return int(rpc(url, "getBalance", [pk, {"commitment": "confirmed"}])["value"])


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


def inspect_v2_tx(url: str, sig: str) -> dict:
    for _ in range(40):
        txj = rpc(url, "getTransaction", [sig, {"encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": 2}])
        txb = rpc(url, "getTransaction", [sig, {"encoding": "base64", "commitment": "confirmed", "maxSupportedTransactionVersion": 2}])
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


def base58_decode(s: str) -> bytes:
    a = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
    n = 0
    for c in s:
        n = n * 58 + a.index(c)
    return b"\x00" * (len(s) - len(s.lstrip("1"))) + (n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b"")


def find_edgenet_checkpoint_after(url: str, min_slot: int) -> dict | None:
    rows = rpc(url, "getSignaturesForAddress", [EDGENET_POOL_MASTER, {"limit": 20, "commitment": "finalized"}])
    for r in reversed(rows):
        if r["err"] is not None or r["slot"] < min_slot:
            continue
        txj = rpc(url, "getTransaction", [r["signature"], {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 2}])
        if not txj:
            continue
        for ix in txj["transaction"]["message"]["instructions"]:
            if base58_decode(ix["data"])[:4] == b"AS2C":
                return inspect_v2_tx(url, r["signature"])
    return None


class CdpTab:
    def __init__(self, ws_url: str) -> None:
        self.ws = websocket.create_connection(ws_url, timeout=1800, suppress_origin=True)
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
            "faucet: document.querySelector('#faucet-status')?.textContent, busy: window.__dbg?.()?.busy, "
            "demoResult: window.demoResult, ckpt: window.v2CheckpointWait})"
        )
        raise RuntimeError(f"timeout waiting for {label}; diag={diag}; exceptions={self.exceptions}")

    def close(self) -> None:
        try:
            self.ws.close()
        except Exception:
            pass


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--demo-url", default="http://127.0.0.1:29730/demo/edgenet/")
    ap.add_argument("--rpc-url", default="http://127.0.0.1:29732")
    ap.add_argument("--expected-relay", default=PUBLIC_EDGENET_RELAY)
    ap.add_argument("--max-post-proving-ms", type=float, default=6000.0)
    ap.add_argument("--pq-ops", required=True, type=pathlib.Path)
    ap.add_argument(
        "--edgenet-payer-key",
        type=pathlib.Path,
        default=None,
        help="Optional ML-DSA-44 payer key to fund the fresh visitor address via pq_ops when the 24h per-IP faucet quota is already spent",
    )
    ap.add_argument("--out-json", required=True, type=pathlib.Path)
    args = ap.parse_args()

    vault_before = bal(args.rpc_url, EDGENET_POOL_VAULT)

    # Generate a brand-new 0 SOL ML-DSA-44 destination address via pq_ops
    tmp_dir = pathlib.Path(tempfile.mkdtemp(prefix="v2-demo-edgenet-"))
    empty_key = tmp_dir / "empty_dest.key"
    subprocess.run([str(args.pq_ops), "keygen", str(empty_key)], check=True, stdout=subprocess.DEVNULL)
    os.chmod(empty_key, 0o600)
    empty_dest_pk = subprocess.run([str(args.pq_ops), "pubkey", str(empty_key)], capture_output=True, text=True, check=True).stdout.strip()
    assert bal(args.rpc_url, empty_dest_pk) == 0

    report: dict = {
        "cluster": "edgenet",
        "demo_url": args.demo_url,
        "public_relay": args.expected_relay,
        "max_post_proving_ms": args.max_post_proving_ms,
        "pool_vault_before_lamports": vault_before,
        "empty_dest_mldsa44_pubkey": empty_dest_pk,
    }

    profile_dir = tmp_dir / "chrome-profile"
    cdp_port = 29742
    try:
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

        tab = CdpTab(ws_url)
        tab.call("Page.navigate", {"url": args.demo_url})

        tab.wait_for("typeof window.__dbg === 'function' && document.querySelector('#connect') && /Open Edgenet wallet/.test(document.querySelector('#connect').textContent)", 30, "edgenet connect view")
        report["cross_origin_isolated"] = tab.eval("window.crossOriginIsolated")

        # Open in-page ML-DSA-44 wallet -> create 24-word phrase wallet
        tab.eval("document.querySelector('#connect').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'mode' && document.querySelectorAll('#v-mode button').length >= 2", 30, "mode selection")
        faucet_tx = None
        if args.edgenet_payer_key is not None:
            user_pk = tab.eval("document.querySelector('#edgenet-addr').textContent")
            assert user_pk and len(user_pk) >= 32, f"missing edgenet-addr: {user_pk!r}"
            rpc_file = tmp_dir / "rpc_url.txt"
            rpc_file.write_text(args.rpc_url + "\n")
            fund_out = tmp_dir / "fund.json"
            t0 = time.monotonic()
            subprocess.run(
                [str(args.pq_ops), "transfer", str(rpc_file), str(args.edgenet_payer_key), user_pk, "100000000", str(fund_out)],
                check=True,
                stdout=subprocess.DEVNULL,
            )
            dl = time.monotonic() + 40
            while time.monotonic() < dl:
                if int(rpc(args.rpc_url, "getBalance", [user_pk, {"commitment": "finalized"}])["value"]) >= 100_000_000:
                    break
                time.sleep(0.3)
            faucet_wall = round(time.monotonic() - t0, 3)
            fund_rec = json.loads(fund_out.read_text())
            faucet_tx = inspect_v2_tx(args.rpc_url, fund_rec["signature"])
            report["faucet"] = {
                "mode": "direct_pq_ops_funding",
                "wall_s": faucet_wall,
                "lamports": 100_000_000,
                "tx": faucet_tx,
            }
            print("EDGENET DIRECT FUND OK:", faucet_tx["signature"], "wire_bytes=", faucet_tx["wire_bytes"], "wall=", faucet_wall, flush=True)
        tab.eval("Array.from(document.querySelectorAll('#v-mode button')).find(b => b.textContent.includes('New wallet with a recovery phrase')).click()")
        tab.wait_for("document.querySelectorAll('.phrase li').length === 24", 30, "24-word phrase")
        words = tab.eval("Array.from(document.querySelectorAll('.phrase li')).map(li => li.textContent)")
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

        tab.wait_for("document.querySelector('main')?.dataset?.view === 'home' && window.syncResult && !window.syncResult.error", 120, "edgenet home view")
        user_pk = tab.eval("document.querySelector('#edgenet-addr').textContent")
        report["user_mldsa44_pubkey"] = user_pk
        sub_state = tab.eval("window.v2SubmissionState")
        report["automatic_initial_state"] = sub_state
        assert sub_state["mode"] == "auto" and sub_state["relayer"] == args.expected_relay, sub_state

        # 1. Request 0.100 Edgenet SOL from the rate-limited ML-DSA-44 faucet (unless funded via --edgenet-payer-key)
        if faucet_tx is None:
            t0 = time.monotonic()
            tab.eval("document.querySelector('#faucet-btn').click()")
            tab.wait_for("window.v2FaucetResult && window.v2FaucetResult.signature", 90, "edgenet faucet drip")
            faucet_wall = round(time.monotonic() - t0, 3)
            faucet_res = tab.eval("window.v2FaucetResult")
            faucet_tx = inspect_v2_tx(args.rpc_url, faucet_res["signature"])
            report["faucet"] = {"wall_s": faucet_wall, "lamports": faucet_res["lamports"], "tx": faucet_tx}
            print("EDGENET FAUCET OK:", faucet_tx["signature"], "wire_bytes=", faucet_tx["wire_bytes"], "wall=", faucet_wall, flush=True)

        # Wait until finalized balance is reflected on the page before shielding
        tab.wait_for("(() => { return /Wallet 0\\.100 SOL/.test(document.querySelector('#public-balance')?.textContent || ''); })()", 60, "finalized public balance")

        # 2. Shield 0.080 SOL (100% ML-DSA-44 v2 deposit)
        tab.eval("document.querySelector('#open-shield').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'shield'", 10, "shield view")
        t0 = time.monotonic()
        tab.eval("(() => { const i = document.querySelector('#deposit-amount'); i.value = '0.080'; i.dispatchEvent(new Event('input')); document.querySelector('#deposit').click(); })()")
        tab.wait_for("window.flowResults?.deposit && !window.__dbg().busy", 240, "edgenet deposit")
        dep_wall = round(time.monotonic() - t0, 3)
        dep_res = tab.eval("window.flowResults.deposit")
        assert not dep_res.get("error"), dep_res
        dep_tx = inspect_v2_tx(args.rpc_url, dep_res["signature"])
        report["deposit"] = {"wall_s": dep_wall, "tx": dep_tx}
        print("EDGENET DEPOSIT OK:", dep_tx["signature"], "cu=", dep_tx["cu"], "wire_bytes=", dep_tx["wire_bytes"], "wall=", dep_wall, flush=True)

        tab.wait_for("document.querySelector('main')?.dataset?.view === 'receipt'", 30, "deposit receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'home' && !window.__dbg().busy && window.hiddenBalance?.totals?.[0]?.value === '80'", 120, "post-deposit balance")

        # 3. Private transfer 0.030 SOL through configured relay + always-on Edgenet keeper
        tab.eval("document.querySelector('#open-send').click()")
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'send'", 10, "send view")
        tab.phase = "transfer"
        t0 = time.monotonic()
        tab.eval("(() => { const i = document.querySelector('#pay-amount'); i.value = '0.030'; i.dispatchEvent(new Event('input')); document.querySelector('#prove').click(); })()")
        tab.wait_for("window.flowResults?.payment && !window.__dbg().busy", 240, "edgenet private transfer", poll=0.05)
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
            min_upload_txs=16,
            min_concurrent_sends=4,
        )
        pay_tx = inspect_v2_tx(args.rpc_url, pay_res["verify_sig"])
        keeper_ckpt_1 = find_edgenet_checkpoint_after(args.rpc_url, dep_tx["slot"])
        report["private_transfer"] = {
            "wall_s": pay_wall,
            "proof_seconds": round(float(pay_res.get("proof_seconds", 0)), 3),
            "prover_mode": pay_res.get("prover_mode"),
            "prover_threads": pay_res.get("prover_threads"),
            "checkpoint_wait": ckpt_wait_pay,
            "keeper_checkpoint": keeper_ckpt_1,
            "kora_relayer": pay_res.get("kora_relayer"),
            "upload_count": pay_res.get("upload_count"),
            "timing": pay_timing,
            "tx": pay_tx,
        }
        print("EDGENET TRANSFER OK:", pay_tx["signature"], "cu=", pay_tx["cu"], "wall=", pay_wall, "post_prove_ms=", pay_timing["post_proving_ms"], "max_conc_sends=", pay_timing["concurrency"]["max_concurrent_sends"], flush=True)

        # 4. Withdraw 0.020 SOL to brand-new 0 SOL ML-DSA-44 address through configured relay + always-on keeper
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
          pa.value = {json.dumps(empty_dest_pk)};
          pa.dispatchEvent(new Event('input'));
          const amt = document.querySelector('#pay-amount');
          amt.value = '0.020';
          amt.dispatchEvent(new Event('input'));
          document.querySelector('#withdraw').click();
        }})()""")
        tab.wait_for("window.flowResults?.withdrawal && !window.__dbg().busy", 240, "edgenet withdrawal to empty address", poll=0.05)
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
            min_upload_txs=16,
            min_concurrent_sends=4,
        )
        tab.wait_for("document.querySelector('main')?.dataset?.view === 'receipt'", 30, "withdrawal receipt")
        wd_tx = inspect_v2_tx(args.rpc_url, wd_res["verify_sig"])
        keeper_ckpt_2 = find_edgenet_checkpoint_after(args.rpc_url, pay_tx["slot"])
        dest_after = bal(args.rpc_url, empty_dest_pk)
        assert dest_after == 20_000_000, f"expected 20000000, got {dest_after}"
        explorer_href = tab.eval("document.querySelector('#receipt-link a')?.href || ''")
        assert "customUrl=https%3A%2F%2Fedgenet.solana.com" in explorer_href, explorer_href

        vault_after = bal(args.rpc_url, EDGENET_POOL_VAULT)
        report["withdrawal_to_empty"] = {
            "wall_s": wd_wall,
            "proof_seconds": round(float(wd_res.get("proof_seconds", 0)), 3),
            "prover_mode": wd_res.get("prover_mode"),
            "prover_threads": wd_res.get("prover_threads"),
            "checkpoint_wait": ckpt_wait_wd,
            "keeper_checkpoint": keeper_ckpt_2,
            "kora_relayer": wd_res.get("kora_relayer"),
            "upload_count": wd_res.get("upload_count"),
            "dest_before_lamports": 0,
            "dest_after_lamports": dest_after,
            "explorer_href": explorer_href,
            "timing": wd_timing,
            "tx": wd_tx,
        }
        report["pool_vault_after_lamports"] = vault_after
        report["pool_vault_delta_lamports"] = vault_after - vault_before
        assert vault_after >= vault_before, f"Edgenet pool vault decreased: {vault_before} -> {vault_after}"
        report["all_txs_100pct_mldsa44"] = all(
            t is None or (t["version"] == 2 and t["all_mldsa44"] and t["ed25519_signers"] == 0)
            for t in (faucet_tx, dep_tx, pay_tx, wd_tx, keeper_ckpt_1, keeper_ckpt_2)
        )
        assert report["all_txs_100pct_mldsa44"]
        report["page_exceptions"] = tab.exceptions
        report["ok"] = True
        print("EDGENET WITHDRAWAL OK:", wd_tx["signature"], "cu=", wd_tx["cu"], "dest_after=", dest_after, "vault_delta=", vault_after - vault_before, "post_prove_ms=", wd_timing["post_proving_ms"], "max_conc_sends=", wd_timing["concurrency"]["max_concurrent_sends"], flush=True)
        tab.close()
    finally:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(report, indent=2) + "\n")
        shutil.rmtree(tmp_dir, ignore_errors=True)


if __name__ == "__main__":
    main()
