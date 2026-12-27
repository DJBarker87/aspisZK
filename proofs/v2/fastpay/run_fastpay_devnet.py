#!/usr/bin/env python3
"""Measure 8 live devnet payments on Client R15 against live V2-PIN-7 pools (DEVNET7.md).

Matrix (all fee 37, CU <= 1,299,999, single verification+settlement transaction):
  1. CLI SOL private transfer
  2. CLI SOL withdrawal
  3. CLI SPL (bump-241) private transfer (sponsored deposit via cosigner_v2)
  4. CLI SPL (bump-241) withdrawal
  5. Browser (8-thread headless Chromium) SOL private transfer
  6. Browser (8-thread headless Chromium) SOL withdrawal
  7. Browser (8-thread headless Chromium) SPL (bump-241) private transfer
  8. Browser (8-thread headless Chromium) SPL (bump-241) withdrawal

Uses the private Helius devnet RPC read from env RPC_URL_FILE via a persistent HTTPS
keep-alive loopback forwarder (keeps the key out of child configs/logs and counts RPCs
and any HTTP 429s separately). Retains all key files and sweeps all temporary SPL token
accounts and throwaway SOL balances back to <payer_keyfile>.

Usage:
  RPC_URL_FILE=~/.config/aspis-devnet-sol-20261203/rpc-url \
    run_fastpay_devnet.py <ids.json> <run_dir> <bins_dir> <relayer_devnet_bin> <web_dir> <server_py> <payer_keyfile> <out_json>
"""
from __future__ import annotations

import atexit
import base64
import http.client
import http.server
import json
import os
import pathlib
import socket
import ssl
import struct
import subprocess
import sys
import threading
import time
import urllib.parse
import urllib.request
from collections import deque

import websocket
from solders.hash import Hash
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.message import Message
from solders.pubkey import Pubkey
from solders.system_program import CreateAccountParams, TransferParams, create_account, transfer
from solders.transaction import Transaction

IDS = json.loads(pathlib.Path(sys.argv[1]).read_text())
RUN = pathlib.Path(sys.argv[2]).resolve()
BINS = pathlib.Path(sys.argv[3]).resolve()
RELAYER_BIN = pathlib.Path(sys.argv[4]).resolve()
WEB = pathlib.Path(sys.argv[5]).resolve()
SERVER_PY = pathlib.Path(sys.argv[6]).resolve()
PAYER_FILE = pathlib.Path(sys.argv[7]).resolve()
OUT_JSON = pathlib.Path(sys.argv[8]).resolve()

RPC_URL_FILE = pathlib.Path(os.environ["RPC_URL_FILE"]).expanduser()
RPC = RPC_URL_FILE.read_text().strip()
assert RPC.startswith("https://") or RPC.startswith("http://"), "invalid RPC_URL_FILE"

CHROME = pathlib.Path.home() / ".cache/ms-playwright/chromium_headless_shell-1228/chrome-headless-shell-linux64/chrome-headless-shell"
TOKEN = Pubkey.from_string("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA")
NATIVE_MINT = str(Pubkey.from_bytes(b"aspis-pool-native-sol-asset-v1\0\0"))
NATIVE_PROG = str(Pubkey.from_bytes(b"aspis-pool-native-sol-program-v1"))
POOL, REGISTRY, VERIFIER, UPLOAD = IDS["pool"], IDS["registry"], IDS["verifier"], IDS["upload"]
SPL_MINT = IDS["spl_mint"]
DOMAIN = IDS.get("domain_hex", "55" * 32)
LIMIT = 1_299_999
PROCS: list[subprocess.Popen] = []


def cleanup() -> None:
    for p in reversed(PROCS):
        try:
            if p.poll() is None:
                p.terminate()
                p.wait(timeout=5)
        except Exception:
            try:
                p.kill()
            except Exception:
                pass


atexit.register(cleanup)


def stop_proc(p: subprocess.Popen) -> None:
    if p in PROCS:
        PROCS.remove(p)
    try:
        if p.poll() is None:
            p.terminate()
            p.wait(timeout=5)
    except Exception:
        try:
            p.kill()
        except Exception:
            pass


def free_port() -> int:
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


class KeepAliveUpstreamPool:
    """Thread-safe HTTP/1.1 persistent keep-alive pool for the private Helius devnet RPC."""

    def __init__(self, url: str, max_idle: int = 32) -> None:
        u = urllib.parse.urlsplit(url)
        self.scheme = u.scheme
        self.host = u.hostname
        self.port = u.port or (443 if u.scheme == "https" else 80)
        self.path = (u.path or "/") + (("?" + u.query) if u.query else "")
        self.ssl_ctx = ssl.create_default_context() if u.scheme == "https" else None
        self.max_idle = max_idle
        self._lock = threading.Lock()
        self._idle: deque[http.client.HTTPConnection] = deque()

    def _new(self, timeout: float) -> http.client.HTTPConnection:
        if self.scheme == "https":
            return http.client.HTTPSConnection(self.host, self.port, timeout=timeout, context=self.ssl_ctx)
        return http.client.HTTPConnection(self.host, self.port, timeout=timeout)

    def _acquire(self, timeout: float) -> http.client.HTTPConnection:
        with self._lock:
            if self._idle:
                c = self._idle.pop()
                if c.sock is not None:
                    c.timeout = timeout
                    return c
        return self._new(timeout)

    def _release(self, c: http.client.HTTPConnection) -> None:
        with self._lock:
            if len(self._idle) < self.max_idle and c.sock is not None:
                self._idle.append(c)
                return
        try:
            c.close()
        except Exception:
            pass

    def post(self, body: bytes, timeout: float = 120.0) -> tuple[int, bytes]:
        headers = {
            "Content-Type": "application/json",
            "Connection": "keep-alive",
            "Content-Length": str(len(body)),
            "User-Agent": "aspis-v2-fastpay/1",
        }
        for attempt in range(2):
            c = self._acquire(timeout) if attempt == 0 else self._new(timeout)
            try:
                c.request("POST", self.path, body=body, headers=headers)
                r = c.getresponse()
                data = r.read()
                status = r.status
                if status >= 500 or r.will_close:
                    try:
                        c.close()
                    except Exception:
                        pass
                else:
                    self._release(c)
                return status, data
            except Exception:
                try:
                    c.close()
                except Exception:
                    pass
                if attempt == 1:
                    raise
        raise RuntimeError("unreachable")


class KeepAliveRpcProxy:
    """Persistent keep-alive loopback forwarder to the private Helius devnet RPC."""

    def __init__(self, upstream: str) -> None:
        self._pool = KeepAliveUpstreamPool(upstream)
        self.lock = threading.Lock()
        self.total_calls = 0
        self.http_429 = 0
        self.method_counts: dict[str, int] = {}
        self.port = free_port()
        proxy = self

        class Handler(http.server.BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def log_message(self, *a):
                pass

            def do_POST(self):
                n = int(self.headers.get("Content-Length", "0"))
                body = self.rfile.read(n)
                method = "unknown"
                try:
                    req_obj = json.loads(body)
                    if isinstance(req_obj, dict):
                        method = str(req_obj.get("method", "unknown"))
                except Exception:
                    pass
                with proxy.lock:
                    proxy.total_calls += 1
                    proxy.method_counts[method] = proxy.method_counts.get(method, 0) + 1
                backoff = 0.2
                for attempt in range(6):
                    try:
                        code, resp = proxy._pool.post(body, timeout=120.0)
                        if code == 429:
                            with proxy.lock:
                                proxy.http_429 += 1
                            if attempt < 5:
                                time.sleep(backoff)
                                backoff = min(backoff * 2, 2.0)
                                continue
                        self.send_response(code)
                        self.send_header("Content-Type", "application/json")
                        self.send_header("Content-Length", str(len(resp)))
                        self.send_header("Connection", "keep-alive")
                        self.end_headers()
                        self.wfile.write(resp)
                        return
                    except Exception:
                        if attempt < 2:
                            time.sleep(0.1)
                            continue
                        err = json.dumps({"jsonrpc": "2.0", "id": 1, "error": {"code": -32000, "message": "upstream"}}).encode()
                        self.send_response(502)
                        self.send_header("Content-Type", "application/json")
                        self.send_header("Content-Length", str(len(err)))
                        self.end_headers()
                        self.wfile.write(err)
                        return

        self.server = http.server.ThreadingHTTPServer(("127.0.0.1", self.port), Handler)
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)
        self.thread.start()

    @property
    def url(self) -> str:
        return f"http://127.0.0.1:{self.port}"

    def snapshot(self) -> dict:
        with self.lock:
            return {
                "total_calls": self.total_calls,
                "http_429": self.http_429,
                "method_counts": dict(sorted(self.method_counts.items())),
            }


_DIRECT_POOL = KeepAliveUpstreamPool(RPC)


def rpc(method: str, params=None):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    code, resp = _DIRECT_POOL.post(body, timeout=120.0)
    if code != 200:
        raise RuntimeError(f"RPC {method}: HTTP {code}")
    v = json.loads(resp)
    if "error" in v and v["error"] is not None:
        raise RuntimeError(f"RPC {method}: {v['error']}")
    return v["result"]


def send_tx(ixs, signers, payer, commitment: str = "confirmed") -> str:
    bh = Hash.from_string(rpc("getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"])
    tx = Transaction(signers, Message(ixs, payer.pubkey()), bh)
    sig = rpc(
        "sendTransaction",
        [base64.b64encode(bytes(tx)).decode(), {"encoding": "base64", "preflightCommitment": "confirmed"}],
    )
    want = ("confirmed", "finalized") if commitment == "confirmed" else ("finalized",)
    for _ in range(180):
        st = rpc("getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st and st.get("confirmationStatus") in want:
            assert st["err"] is None, st
            return sig
        time.sleep(0.25)
    raise RuntimeError("tx not confirmed: " + sig)


def write_secret(path: pathlib.Path, data: bytes) -> None:
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)


def bal(a: str, commitment: str = "confirmed") -> int:
    return int(rpc("getBalance", [a, {"commitment": commitment}])["value"])


def tok(a: str, commitment: str = "confirmed") -> int:
    return int(rpc("getTokenAccountBalance", [a, {"commitment": commitment}])["value"]["amount"])


def wait_http(url: str, tries: int = 120) -> None:
    for _ in range(tries):
        try:
            with urllib.request.urlopen(url, timeout=60) as r:
                if r.status == 200:
                    return
        except Exception:
            time.sleep(0.2)
    raise RuntimeError(f"service failed to start: {url}")


def parse_cli_profile(stderr_text: str) -> dict | None:
    for line in reversed(stderr_text.splitlines()):
        line = line.strip()
        if line.startswith("{") and "cli_profile" in line:
            return json.loads(line)["cli_profile"]
    return None


class CdpTab:
    def __init__(self, ws_url: str):
        self.ws = websocket.create_connection(ws_url, timeout=600, suppress_origin=True)
        self.seq = 0
        self.call("Runtime.enable")
        self.call("Page.enable")

    def call(self, method: str, params=None):
        self.seq += 1
        sid = self.seq
        self.ws.send(json.dumps({"id": sid, "method": method, "params": params or {}}))
        while True:
            v = json.loads(self.ws.recv())
            if v.get("id") == sid:
                if "error" in v:
                    raise RuntimeError(f"CDP {method} error: {v['error']}")
                return v["result"]

    def eval(self, expr: str):
        r = self.call("Runtime.evaluate", {"expression": expr, "awaitPromise": True, "returnByValue": True})
        if "exceptionDetails" in r:
            raise RuntimeError(f"JS exception: {r['exceptionDetails']}")
        return r.get("result", {}).get("value")

    def wait_for(self, expr: str, timeout: float = 240, label: str = "condition"):
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline:
            v = self.eval(expr)
            if v:
                return v
            time.sleep(0.1)
        raise RuntimeError(f"timeout waiting for {label}")

    def close(self) -> None:
        try:
            self.ws.close()
        except Exception:
            pass


def launch_chrome(prof_dir: pathlib.Path, cdp_port: int, log_path: pathlib.Path):
    proc = subprocess.Popen(
        [
            str(CHROME),
            "--no-sandbox",
            "--disable-gpu",
            "--no-first-run",
            "--disable-background-networking",
            "--disable-software-rasterizer",
            "--disable-dev-shm-usage",
            f"--user-data-dir={prof_dir}",
            f"--remote-debugging-port={cdp_port}",
            "about:blank",
        ],
        stdout=open(log_path, "w"),
        stderr=subprocess.STDOUT,
    )
    PROCS.append(proc)
    for _ in range(100):
        try:
            tabs = json.load(urllib.request.urlopen(f"http://127.0.0.1:{cdp_port}/json"))
            return proc, CdpTab(next(t for t in tabs if t["type"] == "page")["webSocketDebuggerUrl"])
        except Exception:
            time.sleep(0.2)
    raise RuntimeError("chrome did not open CDP")


def main() -> None:
    RUN.mkdir(mode=0o700, parents=True, exist_ok=True)
    priv = RUN / "keys"
    priv.mkdir(mode=0o700, exist_ok=True)
    payer = Keypair.from_bytes(bytes(json.loads(PAYER_FILE.read_text())))

    genesis = rpc("getGenesisHash")
    assert genesis == IDS["genesis"], f"wrong genesis {genesis} != {IDS['genesis']}"

    keys: dict[str, Keypair] = {}
    for name in ("funding", "user", "payer", "keeper", "payout", "fresh_sol_cli", "fresh_sol_brw", "splowner"):
        f = priv / f"{name}.key"
        seed = f.read_bytes() if f.exists() else os.urandom(32)
        if not f.exists():
            write_secret(f, seed)
        keys[name] = Keypair.from_seed(seed)

    pw = {}
    for n in ("a", "b"):
        f = priv / f"pw_{n}"
        if not f.exists():
            write_secret(f, (f"aspis-fastpay-{n}-" + os.urandom(12).hex() + "\n").encode())
        pw[n] = f

    start_payer = bal(str(payer.pubkey()), "finalized")
    print("devnet payer lamports before:", start_payer, flush=True)

    fund_plan = {
        "funding": 700_000_000,
        "user": 550_000_000,
        "payer": 120_000_000,
        "keeper": 120_000_000,
        "payout": 2_000_000,
        "fresh_sol_cli": 2_000_000,
        "fresh_sol_brw": 2_000_000,
    }
    for name, lam in fund_plan.items():
        cur = bal(str(keys[name].pubkey()))
        if cur < lam:
            top = lam - cur
            sig = send_tx(
                [transfer(TransferParams(from_pubkey=payer.pubkey(), to_pubkey=keys[name].pubkey(), lamports=top))],
                [payer],
                payer,
            )
            print("funded", name, top, sig, flush=True)

    # Create temporary SPL token accounts (source for CLI+Browser deposits, payout, dest_cli, dest_brw)
    spl_state_f = RUN / "spl-accts.json"
    if spl_state_f.exists():
        spl_accts = json.loads(spl_state_f.read_text())
        cur_src = tok(spl_accts["source"])
        if cur_src < 600_000:
            top_raw = 1_000_000 - cur_src
            sig = send_tx(
                [
                    Instruction(
                        TOKEN,
                        bytes([7]) + struct.pack("<Q", top_raw),
                        [
                            AccountMeta(Pubkey.from_string(SPL_MINT), False, True),
                            AccountMeta(Pubkey.from_string(spl_accts["source"]), False, True),
                            AccountMeta(payer.pubkey(), True, False),
                        ],
                    )
                ],
                [payer],
                payer,
            )
            print("topped up SPL source", top_raw, sig, flush=True)
    else:
        rent = int(rpc("getMinimumBalanceForRentExemption", [165]))
        spl_accts = {}
        for tag, owner, amount in (
            ("source", keys["user"], 1_000_000),  # 1,000 units * 1,000 raw/unit
            ("payout", keys["payout"], 0),
            ("dest_cli", keys["splowner"], 0),
            ("dest_brw", keys["splowner"], 0),
        ):
            kp = Keypair()
            ixs = [
                create_account(
                    CreateAccountParams(
                        from_pubkey=payer.pubkey(),
                        to_pubkey=kp.pubkey(),
                        lamports=rent,
                        space=165,
                        owner=TOKEN,
                    )
                ),
                Instruction(
                    TOKEN,
                    bytes([18]) + bytes(owner.pubkey()),
                    [AccountMeta(kp.pubkey(), False, True), AccountMeta(Pubkey.from_string(SPL_MINT), False, False)],
                ),
            ]
            if amount:
                ixs.append(
                    Instruction(
                        TOKEN,
                        bytes([7]) + struct.pack("<Q", amount),
                        [
                            AccountMeta(Pubkey.from_string(SPL_MINT), False, True),
                            AccountMeta(kp.pubkey(), False, True),
                            AccountMeta(payer.pubkey(), True, False),
                        ],
                    )
                )
            sig = send_tx(ixs, [payer, kp], payer)
            spl_accts[tag] = str(kp.pubkey())
            write_secret(priv / f"tokacct-{tag}.key", kp.secret())
            print("created SPL acct", tag, spl_accts[tag], sig, flush=True)
        spl_state_f.write_text(json.dumps(spl_accts, indent=2))

    proxy = KeepAliveRpcProxy(RPC)
    local_rpc = proxy.url

    rpc_file = priv / "rpc-url"
    write_secret(rpc_file, (local_rpc + "\n").encode())
    rpc_arg = f"@{rpc_file}"
    secrets_txt = [RPC, pw["a"].read_text().strip(), pw["b"].read_text().strip()]

    cli_bin = str(BINS / "cli_wallet_v2")
    keeper_bin = str(BINS / "keeper_v2")
    cosigner_bin = str(BINS / "cosigner_v2")

    def run_keeper_once(kcfg_path: pathlib.Path) -> None:
        for attempt in range(3):
            res = subprocess.run([keeper_bin, "once", str(kcfg_path)], capture_output=True, text=True, timeout=180)
            if res.returncode == 0:
                return
            print(f"keeper_v2 once attempt {attempt+1} failed rc={res.returncode}: {res.stderr.strip()} {res.stdout.strip()}", flush=True)
            time.sleep(1.5)
        raise RuntimeError(f"keeper_v2 once failed after 3 attempts on {kcfg_path}")

    def run_cli(args: list[str], extra_env: dict[str, str] | None = None, timeout: int = 300):
        env = os.environ.copy()
        if extra_env:
            env.update(extra_env)
        t0 = time.monotonic()
        res = subprocess.run([cli_bin] + args, capture_output=True, text=True, timeout=timeout, env=env)
        wall = time.monotonic() - t0
        combined = res.stdout + "\n" + res.stderr
        for s in secrets_txt:
            assert s and s not in combined, "SECRET LEAK in CLI output"
        if res.returncode != 0:
            raise RuntimeError(f"cli {args[0]} failed rc={res.returncode}: {res.stderr[-1500:]}\n{res.stdout[-500:]}")
        return res, wall

    def init_wallet(store: pathlib.Path, extra: list[str]) -> dict:
        phrase = pathlib.Path(str(store) + ".phrase")
        phrase.unlink(missing_ok=True)
        p = subprocess.Popen(
            [cli_bin, "init", "--store", str(store), "--phrase-out-file", str(phrase)] + extra,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        while True:
            line = p.stderr.readline()
            if not line:
                break
            if line.startswith("Confirm backup: type word #"):
                n = int(line.split("#")[1].rstrip(":\n"))
                p.stdin.write(phrase.read_text().split()[n - 1] + "\n")
                p.stdin.flush()
        out = p.stdout.read()
        rc = p.wait()
        assert rc == 0, f"init failed rc={rc}"
        return json.loads(out)

    cli_payments = []
    browser_payments = []

    for side in ("sol", "spl"):
        is_spl = side == "spl"
        mint = SPL_MINT if is_spl else NATIVE_MINT
        asset_id = 77 if is_spl else 1
        unit = 1_000 if is_spl else 1_000_000
        payout = spl_accts["payout"] if is_spl else str(keys["payout"].pubkey())
        dest_cli = spl_accts["dest_cli"] if is_spl else str(keys["fresh_sol_cli"].pubkey())
        dest_brw = spl_accts["dest_brw"] if is_spl else str(keys["fresh_sol_brw"].pubkey())
        read_bal = tok if is_spl else bal

        # Start relayer_v2 for this pool
        rport = free_port()
        rec_dir = RUN / f"relayer-rec-{side}"
        import shutil
        shutil.rmtree(rec_dir / "status", ignore_errors=True)
        rec_dir.mkdir(mode=0o700, exist_ok=True)
        relayer_log = RUN / f"relayer-{side}.log"
        rcfg = RUN / f"relayer-{side}.json"
        write_secret(
            rcfg,
            json.dumps(
                {
                    "listen": f"127.0.0.1:{rport}",
                    "rpc_url": local_rpc,
                    "allow_loopback_http": True,
                    "funding_key_path": str(priv / "funding.key"),
                    "pool": POOL,
                    "mint": mint,
                    "unit": unit,
                    "registry_program": REGISTRY,
                    "verifier": VERIFIER,
                    "upload_program": UPLOAD,
                    "payout_account": payout,
                    "fee_table": [[asset_id, 37, 37]],
                    "recovery_directory": str(rec_dir),
                }
            ).encode(),
        )
        rproc = subprocess.Popen(
            [str(RELAYER_BIN), str(rcfg)],
            stdout=open(relayer_log, "w"),
            stderr=subprocess.STDOUT,
        )
        PROCS.append(rproc)
        wait_http(f"http://127.0.0.1:{rport}/fees")
        relayer_url = f"http://127.0.0.1:{rport}"

        cosign_port = None
        cosign_proc = None
        if is_spl:
            cosign_port = free_port()
            ccfg = RUN / "cosigner-spl.json"
            write_secret(
                ccfg,
                json.dumps(
                    {
                        "listen": f"127.0.0.1:{cosign_port}",
                        "rpc_url": local_rpc,
                        "allow_loopback_http": True,
                        "deposit_sponsor_key_path": str(priv / "payer.key"),
                        "pool": POOL,
                        "mint": mint,
                        "asset_id": asset_id,
                        "unit": unit,
                    }
                ).encode(),
            )
            cosign_proc = subprocess.Popen(
                [cosigner_bin, str(ccfg)],
                stdout=open(RUN / "cosigner-spl.log", "w"),
                stderr=subprocess.STDOUT,
            )
            PROCS.append(cosign_proc)
            wait_http(f"http://127.0.0.1:{cosign_port}/fees")

        kcfg = RUN / f"keeper-{side}.json"
        write_secret(
            kcfg,
            json.dumps(
                {
                    "rpc_url": local_rpc,
                    "allow_loopback_http": True,
                    "pool": POOL,
                    "mint": mint,
                    "payer_key_path": str(priv / "keeper.key"),
                    "journal_path": str(RUN / f"keeper-{side}-journal.json"),
                    "expected_genesis": genesis,
                    "cu_limit": LIMIT,
                    "cu_price_micro_lamports": 0,
                    "confirm_timeout_ms": 180_000,
                }
            ).encode(),
        )
        keeper_arg = f"{keeper_bin}:{kcfg}"

        # ==================== CLI PAYMENTS (transfer + withdrawal) ====================
        import shutil
        common = [
            "--pool", POOL, "--mint", mint, "--registry", REGISTRY, "--verifier", VERIFIER,
            "--upload", UPLOAD, "--expected-genesis", genesis, "--domain-hex", DOMAIN,
        ]
        wa, wb = RUN / f"cli-{side}-a", RUN / f"cli-{side}-b"
        shutil.rmtree(wa, ignore_errors=True)
        shutil.rmtree(wb, ignore_errors=True)
        A = ["--passphrase-file", str(pw["a"])]
        B = ["--passphrase-file", str(pw["b"])]
        init_wallet(wa, common + A)
        pb = init_wallet(wb, common + B)

        dep_args = [
            "deposit", "--store", str(wa), "--rpc", rpc_arg,
            "--payer", str(priv / "user.key"), "--amount", "200", "--lane", "0",
        ] + A
        if is_spl:
            dep_args += ["--cosigner", f"http://127.0.0.1:{cosign_port}", "--source-ata", spl_accts["source"]]
        run_cli(dep_args)
        run_cli(["scan", "--store", str(wa), "--rpc", rpc_arg] + A)
        # Checkpoint after deposit (matching steady-state keeper cadence before user payment)
        run_keeper_once(kcfg)

        seen_status: set[str] = set()

        def cli_pay(cmd: str, store: pathlib.Path, auth: list[str], extra: list[str], amt: int, label: str):
            p_before = proxy.snapshot()
            res, wall = run_cli(
                [cmd, "--store", str(store), "--rpc", rpc_arg, "--relayer", relayer_url]
                + extra
                + ["--amount", str(amt), "--expect-fee", "37", "--keeper", keeper_arg]
                + auth,
                extra_env={"ASPIS_CLI_PROFILE": "1"},
            )
            p_after = proxy.snapshot()
            out = json.loads(res.stdout)
            prof = parse_cli_profile(res.stderr)
            assert out["verify_cu"] <= LIMIT, out
            new_files = [
                f for f in sorted((rec_dir / "status").glob("*.json"), key=lambda x: x.stat().st_mtime)
                if f.name not in seen_status
            ]
            assert len(new_files) == 1
            seen_status.add(new_files[0].name)
            st = json.loads(new_files[0].read_text())
            verify_tx = next((t for t in st.get("txs", []) if t.get("stage") == "verify"), {})
            rec = {
                "client": "cli_wallet_v2",
                "asset": side.upper(),
                "kind": label,
                "fee": 37,
                "amount": amt,
                "approval_to_settled_seconds": round(wall, 3),
                "proof_seconds": out["proof_seconds"],
                "verify_cu": out["verify_cu"],
                "verify_sig": verify_tx.get("sig"),
                "relayer_staging_seconds": st.get("staging_seconds"),
                "relayer_upload_seconds": st.get("upload_seconds"),
                "cli_profile": prof,
                "rpc_calls": p_after["total_calls"] - p_before["total_calls"],
                "http_429": p_after["http_429"] - p_before["http_429"],
            }
            cli_payments.append(rec)
            print(
                f"CLI {side.upper()} {label}: wall={wall:.3f}s cu={out['verify_cu']} "
                f"rpcs={rec['rpc_calls']} 429={rec['http_429']} profile={prof}",
                flush=True,
            )

        d0_cli, p0_cli = read_bal(dest_cli), read_bal(payout)
        cli_pay("transfer", wa, A, ["--to", pb["address"]], 100, "transfer")
        # Verify offline balance immediately reflects 200 - 100 - 37 = 63
        bal_a = json.loads(run_cli(["balance", "--store", str(wa)] + A)[0].stdout)
        assert bal_a["display"]["totals"][0]["value"] == "63", bal_a
        # Advance checkpoint in background/steady-state and scan recipient B
        run_keeper_once(kcfg)
        run_cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + B)
        cli_pay("withdraw", wb, B, ["--to", dest_cli], 60, "withdrawal")
        d1_cli, p1_cli = read_bal(dest_cli), read_bal(payout)
        assert d1_cli - d0_cli == 60 * unit, f"CLI {side} dest delta {d1_cli - d0_cli} != {60 * unit}"
        assert p1_cli - p0_cli == 74 * unit, f"CLI {side} payout delta {p1_cli - p0_cli} != {74 * unit}"

        # ==================== BROWSER PAYMENTS (transfer + withdrawal) ====================
        brw_run = RUN / f"browser-{side}-run"
        (brw_run / "public").mkdir(mode=0o700, parents=True, exist_ok=True)
        (brw_run / "private").mkdir(mode=0o700, parents=True, exist_ok=True)
        pool_info = IDS["spl"] if is_spl else IDS["sol"]
        master_pk = Pubkey.from_string(pool_info["master"])
        lanes = [
            str(Pubkey.find_program_address([b"aspis-pair-forest-lane-v1", bytes(master_pk), bytes([i])], Pubkey.from_string(POOL))[0])
            for i in range(8)
        ]
        demo_doc = {
            "pool": POOL,
            "mint": mint,
            "token_program": str(TOKEN) if is_spl else NATIVE_PROG,
            "vault": pool_info["vault"],
            "registry": REGISTRY,
            "verifier": VERIFIER,
            "upload": UPLOAD,
            "pool_account": pool_info["master"],
            "lanes": lanes,
            "genesis_hash": genesis,
            "domain": DOMAIN,
            "asset_id": asset_id,
            "unit": unit,
            "display": {
                "symbol": "SPL" if is_spl else "SOL",
                "per": 1000,
                "unit": unit,
                "decimals": 3,
            },
        }
        if is_spl:
            demo_doc["source_token_account"] = spl_accts["source"]
        (brw_run / "public/demo.json").write_text(json.dumps(demo_doc, indent=2) + "\n")
        for kf in ("payer.key", "funding.key", "user.key"):
            write_secret(brw_run / "private" / kf, (priv / kf).read_bytes())
        test_key = base64.urlsafe_b64encode(os.urandom(18)).rstrip(b"=").decode()
        write_secret(brw_run / "private/test-provider.enabled", test_key.encode())

        dport = free_port()
        srv_log = RUN / f"demo-server-{side}.log"
        scfg = RUN / f"demo-server-{side}.json"
        rec_receipts = RUN / f"browser-receipts-{side}"
        rec_receipts.mkdir(mode=0o700, exist_ok=True)
        srv_cfg_obj = {
            "port": dport,
            "web": str(WEB),
            "run": str(brw_run),
            "rpc_url_file": str(rpc_file),
            "receipts": str(rec_receipts),
            "retain_receipts": True,
            "relayer": f"127.0.0.1:{rport}",
            "public_hosts": ["127.0.0.1"],
            "setup_binary": str(BINS / "setup_v2"),
            "keeper_binary": str(BINS / "keeper_v2"),
            "cluster": "devnet",
            "limits": {
                "relay_read": [20000, 40000],
                "submit": [200, 400],
                "checkpoint": [200, 400],
                "rpc": [40000, 80000],
                "send": [400, 800],
                "receipt": [1000, 2000],
            },
        }
        if is_spl and cosign_port is not None:
            srv_cfg_obj["cosigner"] = f"127.0.0.1:{cosign_port}"
        scfg.write_text(json.dumps(srv_cfg_obj, indent=2))
        sproc = subprocess.Popen(
            [sys.executable, str(SERVER_PY), str(scfg)],
            stdout=open(srv_log, "w"),
            stderr=subprocess.STDOUT,
        )
        PROCS.append(sproc)
        wait_http(f"http://127.0.0.1:{dport}/demo/config.json", tries=240)

        cdp_port = free_port()
        cproc, tab = launch_chrome(RUN / f"chrome-prof-{side}", cdp_port, RUN / f"chrome-{side}.log")
        tab.call(
            "Page.navigate",
            {
                "url": f"http://127.0.0.1:{dport}/demo/?provider=test&key={test_key}&run=fp-{side}&threads=8&coin=largest&keymode=random"
            },
        )
        tab.wait_for("typeof window.__dbg === 'function' && document.querySelector('#connect') !== null", 60, "connect")
        tab.eval("document.querySelector('#connect').click()")
        sync_res = tab.wait_for("window.syncResult && (window.syncResult.error || !document.querySelector('#v-home').hidden) ? window.syncResult : null", 300, "initial sync")
        assert not sync_res.get("error"), f"browser initial sync error: {sync_res}"
        accts_js = tab.eval("window.v2Accounts")
        w2_addr = accts_js[1]["address"]

        # Shield 250 units (0.250 SOL or 0.250 SPL display)
        tab.eval("document.querySelector('#open-shield').click()")
        tab.eval("{const el=document.querySelector('#deposit-amount'); el.value='0.25'; el.dispatchEvent(new Event('input'));}")
        tab.wait_for("!document.querySelector('#deposit').disabled", 30, "shield enabled")
        tab.eval("window.demoResult=null; document.querySelector('#deposit').click()")
        sres = tab.wait_for("window.demoResult", 300, "shield")
        assert not sres.get("error"), sres
        tab.wait_for("!document.querySelector('#v-receipt').hidden", 60, "shield receipt")
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("!document.querySelector('#v-home').hidden && !window.__dbg().busy", 120, "home after shield")
        # Give background warm-checkpoint 2s to settle (normal human think time before clicking Send)
        time.sleep(2.5)

        def capture_browser(label: str, amt: int, res: dict, p_before: dict, p_after: dict):
            new_files = [
                f for f in sorted((rec_dir / "status").glob("*.json"), key=lambda x: x.stat().st_mtime)
                if f.name not in seen_status
            ]
            assert len(new_files) == 1
            seen_status.add(new_files[0].name)
            st = json.loads(new_files[0].read_text())
            assert res["verify_cu"] <= LIMIT, res
            bp = res.get("profile") or {}
            flow_cfg_ms = round(max(0.0, (float(res["click_seconds"]) - float(res["step_seconds"])) * 1000.0), 1)
            rec = {
                "client": "browser_wallet_v2",
                "asset": side.upper(),
                "kind": label,
                "fee": 37,
                "amount": amt,
                "approval_to_settled_seconds": round(float(res["click_seconds"]), 3),
                "step_seconds": round(float(res["step_seconds"]), 3),
                "flow_config_ms": flow_cfg_ms,
                "proof_seconds": round(float(res["proof_seconds"]), 3),
                "phase_ms": res.get("phase_ms"),
                "verify_cu": res["verify_cu"],
                "verify_sig": res.get("verify_sig"),
                "browser_profile": bp,
                "relayer_staging_seconds": st.get("staging_seconds"),
                "relayer_upload_seconds": st.get("upload_seconds"),
                "rpc_calls": p_after["total_calls"] - p_before["total_calls"],
                "http_429": p_after["http_429"] - p_before["http_429"],
            }
            browser_payments.append(rec)
            print(
                f"BROWSER {side.upper()} {label}: click={rec['approval_to_settled_seconds']:.3f}s "
                f"flow_cfg={flow_cfg_ms:.0f}ms prove={bp.get('prove_ms')}ms sub={bp.get('submit_ms')}ms "
                f"poll={bp.get('poll_ms')}ms settle={bp.get('settle_ms')}ms cu={res['verify_cu']} "
                f"rpcs={rec['rpc_calls']} 429={rec['http_429']}",
                flush=True,
            )

        d0_brw, p0_brw = read_bal(dest_brw), read_bal(payout)

        # Browser private transfer (50 units = 0.050 display, fee 37)
        tab.eval("document.querySelector('#open-send').click()")
        tab.eval("document.querySelector('#seg-private').click()")
        tab.eval("{const rs=document.querySelector('#recipient-select'); rs.value='address'; rs.dispatchEvent(new Event('change'));}")
        tab.eval(f"{{const pa=document.querySelector('#pq-address'); pa.value={json.dumps(w2_addr)}; pa.dispatchEvent(new Event('input'));}}")
        tab.wait_for("!document.querySelector('#pq-fingerprint').hidden", 30, "pq fingerprint")
        tab.eval("{const el=document.querySelector('#pay-amount'); el.value='0.05'; el.dispatchEvent(new Event('input'));}")
        tab.wait_for("!document.querySelector('#prove').disabled", 30, "prove enabled")
        pb1 = proxy.snapshot()
        tab.eval("window.demoResult=null; document.querySelector('#prove').click()")
        res1 = tab.wait_for("window.demoResult", 300, f"browser {side} transfer")
        pa1 = proxy.snapshot()
        assert not res1.get("error"), res1
        tab.wait_for("!document.querySelector('#v-receipt').hidden", 60, "transfer receipt")
        capture_browser("transfer", 50, res1, pb1, pa1)
        tab.eval("document.querySelector('#receipt-done').click()")
        tab.wait_for("!document.querySelector('#v-home').hidden && !window.__dbg().busy", 120, "home after transfer")
        # Give background warm-checkpoint 2.5s (normal user think time between two payments)
        time.sleep(2.5)

        # Browser withdrawal (50 units = 0.050 display, fee 37)
        tab.eval("document.querySelector('#open-send').click()")
        tab.eval("document.querySelector('#seg-public').click()")
        tab.eval("{const ds=document.querySelector('#destination-select'); ds.value='paste'; ds.dispatchEvent(new Event('change'));}")
        tab.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{dest_brw}'; pa.dispatchEvent(new Event('input'));}}")
        tab.eval("{const el=document.querySelector('#pay-amount'); el.value='0.05'; el.dispatchEvent(new Event('input'));}")
        tab.wait_for("!document.querySelector('#withdraw').disabled", 30, "withdraw enabled")
        pb2 = proxy.snapshot()
        tab.eval("window.demoResult=null; document.querySelector('#withdraw').click()")
        res2 = tab.wait_for("window.demoResult", 300, f"browser {side} withdrawal")
        pa2 = proxy.snapshot()
        assert not res2.get("error"), res2
        tab.wait_for("!document.querySelector('#v-receipt').hidden", 60, "withdrawal receipt")
        capture_browser("withdrawal", 50, res2, pb2, pa2)

        d1_brw, p1_brw = read_bal(dest_brw), read_bal(payout)
        assert d1_brw - d0_brw == 50 * unit, f"Browser {side} dest delta {d1_brw - d0_brw} != {50 * unit}"
        assert p1_brw - p0_brw == 74 * unit, f"Browser {side} payout delta {p1_brw - p0_brw} != {74 * unit}"

        tab.close()
        stop_proc(cproc)
        stop_proc(sproc)
        if cosign_proc is not None:
            stop_proc(cosign_proc)
        stop_proc(rproc)

    cleanup()
    PROCS.clear()
    time.sleep(3)

    # Burn & close temporary SPL token accounts, then sweep all throwaway SOL keys back to devnet payer
    sweep_txs = []
    spl_owners = {"source": "user", "payout": "payout", "dest_cli": "splowner", "dest_brw": "splowner"}
    for tag, acct in spl_accts.items():
        info = rpc("getAccountInfo", [acct, {"encoding": "jsonParsed", "commitment": "finalized"}])["value"]
        if info is None:
            continue
        amount = int(info["data"]["parsed"]["info"]["tokenAmount"]["amount"])
        owner = keys[spl_owners[tag]]
        mint_pk = Pubkey.from_string(info["data"]["parsed"]["info"]["mint"])
        a = Pubkey.from_string(acct)
        ixs = []
        if amount:
            ixs.append(
                Instruction(
                    TOKEN,
                    bytes([8]) + struct.pack("<Q", amount),
                    [AccountMeta(a, False, True), AccountMeta(mint_pk, False, True), AccountMeta(owner.pubkey(), True, False)],
                )
            )
        ixs.append(
            Instruction(
                TOKEN,
                bytes([9]),
                [AccountMeta(a, False, True), AccountMeta(payer.pubkey(), False, True), AccountMeta(owner.pubkey(), True, False)],
            )
        )
        sig = send_tx(ixs, [payer, owner], payer, commitment="finalized")
        sweep_txs.append({"kind": f"burn+close {tag}", "burned_raw": amount, "sig": sig})
        print("closed SPL acct", tag, amount, sig, flush=True)

    for name, k in keys.items():
        b = bal(str(k.pubkey()), "finalized")
        if b > 5000:
            sig = send_tx(
                [transfer(TransferParams(from_pubkey=k.pubkey(), to_pubkey=payer.pubkey(), lamports=b - 5000))],
                [k],
                k,
                commitment="finalized",
            )
            sweep_txs.append({"kind": f"sweep {name}", "lamports": b - 5000, "sig": sig})
            print("swept", name, b - 5000, sig, flush=True)

    end_payer = bal(str(payer.pubkey()), "finalized")
    open_up = len(rpc("getProgramAccounts", [UPLOAD, {"encoding": "base64", "commitment": "confirmed"}]))
    open_ver = len(rpc("getProgramAccounts", [VERIFIER, {"encoding": "base64", "commitment": "confirmed"}]))

    report = {
        "rpc": "private Helius devnet RPC",
        "rpc_proxy_stats": proxy.snapshot(),
        "genesis": genesis,
        "programs": {"pool": POOL, "verifier": VERIFIER, "registry": REGISTRY, "upload": UPLOAD, "spl_mint": SPL_MINT},
        "cli_payments": cli_payments,
        "browser_payments": browser_payments,
        "lamports": {
            "payer_before": start_payer,
            "payer_after": end_payer,
            "net_spent_lamports": start_payer - end_payer,
            "sweeps": sweep_txs,
        },
        "open_staging_accounts": {"upload": open_up, "verifier": open_ver},
    }
    encoded = json.dumps(report, indent=2) + "\n"
    assert ("api" + "-key") not in encoded.lower() and RPC not in encoded, "RPC URL leaked into report!"
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(encoded)
    print(
        f"FASTPAY DEVNET DONE: 8 payments, net_spent={start_payer - end_payer} lamports, open_staging=({open_up},{open_ver})",
        flush=True,
    )


if __name__ == "__main__":
    main()
