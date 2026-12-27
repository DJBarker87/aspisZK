#!/usr/bin/env python3
"""Profile unmodified Client R14 payments (2 CLI + 2 Browser) against live V2-PIN-7 devnet pools.

Reads the private Helius devnet RPC URL from the file path in env RPC_URL_FILE (never printed,
logged, or written to any evidence JSON). Keeps all throwaway keys under <run_dir>/keys and
sweeps remaining lamports back to <payer_keyfile> at the end.

Usage:
  RPC_URL_FILE=~/.config/aspis-devnet-sol-20261203/rpc-url \
    run_profile.py <ids.json> <run_dir> <bins_dir> <web_dir> <server_py> <payer_keyfile> <out_json>
"""
from __future__ import annotations

import atexit
import base64
import http.server
import json
import os
import pathlib
import socket
import subprocess
import sys
import threading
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

IDS = json.loads(pathlib.Path(sys.argv[1]).read_text())
RUN = pathlib.Path(sys.argv[2]).resolve()
BINS = pathlib.Path(sys.argv[3]).resolve()
WEB = pathlib.Path(sys.argv[4]).resolve()
SERVER_PY = pathlib.Path(sys.argv[5]).resolve()
PAYER_FILE = pathlib.Path(sys.argv[6]).resolve()
OUT_JSON = pathlib.Path(sys.argv[7]).resolve()

RPC_URL_FILE = pathlib.Path(os.environ["RPC_URL_FILE"]).expanduser()
RPC = RPC_URL_FILE.read_text().strip()
assert RPC.startswith("https://") or RPC.startswith("http://"), "invalid RPC_URL_FILE"

CHROME = pathlib.Path.home() / ".cache/ms-playwright/chromium_headless_shell-1228/chrome-headless-shell-linux64/chrome-headless-shell"
NATIVE_MINT = str(Pubkey.from_bytes(b"aspis-pool-native-sol-asset-v1\0\0"))
NATIVE_PROG = str(Pubkey.from_bytes(b"aspis-pool-native-sol-program-v1"))
POOL, REGISTRY, VERIFIER, UPLOAD = IDS["pool"], IDS["registry"], IDS["verifier"], IDS["upload"]
DOMAIN = IDS.get("domain_hex", "55" * 32)
LIMIT = 1_299_999
WINDOW = 900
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


def stop_proc(p: subprocess.Popen) -> None:
    if p in PROCS:
        PROCS.remove(p)
    try:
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


class LoopbackRpcProxy:
    """Zero-delay multi-threaded loopback proxy to the private Helius devnet RPC.

    Keeps the API key out of child configs/logs and records RPC call counts and any HTTP 429s.
    """

    def __init__(self, upstream: str) -> None:
        self._upstream = upstream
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
                        req = urllib.request.Request(
                            proxy._upstream,
                            body,
                            {"Content-Type": "application/json", "User-Agent": "aspis-v2-fastpay/1"},
                        )
                        with urllib.request.urlopen(req, timeout=120) as r:
                            resp = r.read()
                            code = r.status
                        self.send_response(code)
                        self.send_header("Content-Type", "application/json")
                        self.send_header("Content-Length", str(len(resp)))
                        self.end_headers()
                        self.wfile.write(resp)
                        return
                    except urllib.error.HTTPError as e:
                        if e.code == 429:
                            with proxy.lock:
                                proxy.http_429 += 1
                            if attempt < 5:
                                time.sleep(backoff)
                                backoff = min(backoff * 2, 2.0)
                                continue
                        err_body = e.read()
                        self.send_response(e.code)
                        self.send_header("Content-Type", "application/json")
                        self.send_header("Content-Length", str(len(err_body)))
                        self.end_headers()
                        self.wfile.write(err_body)
                        return
                    except Exception:
                        if attempt < 2:
                            time.sleep(0.1)
                            continue
                        err_body = b'{"jsonrpc":"2.0","id":1,"error":{"code":-32000,"message":"upstream transport error"}}'
                        self.send_response(502)
                        self.send_header("Content-Type", "application/json")
                        self.send_header("Content-Length", str(len(err_body)))
                        self.end_headers()
                        self.wfile.write(err_body)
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
                "method_counts": dict(self.method_counts),
            }


def rpc(method: str, params=None):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    with urllib.request.urlopen(
        urllib.request.Request(RPC, body, {"Content-Type": "application/json"}), timeout=120
    ) as r:
        v = json.load(r)
    if "error" in v and v["error"] is not None:
        raise RuntimeError(f"{method}: {v['error']}")
    return v["result"]


def send_tx(ixs, signers, payer, commitment: str = "confirmed") -> str:
    bh = Hash.from_string(rpc("getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"])
    tx = Transaction(signers, Message(ixs, payer.pubkey()), bh)
    sig = rpc(
        "sendTransaction",
        [base64.b64encode(bytes(tx)).decode(), {"encoding": "base64", "preflightCommitment": "confirmed"}],
    )
    for _ in range(180):
        st = rpc("getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st and st.get("confirmationStatus") in ((commitment, "finalized") if commitment == "confirmed" else ("finalized",)):
            assert st["err"] is None, st
            return sig
        time.sleep(0.4)
    raise RuntimeError("not confirmed " + sig)


def bal(a: str, commitment: str = "confirmed") -> int:
    return int(rpc("getBalance", [a, {"commitment": commitment}])["value"])


def write_secret(path: pathlib.Path, data: bytes) -> None:
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)


def wait_http(url: str, key: str | None = None, tries: int = 120) -> dict:
    for _ in range(tries):
        try:
            with urllib.request.urlopen(url, timeout=5) as r:
                v = json.load(r)
                if key is None or key in v:
                    return v
        except Exception:
            time.sleep(0.25)
    raise RuntimeError("service did not start: " + url)


def parse_tagged_lines(path: pathlib.Path, tag: str) -> list[dict]:
    out = []
    if not path.exists():
        return out
    prefix = tag + " "
    for line in path.read_text().splitlines():
        if line.startswith(prefix):
            try:
                out.append(json.loads(line[len(prefix):]))
            except Exception:
                pass
    return out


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
            time.sleep(0.25)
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
    for name in ("funding", "user", "payer", "keeper", "payout", "fresh1", "fresh2"):
        f = priv / f"{name}.key"
        seed = f.read_bytes() if f.exists() else os.urandom(32)
        if not f.exists():
            write_secret(f, seed)
        keys[name] = Keypair.from_seed(seed)

    pw = {}
    for n in ("a", "b"):
        f = priv / f"pw_{n}"
        if not f.exists():
            write_secret(f, (f"aspis-prof-{n}-" + os.urandom(12).hex() + "\n").encode())
        pw[n] = f

    start_payer = bal(str(payer.pubkey()), "finalized")
    print("devnet payer lamports before:", start_payer, flush=True)

    fund_plan = {
        "funding": 700_000_000,
        "user": 450_000_000,
        "payer": 120_000_000,
        "keeper": 120_000_000,
        "payout": 2_000_000,
        "fresh1": 2_000_000,
        "fresh2": 2_000_000,
    }
    for name, lam in fund_plan.items():
        if bal(str(keys[name].pubkey())) < lam // 2:
            sig = send_tx(
                [transfer(TransferParams(from_pubkey=payer.pubkey(), to_pubkey=keys[name].pubkey(), lamports=lam))],
                [payer],
                payer,
            )
            print("funded", name, lam, sig, flush=True)

    proxy = LoopbackRpcProxy(RPC)
    local_rpc = proxy.url

    rpc_file = priv / "rpc-url"
    write_secret(rpc_file, (local_rpc + "\n").encode())
    rpc_arg = f"@{rpc_file}"
    secrets_txt = [RPC, pw["a"].read_text().strip(), pw["b"].read_text().strip()]

    # Start relayer for SOL (shared across CLI + Browser profile runs)
    rport = free_port()
    rec_dir = RUN / "relayer-rec"
    rec_dir.mkdir(mode=0o700, exist_ok=True)
    relayer_log = RUN / "relayer.log"
    rcfg = RUN / "relayer.json"
    write_secret(
        rcfg,
        json.dumps(
            {
                "listen": f"127.0.0.1:{rport}",
                "rpc_url": local_rpc,
                "allow_loopback_http": True,
                "funding_key_path": str(priv / "funding.key"),
                "pool": POOL,
                "mint": NATIVE_MINT,
                "unit": 1_000_000,
                "registry_program": REGISTRY,
                "verifier": VERIFIER,
                "upload_program": UPLOAD,
                "payout_account": str(keys["payout"].pubkey()),
                "fee_table": [[1, 37, 37]],
                "recovery_directory": str(rec_dir),
            }
        ).encode(),
    )
    rproc = subprocess.Popen(
        [str(BINS / "relayer_v2"), str(rcfg)],
        stdout=open(relayer_log, "w"),
        stderr=subprocess.STDOUT,
    )
    PROCS.append(rproc)
    wait_http(f"http://127.0.0.1:{rport}/fees")
    relayer_url = f"http://127.0.0.1:{rport}"

    kcfg = RUN / "keeper.json"
    write_secret(
        kcfg,
        json.dumps(
            {
                "rpc_url": local_rpc,
                "allow_loopback_http": True,
                "pool": POOL,
                "mint": NATIVE_MINT,
                "payer_key_path": str(priv / "keeper.key"),
                "journal_path": str(RUN / "keeper-journal.json"),
                "expected_genesis": genesis,
                "cu_limit": LIMIT,
                "cu_price_micro_lamports": 0,
                "confirm_timeout_ms": 180_000,
            }
        ).encode(),
    )
    keeper = f"{BINS / 'keeper_v2'}:{kcfg}"
    cli_bin = str(BINS / "cli_wallet_v2")

    def run_cli(args: list[str], timeout: int = 300):
        t0 = time.monotonic()
        res = subprocess.run([cli_bin] + args, capture_output=True, text=True, timeout=timeout)
        wall = time.monotonic() - t0
        comb = res.stdout + "\n" + res.stderr
        for sec in secrets_txt:
            assert sec and sec not in comb, "SECRET LEAK in CLI output"
        if res.returncode != 0:
            raise RuntimeError(f"cli {args[0]} failed rc={res.returncode}: {res.stderr[-1000:]}\n{res.stdout[-500:]}")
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
        os.chmod(phrase, 0o600)
        return json.loads(out)

    common = [
        "--pool", POOL, "--mint", NATIVE_MINT, "--registry", REGISTRY, "--verifier", VERIFIER,
        "--upload", UPLOAD, "--expected-genesis", genesis, "--domain-hex", DOMAIN,
    ]
    wa, wb = RUN / "wallet-a", RUN / "wallet-b"
    if (wa / "identity.enc").exists() or (wa / "store.enc").exists() or any(wa.glob("*.enc")):
        pa = json.loads(run_cli(["address", "--store", str(wa)] + ["--passphrase-file", str(pw["a"])])[0].stdout)
    else:
        pa = init_wallet(wa, common + ["--passphrase-file", str(pw["a"])])
    if (wb / "identity.enc").exists() or (wb / "store.enc").exists() or any(wb.glob("*.enc")):
        pb = json.loads(run_cli(["address", "--store", str(wb)] + ["--passphrase-file", str(pw["b"])])[0].stdout)
    else:
        pb = init_wallet(wb, common + ["--passphrase-file", str(pw["b"])])
    A = ["--passphrase-file", str(pw["a"])]
    B = ["--passphrase-file", str(pw["b"])]

    # 1. CLI Deposit 140 units (0.140 SOL) if wa has no balance yet
    scan_a = json.loads(run_cli(["scan", "--store", str(wa), "--rpc", rpc_arg] + A)[0].stdout)
    if not scan_a.get("totals"):
        dep_res, dep_wall = run_cli(
            ["deposit", "--store", str(wa), "--rpc", rpc_arg, "--payer", str(priv / "user.key"), "--amount", "140", "--lane", "0"] + A
        )
        print(f"CLI deposit: wall={dep_wall:.3f}s", flush=True)
        run_cli(["scan", "--store", str(wa), "--rpc", rpc_arg] + A)
    else:
        print(f"CLI reusing existing wa balance: {scan_a['totals']}", flush=True)

    cli_payments = []
    seen_status: set[str] = set()

    def run_cli_pay(kind: str, store: pathlib.Path, auth: list[str], extra: list[str], amount: int, label: str):
        cmd_args = (
            [kind, "--store", str(store), "--rpc", rpc_arg, "--relayer", relayer_url]
            + extra
            + ["--amount", str(amount), "--expect-fee", "37", "--keeper", keeper, "--expiry-window", str(WINDOW)]
            + auth
        )
        superseded_keeper_s = 0.0
        try:
            res, wall = run_cli(cmd_args)
        except RuntimeError as e:
            if "keeper returned non-final outcome" in str(e):
                # keeper_v2 published the checkpoint, then load-balanced RPC saw it on getMultipleAccounts before getSignatureStatuses -> superseded.
                print(f"NOTE: CLI {label} hit keeper_v2 superseded race on fast RPC; retrying now that checkpoint is live", flush=True)
                t_r = time.monotonic()
                res, wall = run_cli(cmd_args)
                superseded_keeper_s = wall
            else:
                raise
        out = json.loads(res.stdout)
        outer_prof = None
        for line in res.stderr.splitlines():
            if line.startswith("PROFILE_CLI_OUTER "):
                outer_prof = json.loads(line[len("PROFILE_CLI_OUTER "):])
        new_files = [f for f in sorted((rec_dir / "status").glob("*.json"), key=lambda x: x.stat().st_mtime) if f.name not in seen_status]
        assert len(new_files) == 1
        seen_status.add(new_files[0].name)
        st = json.loads(new_files[0].read_text())
        proof_pk = st.get("timings", {}).get("proof_pk")
        up_lines = parse_tagged_lines(relayer_log, "PROFILE_UPLOAD")
        up_detail = next((u for u in up_lines if u.get("proof_pk") == proof_pk), None)
        sub_lines = parse_tagged_lines(relayer_log, "PROFILE_SUBMIT")
        sub_detail = next((u for u in sub_lines if u.get("id") == new_files[0].stem), None)
        verify_tx = [t for t in st["txs"] if t["stage"] == "verify"][0]
        rec = {
            "client": "cli_wallet_v2",
            "asset": "SOL",
            "kind": label,
            "fee": 37,
            "amount": amount,
            "approval_to_settled_seconds": round(wall, 3),
            "verify_cu": out["verify_cu"],
            "verify_sig": verify_tx["sig"],
            "outer_profile": outer_prof,
            "cli_profile": out["profile"],
            "relayer_submit_detail": sub_detail,
            "relayer_upload_detail": up_detail,
            "relayer_staging_seconds": st.get("staging_seconds"),
            "relayer_upload_seconds": st.get("upload_seconds"),
        }
        cli_payments.append(rec)
        print(
            f"CLI {label}: total={wall:.3f}s outer_ms={outer_prof.get('outer_total_ms') if outer_prof else 0:.0f} "
            f"pre_scan={out['profile']['pre_scan_ms']:.0f}ms ckpt={out['profile']['checkpoint_ms']:.0f}ms "
            f"prep={out['profile']['prepare_24_ms']:.0f}ms prove={out['profile']['prove_ms']:.0f}ms "
            f"relayer_post={out['profile']['relayer']['post_ms']:.0f}ms relayer_poll={out['profile']['relayer']['poll_ms']:.0f}ms "
            f"vset={out['profile']['verify_settlement_ms']:.0f}ms post_scan={out['profile']['post_scan_ms']:.0f}ms",
            flush=True,
        )
        return rec

    run_cli_pay("transfer", wa, A, ["--to", pb["address"]], 100, "transfer")
    run_cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + B)
    run_cli_pay("withdraw", wb, B, ["--to", str(keys["fresh1"].pubkey())], 60, "withdrawal")

    # 2. Browser wallet profile (SOL transfer + SOL withdrawal, 8 threads, phrase mode)
    bdir = RUN / "browser"
    bdir.mkdir(mode=0o700, exist_ok=True)
    master_pk = Pubkey.from_string(IDS["sol"]["master"])
    lanes = [str(Pubkey.find_program_address([b"aspis-pair-forest-lane-v1", bytes(master_pk), bytes([i])], Pubkey.from_string(POOL))[0]) for i in range(8)]
    sol_run = bdir / "sol"
    (sol_run / "public").mkdir(parents=True, exist_ok=True)
    (sol_run / "private").mkdir(mode=0o700, parents=True, exist_ok=True)
    (sol_run / "public/demo.json").write_text(
        json.dumps(
            {
                "pool": POOL,
                "pool_account": IDS["sol"]["master"],
                "vault": IDS["sol"]["vault"],
                "lanes": lanes,
                "registry": REGISTRY,
                "verifier": VERIFIER,
                "upload": UPLOAD,
                "domain": DOMAIN,
                "genesis_hash": genesis,
                "mint": NATIVE_MINT,
                "token_program": NATIVE_PROG,
                "asset_id": 1,
                "unit": 1_000_000,
                "display": {"symbol": "SOL", "per": 1000, "unit": 1_000_000, "decimals": 3},
            },
            indent=2,
        )
        + "\n"
    )
    for kf in ("payer.key", "funding.key", "user.key"):
        write_secret(sol_run / "private" / kf, (priv / kf).read_bytes())
    test_key = base64.urlsafe_b64encode(os.urandom(18)).rstrip(b"=").decode()
    write_secret(sol_run / "private/test-provider.enabled", test_key.encode())

    dport = free_port()
    srv_log = RUN / "demo-server.log"
    scfg = RUN / "demo-server.json"
    rec_receipts = RUN / "browser-receipts"
    rec_receipts.mkdir(mode=0o700, exist_ok=True)
    scfg.write_text(
        json.dumps(
            {
                "port": dport,
                "web": str(WEB),
                "run": str(sol_run),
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
            },
            indent=2,
        )
    )
    sproc = subprocess.Popen(
        [sys.executable, str(SERVER_PY), str(scfg)],
        stdout=open(srv_log, "w"),
        stderr=subprocess.STDOUT,
    )
    PROCS.append(sproc)
    wait_http(f"http://127.0.0.1:{dport}/demo/config.json", tries=240)

    cdp_port = free_port()
    cproc, tab = launch_chrome(RUN / "chrome-prof", cdp_port, RUN / "chrome.log")
    t_conn = time.monotonic()
    tab.call(
        "Page.navigate",
        {"url": f"http://127.0.0.1:{dport}/demo/?provider=test&key={test_key}&run=prof1&threads=8&coin=largest&keymode=random"},
    )
    tab.wait_for("document.querySelector('#connect') !== null", 60, "connect")
    tab.eval("document.querySelector('#connect').click()")
    tab.wait_for("window.syncResult && !window.syncResult.error && !document.querySelector('#v-home').hidden", 300, "initial sync")
    print(f"Browser connect+sync: {time.monotonic() - t_conn:.2f}s", flush=True)
    accts = tab.eval("window.v2Accounts")
    w2_addr = accts[1]["address"]

    # Shield 0.250 SOL
    tab.eval("document.querySelector('#open-shield').click()")
    tab.eval("{const el=document.querySelector('#deposit-amount'); el.value='0.25'; el.dispatchEvent(new Event('input'));}")
    tab.wait_for("!document.querySelector('#deposit').disabled", 30, "shield enabled")
    tab.eval("window.demoResult=null; document.querySelector('#deposit').click()")
    sres = tab.wait_for("window.demoResult", 300, "shield")
    assert not sres.get("error"), sres
    tab.wait_for("!document.querySelector('#v-receipt').hidden", 60, "shield receipt")
    tab.eval("document.querySelector('#receipt-done').click()")
    tab.wait_for("!document.querySelector('#v-home').hidden && !window.__dbg().busy", 120, "home after shield")
    print(f"Browser shield: click={sres['click_seconds']:.3f}s", flush=True)

    browser_payments = []

    def capture_browser_pay(label: str, amount: int, res: dict):
        fc_lines = parse_tagged_lines(srv_log, "PROFILE_FLOW_CONFIG")
        fc_detail = fc_lines[-1] if fc_lines else None
        new_files = [f for f in sorted((rec_dir / "status").glob("*.json"), key=lambda x: x.stat().st_mtime) if f.name not in seen_status]
        assert len(new_files) == 1
        seen_status.add(new_files[0].name)
        st = json.loads(new_files[0].read_text())
        proof_pk = st.get("timings", {}).get("proof_pk")
        up_lines = parse_tagged_lines(relayer_log, "PROFILE_UPLOAD")
        up_detail = next((u for u in up_lines if u.get("proof_pk") == proof_pk), None)
        sub_lines = parse_tagged_lines(relayer_log, "PROFILE_SUBMIT")
        sub_detail = next((u for u in sub_lines if u.get("id") == new_files[0].stem), None)
        rec = {
            "client": "browser_wallet_v2",
            "asset": "SOL",
            "kind": label,
            "fee": 37,
            "amount": amount,
            "approval_to_settled_seconds": round(float(res["click_seconds"]), 3),
            "step_seconds": round(float(res["step_seconds"]), 3),
            "flow_config_ms": round(float(res.get("flow_config_ms", 0.0)), 1),
            "flow_config_detail": fc_detail,
            "proof_seconds": round(float(res["proof_seconds"]), 3),
            "phase_ms": res.get("phase_ms"),
            "verify_cu": res["verify_cu"],
            "verify_sig": res.get("verify_sig"),
            "browser_profile": res.get("profile"),
            "relayer_submit_detail": sub_detail,
            "relayer_upload_detail": up_detail,
            "relayer_staging_seconds": st.get("staging_seconds"),
            "relayer_upload_seconds": st.get("upload_seconds"),
        }
        browser_payments.append(rec)
        bp = res.get("profile") or {}
        print(
            f"BROWSER {label}: click={rec['approval_to_settled_seconds']:.3f}s "
            f"flow_cfg={rec['flow_config_ms']:.0f}ms pre_prove={bp.get('pre_prove_ms', 0):.0f}ms "
            f"sab={bp.get('sab_pool_init_ms', 0):.0f}ms bp_prove={bp.get('browser_payment_ms', 0):.0f}ms "
            f"relayer_post={bp.get('relayer_post_ms', 0):.0f}ms relayer_poll={bp.get('relayer_poll_ms', 0):.0f}ms "
            f"settle={bp.get('payment_settle_ms', 0):.0f}ms post_ref={bp.get('post_refresh_ms', 0):.0f}ms",
            flush=True,
        )

    # Browser SOL private transfer (0.050 SOL = 50 units, fee 37)
    tab.eval("document.querySelector('#open-send').click()")
    tab.eval("document.querySelector('#seg-private').click()")
    tab.eval("{const rs=document.querySelector('#recipient-select'); rs.value='address'; rs.dispatchEvent(new Event('change'));}")
    tab.eval(f"{{const pa=document.querySelector('#pq-address'); pa.value={json.dumps(w2_addr)}; pa.dispatchEvent(new Event('input'));}}")
    tab.wait_for("!document.querySelector('#pq-fingerprint').hidden", 30, "pq fingerprint")
    tab.eval("{const el=document.querySelector('#pay-amount'); el.value='0.05'; el.dispatchEvent(new Event('input'));}")
    tab.wait_for("!document.querySelector('#prove').disabled", 30, "prove enabled")
    tab.eval("window.demoResult=null; document.querySelector('#prove').click()")
    res1 = tab.wait_for("window.demoResult", 300, "browser transfer")
    assert not res1.get("error"), res1
    tab.wait_for("!document.querySelector('#v-receipt').hidden", 60, "transfer receipt")
    capture_browser_pay("transfer", 50, res1)
    tab.eval("document.querySelector('#receipt-done').click()")
    tab.wait_for("!document.querySelector('#v-home').hidden && !window.__dbg().busy", 120, "home after transfer")

    # Browser SOL withdrawal (0.050 SOL = 50 units, fee 37)
    dest2 = str(keys["fresh2"].pubkey())
    tab.eval("document.querySelector('#open-send').click()")
    tab.eval("document.querySelector('#seg-public').click()")
    tab.eval("{const ds=document.querySelector('#destination-select'); ds.value='paste'; ds.dispatchEvent(new Event('change'));}")
    tab.eval(f"{{const pa=document.querySelector('#paste-address'); pa.value='{dest2}'; pa.dispatchEvent(new Event('input'));}}")
    tab.eval("{const el=document.querySelector('#pay-amount'); el.value='0.05'; el.dispatchEvent(new Event('input'));}")
    tab.wait_for("!document.querySelector('#withdraw').disabled", 30, "withdraw enabled")
    tab.eval("window.demoResult=null; document.querySelector('#withdraw').click()")
    res2 = tab.wait_for("window.demoResult", 300, "browser withdrawal")
    assert not res2.get("error"), res2
    tab.wait_for("!document.querySelector('#v-receipt').hidden", 60, "withdrawal receipt")
    capture_browser_pay("withdrawal", 50, res2)

    tab.close()
    stop_proc(cproc)
    stop_proc(sproc)
    stop_proc(rproc)
    cleanup()
    PROCS.clear()

    # Wait briefly for Stage 4 sweep to confirm, then sweep all throwaway keys back to devnet payer
    time.sleep(3)
    sweep_txs = []
    for name, k in keys.items():
        b = bal(str(k.pubkey()), "finalized")
        if b > 5000:
            sig = send_tx(
                [transfer(TransferParams(from_pubkey=k.pubkey(), to_pubkey=payer.pubkey(), lamports=b - 5000))],
                [k],
                k,
                commitment="finalized",
            )
            sweep_txs.append({"key": name, "lamports": b - 5000, "sig": sig})
            print("swept", name, b - 5000, sig, flush=True)

    end_payer = bal(str(payer.pubkey()), "finalized")
    open_up = len(rpc("getProgramAccounts", [UPLOAD, {"encoding": "base64", "commitment": "confirmed"}]))
    open_ver = len(rpc("getProgramAccounts", [VERIFIER, {"encoding": "base64", "commitment": "confirmed"}]))

    report = {
        "rpc": "private Helius devnet RPC",
        "rpc_proxy_stats": proxy.snapshot(),
        "genesis": genesis,
        "programs": {"pool": POOL, "verifier": VERIFIER, "registry": REGISTRY, "upload": UPLOAD},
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
    print(f"PROFILE DONE: net_spent={start_payer - end_payer} lamports, open_staging=({open_up},{open_ver})", flush=True)


if __name__ == "__main__":
    main()
