#!/usr/bin/env python3
"""Live signed LiteSVM integration test for Client R14 parallel proof staging (`relayer_v2`).

Runs the real compiled `relayer_v2`, `cli_wallet_v2`, `cosigner_v2`, `keeper_v2`, and `setup_v2`
against `v2-litesvm-rpc` loaded with the pinned V2-PIN-7 sBPF v3 ELFs (`6e7e3627` Pool,
`2c304c5d` Verifier, `0ff3ed91` Registry, `cd59a36c` Upload, `spl_noop.so`), with a fault-injecting
HTTP JSON-RPC proxy between `relayer_v2` and `v2-litesvm-rpc` that verifies:
  1. Concurrent upload dispatch and scrambled out-of-order `getSignatureStatuses` confirmation,
     with exact durable journal entries in `recovery/status/*.json` and valid one-tx settlement.
  2. One silently dropped upload chunk on round 1: `relayer_v2` refreshes the blockhash and
     resends ONLY the dropped chunk (20 total upload sends, 19 confirmed chunks, chunk 7 attempt=2),
     then settles cleanly.
  3. One corrupted byte on `getAccountInfo` read-back: `relayer_v2` aborts BEFORE Stage 3
     (zero verify/settle transactions sent), closes both staging accounts, sweeps lamports back
     to funding (`closed_on_failure=true`, `swept_lamports>0`), and leaves zero orphan `.base` files.
  4. Clean parallel staging on both SOL and SPL (transfer + withdrawal), recording staging seconds
     and settlement CU under 1,299,999.

Usage:
  test_parupload_litesvm.py <gate_dir> <pin7_elf_dir> <bins_dir> <relayer_bin> <litesvm_rpc_bin> <out_json>
"""
from __future__ import annotations

import atexit
import base64
import hashlib
import http.server
import json
import os
import pathlib
import socket
import subprocess
import sys
import threading
import time
import urllib.request

from solders.keypair import Keypair
from solders.pubkey import Pubkey
from solders.transaction import VersionedTransaction

PIN7_ELFS = {
    "aspis_pool.so": "6e7e3627667acc831ab71718c669706d6221e4ab213eb3981ab302bc28ac2c1a",
    "aspis_r1_cost_probe_program.so": "2c304c5deb4824ae083f724b0e9a217eb351b748664312ea2b3d79ca2a1b1660",
    "aspis_registry.so": "0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328",
    "aspis_upload.so": "cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f",
}
POOL_ID = "5PjDJaGfSPJj4tFzMRCiuuAasKg5n8dJKXKenhuwZexx"
REGISTRY_ID = "5bV6jUfhDHCQVA1WfKBUnXUsboJgoKgkzkKcxr3joew5"
VERIFIER_ID = "5jKh25biPsnrmLWXXuqKNH2Q67j69T4Q7Zew5c8wJKaV"
UPLOAD_ID = "9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5"
NOOP_ID = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV"
NATIVE_MINT = str(Pubkey.from_bytes(b"aspis-pool-native-sol-asset-v1\0\0"))
DOMAIN = "55" * 32
LIMIT = 1_299_999
UPLOAD_CHUNK = 3600

GATE = pathlib.Path(sys.argv[1]).resolve()
ELF_DIR = pathlib.Path(sys.argv[2]).resolve()
BINS_DIR = pathlib.Path(sys.argv[3]).resolve()
RELAYER_BIN = pathlib.Path(sys.argv[4]).resolve()
LITESVM_BIN = pathlib.Path(sys.argv[5]).resolve()
OUT_JSON = pathlib.Path(sys.argv[6]).resolve()

PROCS: list[subprocess.Popen] = []


def cleanup() -> None:
    for p in reversed(PROCS):
        try:
            p.terminate()
            p.wait(timeout=4)
        except Exception:
            try:
                p.kill()
            except Exception:
                pass


atexit.register(cleanup)


def free_port() -> int:
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def rpc_post(url: str, body: bytes) -> bytes:
    req = urllib.request.Request(url, body, {"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=60) as r:
        return r.read()


def rpc(url: str, method: str, params=None):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    v = json.loads(rpc_post(url, body))
    if "error" in v and v["error"] is not None:
        raise RuntimeError(f"RPC {method}: {v['error']}")
    return v["result"]


def wait_http(url: str, tries: int = 80) -> None:
    for _ in range(tries):
        try:
            with urllib.request.urlopen(url, timeout=2) as r:
                if r.status == 200:
                    return
        except Exception:
            time.sleep(0.2)
    raise RuntimeError(f"service failed to start: {url}")


def decode_tx_kind(b64_wire: str) -> tuple[str, str, int | None]:
    """Return (kind, sig_b58, upload_chunk_idx_or_none)."""
    raw = base64.b64decode(b64_wire)
    tx = VersionedTransaction.from_bytes(raw)
    sig = str(tx.signatures[0])
    msg = tx.message
    keys = [str(k) for k in msg.account_keys]
    for ix in msg.instructions:
        pid = keys[ix.program_id_index]
        data = bytes(ix.data)
        if pid == UPLOAD_ID and len(data) >= 7 and data[0] == 1:
            slen = data[1]
            off = int.from_bytes(data[2 + slen:6 + slen], "little")
            return ("upload_write", sig, off // UPLOAD_CHUNK)
        if pid == POOL_ID:
            return ("pool_verify", sig, None)
    return ("other", sig, None)


class FaultProxy:
    """Thread-safe JSON-RPC proxy with programmable parallel-upload fault injection."""

    def __init__(self, upstream_url: str) -> None:
        self.upstream = upstream_url
        self.lock = threading.Lock()
        self.mode = "clean"  # "clean" | "ooo" | "drop7" | "corrupt11"
        self.reset_stats()
        self.port = free_port()
        proxy = self

        class Handler(http.server.BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def log_message(self, *a):
                pass

            def do_POST(self):
                n = int(self.headers.get("Content-Length", "0"))
                body = self.rfile.read(n)
                out = proxy.handle(body)
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(out)))
                self.end_headers()
                self.wfile.write(out)

        self.server = http.server.ThreadingHTTPServer(("127.0.0.1", self.port), Handler)
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)
        self.thread.start()

    @property
    def url(self) -> str:
        return f"http://127.0.0.1:{self.port}"

    def reset_stats(self, mode: str = "clean") -> None:
        with self.lock:
            self.mode = mode
            self.upload_sends = 0
            self.verify_sends = 0
            self.active_upload_sends = 0
            self.peak_upload_concurrency = 0
            self.upload_sig_to_chunk: dict[str, int] = {}
            self.dropped_sigs: set[str] = set()
            self.dropped_once = False
            self.batch_poll_count = 0
            self.corrupt_injected = False

    def handle(self, body: bytes) -> bytes:
        req = json.loads(body)
        req_id = req.get("id", 1)
        method = req.get("method", "")
        params = req.get("params") or []

        if method == "sendTransaction" and params:
            kind, sig, chunk_idx = decode_tx_kind(params[0])
            if kind == "pool_verify":
                with self.lock:
                    self.verify_sends += 1
            elif kind == "upload_write":
                with self.lock:
                    self.upload_sends += 1
                    self.active_upload_sends += 1
                    if self.active_upload_sends > self.peak_upload_concurrency:
                        self.peak_upload_concurrency = self.active_upload_sends
                    mode = self.mode
                    assert chunk_idx is not None
                    self.upload_sig_to_chunk[sig] = chunk_idx
                    should_drop = mode == "drop7" and chunk_idx == 7 and not self.dropped_once
                    if should_drop:
                        self.dropped_once = True
                        self.dropped_sigs.add(sig)
                    else:
                        self.dropped_sigs.discard(sig)
                try:
                    if mode in ("ooo", "clean"):
                        time.sleep(0.03)
                    if should_drop:
                        return json.dumps({"jsonrpc": "2.0", "id": req_id, "result": sig}).encode()
                    return rpc_post(self.upstream, body)
                finally:
                    with self.lock:
                        self.active_upload_sends -= 1

        if method == "getSignatureStatuses" and params and isinstance(params[0], list):
            sigs = params[0]
            raw_resp = rpc_post(self.upstream, body)
            with self.lock:
                mode = self.mode
                has_upload = any(s in self.upload_sig_to_chunk for s in sigs)
                if has_upload:
                    self.batch_poll_count += 1
                    wave = self.batch_poll_count
                    dropped = set(self.dropped_sigs)
                    sig_map = dict(self.upload_sig_to_chunk)
                else:
                    wave = 0
                    dropped = set()
                    sig_map = {}
            if has_upload:
                resp = json.loads(raw_resp)
                vals = resp["result"]["value"]
                for i, s in enumerate(sigs):
                    if s in dropped:
                        vals[i] = None
                    elif mode == "ooo" and s in sig_map:
                        ch = sig_map[s]
                        # Wave 1: chunks 12..18; Wave 2: chunks 6..11; Wave 3: chunks 0..5
                        need_wave = 1 if ch >= 12 else (2 if ch >= 6 else 3)
                        if wave < need_wave:
                            vals[i] = None
                return json.dumps(resp).encode()
            return raw_resp

        if method == "getAccountInfo" and params:
            raw_resp = rpc_post(self.upstream, body)
            with self.lock:
                mode = self.mode
            if mode == "corrupt11":
                resp = json.loads(raw_resp)
                val = (resp.get("result") or {}).get("value")
                if val and val.get("owner") == UPLOAD_ID:
                    data = bytearray(base64.b64decode(val["data"][0]))
                    if len(data) == 66_220:
                        data[11 * UPLOAD_CHUNK + 17] ^= 0x01
                        val["data"][0] = base64.b64encode(bytes(data)).decode("ascii")
                        with self.lock:
                            self.corrupt_injected = True
                        return json.dumps(resp).encode()
            return raw_resp

        return rpc_post(self.upstream, body)


def write_secret(path: pathlib.Path, data: bytes) -> None:
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)


def main() -> None:
    for name, expected in PIN7_ELFS.items():
        got = hashlib.sha256((ELF_DIR / name).read_bytes()).hexdigest()
        assert got == expected, f"ELF mismatch {name}: {got} != {expected}"
    assert (ELF_DIR / "spl_noop.so").is_file()

    GATE.mkdir(mode=0o700, parents=True, exist_ok=True)
    rpc_port = free_port()
    litesvm_url = f"http://127.0.0.1:{rpc_port}"
    lproc = subprocess.Popen(
        [
            str(LITESVM_BIN),
            "--listen", f"127.0.0.1:{rpc_port}",
            "--program", f"{POOL_ID}:{ELF_DIR / 'aspis_pool.so'}",
            "--program", f"{REGISTRY_ID}:{ELF_DIR / 'aspis_registry.so'}",
            "--program", f"{VERIFIER_ID}:{ELF_DIR / 'aspis_r1_cost_probe_program.so'}",
            "--program", f"{UPLOAD_ID}:{ELF_DIR / 'aspis_upload.so'}",
            "--program", f"{NOOP_ID}:{ELF_DIR / 'spl_noop.so'}",
        ],
        stdout=open(GATE / "litesvm.log", "w"),
        stderr=subprocess.STDOUT,
    )
    PROCS.append(lproc)
    for _ in range(80):
        try:
            genesis = rpc(litesvm_url, "getGenesisHash")
            break
        except Exception:
            time.sleep(0.2)
    else:
        raise RuntimeError("v2-litesvm-rpc did not start")

    proxy = FaultProxy(litesvm_url)
    cli_bin = str(BINS_DIR / "cli_wallet_v2")
    setup_bin = str(BINS_DIR / "setup_v2")
    keeper_bin = str(BINS_DIR / "keeper_v2")
    cosigner_bin = str(BINS_DIR / "cosigner_v2")

    def run_cli(args: list[str], expect_ok: bool = True) -> subprocess.CompletedProcess[str]:
        res = subprocess.run([cli_bin] + args, capture_output=True, text=True, timeout=180)
        if expect_ok and res.returncode != 0:
            raise RuntimeError(f"cli {args[0]} failed: {res.stderr}\n{res.stdout}")
        return res

    def init_wallet(store: pathlib.Path, extra: list[str]) -> dict:
        phrase = pathlib.Path(str(store) + ".phrase")
        phrase.unlink(missing_ok=True)
        p = subprocess.Popen(
            [cli_bin, "init", "--store", str(store), "--phrase-out-file", str(phrase)] + extra,
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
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

    # Generate throwaway keys and airdrop on LiteSVM
    priv_root = GATE / "keys"
    priv_root.mkdir(mode=0o700, exist_ok=True)
    keys = {}
    for name in ("payer", "governance", "funding", "payout", "user", "fresh1"):
        seed = os.urandom(32)
        write_secret(priv_root / f"{name}.key", seed)
        keys[name] = Keypair.from_seed(seed)
        rpc(litesvm_url, "requestAirdrop", [str(keys[name].pubkey()), 50 * 10**9])

    # Set up SOL and SPL pools via setup_v2
    report: dict = {"pin7_elfs": PIN7_ELFS, "scenarios": {}}
    pw_a = GATE / "pw_a"
    pw_b = GATE / "pw_b"
    write_secret(pw_a, b"parupload-test-passphrase-a\n")
    write_secret(pw_b, b"parupload-test-passphrase-b\n")
    rpc_file = GATE / "rpc_url"
    write_secret(rpc_file, (litesvm_url + "\n").encode())
    rpc_arg = f"@{rpc_file}"

    for side in ("sol", "spl"):
        sdir = GATE / f"setup-{side}"
        priv = sdir / "private"
        priv.mkdir(mode=0o700, parents=True, exist_ok=True)
        for name in ("payer", "governance", "funding", "payout", "user"):
            write_secret(priv / f"{name}.key", (priv_root / f"{name}.key").read_bytes())
        setup_args = [setup_bin, "setup"] + (["--spl"] if side == "spl" else []) + [
            "--rpc", litesvm_url, "--key-dir", str(priv), "--record-dir", str(sdir / "public"),
            "--pool", POOL_ID, "--registry", REGISTRY_ID, "--verifier", VERIFIER_ID, "--upload", UPLOAD_ID,
            "--registry-hash", PIN7_ELFS["aspis_registry.so"],
            "--verifier-hash", PIN7_ELFS["aspis_r1_cost_probe_program.so"],
            "--expected-genesis", genesis, "--activation-delay", "12",
        ]
        subprocess.run(setup_args, check=True, stdout=open(GATE / f"setup-{side}.log", "w"), stderr=subprocess.STDOUT)
        demo = json.loads((sdir / "public/demo.json").read_text())
        mint = demo["mint"]
        asset_id = demo["asset_id"]
        unit = demo["unit"]
        payout = demo.get("payout_token_account") or str(keys["payout"].pubkey())
        dest = demo.get("dest1_token_account") or str(keys["fresh1"].pubkey())

        # Start keeper config
        kcfg = GATE / f"keeper-{side}.json"
        kcfg.write_text(json.dumps({
            "rpc_url": litesvm_url, "allow_loopback_http": True, "pool": POOL_ID, "mint": mint,
            "payer_key_path": str(priv / "payer.key"), "journal_path": str(GATE / f"keeper-{side}-journal.json"),
            "expected_genesis": genesis, "cu_limit": LIMIT, "cu_price_micro_lamports": 0, "confirm_timeout_ms": 60_000,
        }))
        keeper = f"{keeper_bin}:{kcfg}"

        # Start cosigner for SPL
        cosign_url = None
        if side == "spl":
            cp = free_port()
            ccfg = GATE / "cosigner-spl.json"
            ccfg.write_text(json.dumps({
                "listen": f"127.0.0.1:{cp}", "rpc_url": litesvm_url, "allow_loopback_http": True,
                "deposit_sponsor_key_path": str(priv / "payer.key"), "pool": POOL_ID, "mint": mint,
                "asset_id": asset_id, "unit": unit,
            }))
            PROCS.append(subprocess.Popen([cosigner_bin, str(ccfg)], stdout=open(GATE / "cosigner-spl.log", "w"), stderr=subprocess.STDOUT))
            wait_http(f"http://127.0.0.1:{cp}/fees")
            cosign_url = f"http://127.0.0.1:{cp}"

        # Start relayer_v2 pointing at FaultProxy!
        rport = free_port()
        rec_dir = GATE / f"relayer-rec-{side}"
        rec_dir.mkdir(mode=0o700, exist_ok=True)
        rcfg = GATE / f"relayer-{side}.json"
        rcfg.write_text(json.dumps({
            "listen": f"127.0.0.1:{rport}",
            "rpc_url": proxy.url,
            "allow_loopback_http": True,
            "funding_key_path": str(priv / "funding.key"),
            "pool": POOL_ID, "mint": mint, "unit": unit,
            "registry_program": REGISTRY_ID, "verifier": VERIFIER_ID, "upload_program": UPLOAD_ID,
            "payout_account": payout, "fee_table": [[asset_id, 37, 37]],
            "recovery_directory": str(rec_dir),
        }))
        PROCS.append(subprocess.Popen([str(RELAYER_BIN), str(rcfg)], stdout=open(GATE / f"relayer-{side}.log", "w"), stderr=subprocess.STDOUT))
        wait_http(f"http://127.0.0.1:{rport}/fees")
        relayer_url = f"http://127.0.0.1:{rport}"

        common = ["--pool", POOL_ID, "--mint", mint, "--registry", REGISTRY_ID, "--verifier", VERIFIER_ID,
                  "--upload", UPLOAD_ID, "--expected-genesis", genesis, "--domain-hex", DOMAIN]
        wa, wb = GATE / f"wallet-{side}-a", GATE / f"wallet-{side}-b"
        pa = init_wallet(wa, common + ["--passphrase-file", str(pw_a)])
        pb = init_wallet(wb, common + ["--passphrase-file", str(pw_b)])
        A = ["--passphrase-file", str(pw_a)]
        B = ["--passphrase-file", str(pw_b)]

        # Deposit 400 units into A (4 notes of 100 or 1 note of 400 — use 400 for chain)
        dep_args = ["deposit", "--store", str(wa), "--rpc", rpc_arg, "--payer", str(priv / "user.key"),
                    "--amount", "400", "--lane", "0"] + A
        if side == "spl":
            dep_args += ["--cosigner", cosign_url, "--source-ata", demo["source_token_account"]]
        run_cli(dep_args)
        run_cli(["scan", "--store", str(wa), "--rpc", rpc_arg] + A)

        def latest_status() -> dict:
            files = sorted((rec_dir / "status").glob("*.json"), key=lambda p: p.stat().st_mtime)
            assert files, "no relayer status JSON"
            return json.loads(files[-1].read_text())

        if side == "sol":
            # 1. Out-of-order confirmation test (SOL transfer)
            proxy.reset_stats("ooo")
            out = json.loads(run_cli([
                "transfer", "--store", str(wa), "--rpc", rpc_arg, "--relayer", relayer_url,
                "--to", pb["address"], "--amount", "100", "--expect-fee", "37", "--keeper", keeper,
            ] + A).stdout)
            st = latest_status()
            up_txs = [t for t in st["txs"] if t["stage"] == "upload"]
            assert len(up_txs) == 19, len(up_txs)
            chunks = [t["chunk"] for t in up_txs]
            assert sorted(chunks) == list(range(19)), chunks
            assert chunks.index(18) < chunks.index(0), f"expected out-of-order confirmation, got {chunks}"
            assert proxy.upload_sends == 19 and proxy.peak_upload_concurrency >= 4
            assert st["outcome"] == "settled" and out["verify_cu"] <= LIMIT
            assert len(list(rec_dir.glob("*.base"))) == 0
            report["scenarios"]["sol_ooo_transfer"] = {
                "verify_cu": out["verify_cu"],
                "staging_seconds": st["staging_seconds"],
                "upload_seconds": st["upload_seconds"],
                "upload_sends": proxy.upload_sends,
                "peak_concurrency": proxy.peak_upload_concurrency,
                "first_confirmed_chunk": chunks[0],
                "last_confirmed_chunk": chunks[-1],
            }
            print("PASS sol_ooo_transfer:", report["scenarios"]["sol_ooo_transfer"], flush=True)

            # 2. Corrupted read-back test (SOL transfer aborts before verify, cleans up and sweeps!)
            proxy.reset_stats("corrupt11")
            res_bad = run_cli([
                "transfer", "--store", str(wa), "--rpc", rpc_arg, "--relayer", relayer_url,
                "--to", pb["address"], "--amount", "50", "--expect-fee", "37", "--keeper", keeper,
            ] + A, expect_ok=False)
            assert res_bad.returncode != 0, "corrupted read-back must fail"
            st_bad = latest_status()
            assert proxy.corrupt_injected, "corruption was not injected"
            assert proxy.verify_sends == 0, f"verify must NOT be sent on read-back mismatch (got {proxy.verify_sends})"
            assert st_bad["outcome"] != "settled"
            assert "staging read-back mismatch" in (st_bad.get("error") or ""), st_bad
            assert st_bad["closed_on_failure"] is True and (st_bad["swept_lamports"] or 0) > 0, st_bad
            assert len(list(rec_dir.glob("*.base"))) == 0, "orphan .base left after read-back failure"
            report["scenarios"]["sol_corrupt_readback_abort"] = {
                "error": st_bad["error"],
                "verify_sends": proxy.verify_sends,
                "closed_on_failure": st_bad["closed_on_failure"],
                "swept_lamports": st_bad["swept_lamports"],
                "orphan_base_files": len(list(rec_dir.glob("*.base"))),
            }
            print("PASS sol_corrupt_readback_abort:", report["scenarios"]["sol_corrupt_readback_abort"], flush=True)

            # 3. Dropped chunk 7 resend test (SOL withdrawal from B after scanning)
            run_cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + B)
            proxy.reset_stats("drop7")
            out_w = json.loads(run_cli([
                "withdraw", "--store", str(wb), "--rpc", rpc_arg, "--relayer", relayer_url,
                "--to", dest, "--amount", "30", "--expect-fee", "37", "--keeper", keeper,
            ] + B).stdout)
            st_w = latest_status()
            up_w = [t for t in st_w["txs"] if t["stage"] == "upload"]
            assert len(up_w) == 19, len(up_w)
            assert proxy.upload_sends == 20, f"expected 19+1=20 upload sends, got {proxy.upload_sends}"
            row7 = [t for t in up_w if t["chunk"] == 7][0]
            assert row7["attempt"] == 2, row7
            assert all(t["attempt"] == 1 for t in up_w if t["chunk"] != 7)
            assert st_w["outcome"] == "settled" and out_w["verify_cu"] <= LIMIT
            assert len(list(rec_dir.glob("*.base"))) == 0
            report["scenarios"]["sol_drop7_resend_withdrawal"] = {
                "verify_cu": out_w["verify_cu"],
                "staging_seconds": st_w["staging_seconds"],
                "upload_seconds": st_w["upload_seconds"],
                "upload_sends": proxy.upload_sends,
                "chunk7_attempt": row7["attempt"],
            }
            print("PASS sol_drop7_resend_withdrawal:", report["scenarios"]["sol_drop7_resend_withdrawal"], flush=True)
        else:
            # 4. Clean parallel staging on SPL transfer + withdrawal
            proxy.reset_stats("clean")
            out_t = json.loads(run_cli([
                "transfer", "--store", str(wa), "--rpc", rpc_arg, "--relayer", relayer_url,
                "--to", pb["address"], "--amount", "100", "--expect-fee", "37", "--keeper", keeper,
            ] + A).stdout)
            st_t = latest_status()
            assert st_t["outcome"] == "settled" and out_t["verify_cu"] <= LIMIT
            assert proxy.upload_sends == 19 and proxy.peak_upload_concurrency >= 4
            report["scenarios"]["spl_clean_transfer"] = {
                "verify_cu": out_t["verify_cu"],
                "staging_seconds": st_t["staging_seconds"],
                "upload_seconds": st_t["upload_seconds"],
                "upload_sends": proxy.upload_sends,
                "peak_concurrency": proxy.peak_upload_concurrency,
            }
            print("PASS spl_clean_transfer:", report["scenarios"]["spl_clean_transfer"], flush=True)

            run_cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + B)
            proxy.reset_stats("clean")
            out_w = json.loads(run_cli([
                "withdraw", "--store", str(wb), "--rpc", rpc_arg, "--relayer", relayer_url,
                "--to", dest, "--amount", "30", "--expect-fee", "37", "--keeper", keeper,
            ] + B).stdout)
            st_w = latest_status()
            assert st_w["outcome"] == "settled" and out_w["verify_cu"] <= LIMIT
            assert proxy.upload_sends == 19 and proxy.peak_upload_concurrency >= 4
            report["scenarios"]["spl_clean_withdrawal"] = {
                "verify_cu": out_w["verify_cu"],
                "staging_seconds": st_w["staging_seconds"],
                "upload_seconds": st_w["upload_seconds"],
                "upload_sends": proxy.upload_sends,
                "peak_concurrency": proxy.peak_upload_concurrency,
            }
            print("PASS spl_clean_withdrawal:", report["scenarios"]["spl_clean_withdrawal"], flush=True)

    proxy.server.shutdown()
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
    print("ALL LITESVM PARALLEL UPLOAD SCENARIOS PASSED")


if __name__ == "__main__":
    main()
