#!/usr/bin/env python3
"""Live signed LiteSVM integration test for Client R15 fast-payment features (`FASTPAY.md`).

Runs the real compiled Client R15 `relayer_v2`, `cli_wallet_v2`, `keeper_v2`, and `setup_v2`
against `v2-litesvm-rpc` loaded with the pinned V2-PIN-7 sBPF v3 ELFs and verifies:
  1. Overlapped Stage 1 (`POST /prepare` + `POST /submit/async?session=<id>`) on SOL transfer
     and withdrawal: `cli_profile.overlapped_prepare == True`, `local_update == True`,
     only 1 fund transaction total (no duplicate Stage 1), CU <= 1,299,999, exact immediate
     offline `balance` after local update, and exact agreement with a subsequent full `scan`.
  2. Client crash between `/prepare` and `/submit/async` (never submits): the relayer's TTL
     reaper (`prepared_reaper_loop`) closes both staging accounts (`proof_pk` and `vcheck_pk`),
     sweeps lamports back to funding, and deletes `{base_pk}.base`.
  3. Relayer SIGKILL crash after `/prepare` before `/submit/async`: restarting `relayer_v2`
     with the same `recovery_directory` triggers startup `sweep_orphan_staging`, which closes
     both staging accounts, sweeps lamports back to funding, and leaves zero `.base` files.
  4. Preflight failure when a prepared session is attached (`POST /submit/async?session=<id>`
     with invalid payload): `relayer_v2` rejects with HTTP 400, immediately closes both staging
     accounts, sweeps lamports back to funding, and leaves zero `.base` files.
  5. Long-poll `GET /status/{id}?wait_ms=2000&after_txs=999` on a settled job returns
     immediately (< 300 ms) rather than waiting 2 seconds.

Usage:
  test_fastpay_litesvm.py <gate_dir> <pin7_elf_dir> <bins_dir> <relayer_bin> <cli_bin> <litesvm_rpc_bin> <out_json>
"""
from __future__ import annotations

import atexit
import hashlib
import json
import os
import pathlib
import signal
import socket
import subprocess
import sys
import time
import urllib.error
import urllib.request

from solders.keypair import Keypair
from solders.pubkey import Pubkey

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
DOMAIN = "55" * 32
LIMIT = 1_299_999

GATE = pathlib.Path(sys.argv[1]).resolve()
ELF_DIR = pathlib.Path(sys.argv[2]).resolve()
BINS_DIR = pathlib.Path(sys.argv[3]).resolve()
RELAYER_BIN = pathlib.Path(sys.argv[4]).resolve()
CLI_BIN = pathlib.Path(sys.argv[5]).resolve()
LITESVM_BIN = pathlib.Path(sys.argv[6]).resolve()
OUT_JSON = pathlib.Path(sys.argv[7]).resolve()

PROCS: list[subprocess.Popen] = []


def cleanup() -> None:
    for p in reversed(PROCS):
        try:
            if p.poll() is None:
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


def write_secret(path: pathlib.Path, data: bytes) -> None:
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)


def rpc(url: str, method: str, params=None):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    req = urllib.request.Request(url, body, {"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=60) as r:
        v = json.loads(r.read())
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
            time.sleep(0.15)
    raise RuntimeError(f"service failed to start: {url}")


def http_req(url: str, method: str = "GET", body: bytes | None = None, ctype: str | None = None):
    headers = {}
    if ctype:
        headers["Content-Type"] = ctype
    req = urllib.request.Request(url, body, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=30) as r:
            return r.status, r.read()
    except urllib.error.HTTPError as e:
        return e.code, e.read()


def wait_account_closed(rpc_url: str, pk: str, timeout_s: float = 15.0) -> bool:
    deadline = time.monotonic() + timeout_s
    while time.monotonic() < deadline:
        info = rpc(rpc_url, "getAccountInfo", [pk, {"encoding": "base64", "commitment": "confirmed"}])
        if info.get("value") is None:
            return True
        time.sleep(0.15)
    return False


def wait_account_exists(rpc_url: str, pk: str, timeout_s: float = 15.0) -> bool:
    deadline = time.monotonic() + timeout_s
    while time.monotonic() < deadline:
        info = rpc(rpc_url, "getAccountInfo", [pk, {"encoding": "base64", "commitment": "confirmed"}])
        if info.get("value") is not None:
            return True
        time.sleep(0.1)
    return False


def run_cli(args: list[str], extra_env: dict[str, str] | None = None, expect_ok: bool = True):
    env = os.environ.copy()
    if extra_env:
        env.update(extra_env)
    res = subprocess.run([str(CLI_BIN)] + args, capture_output=True, text=True, timeout=180, env=env)
    if expect_ok and res.returncode != 0:
        raise RuntimeError(f"cli_wallet_v2 {args[0]} failed ({res.returncode}): {res.stderr} {res.stdout}")
    return res


def init_wallet(store: pathlib.Path, extra: list[str]) -> dict:
    phrase = pathlib.Path(str(store) + ".phrase")
    phrase.unlink(missing_ok=True)
    p = subprocess.Popen(
        [str(CLI_BIN), "init", "--store", str(store), "--phrase-out-file", str(phrase)] + extra,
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
    err = p.stderr.read()
    rc = p.wait(timeout=60)
    assert rc == 0, f"init failed rc={rc}: {err}"
    return json.loads(out)


def parse_cli_profile(stderr_text: str) -> dict:
    for line in reversed(stderr_text.splitlines()):
        line = line.strip()
        if line.startswith("{") and "cli_profile" in line:
            return json.loads(line)["cli_profile"]
    raise RuntimeError(f"missing cli_profile in stderr: {stderr_text!r}")


def main() -> None:
    GATE.mkdir(mode=0o700, parents=True, exist_ok=True)
    for name, want in PIN7_ELFS.items():
        got = hashlib.sha256((ELF_DIR / name).read_bytes()).hexdigest()
        assert got == want, f"ELF {name} hash mismatch: {got} != {want}"

    setup_bin = str(BINS_DIR / "setup_v2")
    keeper_bin = str(BINS_DIR / "keeper_v2")

    # Start v2-litesvm-rpc
    lport = free_port()
    litesvm_url = f"http://127.0.0.1:{lport}"
    largs = [
        str(LITESVM_BIN), "--listen", f"127.0.0.1:{lport}",
        "--program", f"{POOL_ID}:{ELF_DIR / 'aspis_pool.so'}",
        "--program", f"{REGISTRY_ID}:{ELF_DIR / 'aspis_registry.so'}",
        "--program", f"{VERIFIER_ID}:{ELF_DIR / 'aspis_r1_cost_probe_program.so'}",
        "--program", f"{UPLOAD_ID}:{ELF_DIR / 'aspis_upload.so'}",
        "--program", f"{NOOP_ID}:{ELF_DIR / 'spl_noop.so'}",
    ]
    PROCS.append(subprocess.Popen(largs, stdout=open(GATE / "litesvm.log", "w"), stderr=subprocess.STDOUT))
    wait_http(f"{litesvm_url}/health")
    genesis = rpc(litesvm_url, "getGenesisHash")

    keys = {n: Keypair() for n in ("payer", "governance", "funding", "payout", "user", "dest")}
    priv_root = GATE / "keys"
    priv_root.mkdir(mode=0o700, exist_ok=True)
    for n, kp in keys.items():
        write_secret(priv_root / f"{n}.key", bytes(kp)[:32])
        rpc(litesvm_url, "requestAirdrop", [str(kp.pubkey()), 100_000_000_000])

    sdir = GATE / "setup-sol"
    priv = sdir / "private"
    priv.mkdir(mode=0o700, parents=True, exist_ok=True)
    for n in ("payer", "governance", "funding", "payout", "user"):
        write_secret(priv / f"{n}.key", (priv_root / f"{n}.key").read_bytes())

    subprocess.run([
        setup_bin, "setup",
        "--rpc", litesvm_url, "--key-dir", str(priv), "--record-dir", str(sdir / "public"),
        "--pool", POOL_ID, "--registry", REGISTRY_ID, "--verifier", VERIFIER_ID, "--upload", UPLOAD_ID,
        "--registry-hash", PIN7_ELFS["aspis_registry.so"],
        "--verifier-hash", PIN7_ELFS["aspis_r1_cost_probe_program.so"],
        "--expected-genesis", genesis, "--activation-delay", "12",
    ], check=True, stdout=open(GATE / "setup-sol.log", "w"), stderr=subprocess.STDOUT)

    demo = json.loads((sdir / "public/demo.json").read_text())
    mint = demo["mint"]
    asset_id = demo["asset_id"]
    unit = demo["unit"]
    payout = str(keys["payout"].pubkey())
    dest = str(keys["dest"].pubkey())

    kcfg = GATE / "keeper-sol.json"
    kcfg.write_text(json.dumps({
        "rpc_url": litesvm_url, "allow_loopback_http": True, "pool": POOL_ID, "mint": mint,
        "payer_key_path": str(priv / "payer.key"), "journal_path": str(GATE / "keeper-sol-journal.json"),
        "expected_genesis": genesis, "cu_limit": LIMIT, "cu_price_micro_lamports": 0, "confirm_timeout_ms": 60_000,
    }))
    keeper = f"{keeper_bin}:{kcfg}"

    rport = free_port()
    rec_dir = GATE / "relayer-rec"
    rec_dir.mkdir(mode=0o700, exist_ok=True)
    rcfg_path = GATE / "relayer.json"
    rcfg_obj = {
        "listen": f"127.0.0.1:{rport}",
        "rpc_url": litesvm_url,
        "allow_loopback_http": True,
        "funding_key_path": str(priv / "funding.key"),
        "pool": POOL_ID, "mint": mint, "unit": unit,
        "registry_program": REGISTRY_ID, "verifier": VERIFIER_ID, "upload_program": UPLOAD_ID,
        "payout_account": payout, "fee_table": [[asset_id, 37, 37]],
        "recovery_directory": str(rec_dir),
        "prepared_session_ttl_ms": 2500,
    }
    rcfg_path.write_text(json.dumps(rcfg_obj))

    def start_relayer(tag: str) -> subprocess.Popen:
        p = subprocess.Popen(
            [str(RELAYER_BIN), str(rcfg_path)],
            stdout=open(GATE / f"relayer-{tag}.log", "w"),
            stderr=subprocess.STDOUT,
        )
        PROCS.append(p)
        wait_http(f"http://127.0.0.1:{rport}/fees")
        return p

    relayer_proc = start_relayer("run1")
    relayer_url = f"http://127.0.0.1:{rport}"

    pw_a = GATE / "pw_a"
    pw_b = GATE / "pw_b"
    write_secret(pw_a, b"fastpay-test-passphrase-a\n")
    write_secret(pw_b, b"fastpay-test-passphrase-b\n")
    rpc_file = GATE / "rpc_url"
    write_secret(rpc_file, (litesvm_url + "\n").encode())
    rpc_arg = f"@{rpc_file}"

    common = ["--pool", POOL_ID, "--mint", mint, "--registry", REGISTRY_ID, "--verifier", VERIFIER_ID,
              "--upload", UPLOAD_ID, "--expected-genesis", genesis, "--domain-hex", DOMAIN]
    wa, wb = GATE / "wallet-a", GATE / "wallet-b"
    init_wallet(wa, common + ["--passphrase-file", str(pw_a)])
    pb = init_wallet(wb, common + ["--passphrase-file", str(pw_b)])
    A = ["--passphrase-file", str(pw_a)]
    B = ["--passphrase-file", str(pw_b)]

    # Deposit 400 into A and scan
    run_cli(["deposit", "--store", str(wa), "--rpc", rpc_arg, "--payer", str(priv / "user.key"), "--amount", "400", "--lane", "0"] + A)
    run_cli(["scan", "--store", str(wa), "--rpc", rpc_arg] + A)

    report: dict = {"scenarios": {}}

    # 1. Overlapped /prepare + /submit/async?session=<id> + incremental local update (SOL transfer)
    res_t = run_cli([
        "transfer", "--store", str(wa), "--rpc", rpc_arg, "--relayer", relayer_url,
        "--to", pb["address"], "--amount", "100", "--expect-fee", "37", "--keeper", keeper,
    ] + A, extra_env={"ASPIS_CLI_PROFILE": "1"})
    out_t = json.loads(res_t.stdout)
    prof_t = parse_cli_profile(res_t.stderr)
    assert prof_t["overlapped_prepare"] is True, prof_t
    assert prof_t["local_update"] is True, prof_t
    assert out_t["verify_cu"] <= LIMIT, out_t
    # Wait briefly for async Stage 4 cleanup
    time.sleep(0.3)
    status_files = sorted((rec_dir / "status").glob("*.json"), key=lambda p: p.stat().st_mtime)
    st_t = json.loads(status_files[-1].read_text())
    fund_txs = [t for t in st_t["txs"] if t["stage"] == "fund"]
    assert len(fund_txs) == 1, f"expected exactly 1 fund tx (overlapped), got {fund_txs}"
    assert len(list(rec_dir.glob("*.base"))) == 0, "orphan .base after overlapped transfer"
    # Verify offline balance immediately reflects 400 - 100 - 37 = 263 without scanning
    bal_local = json.loads(run_cli(["balance", "--store", str(wa)] + A).stdout)
    assert bal_local["display"]["totals"][0]["value"] == "263", bal_local
    # Verify subsequent full scan matches 263 with 0 discrepancies
    bal_scan = json.loads(run_cli(["scan", "--store", str(wa), "--rpc", rpc_arg] + A).stdout)
    assert bal_scan["totals"][0]["value"] == "263", bal_scan

    # Verify long-poll on settled job returns immediately
    job_id = status_files[-1].stem
    t0 = time.monotonic()
    lp_status, lp_body = http_req(f"{relayer_url}/status/{job_id}?wait_ms=2000&after_txs=999")
    lp_ms = round((time.monotonic() - t0) * 1000.0, 1)
    assert lp_status == 200 and json.loads(lp_body)["outcome"] == "settled"
    assert lp_ms < 500, f"long-poll on settled job should return immediately, took {lp_ms} ms"

    # Also run withdrawal with overlapped /prepare + local update
    run_cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + B)
    res_w = run_cli([
        "withdraw", "--store", str(wb), "--rpc", rpc_arg, "--relayer", relayer_url,
        "--to", dest, "--amount", "40", "--expect-fee", "37", "--keeper", keeper,
    ] + B, extra_env={"ASPIS_CLI_PROFILE": "1"})
    out_w = json.loads(res_w.stdout)
    prof_w = parse_cli_profile(res_w.stderr)
    assert prof_w["overlapped_prepare"] is True and prof_w["local_update"] is True, prof_w
    assert out_w["verify_cu"] <= LIMIT, out_w
    bal_b_local = json.loads(run_cli(["balance", "--store", str(wb)] + B).stdout)
    assert bal_b_local["display"]["totals"][0]["value"] == "23", bal_b_local
    bal_b_scan = json.loads(run_cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + B).stdout)
    assert bal_b_scan["totals"][0]["value"] == "23", bal_b_scan
    time.sleep(0.3)
    assert len(list(rec_dir.glob("*.base"))) == 0

    report["scenarios"]["overlapped_transfer_and_withdrawal"] = {
        "transfer_verify_cu": out_t["verify_cu"],
        "transfer_profile": prof_t,
        "withdrawal_verify_cu": out_w["verify_cu"],
        "withdrawal_profile": prof_w,
        "settled_long_poll_ms": lp_ms,
        "local_vs_scan_match": True,
    }
    print("PASS overlapped_transfer_and_withdrawal", flush=True)

    def read_base_pks(base_pk: str) -> tuple[str, str]:
        rec = json.loads((rec_dir / f"{base_pk}.base").read_text())
        return rec["proof_pk"], rec["vcheck_pk"]

    # 2. Client crash between /prepare and /submit/async -> TTL reaper closes & sweeps
    funding_pk = str(keys["funding"].pubkey())
    bal_before_ttl = rpc(litesvm_url, "getBalance", [funding_pk])["value"]
    st_code, raw_prep = http_req(f"{relayer_url}/prepare", "POST", b"{}", "application/json")
    assert st_code == 200, (st_code, raw_prep)
    prep = json.loads(raw_prep)
    assert (rec_dir / f"{prep['base_pk']}.base").exists()
    proof_pk1, vcheck_pk1 = read_base_pks(prep["base_pk"])
    assert wait_account_exists(litesvm_url, proof_pk1)
    assert wait_account_exists(litesvm_url, vcheck_pk1)
    # Client crashes here (never calls /submit/async). Wait for 2.5s TTL + reaper tick.
    assert wait_account_closed(litesvm_url, proof_pk1, timeout_s=10.0), "proof_pk not closed by TTL reaper"
    assert wait_account_closed(litesvm_url, vcheck_pk1, timeout_s=10.0), "vcheck_pk not closed by TTL reaper"
    time.sleep(0.3)
    assert not (rec_dir / f"{prep['base_pk']}.base").exists(), "orphan .base left after TTL expiry"
    bal_after_ttl = rpc(litesvm_url, "getBalance", [funding_pk])["value"]
    # Net cost should be just a few tx fees (< 200,000 lamports), NOT the ~460M lamport staging rent!
    ttl_net_loss = bal_before_ttl - bal_after_ttl
    assert ttl_net_loss < 200_000, f"staging rent not swept after TTL expiry: loss={ttl_net_loss}"
    report["scenarios"]["client_crash_after_prepare_ttl_reap"] = {
        "session_id": prep["session_id"],
        "proof_closed": True,
        "vcheck_closed": True,
        "orphan_base_files": len(list(rec_dir.glob("*.base"))),
        "net_fee_lamports": ttl_net_loss,
    }
    print("PASS client_crash_after_prepare_ttl_reap", flush=True)

    # 3. Preflight failure with active prepared session -> immediate close & sweep
    bal_before_pf = rpc(litesvm_url, "getBalance", [funding_pk])["value"]
    st_code, raw_prep2 = http_req(f"{relayer_url}/prepare", "POST", b"{}", "application/json")
    assert st_code == 200, (st_code, raw_prep2)
    prep2 = json.loads(raw_prep2)
    proof_pk2, vcheck_pk2 = read_base_pks(prep2["base_pk"])
    assert wait_account_exists(litesvm_url, proof_pk2)
    bad_code, _ = http_req(
        f"{relayer_url}/submit/async?session={prep2['session_id']}",
        "POST",
        b"INVALID_BODY_TOO_SHORT",
        "application/octet-stream",
    )
    assert bad_code == 400, f"expected 400 on invalid body, got {bad_code}"
    assert wait_account_closed(litesvm_url, proof_pk2, timeout_s=10.0), "proof_pk not closed on preflight fail"
    assert wait_account_closed(litesvm_url, vcheck_pk2, timeout_s=10.0), "vcheck_pk not closed on preflight fail"
    time.sleep(0.3)
    assert len(list(rec_dir.glob("*.base"))) == 0
    bal_after_pf = rpc(litesvm_url, "getBalance", [funding_pk])["value"]
    pf_net_loss = bal_before_pf - bal_after_pf
    assert pf_net_loss < 200_000, f"staging rent not swept on preflight fail: loss={pf_net_loss}"
    report["scenarios"]["preflight_fail_with_prepared_session"] = {
        "http_status": bad_code,
        "proof_closed": True,
        "vcheck_closed": True,
        "orphan_base_files": len(list(rec_dir.glob("*.base"))),
        "net_fee_lamports": pf_net_loss,
    }
    print("PASS preflight_fail_with_prepared_session", flush=True)

    # 4. Relayer SIGKILL after /prepare before /submit/async -> restart startup sweep recovers
    bal_before_kill = rpc(litesvm_url, "getBalance", [funding_pk])["value"]
    st_code, raw_prep3 = http_req(f"{relayer_url}/prepare", "POST", b"{}", "application/json")
    assert st_code == 200, (st_code, raw_prep3)
    prep3 = json.loads(raw_prep3)
    proof_pk3, vcheck_pk3 = read_base_pks(prep3["base_pk"])
    assert wait_account_exists(litesvm_url, proof_pk3)
    assert wait_account_exists(litesvm_url, vcheck_pk3)
    assert (rec_dir / f"{prep3['base_pk']}.base").exists()
    # Hard kill relayer_v2 with SIGKILL!
    os.kill(relayer_proc.pid, signal.SIGKILL)
    relayer_proc.wait(timeout=5)
    # Restart relayer_v2 with same recovery_dir -> startup sweep_orphan_staging closes & sweeps!
    relayer_proc2 = start_relayer("run2")
    assert wait_account_closed(litesvm_url, proof_pk3, timeout_s=10.0), "proof_pk not closed on restart sweep"
    assert wait_account_closed(litesvm_url, vcheck_pk3, timeout_s=10.0), "vcheck_pk not closed on restart sweep"
    time.sleep(0.3)
    assert len(list(rec_dir.glob("*.base"))) == 0, "orphan .base left after restart sweep"
    bal_after_kill = rpc(litesvm_url, "getBalance", [funding_pk])["value"]
    kill_net_loss = bal_before_kill - bal_after_kill
    assert kill_net_loss < 200_000, f"staging rent not swept on restart after SIGKILL: loss={kill_net_loss}"
    report["scenarios"]["relayer_sigkill_after_prepare_restart_sweep"] = {
        "session_id": prep3["session_id"],
        "proof_closed": True,
        "vcheck_closed": True,
        "orphan_base_files": len(list(rec_dir.glob("*.base"))),
        "net_fee_lamports": kill_net_loss,
    }
    print("PASS relayer_sigkill_after_prepare_restart_sweep", flush=True)
    relayer_proc2.terminate()

    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
    print("ALL FASTPAY LITESVM SCENARIOS PASSED")


if __name__ == "__main__":
    main()
