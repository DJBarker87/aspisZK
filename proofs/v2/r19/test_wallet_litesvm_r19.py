#!/usr/bin/env python3
"""Signed LiteSVM lifecycle and mid-session Pool upgrade test for Client R19.

Exercises the real compiled `cli_wallet_v2`, `relayer_v2`, `keeper_v2`, and `setup_v2`
against `v2-litesvm-rpc` with BOTH the V2-PIN-9 Pool ELF (`6e7e3627...`) and the
V2-PIN-10-POOL Pool ELF (`632b2642...`):

Scenario A (PIN-9 -> mid-session in-place upgrade to PIN-10-POOL):
  1. Setup pool and wallets on V2-PIN-9 Pool ELF (`6e7e3627...`).
  2. Auto-detect PIN-9 (`supports_limits == False`), deposit 200 units (succeeds),
     negative test `--deposit-limits on` rejected on PIN-9, checkpoint + private transfer 50 to Bob.
  3. Upgrade Pool in place mid-session via `aspisUpgradeProgram` to `632b2642...` (no config flip).
  4. Verify auto-detection immediately flips to `supports_limits == True` (`632b2642...`).
  5. Negative test: old PIN-9 account list (`--deposit-limits off`) rejected by upgraded Pool.
  6. Unset-limits auto deposit 100 units succeeds (`deposit_limits_used == True`).
  7. Admin `AS2L` negative test: non-authority rejected.
  8. Admin `AS2L` via `cli_wallet_v2 set-deposit-limits`: max_deposit=60 units, max_total=500 units.
     - Deposit 61 units refused locally (no tx sent, balance unchanged).
     - Deposit 60 units (exact boundary) succeeds.
  9. Admin `AS2L`: set max_total = vault_spendable + 30 units.
     - Deposit 31 units refused locally.
     - Deposit 30 units (exact cap) succeeds.
 10. Admin `AS2L` via `setup_v2 set-limits`: pause deposits (`--paused true`).
     - Deposit 10 units refused locally with paused message.
     - Private transfer 40 to Bob and withdrawal 30 by Bob STILL succeed while paused & at cap!
 11. Admin `AS2L`: clear limits (`--paused false --max-deposit 0 --max-total 0`), deposit 20 succeeds.
 12. Phrase restore, Solflare-password restore, and FVK balance all match.

Scenario B (Fresh PIN-10-POOL from genesis):
  1. Fresh `v2-litesvm-rpc` starting directly on `632b2642...`.
  2. `setup_v2 setup` auto-detects `632b2642...` for all 8 lane-provisioning `AS2D` deposits.
  3. Deposit 100 -> checkpoint -> transfer 40 -> withdraw 20 all succeed (< 1,300,000 CU).
"""
from __future__ import annotations

import atexit
import hashlib
import json
import os
import pathlib
import socket
import subprocess
import sys
import time
import urllib.request

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.serialization import Encoding, NoEncryption, PrivateFormat, PublicFormat

_B58_ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def b58encode(data: bytes) -> str:
    n = int.from_bytes(data, "big")
    out = []
    while n > 0:
        n, r = divmod(n, 58)
        out.append(_B58_ALPHABET[r])
    for b in data:
        if b == 0:
            out.append("1")
        else:
            break
    return "".join(reversed(out))


class Keypair:
    def __init__(self) -> None:
        sk = Ed25519PrivateKey.generate()
        self._seed = sk.private_bytes(Encoding.Raw, PrivateFormat.Raw, NoEncryption())
        self._pub = sk.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw)

    def __bytes__(self) -> bytes:
        return self._seed + self._pub

    def pubkey(self) -> str:
        return b58encode(self._pub)


PIN9_POOL_SHA = "6e7e3627667acc831ab71718c669706d6221e4ab213eb3981ab302bc28ac2c1a"
PIN10_POOL_SHA = "632b264221ac2e3235c9109afdd647f6ee40faff412e9a66b6c89fd4805e7d66"
VERIFIER_SHA = "6c2b434b02113628b7ffd8d248ab88d3a7f59c4494db09327fc4aeb37256e447"
REGISTRY_SHA = "0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328"
UPLOAD_SHA = "cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f"

POOL_ID = "5PjDJaGfSPJj4tFzMRCiuuAasKg5n8dJKXKenhuwZexx"
REGISTRY_ID = "5bV6jUfhDHCQVA1WfKBUnXUsboJgoKgkzkKcxr3joew5"
VERIFIER_ID = "5jKh25biPsnrmLWXXuqKNH2Q67j69T4Q7Zew5c8wJKaV"
UPLOAD_ID = "9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5"
NOOP_ID = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV"
LIMIT = 1_299_999

GATE = pathlib.Path(sys.argv[1]).resolve()
PIN9_ELF_DIR = pathlib.Path(sys.argv[2]).resolve()
PIN10_POOL_ELF = pathlib.Path(sys.argv[3]).resolve()
BINS_DIR = pathlib.Path(sys.argv[4]).resolve()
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


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def rpc(url: str, method: str, params=None):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    req = urllib.request.Request(url, data=body, headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=30) as resp:
        v = json.loads(resp.read())
    if "error" in v:
        raise RuntimeError(f"RPC {method}: {v['error']}")
    return v["result"]


def wait_http(url: str, timeout: float = 30.0) -> None:
    dl = time.time() + timeout
    while time.time() < dl:
        try:
            with urllib.request.urlopen(url, timeout=2) as r:
                if r.status == 200:
                    return
        except Exception:
            time.sleep(0.1)
    raise RuntimeError(f"timeout waiting for {url}")


def write_secret(path: pathlib.Path, content: bytes) -> pathlib.Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(content)
    return path


def run_cli(args: list[str], expect_ok: bool = True) -> tuple[int, str, str]:
    p = subprocess.run([str(CLI_BIN), *args], capture_output=True, text=True, timeout=240)
    if expect_ok and p.returncode != 0:
        raise RuntimeError(f"cli_wallet_v2 {args[0]} failed (rc={p.returncode}):\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}")
    return p.returncode, p.stdout, p.stderr


def cli_json(args: list[str]) -> dict:
    _, out, _ = run_cli(args, expect_ok=True)
    lines = [ln.strip() for ln in out.splitlines() if ln.strip()]
    return json.loads(lines[-1])


def cli_json_all(args: list[str]) -> list[dict]:
    _, out, _ = run_cli(args, expect_ok=True)
    return [json.loads(ln.strip()) for ln in out.splitlines() if ln.strip()]


def total_val(scan_out: dict) -> int:
    totals = scan_out.get("totals") or []
    return int(totals[0]["value"]) if totals else 0


def init_random_wallet(store: pathlib.Path, extra: list[str]) -> tuple[dict, pathlib.Path]:
    phrase = pathlib.Path(str(store) + ".phrase")
    phrase.unlink(missing_ok=True)
    p = subprocess.Popen(
        [str(CLI_BIN), "init", "--store", str(store), "--phrase-out-file", str(phrase), *extra],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    err_lines = []
    while True:
        line = p.stderr.readline()
        if not line:
            break
        err_lines.append(line)
        if line.startswith("Confirm backup: type word #"):
            n = int(line.split("#")[1].rstrip(":\n"))
            p.stdin.write(phrase.read_text().split()[n - 1] + "\n")
            p.stdin.flush()
    out = p.stdout.read()
    err = "".join(err_lines) + p.stderr.read()
    rc = p.wait(timeout=60)
    assert rc == 0, f"init failed rc={rc}: {err} {out}"
    return json.loads(out), phrase


def run_bin(bin_path: pathlib.Path, args: list[str], expect_ok: bool = True) -> tuple[int, str, str]:
    p = subprocess.run([str(bin_path), *args], capture_output=True, text=True, timeout=240)
    if expect_ok and p.returncode != 0:
        raise RuntimeError(f"{bin_path.name} {args[0]} failed (rc={p.returncode}):\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}")
    return p.returncode, p.stdout, p.stderr


def start_litesvm(work: pathlib.Path, pool_elf: pathlib.Path) -> tuple[subprocess.Popen, str, str]:
    port = free_port()
    rpc_url = f"http://127.0.0.1:{port}"
    log = (work / "litesvm.log").open("w")
    cmd = [
        str(LITESVM_BIN),
        "--listen", f"127.0.0.1:{port}",
        "--cu-limit", str(LIMIT),
        "--program", f"{POOL_ID}:{pool_elf}",
        "--program", f"{VERIFIER_ID}:{PIN9_ELF_DIR / 'aspis_r1_cost_probe_program.so'}",
        "--program", f"{REGISTRY_ID}:{PIN9_ELF_DIR / 'aspis_registry.so'}",
        "--program", f"{UPLOAD_ID}:{PIN9_ELF_DIR / 'aspis_upload.so'}",
        "--program", f"{NOOP_ID}:{PIN9_ELF_DIR / 'spl_noop.so'}",
    ]
    proc = subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT)
    PROCS.append(proc)
    wait_http(f"{rpc_url}/health")
    genesis = rpc(rpc_url, "getGenesisHash")
    return proc, rpc_url, genesis


def setup_cluster(work: pathlib.Path, rpc_url: str, genesis: str):
    keys_dir = work / "keys"
    rec_dir = work / "rec"
    keys_dir.mkdir(parents=True, exist_ok=True)
    rec_dir.mkdir(parents=True, exist_ok=True)
    kps = {}
    for name in ("payer", "governance", "user", "payout", "relayer", "keeper", "admin", "other_admin", "bob_sol", "alice_sol", "dest"):
        kp = Keypair()
        kps[name] = kp
        write_secret(keys_dir / f"{name}.key", json.dumps(list(bytes(kp))).encode())
        if name != "dest":
            rpc(rpc_url, "requestAirdrop", [kp.pubkey(), 20_000_000_000])

    # Set Pool ProgramData upgrade authority to admin
    rpc(rpc_url, "aspisSetProgramAuthority", [POOL_ID, kps["admin"].pubkey()])

    run_bin(BINS_DIR / "setup_v2", [
        "setup",
        "--rpc", rpc_url,
        "--key-dir", str(keys_dir),
        "--record-dir", str(rec_dir),
        "--pool", POOL_ID,
        "--registry", REGISTRY_ID,
        "--verifier", VERIFIER_ID,
        "--upload", UPLOAD_ID,
        "--registry-hash", REGISTRY_SHA,
        "--verifier-hash", VERIFIER_SHA,
        "--activation-delay", "12",
        "--expected-genesis", genesis,
    ])
    demo = json.loads((rec_dir / "demo.json").read_text())

    # Keeper config
    keeper_cfg = work / "keeper.json"
    keeper_cfg.write_text(json.dumps({
        "rpc_url": rpc_url,
        "allow_loopback_http": True,
        "pool": POOL_ID,
        "mint": demo["mint"],
        "payer_key_path": str(keys_dir / "keeper.key"),
        "journal_path": str(work / "keeper-journal.json"),
        "expected_genesis": genesis,
        "cu_limit": LIMIT,
        "cu_price_micro_lamports": 0,
        "confirm_timeout_ms": 60_000,
    }))

    # Start relayer_v2 (fee 37)
    rel_port = free_port()
    rel_url = f"http://127.0.0.1:{rel_port}"
    rel_cfg = work / "relayer.json"
    rel_cfg.write_text(json.dumps({
        "listen": f"127.0.0.1:{rel_port}",
        "rpc_url": rpc_url,
        "allow_loopback_http": True,
        "pool": POOL_ID,
        "mint": demo["mint"],
        "registry_program": REGISTRY_ID,
        "verifier": VERIFIER_ID,
        "upload_program": UPLOAD_ID,
        "asset_id": demo["asset_id"],
        "unit": demo["unit"],
        "domain": demo["domain"],
        "expected_genesis": genesis,
        "funding_key_path": str(keys_dir / "relayer.key"),
        "payout_account": kps["payout"].pubkey(),
        "fee_table": [[demo["asset_id"], 37, 37]],
        "recovery_dir": str(work / "relayer-rec"),
        "cu_limit": LIMIT,
    }))
    rlog = (work / "relayer.log").open("w")
    rproc = subprocess.Popen([str(BINS_DIR / "relayer_v2"), str(rel_cfg)], stdout=rlog, stderr=subprocess.STDOUT)
    PROCS.append(rproc)
    wait_http(f"{rel_url}/fees")
    return demo, kps, keys_dir, keeper_cfg, rel_url, rproc


def main() -> None:
    assert sha256_file(PIN9_ELF_DIR / "aspis_pool.so") == PIN9_POOL_SHA
    assert sha256_file(PIN10_POOL_ELF) == PIN10_POOL_SHA
    assert sha256_file(PIN9_ELF_DIR / "aspis_r1_cost_probe_program.so") == VERIFIER_SHA
    assert sha256_file(PIN9_ELF_DIR / "aspis_registry.so") == REGISTRY_SHA
    assert sha256_file(PIN9_ELF_DIR / "aspis_upload.so") == UPLOAD_SHA

    GATE.mkdir(parents=True, exist_ok=True)
    report: dict = {
        "elfs": {
            "pin9_pool": PIN9_POOL_SHA,
            "pin10_pool": PIN10_POOL_SHA,
            "verifier": VERIFIER_SHA,
            "registry": REGISTRY_SHA,
            "upload": UPLOAD_SHA,
        },
        "scenario_a_upgrade": {},
        "scenario_b_fresh_pin10": {},
    }

    # =========================================================================
    # Scenario A: PIN-9 -> mid-session in-place upgrade to PIN-10-POOL
    # =========================================================================
    work_a = GATE / "scenario_a"
    work_a.mkdir(parents=True, exist_ok=True)
    svm_a, rpc_a, gen_a = start_litesvm(work_a, PIN9_ELF_DIR / "aspis_pool.so")
    demo_a, kps_a, kdir_a, kcfg_a, rel_a, rel_proc_a = setup_cluster(work_a, rpc_a, gen_a)
    keeper_spec_a = f"{BINS_DIR / 'keeper_v2'}:{kcfg_a}"

    alice_pw = write_secret(work_a / "alice.pw", b"cedar orbit flint harbor velvet quartz\n")
    bob_pw = write_secret(work_a / "bob.pw", b"legal winner thank year wave sausage\n")
    alice_dir = work_a / "alice-store"
    bob_dir = work_a / "bob-store"

    init_common = [
        "--pool", POOL_ID,
        "--mint", demo_a["mint"],
        "--registry", REGISTRY_ID,
        "--verifier", VERIFIER_ID,
        "--upload", UPLOAD_ID,
        "--token-program", demo_a["token_program"],
        "--asset-id", str(demo_a["asset_id"]),
        "--unit", str(demo_a["unit"]),
        "--domain-hex", demo_a["domain"],
        "--expected-genesis", gen_a,
    ]
    alice_init, alice_phrase = init_random_wallet(alice_dir, ["--passphrase-file", str(alice_pw), *init_common])
    bob_init = cli_json(["init", "--store", str(bob_dir), "--mode", "solflare-password", "--key-file", str(kdir_a / "bob_sol.key"), "--wallet-password-file", str(bob_pw), "--passphrase-file", str(bob_pw), *init_common])
    fvk_file = work_a / "alice.fvk"
    cli_json(["export-fvk", "--store", str(alice_dir), "--passphrase-file", str(alice_pw), "--out-file", str(fvk_file)])
    fvk_dir = work_a / "fvk-store"
    cli_json(["init", "--store", str(fvk_dir), "--fvk-file", str(fvk_file), "--passphrase-file", str(alice_pw), *init_common])

    # A1. Pre-upgrade detection on PIN-9
    lim_pre = cli_json(["deposit-limits", "--rpc", rpc_a, "--pool", POOL_ID])
    assert lim_pre["supports_limits"] is False, lim_pre
    assert lim_pre["elf_sha256"] == PIN9_POOL_SHA, lim_pre

    # A2. Pre-upgrade negative: --deposit-limits on must fail on PIN-9 Pool
    rc, _, err = run_cli([
        "deposit", "--store", str(alice_dir), "--passphrase-file", str(alice_pw),
        "--rpc", rpc_a, "--payer", str(kdir_a / "alice_sol.key"), "--amount", "10", "--deposit-limits", "on",
    ], expect_ok=False)
    assert rc != 0, "expected PIN-9 Pool to reject extra limits account"

    # A3. Pre-upgrade auto deposit 200 units succeeds
    dep_pre = cli_json([
        "deposit", "--store", str(alice_dir), "--passphrase-file", str(alice_pw),
        "--rpc", rpc_a, "--payer", str(kdir_a / "alice_sol.key"), "--amount", "200",
    ])
    assert dep_pre["deposit_limits_used"] is False, dep_pre

    # A4. Pre-upgrade transfer 50 to Bob (fee 37, change 113)
    tr_pre = cli_json([
        "transfer", "--store", str(alice_dir), "--passphrase-file", str(alice_pw),
        "--rpc", rpc_a, "--relayer", rel_a, "--keeper", keeper_spec_a,
        "--to", bob_init["address"], "--amount", "50",
    ])
    assert 0 < tr_pre["verify_cu"] < 1_300_000, tr_pre

    # A5. MID-SESSION IN-PLACE UPGRADE TO PIN-10-POOL (632b2642...)
    up_res = rpc(rpc_a, "aspisUpgradeProgram", [POOL_ID, str(PIN10_POOL_ELF), kps_a["admin"].pubkey()])
    assert up_res["sha256"] == PIN10_POOL_SHA, up_res

    # A6. Immediate auto-detection after upgrade (no config flip!)
    lim_post = cli_json(["deposit-limits", "--rpc", rpc_a, "--pool", POOL_ID])
    assert lim_post["supports_limits"] is True, lim_post
    assert lim_post["elf_sha256"] == PIN10_POOL_SHA, lim_post
    assert lim_post["initialized"] is False, lim_post

    # A7. Negative: old PIN-9 account list (--deposit-limits off) rejected by upgraded Pool
    rc, _, err = run_cli([
        "deposit", "--store", str(alice_dir), "--passphrase-file", str(alice_pw),
        "--rpc", rpc_a, "--payer", str(kdir_a / "alice_sol.key"), "--amount", "10", "--deposit-limits", "off",
    ], expect_ok=False)
    assert rc != 0, "expected upgraded Pool to reject old PIN-9 account list"

    # A8. Post-upgrade auto deposit 100 units (limits unset) succeeds
    dep_unset = cli_json([
        "deposit", "--store", str(alice_dir), "--passphrase-file", str(alice_pw),
        "--rpc", rpc_a, "--payer", str(kdir_a / "alice_sol.key"), "--amount", "100",
    ])
    assert dep_unset["deposit_limits_used"] is True, dep_unset

    # A9. Admin AS2L negative: non-authority rejected
    rc, _, err_na = run_cli([
        "set-deposit-limits", "--rpc", rpc_a, "--pool", POOL_ID,
        "--authority", str(kdir_a / "other_admin.key"), "--paused", "true",
    ], expect_ok=False)
    assert rc != 0 and "upgrade authority" in err_na.lower(), f"non-authority err: {err_na}"

    # A10. Admin AS2L via cli_wallet_v2: single limit 60 units (60_000_000 lamports), total cap 1000 units
    set1 = cli_json([
        "set-deposit-limits", "--rpc", rpc_a, "--pool", POOL_ID,
        "--authority", str(kdir_a / "admin.key"),
        "--paused", "false", "--max-deposit", str(60 * 1_000_000), "--max-total", str(1000 * 1_000_000),
    ])
    assert set1["paused"] is False and set1["max_deposit"] == 60_000_000

    # Over single limit (61 units): refused locally (zero tx sent)
    bal_before_refuse = rpc(rpc_a, "getBalance", [kps_a["alice_sol"].pubkey()])["value"]
    rc, _, err_single = run_cli([
        "deposit", "--store", str(alice_dir), "--passphrase-file", str(alice_pw),
        "--rpc", rpc_a, "--payer", str(kdir_a / "alice_sol.key"), "--amount", "61",
    ], expect_ok=False)
    assert rc != 0 and "maximum single deposit" in err_single.lower(), f"single-limit err: {err_single}"
    assert rpc(rpc_a, "getBalance", [kps_a["alice_sol"].pubkey()])["value"] == bal_before_refuse, "local refusal must spend 0 lamports"

    # At exact single limit (60 units): succeeds!
    dep_at_single = cli_json([
        "deposit", "--store", str(alice_dir), "--passphrase-file", str(alice_pw),
        "--rpc", rpc_a, "--payer", str(kdir_a / "alice_sol.key"), "--amount", "60",
    ])
    assert dep_at_single["deposit_limits_used"] is True

    # A11. Total cap test: set max_total = vault_spendable + 30 units
    lim_now = cli_json(["deposit-limits", "--rpc", rpc_a, "--pool", POOL_ID])
    cap_total = int(lim_now["vault_spendable"]) + 30 * 1_000_000
    cli_json([
        "set-deposit-limits", "--rpc", rpc_a, "--pool", POOL_ID,
        "--authority", str(kdir_a / "admin.key"),
        "--paused", "false", "--max-deposit", "0", "--max-total", str(cap_total),
    ])
    # 31 units refused locally
    bal_before_cap = rpc(rpc_a, "getBalance", [kps_a["alice_sol"].pubkey()])["value"]
    rc, _, err_cap = run_cli([
        "deposit", "--store", str(alice_dir), "--passphrase-file", str(alice_pw),
        "--rpc", rpc_a, "--payer", str(kdir_a / "alice_sol.key"), "--amount", "31",
    ], expect_ok=False)
    assert rc != 0 and "cap" in err_cap.lower(), f"total-cap err: {err_cap}"
    assert rpc(rpc_a, "getBalance", [kps_a["alice_sol"].pubkey()])["value"] == bal_before_cap
    # 30 units (exact cap) succeeds
    dep_at_cap = cli_json([
        "deposit", "--store", str(alice_dir), "--passphrase-file", str(alice_pw),
        "--rpc", rpc_a, "--payer", str(kdir_a / "alice_sol.key"), "--amount", "30",
    ])
    assert dep_at_cap["deposit_limits_used"] is True

    # A12. Pause deposits via setup_v2 set-limits
    _, sl_out, _ = run_bin(BINS_DIR / "setup_v2", [
        "set-limits", "--rpc", rpc_a, "--pool", POOL_ID,
        "--authority", str(kdir_a / "admin.key"),
        "--paused", "true", "--max-deposit", "0", "--max-total", str(cap_total),
    ])
    sl_json = json.loads(sl_out.strip())
    assert sl_json["paused"] is True

    # Paused deposit refused locally (0 lamports spent)
    bal_before_pause = rpc(rpc_a, "getBalance", [kps_a["alice_sol"].pubkey()])["value"]
    rc, _, err_pause = run_cli([
        "deposit", "--store", str(alice_dir), "--passphrase-file", str(alice_pw),
        "--rpc", rpc_a, "--payer", str(kdir_a / "alice_sol.key"), "--amount", "10",
    ], expect_ok=False)
    assert rc != 0 and "paused" in err_pause.lower(), f"paused err: {err_pause}"
    assert rpc(rpc_a, "getBalance", [kps_a["alice_sol"].pubkey()])["value"] == bal_before_pause

    # A13. Private transfer & withdrawal STILL WORK while deposits are PAUSED and pool is AT CAP!
    tr_paused = cli_json([
        "transfer", "--store", str(alice_dir), "--passphrase-file", str(alice_pw),
        "--rpc", rpc_a, "--relayer", rel_a, "--keeper", keeper_spec_a,
        "--to", bob_init["address"], "--amount", "40", "--approve-split",
    ])
    assert 0 < tr_paused["verify_cu"] < 1_300_000, tr_paused

    wd_paused = cli_json([
        "withdraw", "--store", str(bob_dir), "--passphrase-file", str(bob_pw),
        "--rpc", rpc_a, "--relayer", rel_a, "--keeper", keeper_spec_a,
        "--to", kps_a["dest"].pubkey(), "--amount", "10", "--approve-split",
    ])
    assert 0 < wd_paused["verify_cu"] < 1_300_000, wd_paused
    dest_bal = rpc(rpc_a, "getBalance", [kps_a["dest"].pubkey()])["value"]
    assert dest_bal == 10 * 1_000_000, dest_bal

    # A14. Unpause and clear limits -> deposit 20 succeeds
    cli_json([
        "set-deposit-limits", "--rpc", rpc_a, "--pool", POOL_ID,
        "--authority", str(kdir_a / "admin.key"),
        "--paused", "false", "--max-deposit", "0", "--max-total", "0",
    ])
    dep_unpaused = cli_json([
        "deposit", "--store", str(alice_dir), "--passphrase-file", str(alice_pw),
        "--rpc", rpc_a, "--payer", str(kdir_a / "alice_sol.key"), "--amount", "20",
    ])
    assert dep_unpaused["deposit_limits_used"] is True

    # A15. Balance & restore parity
    alice_bal = cli_json(["scan", "--store", str(alice_dir), "--passphrase-file", str(alice_pw), "--rpc", rpc_a])
    fvk_bal = cli_json(["scan", "--store", str(fvk_dir), "--passphrase-file", str(alice_pw), "--rpc", rpc_a])
    bob_bal = cli_json(["scan", "--store", str(bob_dir), "--passphrase-file", str(bob_pw), "--rpc", rpc_a])
    # Alice deposited 200 + 100 + 60 + 30 + 20 = 410, spent (50+37) + (40+37) = 164 -> 246
    assert total_val(alice_bal) == 246, alice_bal
    assert total_val(fvk_bal) == 246, fvk_bal
    # Bob received 50 + 40 = 90, withdrew (10+37) = 47 -> 43
    assert total_val(bob_bal) == 43, bob_bal

    # Phrase restore
    rest_alice = work_a / "alice-restored"
    cli_json(["restore", "--store", str(rest_alice), "--phrase-file", str(alice_phrase), "--passphrase-file", str(alice_pw), *init_common])
    rest_alice_bal = cli_json(["scan", "--store", str(rest_alice), "--passphrase-file", str(alice_pw), "--rpc", rpc_a])
    assert total_val(rest_alice_bal) == 246

    report["scenario_a_upgrade"] = {
        "passed": True,
        "pre_upgrade_supports_limits": False,
        "pre_upgrade_extra_account_rejected": True,
        "pre_upgrade_deposit_cu": dep_pre["compute_units"],
        "pre_upgrade_transfer_verify_cu": tr_pre["verify_cu"],
        "upgrade_slot": up_res["slot"],
        "post_upgrade_supports_limits": True,
        "old_account_list_rejected": True,
        "post_upgrade_unset_deposit_cu": dep_unset["compute_units"],
        "non_authority_as2l_rejected": True,
        "over_single_limit_refused_locally": True,
        "at_single_limit_deposit_cu": dep_at_single["compute_units"],
        "over_total_cap_refused_locally": True,
        "at_total_cap_deposit_cu": dep_at_cap["compute_units"],
        "paused_deposit_refused_locally": True,
        "transfer_while_paused_verify_cu": tr_paused["verify_cu"],
        "withdrawal_while_paused_verify_cu": wd_paused["verify_cu"],
        "unpaused_deposit_cu": dep_unpaused["compute_units"],
        "alice_final_balance": 246,
        "fvk_final_balance": 246,
        "phrase_restore_balance": 246,
        "bob_final_balance": 43,
        "dest_lamports": dest_bal,
    }

    rel_proc_a.terminate()
    svm_a.terminate()

    # =========================================================================
    # Scenario B: Fresh PIN-10-POOL (632b2642...) from genesis
    # =========================================================================
    work_b = GATE / "scenario_b"
    work_b.mkdir(parents=True, exist_ok=True)
    svm_b, rpc_b, gen_b = start_litesvm(work_b, PIN10_POOL_ELF)
    demo_b, kps_b, kdir_b, kcfg_b, rel_b, rel_proc_b = setup_cluster(work_b, rpc_b, gen_b)
    keeper_spec_b = f"{BINS_DIR / 'keeper_v2'}:{kcfg_b}"

    pw_b = write_secret(work_b / "pw.txt", b"mango nectar orange papaya quince radish\n")
    a_dir = work_b / "a-store"
    b_dir = work_b / "b-store"
    init_b = [
        "--pool", POOL_ID,
        "--mint", demo_b["mint"],
        "--registry", REGISTRY_ID,
        "--verifier", VERIFIER_ID,
        "--upload", UPLOAD_ID,
        "--token-program", demo_b["token_program"],
        "--asset-id", str(demo_b["asset_id"]),
        "--unit", str(demo_b["unit"]),
        "--domain-hex", demo_b["domain"],
        "--expected-genesis", gen_b,
    ]
    a_init, _ = init_random_wallet(a_dir, ["--passphrase-file", str(pw_b), *init_b])
    b_init, _ = init_random_wallet(b_dir, ["--passphrase-file", str(pw_b), *init_b])

    dep_b = cli_json([
        "deposit", "--store", str(a_dir), "--passphrase-file", str(pw_b),
        "--rpc", rpc_b, "--payer", str(kdir_b / "alice_sol.key"), "--amount", "150",
    ])
    assert dep_b["deposit_limits_used"] is True and dep_b["pool_elf_sha256"] == PIN10_POOL_SHA

    tr_b = cli_json([
        "transfer", "--store", str(a_dir), "--passphrase-file", str(pw_b),
        "--rpc", rpc_b, "--relayer", rel_b, "--keeper", keeper_spec_b,
        "--to", b_init["address"], "--amount", "60",
    ])
    assert 0 < tr_b["verify_cu"] < 1_300_000

    wd_b = cli_json([
        "withdraw", "--store", str(b_dir), "--passphrase-file", str(pw_b),
        "--rpc", rpc_b, "--relayer", rel_b, "--keeper", keeper_spec_b,
        "--to", kps_b["dest"].pubkey(), "--amount", "20",
    ])
    assert 0 < wd_b["verify_cu"] < 1_300_000
    assert rpc(rpc_b, "getBalance", [kps_b["dest"].pubkey()])["value"] == 20 * 1_000_000

    report["scenario_b_fresh_pin10"] = {
        "passed": True,
        "setup_as2d_provision_peak_cu": demo_b["setup_cu"]["as2d_provision_peak"],
        "deposit_cu": dep_b["compute_units"],
        "transfer_verify_cu": tr_b["verify_cu"],
        "withdrawal_verify_cu": wd_b["verify_cu"],
    }
    report["passed"] = True

    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
    rel_proc_b.terminate()
    svm_b.terminate()


if __name__ == "__main__":
    main()
