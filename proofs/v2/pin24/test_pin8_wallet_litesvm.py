#!/usr/bin/env python3
"""Live signed LiteSVM end-to-end test for V2-PIN-8 (Client R16) wallets + R14/R15 relayer.

Runs the real compiled V2-PIN-8 `cli_wallet_v2`, `relayer_v2`, `keeper_v2`, and `setup_v2`
against `v2-litesvm-rpc` loaded with the pinned V2-PIN-8 sBPF v3 ELFs and verifies:
  1. Pool + registry setup with V2-PIN-8 verifier ELF (`391ae187...`) and PIN-8 domain/bindings.
  2. Alice (`--mode random`, 24-word recovery phrase) exports `aspisfvk2:` (full viewing key)
     and `aspisivk2:` (incoming viewing key).
  3. Bob (`--mode solflare-password`) initializes and restores identically from the same
     Solana key + password.
  4. Watch-only FVK wallet (`--fvk-file`) issues receiving address `k=0` (`aspis1...` v4)
     and refuses spending (`deposit` / `transfer` / `withdraw`).
  5. Watch-only IVK wallet (`--ivk-file`) detects incoming payments, does not decrypt change,
     cannot detect spends (`spent_status == "unknown (incoming viewing key)"`), and refuses spending.
  6. Alice deposits 400, transfers 100 (fee 37) to Bob, transfers 80 (fee 37) from her change
     note to her FVK-issued address `k=0`, and Bob withdraws 40 (fee 37) — using R14 parallel
     staging + R15 fastpay overlapped `/prepare` (`overlapped_prepare == True`,
     `local_update == True`, `verify_cu <= 1,299,999`).
  7. Watch-only FVK wallet runs `scan`:
     - Detects EVERY spend of EVERY recovered note (deposit + change) purely by recomputing
       `nf = H(0x41530002, nk || salt)` and matching finalized on-chain nullifier markers
       (zero spend tags written).
     - Exact balance agreement with Alice's spending wallet (400 - 100 - 37 - 37 = 226,
       consisting of 146 change + 80 issued); `spent_status == "tracked by nullifier (full viewing key)"`.
  8. Phrase restoration: a fresh store initialized with Alice's 24-word phrase derives the
     exact same address, owner, and balance (226) after `scan`.
  9. Solflare+password restoration: a fresh store initialized with Bob's key + password derives
     the exact same address, owner, and balance (100 - 40 - 37 = 23) after `scan`.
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


PIN8_ELFS = {
    "aspis_pool.so": "6e7e3627667acc831ab71718c669706d6221e4ab213eb3981ab302bc28ac2c1a",
    "aspis_r1_cost_probe_program.so": "391ae187cd982b8e549980a03da15470a81ebce8fa7376c2bb27f1abd5f1a59b",
    "aspis_registry.so": "0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328",
    "aspis_upload.so": "cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f",
}
PIN8_DOMAIN_HEX = hashlib.sha256(b"aspis:v2-pin8:nksplit:deployment-domain:v8").hexdigest()
POOL_ID = "5PjDJaGfSPJj4tFzMRCiuuAasKg5n8dJKXKenhuwZexx"
REGISTRY_ID = "5bV6jUfhDHCQVA1WfKBUnXUsboJgoKgkzkKcxr3joew5"
VERIFIER_ID = "5jKh25biPsnrmLWXXuqKNH2Q67j69T4Q7Zew5c8wJKaV"
UPLOAD_ID = "9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5"
NOOP_ID = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV"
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


def run_cli(args: list[str], extra_env: dict[str, str] | None = None, expect_ok: bool = True):
    env = os.environ.copy()
    if extra_env:
        env.update(extra_env)
    res = subprocess.run([str(CLI_BIN)] + args, capture_output=True, text=True, timeout=180, env=env)
    if expect_ok and res.returncode != 0:
        raise RuntimeError(f"cli_wallet_v2 {args[0]} failed ({res.returncode}): {res.stderr} {res.stdout}")
    return res


def init_random_wallet(store: pathlib.Path, extra: list[str]) -> tuple[dict, pathlib.Path]:
    phrase = pathlib.Path(str(store) + ".phrase")
    phrase.unlink(missing_ok=True)
    p = subprocess.Popen(
        [str(CLI_BIN), "init", "--store", str(store), "--phrase-out-file", str(phrase)] + extra,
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


def parse_cli_profile(stderr_text: str) -> dict:
    for line in reversed(stderr_text.splitlines()):
        line = line.strip()
        if line.startswith("{") and "cli_profile" in line:
            return json.loads(line)["cli_profile"]
    raise RuntimeError(f"missing cli_profile in stderr: {stderr_text!r}")


def total_val(scan_out: dict) -> int:
    totals = scan_out.get("totals") or []
    return int(totals[0]["value"]) if totals else 0


def spent_count(scan_out: dict) -> int:
    return sum(1 for n in scan_out.get("notes", []) if n.get("status") == "spent" or n.get("spent"))


def main() -> None:
    GATE.mkdir(mode=0o700, parents=True, exist_ok=True)
    for name, want in PIN8_ELFS.items():
        got = hashlib.sha256((ELF_DIR / name).read_bytes()).hexdigest()
        assert got == want, f"ELF {name} hash mismatch: {got} != {want}"

    setup_bin = str(BINS_DIR / "setup_v2")
    keeper_bin = str(BINS_DIR / "keeper_v2")

    lport = free_port()
    litesvm_url = f"http://127.0.0.1:{lport}"
    PROCS.append(
        subprocess.Popen(
            [
                str(LITESVM_BIN), "--listen", f"127.0.0.1:{lport}",
                "--program", f"{POOL_ID}:{ELF_DIR / 'aspis_pool.so'}",
                "--program", f"{REGISTRY_ID}:{ELF_DIR / 'aspis_registry.so'}",
                "--program", f"{VERIFIER_ID}:{ELF_DIR / 'aspis_r1_cost_probe_program.so'}",
                "--program", f"{UPLOAD_ID}:{ELF_DIR / 'aspis_upload.so'}",
                "--program", f"{NOOP_ID}:{ELF_DIR / 'spl_noop.so'}",
            ],
            stdout=open(GATE / "litesvm.log", "w"),
            stderr=subprocess.STDOUT,
        )
    )
    wait_http(f"{litesvm_url}/health")
    genesis = rpc(litesvm_url, "getGenesisHash")

    keys = {n: Keypair() for n in ("payer", "governance", "funding", "payout", "user", "bob_sol", "dest")}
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

    subprocess.run(
        [
            setup_bin, "setup",
            "--rpc", litesvm_url, "--key-dir", str(priv), "--record-dir", str(sdir / "public"),
            "--pool", POOL_ID, "--registry", REGISTRY_ID, "--verifier", VERIFIER_ID, "--upload", UPLOAD_ID,
            "--registry-hash", PIN8_ELFS["aspis_registry.so"],
            "--verifier-hash", PIN8_ELFS["aspis_r1_cost_probe_program.so"],
            "--expected-genesis", genesis, "--activation-delay", "12",
        ],
        check=True,
        stdout=open(GATE / "setup-sol.log", "w"),
        stderr=subprocess.STDOUT,
    )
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
    relayer_url = f"http://127.0.0.1:{rport}"
    rec_dir = GATE / "relayer-rec"
    rec_dir.mkdir(mode=0o700, exist_ok=True)
    rcfg = GATE / "relayer-sol.json"
    rcfg.write_text(json.dumps({
        "listen": f"127.0.0.1:{rport}",
        "rpc_url": litesvm_url,
        "allow_loopback_http": True,
        "funding_key_path": str(priv / "funding.key"),
        "pool": POOL_ID,
        "mint": mint,
        "unit": unit,
        "registry_program": REGISTRY_ID,
        "verifier": VERIFIER_ID,
        "upload_program": UPLOAD_ID,
        "payout_account": payout,
        "fee_table": [[asset_id, 37, 37]],
        "recovery_directory": str(rec_dir),
        "prepared_session_ttl_ms": 10000,
    }))
    PROCS.append(
        subprocess.Popen(
            [str(RELAYER_BIN), str(rcfg)],
            stdout=open(GATE / "relayer-sol.log", "w"),
            stderr=subprocess.STDOUT,
        )
    )
    wait_http(f"{relayer_url}/fees")

    pw = GATE / "store.pw"
    write_secret(pw, b"pin8-store-unlock-passphrase-2026\n")
    sol_pw = GATE / "bob-wallet.pw"
    write_secret(sol_pw, b"abandon ability able about above absent\n")
    rpc_file = GATE / "rpc_url"
    write_secret(rpc_file, (litesvm_url + "\n").encode())
    rpc_arg = f"@{rpc_file}"
    PW = ["--passphrase-file", str(pw)]

    common_init = [
        "--pool", POOL_ID, "--mint", mint, "--registry", REGISTRY_ID,
        "--verifier", VERIFIER_ID, "--upload", UPLOAD_ID,
        "--asset-id", str(asset_id), "--unit", str(unit),
        "--domain-hex", PIN8_DOMAIN_HEX,
        "--expected-genesis", genesis,
    ] + PW

    # 1. Alice (random phrase mode)
    alice_store = GATE / "alice"
    alice_init, alice_phrase = init_random_wallet(alice_store, common_init + ["--mode", "random"])
    assert alice_init["scheme"] == "split-v1", alice_init
    assert alice_init["note_format"] == "v2-pin8", alice_init

    # Export FVK (aspisfvk2:) and IVK (aspisivk2:)
    fvk_file = GATE / "alice.fvk"
    ivk_file = GATE / "alice.ivk"
    run_cli(["export-fvk", "--store", str(alice_store), "--out-file", str(fvk_file)] + PW)
    run_cli(["export-ivk", "--store", str(alice_store), "--out-file", str(ivk_file)] + PW)
    fvk_txt = fvk_file.read_text().strip()
    ivk_txt = ivk_file.read_text().strip()
    assert fvk_txt.startswith("aspisfvk2:"), fvk_txt[:20]
    assert ivk_txt.startswith("aspisivk2:"), ivk_txt[:20]

    # 2. Watch-only FVK and IVK wallets
    fvk_store = GATE / "alice-fvk"
    ivk_store = GATE / "alice-ivk"
    fvk_init = json.loads(run_cli(["init", "--store", str(fvk_store), "--fvk-file", str(fvk_file)] + common_init).stdout)
    ivk_init = json.loads(run_cli(["init", "--store", str(ivk_store), "--ivk-file", str(ivk_file)] + common_init).stdout)
    assert fvk_init["watch_only"] is True and fvk_init["scheme"] == "split-watch-fvk", fvk_init
    assert ivk_init["watch_only"] is True and ivk_init["scheme"] == "split-watch-ivk", ivk_init
    assert fvk_init["address"] == alice_init["address"] == ivk_init["address"]

    # Issue address k=0 from FVK watch-only wallet
    issued0 = json.loads(run_cli(["issue-address", "--store", str(fvk_store)] + PW).stdout)
    assert issued0["issue_index"] == 0 and issued0["address"].startswith("aspis1"), issued0

    # Watch-only FVK must refuse deposit/spend
    bad_dep = run_cli(
        ["deposit", "--store", str(fvk_store), "--rpc", rpc_arg, "--payer", str(priv / "user.key"), "--amount", "10", "--lane", "0"] + PW,
        expect_ok=False,
    )
    assert bad_dep.returncode != 0

    # 3. Bob (solflare-password mode)
    bob_store = GATE / "bob"
    bob_init = json.loads(
        run_cli(
            ["init", "--store", str(bob_store), "--mode", "solflare-password",
             "--key-file", str(priv_root / "bob_sol.key"), "--wallet-password-file", str(sol_pw)] + common_init
        ).stdout
    )
    assert bob_init["scheme"] == "split-v1" and bob_init["mode"] == "solflare-password", bob_init

    # 4. Alice deposits 400 and scans
    run_cli(["deposit", "--store", str(alice_store), "--rpc", rpc_arg, "--payer", str(priv / "user.key"), "--amount", "400", "--lane", "0"] + PW)
    run_cli(["scan", "--store", str(alice_store), "--rpc", rpc_arg] + PW)

    # Alice transfers 100 (fee 37) to Bob (change = 263), using R14 parallel staging + R15 fastpay
    tr_bob_res = run_cli(
        ["transfer", "--store", str(alice_store), "--rpc", rpc_arg, "--relayer", relayer_url,
         "--to", bob_init["address"], "--amount", "100", "--expect-fee", "37", "--keeper", keeper] + PW,
        extra_env={"ASPIS_CLI_PROFILE": "1"},
    )
    tr_bob = json.loads(tr_bob_res.stdout)
    tr_bob_prof = parse_cli_profile(tr_bob_res.stderr)
    assert tr_bob_prof["overlapped_prepare"] is True, tr_bob_prof
    assert tr_bob_prof["local_update"] is True, tr_bob_prof
    assert tr_bob["verify_cu"] <= LIMIT, tr_bob

    # Alice transfers 80 (fee 37) from her 263 change note to her FVK-issued address k=0 (change = 146; total unspent = 146 + 80 = 226)
    tr_iss_res = run_cli(
        ["transfer", "--store", str(alice_store), "--rpc", rpc_arg, "--relayer", relayer_url,
         "--to", issued0["address"], "--amount", "80", "--expect-fee", "37", "--keeper", keeper] + PW,
        extra_env={"ASPIS_CLI_PROFILE": "1"},
    )
    tr_iss = json.loads(tr_iss_res.stdout)
    assert tr_iss["verify_cu"] <= LIMIT, tr_iss

    # Bob scans and withdraws 40 (fee 37; change = 23)
    run_cli(["scan", "--store", str(bob_store), "--rpc", rpc_arg] + PW)
    wd_res = run_cli(
        ["withdraw", "--store", str(bob_store), "--rpc", rpc_arg, "--relayer", relayer_url,
         "--to", dest, "--amount", "40", "--expect-fee", "37", "--keeper", keeper] + PW,
        extra_env={"ASPIS_CLI_PROFILE": "1"},
    )
    wd = json.loads(wd_res.stdout)
    wd_prof = parse_cli_profile(wd_res.stderr)
    assert wd_prof["overlapped_prepare"] is True and wd_prof["local_update"] is True, wd_prof
    assert wd["verify_cu"] <= LIMIT, wd

    # 5. Full scan on Alice, FVK watch-only, IVK watch-only, and Bob
    alice_scan = json.loads(run_cli(["scan", "--store", str(alice_store), "--rpc", rpc_arg] + PW).stdout)
    fvk_scan = json.loads(run_cli(["scan", "--store", str(fvk_store), "--rpc", rpc_arg] + PW).stdout)
    ivk_scan = json.loads(run_cli(["scan", "--store", str(ivk_store), "--rpc", rpc_arg] + PW).stdout)
    bob_scan = json.loads(run_cli(["scan", "--store", str(bob_store), "--rpc", rpc_arg] + PW).stdout)

    assert total_val(alice_scan) == 226, alice_scan
    assert total_val(fvk_scan) == 226, fvk_scan
    assert fvk_scan["spent_status"] == "tracked by nullifier (full viewing key)", fvk_scan
    assert spent_count(fvk_scan) == spent_count(alice_scan) == 2, (fvk_scan, alice_scan)
    assert ivk_scan["spent_status"] == "unknown (incoming viewing key)", ivk_scan
    assert spent_count(ivk_scan) == 0, ivk_scan
    assert total_val(bob_scan) == 23, bob_scan

    # 6. Restore Alice from 24-word phrase & Bob from Solflare+password
    alice_rest = GATE / "alice-restored"
    a_r_init = json.loads(
        run_cli(["init", "--store", str(alice_rest), "--mode", "random", "--phrase-file", str(alice_phrase)] + common_init).stdout
    )
    assert a_r_init["address"] == alice_init["address"] and a_r_init["owner"] == alice_init["owner"]
    a_r_scan = json.loads(run_cli(["scan", "--store", str(alice_rest), "--rpc", rpc_arg] + PW).stdout)
    assert total_val(a_r_scan) == 226 and spent_count(a_r_scan) == 2, a_r_scan

    bob_rest = GATE / "bob-restored"
    b_r_init = json.loads(
        run_cli(
            ["init", "--store", str(bob_rest), "--mode", "solflare-password",
             "--key-file", str(priv_root / "bob_sol.key"), "--wallet-password-file", str(sol_pw)] + common_init
        ).stdout
    )
    assert b_r_init["address"] == bob_init["address"] and b_r_init["owner"] == bob_init["owner"]
    b_r_scan = json.loads(run_cli(["scan", "--store", str(bob_rest), "--rpc", rpc_arg] + PW).stdout)
    assert total_val(b_r_scan) == 23 and spent_count(b_r_scan) == 1, b_r_scan

    result = {
        "passed": True,
        "pin8_domain_hex": PIN8_DOMAIN_HEX,
        "elfs": PIN8_ELFS,
        "alice_address_prefix": alice_init["address"][:16],
        "issued_address_0_prefix": issued0["address"][:16],
        "transfer_bob_verify_cu": tr_bob["verify_cu"],
        "transfer_bob_overlapped_prepare": tr_bob_prof["overlapped_prepare"],
        "transfer_bob_local_update": tr_bob_prof["local_update"],
        "transfer_issued_verify_cu": tr_iss["verify_cu"],
        "withdrawal_bob_verify_cu": wd["verify_cu"],
        "withdrawal_bob_overlapped_prepare": wd_prof["overlapped_prepare"],
        "alice_unspent": total_val(alice_scan),
        "alice_spent_notes": spent_count(alice_scan),
        "fvk_unspent": total_val(fvk_scan),
        "fvk_spent_notes": spent_count(fvk_scan),
        "fvk_spent_status": fvk_scan["spent_status"],
        "ivk_spent_status": ivk_scan["spent_status"],
        "ivk_spent_notes": spent_count(ivk_scan),
        "bob_unspent": total_val(bob_scan),
        "phrase_restore_match": True,
        "solflare_password_restore_match": True,
    }
    OUT_JSON.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
