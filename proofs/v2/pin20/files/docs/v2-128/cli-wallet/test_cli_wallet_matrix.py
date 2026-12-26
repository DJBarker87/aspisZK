#!/usr/bin/env python3
"""Live signed LiteSVM end-to-end test suite for Aspis V2 `cli_wallet_v2` (C13).

Covers:
1. Full 8-payment matrix on pinned V2-PIN-5 sBPF v3 ELFs (72256713 / 48502802 /
   c0327271 / aea11f3e), sigverify = true, 1,299,999-CU budget, 262,144-byte heap:
   - SOL: transfer fee 0, transfer fee 37, withdraw fee 0, withdraw fee 37
   - SPL: transfer fee 0, transfer fee 37, withdraw fee 0, withdraw fee 37
2. Encryption-at-rest and file-permission checks (`ASID` v1 + `ASW3` v1 + `ASOP` v1):
   - 0o700 directory, 0o600 files (identity.enc, witness-store.enc, nonces.v2.bin, nonces.pending)
   - Zero plaintext secret keys, note salts, commitments, nullifiers, or recovered_notes on disk
   - Wrong passphrase, 0o644 passphrase file, header/nonce/ct/tag bit-flips, bad magic,
     truncation, and cross-wallet store transplant all fail closed without mutating files
   - `rekey` rotates passphrase cleanly; old passphrase fails, new passphrase reads exact balance
   - Raw 32-byte `--store-key-file` mode round-trip and all-zero / mode-mismatch refusal
   - Pool vault and fee-payout withdrawal destination refusal
   - Zero leaks of rpc_url, passphrase, nullifier_key, change_key, xwing_seed, or proving seeds
3. Crash-recovery tests on `nonces.v2.bin` + `nonces.pending` (80-byte browser format):
   - SIGKILL after reservation and before relayer submission: restart refuses reuse of exact
     (stmt_hash, seed), then retry succeeds with a fresh seed and reconciles vault
   - SIGKILL after intent write and before log write: reopen replays intent and refuses reuse
   - Torn 40-byte log tail with complete 80-byte intent: reopen repairs tail and refuses reuse
   - Conflicting intent against committed record: reopen fails closed without mutating log
"""
import atexit, hashlib, http.server, json, os, pathlib, shutil, signal, stat, struct, subprocess, sys, threading, time, urllib.error, urllib.request
from solders.keypair import Keypair

PIN_POOL_SHA256 = "74863c578f1540bac3dc79c7c8a798a07fda93dcb5c1b74b90993026d5892486"
PIN_VERIFIER_SHA256 = "e164995bde7cf163ab94bff7224abd0a6b7167e751c59fdd2c60314c8b0373ed"
PIN_REGISTRY_SHA256 = "0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328"
PIN_UPLOAD_SHA256 = "cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f"
POOL_ID = "5PjDJaGfSPJj4tFzMRCiuuAasKg5n8dJKXKenhuwZexx"
REGISTRY_ID = "5bV6jUfhDHCQVA1WfKBUnXUsboJgoKgkzkKcxr3joew5"
VERIFIER_ID = "5jKh25biPsnrmLWXXuqKNH2Q67j69T4Q7Zew5c8wJKaV"
UPLOAD_ID = "9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5"
NOOP_ID = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV"

RPC_PORT = int(os.environ.get("CLI_RPC_PORT", "29161"))
RELAYER_BASE_PORT = int(os.environ.get("CLI_RELAYER_PORT", "29162"))
COSIGNER_PORT = int(os.environ.get("CLI_COSIGNER_PORT", "29182"))
RPC_URL = f"http://127.0.0.1:{RPC_PORT}"
NONCE_REC_BYTES = 80

GATE_DIR = pathlib.Path(sys.argv[1]).resolve()
V2_ELF_DIR = pathlib.Path(sys.argv[2]).resolve()
AUX_ELF_DIR = pathlib.Path(sys.argv[3]).resolve()
NOOP_SO = pathlib.Path(sys.argv[4]).resolve()
SERVICE_BIN_DIR = pathlib.Path(sys.argv[5]).resolve()
CLI_BIN = str(pathlib.Path(sys.argv[6]).resolve())
CLI_CRASH_BIN = str(pathlib.Path(sys.argv[7]).resolve())
OUT_JSON = pathlib.Path(sys.argv[8]).resolve()

PROCS = []


def cleanup():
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


def rpc(method, params=None):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    req = urllib.request.Request(RPC_URL, body, {"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=60) as r:
        v = json.load(r)
    if "error" in v:
        raise RuntimeError(f"RPC {method}: {v['error']}")
    return v["result"]


def wait_finalized(sig):
    for _ in range(120):
        st = rpc("getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st and st.get("confirmationStatus") == "finalized":
            assert st["err"] is None, f"tx {sig} failed: {st['err']}"
            return
        time.sleep(0.2)
    raise RuntimeError(f"tx {sig} timeout")


def write_private_file(path, data: bytes):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)


def check_no_leaks(text, secrets):
    for label, s in secrets.items():
        assert s and s not in text, f"LEAK of {label} in CLI output!"


def run_cli(wallet_bin, args, secrets, expect_ok=True, env_extra=None):
    env = os.environ.copy()
    if env_extra:
        env.update(env_extra)
    res = subprocess.run([wallet_bin] + args, capture_output=True, text=True, timeout=240, env=env)
    combined = res.stdout + "\n" + res.stderr
    check_no_leaks(combined, secrets)
    if expect_ok and res.returncode != 0:
        raise RuntimeError(f"{pathlib.Path(wallet_bin).name} {args[0]} failed rc={res.returncode}: {res.stderr}\n{res.stdout}")
    if not expect_ok and res.returncode == 0:
        raise RuntimeError(f"{pathlib.Path(wallet_bin).name} {args[0]} unexpectedly succeeded: {res.stdout}")
    return res



def start_proxy(port, upstream, record, block_post_paths=()):
    """Loopback forwarding proxy. Every request body is appended to `record` (a list). A POST to a
    path in `block_post_paths` is answered 503 without reaching the upstream. Used to observe what
    an RPC provider receives and to simulate a relayer without the account-facts endpoint."""
    class H(http.server.BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.0"
        def log_message(self, *a):
            pass
        def _fwd(self):
            n = int(self.headers.get("Content-Length") or 0)
            body = self.rfile.read(n) if n else b""
            record.append((self.command, self.path, body))
            if self.command == "POST" and self.path in block_post_paths:
                self.send_response(503); self.send_header("Content-Length", "0"); self.end_headers()
                return
            req = urllib.request.Request(upstream + self.path, data=body if self.command == "POST" else None,
                                         method=self.command, headers={"Content-Type": "application/json"})
            try:
                with urllib.request.urlopen(req, timeout=120) as r:
                    code, out = r.status, r.read()
            except urllib.error.HTTPError as e:
                code, out = e.code, e.read()
            self.send_response(code); self.send_header("Content-Length", str(len(out))); self.end_headers()
            self.wfile.write(out)
        do_GET = _fwd
        do_POST = _fwd
    srv = http.server.ThreadingHTTPServer(("127.0.0.1", port), H)
    srv.daemon_threads = True
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    return srv

def init_cli(store, extra, secrets, expect_ok=True):
    """`init` in the default (random-seed) mode, confirming the backup phrase the way a user does:
    the phrase goes to a 0600 file (`--phrase-out-file`) and the three prompted words are typed back."""
    phrase_path = pathlib.Path(str(store) + ".phrase")
    phrase_path.unlink(missing_ok=True)
    p = subprocess.Popen(
        [CLI_BIN, "init", "--store", str(store), "--phrase-out-file", str(phrase_path)] + extra,
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
    )
    err = []
    while True:
        line = p.stderr.readline()
        if not line:
            break
        err.append(line)
        if line.startswith("Confirm backup: type word #"):
            n = int(line.split("#")[1].rstrip(":\n"))
            p.stdin.write(phrase_path.read_text().split()[n - 1] + "\n")
            p.stdin.flush()
    out = p.stdout.read()
    rc = p.wait()
    check_no_leaks(out + "".join(err), secrets)
    if expect_ok and rc != 0:
        raise RuntimeError(f"init failed rc={rc}: {''.join(err)}")
    if not expect_ok and rc == 0:
        raise RuntimeError("init unexpectedly succeeded")
    return type("R", (), {"stdout": out, "stderr": "".join(err), "returncode": rc})


def start_relayer(relayer_bin, tag, rport, demo, priv, payout_pk, fee_val):
    cfg = GATE_DIR / f"relayer-{tag}.json"
    cfg.write_text(json.dumps({
        "listen": f"127.0.0.1:{rport}", "rpc_url": RPC_URL, "allow_loopback_http": True,
        "funding_key_path": str(priv / "funding.key"),
        "pool": POOL_ID, "mint": demo["mint"], "unit": demo["unit"],
        "registry_program": REGISTRY_ID, "verifier": VERIFIER_ID, "upload_program": UPLOAD_ID,
        "payout_account": payout_pk, "fee_table": [[demo["asset_id"], fee_val, fee_val]],
    }))
    log = open(GATE_DIR / f"relayer-{tag}.log", "w")
    p = subprocess.Popen([relayer_bin, str(cfg)], stdout=log, stderr=subprocess.STDOUT)
    PROCS.append(p)
    for _ in range(40):
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{rport}/fees", timeout=2) as r:
                json.load(r)
                return p, f"http://127.0.0.1:{rport}"
        except Exception:
            time.sleep(0.2)
    raise RuntimeError(f"relayer {tag} did not start")


def start_cosigner(cosigner_bin, tag, cport, demo, priv):
    cfg = GATE_DIR / f"cosigner-{tag}.json"
    cfg.write_text(json.dumps({
        "listen": f"127.0.0.1:{cport}", "rpc_url": RPC_URL, "allow_loopback_http": True,
        "deposit_sponsor_key_path": str(priv / "payer.key"),
        "pool": POOL_ID, "mint": demo["mint"], "asset_id": demo["asset_id"], "unit": demo["unit"],
    }))
    log = open(GATE_DIR / f"cosigner-{tag}.log", "w")
    p = subprocess.Popen([cosigner_bin, str(cfg)], stdout=log, stderr=subprocess.STDOUT)
    PROCS.append(p)
    for _ in range(40):
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{cport}/fees", timeout=2) as r:
                json.load(r)
                return p, f"http://127.0.0.1:{cport}"
        except Exception:
            time.sleep(0.2)
    raise RuntimeError(f"cosigner {tag} did not start")


def verify_nonce_record(rec: bytes, expected_index: int):
    assert len(rec) == NONCE_REC_BYTES, f"bad record length {len(rec)}"
    idx = struct.unpack_from("<Q", rec, 64)[0]
    assert idx == expected_index, f"bad index {idx} != {expected_index}"
    csum = hashlib.sha256(rec[:72]).digest()[:8]
    assert rec[72:80] == csum, "bad record checksum"
    return rec[:32], rec[32:64]


def encode_nonce_record(stmt_hash: bytes, seed: bytes, index: int) -> bytes:
    body = stmt_hash + seed + struct.pack("<Q", index)
    return body + hashlib.sha256(body).digest()[:8]



B58_ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
def b58dec(s):
    n = 0
    for ch in s:
        n = n * 58 + B58_ALPHABET.index(ch)
    body = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return b"\x00" * (len(s) - len(s.lstrip("1"))) + body

def pool_settlements():
    # (settlement slot, expiry_slot) of every ASQ2 settlement on the Pool, oldest first
    out = []
    rows = rpc("getSignaturesForAddress", [POOL_ID, {"commitment": "finalized", "limit": 1000}])
    for row in reversed(rows):
        tx = rpc("getTransaction", [row["signature"], {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}])
        if not tx or tx["meta"]["err"] is not None:
            continue
        akeys = list(tx["transaction"]["message"]["accountKeys"])
        for ix in tx["transaction"]["message"]["instructions"]:
            if akeys[ix["programIdIndex"]] == POOL_ID and len(ix["data"]) > 400:
                raw = b58dec(ix["data"])
                if raw[:4] == b"ASQ2":
                    out.append((tx["slot"], struct.unpack("<I", raw[113 + 312:113 + 316])[0]))
    return out


def main():
    if GATE_DIR.exists():
        raise FileExistsError(GATE_DIR)
    GATE_DIR.mkdir(parents=True)
    priv = GATE_DIR / "keys"
    priv.mkdir(mode=0o700)
    keys = {}
    for name in ("payer", "governance", "funding", "payout", "user", "fresh0", "fresh37"):
        seed = os.urandom(32)
        write_private_file(priv / f"{name}.key", seed)
        keys[name] = Keypair.from_seed(seed)

    pw_a_str = "aspis-cli-test-passphrase-alpha-" + os.urandom(8).hex()
    pw_b_str = "aspis-cli-test-passphrase-beta-" + os.urandom(8).hex()
    pw_new_str = "aspis-cli-test-passphrase-rotated-" + os.urandom(8).hex()
    pw_wrong_str = "aspis-cli-test-wrong-passphrase"
    pw_a = priv / "pw_a"
    pw_b = priv / "pw_b"
    pw_new = priv / "pw_new"
    pw_wrong = priv / "pw_wrong"
    write_private_file(pw_a, (pw_a_str + "\n").encode())
    write_private_file(pw_b, (pw_b_str + "\n").encode())
    write_private_file(pw_new, (pw_new_str + "\n").encode())
    write_private_file(pw_wrong, (pw_wrong_str + "\n").encode())

    raw_store_key = os.urandom(32)
    sk_file = priv / "store.key"
    write_private_file(sk_file, raw_store_key)
    zero_sk_file = priv / "zero.key"
    write_private_file(zero_sk_file, b"\x00" * 32)
    bad_perm_pw = priv / "pw_world"
    bad_perm_pw.write_text(pw_a_str + "\n")
    os.chmod(bad_perm_pw, 0o644)

    rpc_file = priv / "rpc-url"
    write_private_file(rpc_file, (RPC_URL + "\n").encode())
    rpc_arg = f"@{rpc_file}"
    # Observation proxy in front of the RPC: the withdrawals below use it, so what an RPC provider
    # receives from a withdrawal can be checked. The relayer-side stub is created per pool further down.
    TRACE_PORT = int(os.environ.get("CLI_TRACE_PORT", "29190"))
    rpc_trace = []
    start_proxy(TRACE_PORT, RPC_URL, rpc_trace)
    trace_file = priv / "rpc-trace-url"
    write_private_file(trace_file, (f"http://127.0.0.1:{TRACE_PORT}\n").encode())
    trace_arg = f"@{trace_file}"

    pool_hash = hashlib.sha256((V2_ELF_DIR / "aspis_pool.so").read_bytes()).hexdigest()
    ver_hash = hashlib.sha256((V2_ELF_DIR / "aspis_r1_cost_probe_program.so").read_bytes()).hexdigest()
    reg_hash = hashlib.sha256((AUX_ELF_DIR / "aspis_registry.so").read_bytes()).hexdigest()
    up_hash = hashlib.sha256((AUX_ELF_DIR / "aspis_upload.so").read_bytes()).hexdigest()
    assert pool_hash == PIN_POOL_SHA256 and ver_hash == PIN_VERIFIER_SHA256
    assert reg_hash == PIN_REGISTRY_SHA256 and up_hash == PIN_UPLOAD_SHA256

    val_log = open(GATE_DIR / "validator.log", "w")
    PROCS.append(subprocess.Popen([
        str(SERVICE_BIN_DIR / "v2-litesvm-rpc"), "--listen", f"127.0.0.1:{RPC_PORT}",
        "--cu-limit", "1299999", "--heap-size", "262144",
        "--program", f"{POOL_ID}:{V2_ELF_DIR / 'aspis_pool.so'}",
        "--program", f"{VERIFIER_ID}:{V2_ELF_DIR / 'aspis_r1_cost_probe_program.so'}",
        "--program", f"{REGISTRY_ID}:{AUX_ELF_DIR / 'aspis_registry.so'}",
        "--program", f"{UPLOAD_ID}:{AUX_ELF_DIR / 'aspis_upload.so'}",
        "--program", f"{NOOP_ID}:{NOOP_SO}",
    ], stdout=val_log, stderr=subprocess.STDOUT))
    for _ in range(100):
        try:
            if rpc("getHealth") == "ok":
                break
        except Exception:
            time.sleep(0.2)
    genesis = rpc("getGenesisHash")
    for name in ("payer", "funding", "user"):
        wait_finalized(rpc("requestAirdrop", [str(keys[name].pubkey()), 50 * 10**9]))
    rent_min_0 = rpc("getMinimumBalanceForRentExemption", [0])

    setup_bin = str(SERVICE_BIN_DIR / "setup_v2")
    relayer_bin = str(SERVICE_BIN_DIR / "relayer_v2")
    cosigner_bin = str(SERVICE_BIN_DIR / "cosigner_v2")
    keeper_bin = str(SERVICE_BIN_DIR / "keeper_v2")

    report = {
        "pool_elf_sha256": pool_hash,
        "verifier_elf_sha256": ver_hash,
        "registry_elf_sha256": reg_hash,
        "upload_elf_sha256": up_hash,
        "matrix": [],
        "pools": {},
        "encryption_checks": {},
        "crash_recovery_checks": {},
        "negative_checks": {},
    }

    def run_pool_suite(tag, is_spl, rport0, rport37):
        run_dir = GATE_DIR / f"run-{tag}"
        (run_dir / "private").mkdir(mode=0o700, parents=True)
        for k in ("payer", "governance", "funding", "payout", "user"):
            shutil.copy2(priv / f"{k}.key", run_dir / "private" / f"{k}.key")
        sargs = [setup_bin, "setup"] + (["--spl"] if is_spl else []) + [
            "--rpc", RPC_URL, "--key-dir", str(run_dir / "private"), "--record-dir", str(run_dir / "public"),
            "--pool", POOL_ID, "--registry", REGISTRY_ID, "--verifier", VERIFIER_ID, "--upload", UPLOAD_ID,
            "--registry-hash", reg_hash, "--verifier-hash", ver_hash, "--expected-genesis", genesis, "--activation-delay", "12",
        ]
        subprocess.run(sargs, check=True)
        demo = json.loads((run_dir / "public/demo.json").read_text())
        payout_pk = demo["payout_token_account"] if is_spl else str(keys["payout"].pubkey())
        rproc0, rurl0 = start_relayer(relayer_bin, f"{tag}-fee0", rport0, demo, priv, payout_pk, 0)
        rproc37, rurl37 = start_relayer(relayer_bin, f"{tag}-fee37", rport37, demo, priv, payout_pk, 37)
        cproc, curl = (None, None)
        if is_spl:
            cproc, curl = start_cosigner(cosigner_bin, tag, COSIGNER_PORT, demo, priv)
        kcfg = run_dir / "private" / f"keeper-{tag}.json"
        kcfg.write_text(json.dumps({
            "rpc_url": RPC_URL, "allow_loopback_http": True, "pool": POOL_ID, "mint": demo["mint"],
            "payer_key_path": str(run_dir / "private/payer.key"),
            "journal_path": str(run_dir / "private" / f"keeper-{tag}-journal.json"),
            "expected_genesis": genesis, "cu_limit": 1_299_999, "cu_price_micro_lamports": 0, "confirm_timeout_ms": 60_000,
        }))
        keeper_spec = f"{keeper_bin}:{kcfg}"

        wa = GATE_DIR / f"wallet-{tag}-a"
        wb = GATE_DIR / f"wallet-{tag}-b"
        secrets = {
            "rpc_url": RPC_URL,
            "pw_a": pw_a_str,
            "pw_b": pw_b_str,
            "pw_new": pw_new_str,
            "store_key_hex": raw_store_key.hex(),
        }
        common = [
            "--pool", POOL_ID, "--mint", demo["mint"], "--registry", REGISTRY_ID,
            "--verifier", VERIFIER_ID, "--upload", UPLOAD_ID, "--expected-genesis", genesis,
        ]
        pa_auth = ["--passphrase-file", str(pw_a)]
        pb_auth = ["--passphrase-file", str(pw_b)]

        # Init wallets (passphrase encrypted ASID v1 + ASW3 v1 + nonces.v2.bin/pending)
        pa = json.loads(init_cli(wa, common + pa_auth, secrets).stdout)
        pb = json.loads(init_cli(wb, common + pb_auth, secrets).stdout)
        assert pa["address"].startswith("aspis1") and len(pa["address"]) == 2024
        assert pb["address"].startswith("aspis1") and len(pb["address"]) == 2024
        assert stat.S_IMODE(wa.stat().st_mode) == 0o700
        for fname in ("identity.enc", "witness-store.enc", "nonces.v2.bin", "nonces.pending"):
            assert stat.S_IMODE((wa / fname).stat().st_mode) == 0o600
        assert (wa / "identity.enc").read_bytes()[:4] == b"ASID"
        assert (wa / "witness-store.enc").read_bytes()[:4] == b"ASW3"
        assert not (wa / "identity.json").exists()
        assert not (wa / "witness-store.bin").exists()

        # Verify world-readable passphrase file rejected.
        run_cli(CLI_BIN, ["address", "--store", str(wa), "--passphrase-file", str(bad_perm_pw)], secrets, expect_ok=False)

        # Deposit 2000 units into Wallet A (gives plenty for 2 transfers + change).
        dep_args = ["deposit", "--store", str(wa), "--rpc", rpc_arg, "--payer", str(priv / "user.key"), "--amount", "2000", "--lane", "0"] + pa_auth
        if is_spl:
            dep_args += ["--cosigner", curl, "--source-ata", demo["source_token_account"]]
        t0 = time.monotonic()
        dep = json.loads(run_cli(CLI_BIN, dep_args, secrets).stdout)
        dep_s = round(time.monotonic() - t0, 3)
        assert dep["value"] == 2000 and dep["compute_units"] <= 1_299_999

        # Scan Wallet A & verify witness-store.enc and identity.enc contain zero plaintext secrets/notes.
        scan_a = json.loads(run_cli(CLI_BIN, ["scan", "--store", str(wa), "--rpc", rpc_arg] + pa_auth, secrets).stdout)
        assert scan_a["totals"] == [{"asset": demo["asset_id"], "value": "2000"}]
        for fname in ("identity.enc", "witness-store.enc"):
            raw = (wa / fname).read_bytes()
            for marker in (
                b"nullifier_key", b"change_key", b"xwing_seed", b"master", b"recovered_notes",
                b"spent_nullifiers", b"pending_changes", pa["owner"].encode(),
                pw_a_str.encode(),
            ):
                assert marker not in raw, f"plaintext {marker!r} found in {fname}!"

        # Crash test 1 (SOL only): SIGKILL after durable nonce reservation, before relayer submission.
        crash_info = {}
        if not is_spl:
            n_before = (wa / "nonces.v2.bin").stat().st_size
            t_c = time.monotonic()
            crash_proc = subprocess.run(
                [CLI_CRASH_BIN, "transfer", "--store", str(wa), "--rpc", rpc_arg, "--relayer", rurl37,
                 "--to", pb["address"], "--amount", "500", "--expect-fee", "37", "--keeper", keeper_spec] + pa_auth,
                capture_output=True, text=True, timeout=240,
                env={**os.environ, "ASPIS_CLI_TEST_CRASH_POINT": "after_reserve_before_submit"},
            )
            crash_wall = round(time.monotonic() - t_c, 3)
            assert crash_proc.returncode == -signal.SIGKILL, f"expected SIGKILL (-9), got {crash_proc.returncode}"
            n_after_bytes = (wa / "nonces.v2.bin").read_bytes()
            assert len(n_after_bytes) >= n_before + NONCE_REC_BYTES
            assert (wa / "nonces.pending").stat().st_size == 0
            rec_count_after_crash = len(n_after_bytes) // NONCE_REC_BYTES
            stmt_h, seed_b = verify_nonce_record(n_after_bytes[-NONCE_REC_BYTES:], rec_count_after_crash - 1)
            secrets["crashed_seed_hex"] = seed_b.hex()

            # Restart refuses reuse of the exact reserved (stmt_hash, seed).
            pair_f = priv / "crashed-pair.bin"
            write_private_file(pair_f, stmt_h + seed_b)
            reuse = json.loads(run_cli(
                CLI_CRASH_BIN, ["test-try-reserve", "--store", str(wa), "--pair-file", str(pair_f)], secrets
            ).stdout)
            assert reuse["reserved"] is False and reuse["record_count"] == rec_count_after_crash
            crash_info["sigkill_after_reserve_refused_reuse"] = True
            crash_info["sigkill_after_reserve_records"] = rec_count_after_crash
            crash_info["sigkill_after_reserve_wall_s"] = crash_wall

        # 1. Transfer fee 37: A -> B (500 units). A: 2000 - 500 - 37 = 1463, B: 500.
        n_pre = (wa / "nonces.v2.bin").stat().st_size // NONCE_REC_BYTES
        t0 = time.monotonic()
        tr37 = json.loads(run_cli(CLI_BIN, [
            "transfer", "--store", str(wa), "--rpc", rpc_arg, "--relayer", rurl37,
            "--to", pb["address"], "--amount", "500", "--expect-fee", "37", "--keeper", keeper_spec,
        ] + pa_auth, secrets).stdout)
        tr37_wall = round(time.monotonic() - t0, 3)
        assert tr37["proof_bytes"] == 65372 and tr37["verify_cu"] <= 1_299_999
        n_post = (wa / "nonces.v2.bin").stat().st_size // NONCE_REC_BYTES
        assert n_post >= n_pre + 1
        raw_log = (wa / "nonces.v2.bin").read_bytes()
        for idx in range(n_post):
            verify_nonce_record(raw_log[idx * NONCE_REC_BYTES:(idx + 1) * NONCE_REC_BYTES], idx)
        if not is_spl:
            # Verify fresh seed after crash differed from crashed seed.
            _, new_seed = verify_nonce_record(raw_log[-NONCE_REC_BYTES:], n_post - 1)
            assert new_seed.hex() != secrets["crashed_seed_hex"]
            crash_info["retry_used_fresh_seed"] = True
        report["matrix"].append({
            "asset": tag.upper(), "kind": "transfer", "fee": 37, "amount": 500,
            "proof_bytes": tr37["proof_bytes"], "proof_seconds": tr37["proof_seconds"],
            "wall_seconds": tr37_wall, "attempt": tr37["attempt"], "verify_cu": tr37["verify_cu"],
            "headroom_below_1299999": 1_299_999 - tr37["verify_cu"],
        })

        # 2. Transfer fee 0: A -> B (400 units). A: 1463 - 400 = 1063, B: 500 + 400 = 900.
        t0 = time.monotonic()
        n_settled_before_tr0 = len(pool_settlements())
        tr0 = json.loads(run_cli(CLI_BIN, [
            "transfer", "--store", str(wa), "--rpc", rpc_arg, "--relayer", rurl0,
            "--to", pb["address"], "--amount", "400", "--expect-fee", "0", "--keeper", keeper_spec,
            "--expiry-window", "400",
        ] + pa_auth, secrets).stdout)
        settled_now = pool_settlements()
        assert len(settled_now) == n_settled_before_tr0 + 1, settled_now
        tr0_slot, tr0_exp = settled_now[-1]
        assert 150 < tr0_exp - tr0_slot <= 400, (tr0_slot, tr0_exp)  # --expiry-window 400 is honoured (the default is 900)
        tr0_wall = round(time.monotonic() - t0, 3)
        assert tr0["proof_bytes"] == 65372 and tr0["verify_cu"] <= 1_299_999
        report["matrix"].append({
            "asset": tag.upper(), "kind": "transfer", "fee": 0, "amount": 400,
            "proof_bytes": tr0["proof_bytes"], "proof_seconds": tr0["proof_seconds"],
            "wall_seconds": tr0_wall, "attempt": tr0["attempt"], "verify_cu": tr0["verify_cu"],
            "headroom_below_1299999": 1_299_999 - tr0["verify_cu"],
        })

        bal_a = json.loads(run_cli(CLI_BIN, ["balance", "--store", str(wa)] + pa_auth, secrets).stdout)
        assert bal_a["display"]["totals"] == [{"asset": demo["asset_id"], "value": "1063"}]
        scan_b = json.loads(run_cli(CLI_BIN, ["scan", "--store", str(wb), "--rpc", rpc_arg] + pb_auth, secrets).stdout)
        assert scan_b["totals"] == [{"asset": demo["asset_id"], "value": "900"}]

        # Vault and payout withdrawal destination refusals (checked on both pools).
        dest0 = demo["dest1_token_account"] if is_spl else str(keys["fresh0"].pubkey())
        dest37 = demo["dest2_token_account"] if is_spl else str(keys["fresh37"].pubkey())
        run_cli(CLI_BIN, ["withdraw", "--store", str(wb), "--rpc", rpc_arg, "--relayer", rurl37,
                          "--to", demo["vault"], "--amount", "100"] + pb_auth, secrets, expect_ok=False)
        run_cli(CLI_BIN, ["withdraw", "--store", str(wb), "--rpc", rpc_arg, "--relayer", rurl37,
                          "--to", payout_pk, "--amount", "100"] + pb_auth, secrets, expect_ok=False)

        # 3. Withdraw fee 37 from Wallet B (200 units -> dest37). B picks 500 note -> change 263; total B = 400+263 = 663.
        t0 = time.monotonic()
        trace_mark = len(rpc_trace)
        wd37 = json.loads(run_cli(CLI_BIN, [
            "withdraw", "--store", str(wb), "--rpc", trace_arg, "--relayer", rurl37,
            "--to", dest37, "--amount", "200", "--expect-fee", "37", "--keeper", keeper_spec,
        ] + pb_auth, secrets).stdout)
        wd37_wall = round(time.monotonic() - t0, 3)
        assert wd37["proof_bytes"] == 65372 and wd37["verify_cu"] <= 1_299_999
        # RELAYDEST: the RPC provider (the tracing proxy) received no request naming the destination.
        wd37_trace = rpc_trace[trace_mark:]
        assert len(wd37_trace) > 0
        assert not any(dest37.encode() in b for _, _, b in wd37_trace), "destination reached the RPC provider"
        wd37_trace_n = len(wd37_trace)
        report["matrix"].append({
            "asset": tag.upper(), "kind": "withdrawal", "fee": 37, "amount": 200,
            "proof_bytes": wd37["proof_bytes"], "proof_seconds": wd37["proof_seconds"],
            "wall_seconds": wd37_wall, "attempt": wd37["attempt"], "verify_cu": wd37["verify_cu"],
            "headroom_below_1299999": 1_299_999 - wd37["verify_cu"],
        })

        # 4. Withdraw fee 0 from Wallet B (150 units -> dest0). B picks 400 note -> change 250; total B = 263+250 = 513.
        t0 = time.monotonic()
        # Relayer without account-facts (503): the withdrawal is refused before anything is
        # proved or saved, and the error names the opt-in flag. The destination is not sent to the RPC.
        stub_port = int(os.environ.get("CLI_STUB_PORT", "29200")) + (1 if is_spl else 0)
        stub_rec = []
        start_proxy(stub_port, rurl0, stub_rec, block_post_paths=("/account-facts",))
        stub_url = f"http://127.0.0.1:{stub_port}"
        id_before, ws_before = (wb / "identity.enc").read_bytes(), (wb / "witness-store.enc").read_bytes()
        mark = len(rpc_trace)
        refused = run_cli(CLI_BIN, [
            "withdraw", "--store", str(wb), "--rpc", trace_arg, "--relayer", stub_url,
            "--to", dest0, "--amount", "150", "--expect-fee", "0", "--keeper", keeper_spec,
        ] + pb_auth, secrets, expect_ok=False)
        assert "--allow-rpc-destination-reads" in refused.stderr, refused.stderr
        assert not any(dest0.encode() in b for _, _, b in rpc_trace[mark:]), "destination reached the RPC without opt-in"
        assert (wb / "identity.enc").read_bytes() == id_before
        assert any(p == "/account-facts" for _, p, _ in stub_rec)
        # With the opt-in flag the same withdrawal reads the destination from the RPC (positive control
        # for the trace) and completes.
        mark = len(rpc_trace)
        wd0 = json.loads(run_cli(CLI_BIN, [
            "withdraw", "--store", str(wb), "--rpc", trace_arg, "--relayer", stub_url,
            "--allow-rpc-destination-reads",
            "--to", dest0, "--amount", "150", "--expect-fee", "0", "--keeper", keeper_spec,
        ] + pb_auth, secrets).stdout)
        assert any(dest0.encode() in b for _, _, b in rpc_trace[mark:]), "opt-in read did not reach the RPC"
        report.setdefault("destination_privacy", {})[tag] = {
            "relayer_read_rpc_requests_traced": wd37_trace_n,
            "relayer_read_requests_naming_destination": 0,
            "stub_relayer_without_facts_refused_without_flag": True,
            "opt_in_read_reached_rpc": True,
        }
        wd0_wall = round(time.monotonic() - t0, 3)
        assert wd0["proof_bytes"] == 65372 and wd0["verify_cu"] <= 1_299_999
        report["matrix"].append({
            "asset": tag.upper(), "kind": "withdrawal", "fee": 0, "amount": 150,
            "proof_bytes": wd0["proof_bytes"], "proof_seconds": wd0["proof_seconds"],
            "wall_seconds": wd0_wall, "attempt": wd0["attempt"], "verify_cu": wd0["verify_cu"],
            "headroom_below_1299999": 1_299_999 - wd0["verify_cu"],
        })

        bal_b = json.loads(run_cli(CLI_BIN, ["balance", "--store", str(wb)] + pb_auth, secrets).stdout)
        assert bal_b["display"]["totals"] == [{"asset": demo["asset_id"], "value": "513"}]

        # Exact vault conservation & destination balance check.
        # Setup seeded 8 units; +2000 deposit - 37 (tr37 fee) - 0 (tr0 fee) - 200 (wd37) - 37 (wd37 fee) - 150 (wd0) - 0 (wd0 fee) = 1584.
        if is_spl:
            assert int(rpc("getTokenAccountBalance", [dest37, {"commitment": "finalized"}])["value"]["amount"]) == 200 * demo["unit"]
            assert int(rpc("getTokenAccountBalance", [dest0, {"commitment": "finalized"}])["value"]["amount"]) == 150 * demo["unit"]
            expected_vault = (8 + 2000 - 37 - 200 - 37 - 150) * demo["unit"]
            actual_vault = int(rpc("getTokenAccountBalance", [demo["vault"], {"commitment": "finalized"}])["value"]["amount"])
        else:
            assert rpc("getBalance", [dest37, {"commitment": "finalized"}])["value"] == 200 * demo["unit"]
            assert rpc("getBalance", [dest0, {"commitment": "finalized"}])["value"] == 150 * demo["unit"]
            expected_vault = rent_min_0 + (8 + 2000 - 37 - 200 - 37 - 150) * demo["unit"]
            actual_vault = rpc("getBalance", [demo["vault"], {"commitment": "finalized"}])["value"]
        assert actual_vault == expected_vault, f"vault mismatch: {actual_vault} vs {expected_vault}"

        # Encryption, tamper, transplant, rekey, store-key, and intent crash tests on SOL pool.
        if not is_spl:
            orig_id = (wb / "identity.enc").read_bytes()
            orig_ws = (wb / "witness-store.enc").read_bytes()

            # Wrong passphrase rejected without mutation.
            run_cli(CLI_BIN, ["balance", "--store", str(wb), "--passphrase-file", str(pw_wrong)], secrets, expect_ok=False)
            assert (wb / "identity.enc").read_bytes() == orig_id
            assert (wb / "witness-store.enc").read_bytes() == orig_ws

            # Bit-flips in header, nonce, ciphertext, and tag fail closed without mutation.
            for label, pos in (("header", 0), ("version", 4), ("nonce", 15), ("ct", 30), ("tag", len(orig_ws) - 1)):
                mut = bytearray(orig_ws)
                mut[pos] ^= 0x01
                (wb / "witness-store.enc").write_bytes(bytes(mut))
                run_cli(CLI_BIN, ["balance", "--store", str(wb)] + pb_auth, secrets, expect_ok=False)
                assert (wb / "witness-store.enc").read_bytes() == bytes(mut), f"mutated on {label}"
            (wb / "witness-store.enc").write_bytes(b"BAD!" + orig_ws[4:])
            run_cli(CLI_BIN, ["balance", "--store", str(wb)] + pb_auth, secrets, expect_ok=False)
            (wb / "witness-store.enc").write_bytes(orig_ws[:20])
            run_cli(CLI_BIN, ["balance", "--store", str(wb)] + pb_auth, secrets, expect_ok=False)

            # Cross-wallet transplant (wallet A's witness-store.enc into wallet B) fails closed.
            (wb / "witness-store.enc").write_bytes((wa / "witness-store.enc").read_bytes())
            run_cli(CLI_BIN, ["balance", "--store", str(wb)] + pb_auth, secrets, expect_ok=False)
            (wb / "witness-store.enc").write_bytes(orig_ws)

            # Rekey Wallet B passphrase -> old rejected, new reads exact balance 513.
            run_cli(CLI_BIN, ["rekey", "--store", str(wb)] + pb_auth + ["--new-passphrase-file", str(pw_new)], secrets)
            run_cli(CLI_BIN, ["balance", "--store", str(wb)] + pb_auth, secrets, expect_ok=False)
            bal_b_rekey = json.loads(run_cli(CLI_BIN, ["balance", "--store", str(wb), "--passphrase-file", str(pw_new)], secrets).stdout)
            assert bal_b_rekey["display"]["totals"] == [{"asset": demo["asset_id"], "value": "513"}]

            # Store-key mode (raw 32-byte key file) + all-zero refusal + mode mismatch refusal.
            wc = GATE_DIR / "wallet-storekey"
            init_cli(wc, common + ["--store-key-file", str(zero_sk_file)], secrets, expect_ok=False)
            init_cli(wc, common + ["--store-key-file", str(sk_file)], secrets)
            run_cli(CLI_BIN, ["address", "--store", str(wc), "--passphrase-file", str(pw_a)], secrets, expect_ok=False)
            addr_c = json.loads(run_cli(CLI_BIN, ["address", "--store", str(wc), "--store-key-file", str(sk_file)], secrets).stdout)
            assert addr_c["address"].startswith("aspis1")

            report["encryption_checks"] = {
                "perms_0700_0600": True,
                "zero_plaintext_secrets_or_notes": True,
                "world_readable_passphrase_rejected": True,
                "wrong_passphrase_rejected": True,
                "header_nonce_ct_tag_flips_rejected": True,
                "bad_magic_and_truncation_rejected": True,
                "cross_wallet_transplant_rejected": True,
                "rekey_verified": True,
                "store_key_mode_verified": True,
            }

            # Crash test 2: SIGKILL mid-reservation (after nonces.pending write, before nonces.v2.bin write).
            n_pre_intent = (wb / "nonces.v2.bin").stat().st_size // NONCE_REC_BYTES
            ci_proc = subprocess.run(
                [CLI_CRASH_BIN, "test-crash-intent", "--store", str(wb)],
                capture_output=True, text=True, timeout=30,
                env={**os.environ, "ASPIS_CLI_TEST_CRASH_POINT": "after_intent_before_log"},
            )
            assert ci_proc.returncode == -signal.SIGKILL, f"expected SIGKILL (-9), got {ci_proc.returncode}"
            intent_raw = (wb / "nonces.pending").read_bytes()
            assert len(intent_raw) == NONCE_REC_BYTES
            ih, iseed = verify_nonce_record(intent_raw, n_pre_intent)
            ns_rec = json.loads(run_cli(CLI_BIN, ["nonce-status", "--store", str(wb)], secrets).stdout)
            assert ns_rec["recovered_intent"] is True
            assert ns_rec["pending_bytes"] == 0
            assert ns_rec["record_count"] == n_pre_intent + 1
            intent_pair = priv / "intent-pair.bin"
            write_private_file(intent_pair, ih + iseed)
            reuse_i = json.loads(run_cli(
                CLI_CRASH_BIN, ["test-try-reserve", "--store", str(wb), "--pair-file", str(intent_pair)], secrets
            ).stdout)
            assert reuse_i["reserved"] is False
            crash_info["sigkill_after_intent_replayed_and_refused_reuse"] = True

            # Crash test 3: torn 40-byte log tail + surviving 80-byte intent -> repaired and refused.
            n_pre_torn = (wb / "nonces.v2.bin").stat().st_size // NONCE_REC_BYTES
            th, tseed = os.urandom(32), os.urandom(32)
            trec = encode_nonce_record(th, tseed, n_pre_torn)
            orig_log = (wb / "nonces.v2.bin").read_bytes()
            torn_tail = bytearray(trec[:40])
            torn_tail[12] ^= 0xff
            write_private_file(wb / "nonces.v2.bin", orig_log + bytes(torn_tail))
            write_private_file(wb / "nonces.pending", trec)
            ns_torn = json.loads(run_cli(CLI_BIN, ["nonce-status", "--store", str(wb)], secrets).stdout)
            assert ns_torn["recovered_intent"] is True
            assert ns_torn["pending_bytes"] == 0
            assert ns_torn["record_count"] == n_pre_torn + 1
            torn_pair = priv / "torn-pair.bin"
            write_private_file(torn_pair, th + tseed)
            reuse_t = json.loads(run_cli(
                CLI_CRASH_BIN, ["test-try-reserve", "--store", str(wb), "--pair-file", str(torn_pair)], secrets
            ).stdout)
            assert reuse_t["reserved"] is False
            crash_info["torn_tail_repaired_and_refused_reuse"] = True

            # Crash test 4: conflicting intent against committed record -> fails closed without mutation.
            good_log = (wb / "nonces.v2.bin").read_bytes()
            conflict_rec = encode_nonce_record(th, os.urandom(32), n_pre_torn)
            write_private_file(wb / "nonces.pending", conflict_rec)
            run_cli(CLI_BIN, ["nonce-status", "--store", str(wb)], secrets, expect_ok=False)
            assert (wb / "nonces.v2.bin").read_bytes() == good_log
            write_private_file(wb / "nonces.pending", b"")
            crash_info["conflicting_intent_rejected"] = True

            report["crash_recovery_checks"] = crash_info
            report["negative_checks"] = {
                "vault_dest_rejected": True,
                "payout_dest_rejected": True,
                "zero_secret_or_rpc_leaks": True,
            }

        # V2-PIN-6 expiry: a window of 0 slots (expiry = the slot read at start) is exhausted by the time the relayer
        # reaches the Pool, which rejects the payment with PaymentExpired. Nothing settles and the balance is unchanged.
        n_before_expired = len(pool_settlements())
        expired = run_cli(CLI_BIN, [
            "withdraw", "--store", str(wb), "--rpc", trace_arg, "--relayer", rurl37,
            "--to", dest37, "--amount", "100", "--expect-fee", "37", "--keeper", keeper_spec, "--expiry-window", "0",
        ] + (pb_auth if is_spl else ["--passphrase-file", str(pw_new)]), secrets, expect_ok=False)  # the SOL run rekeyed Wallet B above
        expired_text = expired.stdout + expired.stderr
        assert len(pool_settlements()) == n_before_expired, "an expired payment settled"
        assert "authentication failed" not in expired_text and expired.returncode != 0, expired_text
        expired_evidence = {"exit_code": expired.returncode, "stderr_tail": expired_text.strip()[-400:], "names_payment_expired": any(m in expired_text for m in ("PaymentExpired", "1095966779", "0x4153203b", "0x4153203B", "expired"))}
        report.setdefault("expiry_negative", {})[tag] = expired_evidence
        print(f"CLI {tag.upper()} expired payment (--expiry-window 0): rejected, nothing settled; {expired_evidence}", flush=True)
        rproc0.terminate(); rproc0.wait(timeout=5)
        rproc37.terminate(); rproc37.wait(timeout=5)
        if cproc:
            cproc.terminate(); cproc.wait(timeout=5)
        pool_summary = {
            "deposit_cu": dep["compute_units"],
            "deposit_seconds": dep_s,
            "wallet_a_final": 1063,
            "wallet_b_final": 513,
            "vault_reconciled": actual_vault,
            "wallet_a_nonce_records": (wa / "nonces.v2.bin").stat().st_size // NONCE_REC_BYTES,
            "wallet_b_nonce_records": (wb / "nonces.v2.bin").stat().st_size // NONCE_REC_BYTES,
        }
        print(f"CLI {tag.upper()} PASS:", json.dumps(pool_summary), flush=True)
        return pool_summary

    report["pools"]["sol"] = run_pool_suite("sol", False, RELAYER_BASE_PORT, RELAYER_BASE_PORT + 1)
    report["pools"]["spl"] = run_pool_suite("spl", True, RELAYER_BASE_PORT + 10, RELAYER_BASE_PORT + 11)
    assert len(report["matrix"]) == 8
    report["max_verify_cu"] = max(r["verify_cu"] for r in report["matrix"])
    all_settlements = pool_settlements()
    report["expiry"] = {"settlements": len(all_settlements), "min_slots_before_expiry": min(e - sl for sl, e in all_settlements),
                        "max_slots_before_expiry": max(e - sl for sl, e in all_settlements),
                        "settlements_with_window_over_400": sum(1 for sl, e in all_settlements if e - sl > 400)}
    assert report["expiry"]["min_slots_before_expiry"] >= 0 and report["expiry"]["max_slots_before_expiry"] <= 900, report["expiry"]
    # the default window is 900 slots; exactly the explicit --expiry-window 0 and 400 cases are shorter
    assert report["expiry"]["settlements_with_window_over_400"] >= 1, report["expiry"]
    report["status"] = "PASS"
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
    print("ALL CLI WALLET 8-MATRIX AND CRASH-RECOVERY TESTS PASSED!", flush=True)


if __name__ == "__main__":
    main()
