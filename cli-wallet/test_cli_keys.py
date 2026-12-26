#!/usr/bin/env python3
"""Signed LiteSVM end-to-end tests for the R10 key hierarchy in `cli_wallet_v2`.

Usage: test_cli_keys.py GATE_DIR V2_ELF_DIR AUX_ELF_DIR NOOP_SO SERVICE_BIN_DIR CLI_BIN OUT_JSON

Runs against the four pinned V2-PIN-5 ELFs (sigverify on, 1,299,999 CU, 262,144-byte heap), one
native-SOL pool, a fee-0 relayer and the keeper. All keys are generated per run.

Covered:
 1. random-seed mode: phrase shown once, wrong confirmation word aborts with nothing stored,
    deposits go to fresh addresses (distinct on-chain owner keys), transfers, change recovery,
    restore from the 24-word phrase on a fresh store recovers every note across derived addresses
    and the address counter;
 2. Solflare + password mode: weak password refused, create/restore round trip, wrong password
    yields a different wallet that sees nothing;
 3. signature-only (key file) accounts keep opening and `migrate` sweeps them to a new-mode account;
 4. incoming viewing key: watch-only store shows received notes (deposits, incoming transfer,
    change), cannot deposit or spend;
 5. unknown-outcome guard: after a submission with unknown outcome new payments are refused until
    a scan shows the nullifier spent or the output lane moved.
"""
import atexit, hashlib, json, os, pathlib, shutil, stat, subprocess, sys, time, urllib.request
from solders.keypair import Keypair

POOL_ID = "5PjDJaGfSPJj4tFzMRCiuuAasKg5n8dJKXKenhuwZexx"
REGISTRY_ID = "5bV6jUfhDHCQVA1WfKBUnXUsboJgoKgkzkKcxr3joew5"
VERIFIER_ID = "5jKh25biPsnrmLWXXuqKNH2Q67j69T4Q7Zew5c8wJKaV"
UPLOAD_ID = "9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5"
NOOP_ID = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV"
PIN = {
    "aspis_pool.so": "74863c578f1540bac3dc79c7c8a798a07fda93dcb5c1b74b90993026d5892486",
    "aspis_r1_cost_probe_program.so": "e164995bde7cf163ab94bff7224abd0a6b7167e751c59fdd2c60314c8b0373ed",
    "aspis_registry.so": "0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328",
    "aspis_upload.so": "cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f",
}
RPC_PORT = int(os.environ.get("CLI_RPC_PORT", "29261"))
RELAYER_PORT = int(os.environ.get("CLI_RELAYER_PORT", "29262"))
RPC_URL = f"http://127.0.0.1:{RPC_PORT}"

GATE_DIR = pathlib.Path(sys.argv[1]).resolve()
V2_ELF_DIR = pathlib.Path(sys.argv[2]).resolve()
AUX_ELF_DIR = pathlib.Path(sys.argv[3]).resolve()
NOOP_SO = pathlib.Path(sys.argv[4]).resolve()
SERVICE_BIN_DIR = pathlib.Path(sys.argv[5]).resolve()
CLI_BIN = str(pathlib.Path(sys.argv[6]).resolve())
OUT_JSON = pathlib.Path(sys.argv[7]).resolve()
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


def wpf(path, data: bytes):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)


SECRETS = {}


def leak_check(text):
    for label, s in SECRETS.items():
        assert s and s not in text, f"LEAK of {label}"


def cli(args, ok=True, stdin=None):
    res = subprocess.run([CLI_BIN] + args, capture_output=True, text=True, timeout=300, input=stdin)
    leak_check(res.stdout + "\n" + res.stderr)
    if ok and res.returncode != 0:
        raise RuntimeError(f"{args[0]} failed rc={res.returncode}: {res.stderr}\n{res.stdout}")
    if not ok and res.returncode == 0:
        raise RuntimeError(f"{args[0]} unexpectedly succeeded: {res.stdout}")
    return res


def cli_json(args, **kw):
    return json.loads(cli(args, **kw).stdout)


def init_random(store, common, auth, phrase_path, wrong_word=False):
    """`init` in the default mode, answering the three backup-confirmation prompts like a user
    who has copied the phrase from `phrase_path` (written by `--phrase-out-file`)."""
    p = subprocess.Popen(
        [CLI_BIN, "init", "--store", str(store), "--phrase-out-file", str(phrase_path)] + common + auth,
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
    )
    err_lines = []
    first = True
    while True:
        line = p.stderr.readline()
        if not line:
            break
        err_lines.append(line)
        if line.startswith("Confirm backup: type word #"):
            n = int(line.split("#")[1].rstrip(":\n"))
            words = pathlib.Path(phrase_path).read_text().split()
            w = words[n - 1]
            if wrong_word and first:
                w = "zzzz"
            first = False
            p.stdin.write(w + "\n")
            p.stdin.flush()
    out = p.stdout.read()
    rc = p.wait()
    text = out + "".join(err_lines)
    leak_check(text)
    phrase = pathlib.Path(phrase_path).read_text().strip() if pathlib.Path(phrase_path).exists() else ""
    if phrase:
        assert phrase not in text, "backup phrase leaked to stdout/stderr in file mode"
    return rc, out, phrase


def main():
    t0 = time.monotonic()
    if GATE_DIR.exists():
        raise FileExistsError(GATE_DIR)
    GATE_DIR.mkdir(parents=True)
    priv = GATE_DIR / "keys"
    priv.mkdir(mode=0o700)
    keys = {}
    for name in ("payer", "governance", "funding", "payout", "user", "solflare", "legacy"):
        seed = os.urandom(32)
        wpf(priv / f"{name}.key", seed)
        keys[name] = Keypair.from_seed(seed)
    pw_str = "aspis-keys-test-unlock-" + os.urandom(8).hex()
    wpf(priv / "pw", (pw_str + "\n").encode())
    SECRETS.update({"unlock_pw": pw_str})
    auth = ["--passphrase-file", str(priv / "pw")]
    rpc_file = priv / "rpc-url"
    wpf(rpc_file, (RPC_URL + "\n").encode())
    rpc_arg = f"@{rpc_file}"

    for name, h in PIN.items():
        d = V2_ELF_DIR if name in ("aspis_pool.so", "aspis_r1_cost_probe_program.so") else AUX_ELF_DIR
        assert hashlib.sha256((d / name).read_bytes()).hexdigest() == h, name

    log = open(GATE_DIR / "validator.log", "w")
    PROCS.append(subprocess.Popen([
        str(SERVICE_BIN_DIR / "v2-litesvm-rpc"), "--listen", f"127.0.0.1:{RPC_PORT}",
        "--cu-limit", "1299999", "--heap-size", "262144",
        "--program", f"{POOL_ID}:{V2_ELF_DIR / 'aspis_pool.so'}",
        "--program", f"{VERIFIER_ID}:{V2_ELF_DIR / 'aspis_r1_cost_probe_program.so'}",
        "--program", f"{REGISTRY_ID}:{AUX_ELF_DIR / 'aspis_registry.so'}",
        "--program", f"{UPLOAD_ID}:{AUX_ELF_DIR / 'aspis_upload.so'}",
        "--program", f"{NOOP_ID}:{NOOP_SO}",
    ], stdout=log, stderr=subprocess.STDOUT))
    for _ in range(100):
        try:
            if rpc("getHealth") == "ok":
                break
        except Exception:
            time.sleep(0.2)
    genesis = rpc("getGenesisHash")
    for name in ("payer", "funding", "user"):
        wait_finalized(rpc("requestAirdrop", [str(keys[name].pubkey()), 50 * 10**9]))
    reg_hash, ver_hash = PIN["aspis_registry.so"], PIN["aspis_r1_cost_probe_program.so"]

    run_dir = GATE_DIR / "run"
    (run_dir / "private").mkdir(mode=0o700, parents=True)
    for k in ("payer", "governance", "funding", "payout", "user"):
        shutil.copy2(priv / f"{k}.key", run_dir / "private" / f"{k}.key")
    subprocess.run([
        str(SERVICE_BIN_DIR / "setup_v2"), "setup",
        "--rpc", RPC_URL, "--key-dir", str(run_dir / "private"), "--record-dir", str(run_dir / "public"),
        "--pool", POOL_ID, "--registry", REGISTRY_ID, "--verifier", VERIFIER_ID, "--upload", UPLOAD_ID,
        "--registry-hash", reg_hash, "--verifier-hash", ver_hash, "--expected-genesis", genesis, "--activation-delay", "12",
    ], check=True)
    demo = json.loads((run_dir / "public/demo.json").read_text())
    asset = demo["asset_id"]

    def start_relayer(port):
        cfg = GATE_DIR / f"relayer-{port}.json"
        cfg.write_text(json.dumps({
            "listen": f"127.0.0.1:{port}", "rpc_url": RPC_URL, "allow_loopback_http": True,
            "funding_key_path": str(priv / "funding.key"),
            "pool": POOL_ID, "mint": demo["mint"], "unit": demo["unit"],
            "registry_program": REGISTRY_ID, "verifier": VERIFIER_ID, "upload_program": UPLOAD_ID,
            "payout_account": str(keys["payout"].pubkey()), "fee_table": [[asset, 0, 0]],
        }))
        p = subprocess.Popen([str(SERVICE_BIN_DIR / "relayer_v2"), str(cfg)],
                             stdout=open(GATE_DIR / f"relayer-{port}.log", "w"), stderr=subprocess.STDOUT)
        PROCS.append(p)
        for _ in range(60):
            try:
                with urllib.request.urlopen(f"http://127.0.0.1:{port}/fees", timeout=2) as r:
                    json.load(r)
                return f"http://127.0.0.1:{port}"
            except Exception:
                time.sleep(0.2)
        raise RuntimeError("relayer did not start")

    relayer = start_relayer(RELAYER_PORT)
    kcfg = run_dir / "private" / "keeper.json"
    kcfg.write_text(json.dumps({
        "rpc_url": RPC_URL, "allow_loopback_http": True, "pool": POOL_ID, "mint": demo["mint"],
        "payer_key_path": str(run_dir / "private/payer.key"),
        "journal_path": str(run_dir / "private/keeper-journal.json"),
        "expected_genesis": genesis, "cu_limit": 1_299_999, "cu_price_micro_lamports": 0, "confirm_timeout_ms": 60_000,
    }))
    keeper = f"{SERVICE_BIN_DIR / 'keeper_v2'}:{kcfg}"
    common = ["--pool", POOL_ID, "--mint", demo["mint"], "--registry", REGISTRY_ID,
              "--verifier", VERIFIER_ID, "--upload", UPLOAD_ID, "--expected-genesis", genesis]
    payer = str(priv / "user.key")

    def deposit(store, amount, lane=None, extra=None):
        a = ["deposit", "--store", str(store), "--rpc", rpc_arg, "--payer", payer, "--amount", str(amount)]
        if lane is not None:
            a += ["--lane", str(lane)]
        return cli_json(a + auth + (extra or []))

    def scan(store):
        return cli_json(["scan", "--store", str(store), "--rpc", rpc_arg] + auth)

    def total(d):
        for t in d["totals"]:
            if t["asset"] == asset:
                return int(t["value"])
        return 0

    def transfer(store, to, amount, rel=None):
        return cli_json(["transfer", "--store", str(store), "--rpc", rpc_arg, "--relayer", rel or relayer,
                         "--to", to, "--amount", str(amount), "--expect-fee", "0", "--keeper", keeper] + auth)

    def pool_deposit_owner_keys():
        """Owner keys of every AS2D deposit instruction on chain (public data)."""
        out = []
        alpha = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"

        def un58(s):
            n = 0
            for ch in s:
                n = n * 58 + alpha.index(ch)
            b = n.to_bytes((n.bit_length() + 7) // 8, "big")
            return b"\x00" * (len(s) - len(s.lstrip("1"))) + b

        master = json.loads((run_dir / "public/demo.json").read_text()).get("pool_account")
        sigs = rpc("getSignaturesForAddress", [master, {"commitment": "finalized", "limit": 1000}])
        for row in sigs:
            tx = rpc("getTransaction", [row["signature"], {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}])
            keys_ = tx["transaction"]["message"]["accountKeys"]
            for ix in tx["transaction"]["message"]["instructions"]:
                if keys_[ix["programIdIndex"]] != POOL_ID:
                    continue
                raw = un58(ix["data"])
                if raw[:4] == b"AS2D" and len(raw) >= 64:
                    out.append(raw)
        return out

    report = {"checks": {}}
    chk = report["checks"]

    # ---- 1. random-seed mode ------------------------------------------------------------------
    wa = GATE_DIR / "wallet-a"
    rc, _, _ = init_random(wa, common, auth, GATE_DIR / "a.phrase", wrong_word=True)
    assert rc != 0 and not wa.exists() or not (wa / "identity.enc").exists(), "wrong confirmation must store nothing"
    chk["wrong_confirmation_word_stores_nothing"] = True
    if wa.exists():
        shutil.rmtree(wa)
    (GATE_DIR / "a.phrase").unlink(missing_ok=True)
    rc, out, phrase_a = init_random(wa, common, auth, GATE_DIR / "a.phrase")
    assert rc == 0, out
    pa = json.loads(out)
    SECRETS["phrase_a"] = phrase_a
    assert len(phrase_a.split()) == 24 and pa["mode"] == "random" and pa["scheme"] == "tree-v1"
    assert stat.S_IMODE((GATE_DIR / "a.phrase").stat().st_mode) == 0o600
    for f in ("identity.enc", "witness-store.enc"):
        raw = (wa / f).read_bytes()
        for w in (b"master", b"xwing_seed", b"change_key", phrase_a.encode()):
            assert w not in raw
    chk["random_mode_init_and_phrase_file_0600"] = True

    wb = GATE_DIR / "wallet-b"
    rc, out, phrase_b = init_random(wb, common, auth, GATE_DIR / "b.phrase")
    assert rc == 0
    pb = json.loads(out)

    dep1 = deposit(wa, 1000, lane=0)
    dep2 = deposit(wa, 2000, lane=1)
    assert dep1["compute_units"] <= 1_299_999 and dep2["compute_units"] <= 1_299_999
    sa = scan(wa)
    assert total(sa) == 3000, sa
    ds = pool_deposit_owner_keys()
    a1 = cli_json(["address", "--store", str(wa), "--index", "1"] + auth)
    a2 = cli_json(["address", "--store", str(wa), "--index", "2"] + auth)
    assert a1["owner"] != a2["owner"] and a1["owner"] != pa["owner"] and a2["owner"] != pa["owner"]
    blobs = b"".join(ds)
    assert bytes.fromhex(a1["owner"]) in blobs and bytes.fromhex(a2["owner"]) in blobs, "deposits must use addresses 1 and 2"
    assert bytes.fromhex(pa["owner"]) not in blobs, "address 0 (the published address) is never a deposit owner"
    chk["deposits_use_distinct_fresh_addresses"] = True

    # transfer A -> B (500): change lands under a per-change key, B receives at address 0
    tr = transfer(wa, pb["address"], 500)
    assert tr["proof_bytes"] == 65372 and tr["verify_cu"] <= 1_299_999
    assert total(scan(wa)) == 2500
    assert total(scan(wb)) == 500
    chk["transfer_and_change_recovered"] = {"verify_cu": tr["verify_cu"], "proof_seconds": tr["proof_seconds"]}

    # fresh-device rescan from the phrase only
    wa2 = GATE_DIR / "wallet-a-restored"
    cli(["init", "--store", str(wa2), "--phrase-file", str(GATE_DIR / "a.phrase")] + common + auth)
    ra = scan(wa2)
    assert total(ra) == 2500, ra
    na = cli_json(["new-address", "--store", str(wa2)] + auth)
    assert na["index"] == 3, na
    same = cli_json(["address", "--store", str(wa2)] + auth)
    assert same["address"] == pa["address"]
    chk["restore_from_phrase_recovers_all_notes_and_address_counter"] = {"balance": 2500, "next_address": na["index"]}

    # restored wallet can spend (change under a per-change key): A2 -> B 100
    tr2 = transfer(wa2, pb["address"], 100)
    assert total(scan(wa2)) == 2400 and total(scan(wb)) == 600
    chk["restored_wallet_spends"] = True

    # ---- 2. Solflare + password -------------------------------------------------------------------
    weak = priv / "weak.pw"
    wpf(weak, b"correct horse battery staple\n")
    ws = GATE_DIR / "wallet-sf"
    cli(["init", "--store", str(ws), "--mode", "solflare-password", "--key-file", str(priv / "solflare.key"),
         "--wallet-password-file", str(weak)] + common + auth, ok=False)
    assert not (ws / "identity.enc").exists()
    chk["weak_password_refused"] = True
    strong = priv / "strong.pw"
    wpf(strong, b"legal winner thank year wave sausage\n")
    SECRETS["wallet_password"] = "legal winner thank year wave sausage"
    sfa = ["--mode", "solflare-password", "--key-file", str(priv / "solflare.key"), "--wallet-password-file", str(strong)]
    psf = cli_json(["init", "--store", str(ws)] + sfa + common + auth)
    assert psf["mode"] == "solflare-password" and psf["scheme"] == "tree-v1"
    deposit(ws, 700, lane=2)
    assert total(scan(ws)) == 700
    ws2 = GATE_DIR / "wallet-sf-restored"
    psf2 = cli_json(["restore", "--store", str(ws2)] + sfa + common + auth)
    assert psf2["address"] == psf["address"]
    assert total(scan(ws2)) == 700
    wrong = priv / "wrong.pw"
    ws3 = GATE_DIR / "wallet-sf-wrong"
    wpf(wrong, b"legal winner thank year wave useful\n")
    pw3 = cli_json(["init", "--store", str(ws3), "--mode", "solflare-password", "--key-file", str(priv / "solflare.key"),
                    "--wallet-password-file", str(wrong)] + common + auth)
    assert pw3["address"] != psf["address"]
    assert total(scan(ws3)) == 0
    chk["solflare_password_roundtrip_and_wrong_password_sees_nothing"] = True

    # ---- 3. signature-only account and migrate -------------------------------------------------
    wl = GATE_DIR / "wallet-legacy"
    pl = cli_json(["init", "--store", str(wl), "--mode", "signature-only", "--key-file", str(priv / "legacy.key")] + common + auth)
    assert pl["scheme"] == "legacy"
    cli(["new-address", "--store", str(wl)] + auth, ok=False)
    cli(["address", "--store", str(wl), "--index", "1"] + auth, ok=False)
    deposit(wl, 900, lane=3)
    assert total(scan(wl)) == 900
    mig = json.loads(cli(["migrate", "--store", str(wl), "--rpc", rpc_arg, "--relayer", relayer, "--to", psf["address"],
                    "--expect-fee", "0", "--keeper", keeper] + auth).stdout.strip().splitlines()[-1])
    assert mig["migrated_notes"] == 1
    assert total(scan(wl)) == 0
    assert total(scan(ws)) == 1600, "new-mode account holds the swept legacy note"
    chk["signature_only_opens_and_migrates"] = {"swept": 900}

    # ---- 4. incoming viewing key -------------------------------------------------------------------
    ivk_path = GATE_DIR / "a.ivk"
    cli(["export-ivk", "--store", str(wa2), "--owners", "8", "--out-file", str(ivk_path)] + auth)
    assert stat.S_IMODE(ivk_path.stat().st_mode) == 0o600
    ivk = ivk_path.read_text().strip()
    assert ivk.startswith("aspisivk1:")
    SECRETS["ivk"] = ivk
    ww = GATE_DIR / "wallet-watch"
    pw_ = cli_json(["init", "--store", str(ww), "--ivk-file", str(ivk_path)] + common + auth)
    assert pw_["watch_only"] is True and pw_["address"] == pa["address"]
    wscan = scan(ww)
    assert wscan["spent_status"].startswith("unknown")
    a_notes = {n["commitment"] for n in scan(wa2)["notes"] if n["spent"] is False}
    w_notes = {n["commitment"]: n for n in wscan["notes"]}
    assert a_notes <= set(w_notes), "watch-only wallet must show every unspent received note"
    assert len(w_notes) > len(a_notes), "it also lists spent notes (status unknown)"
    # incoming transfer after export: B -> A address 0, visible to the watch-only wallet
    transfer(wb, pa["address"], 50)
    wafter = scan(ww)
    new = [n for n in wafter["notes"] if n["commitment"] not in w_notes]
    assert len(new) == 1 and new[0]["value"] == 50, new
    assert total(scan(wa2)) == 2450
    after = 2450
    for bad in (["deposit", "--store", str(ww), "--rpc", rpc_arg, "--payer", payer, "--amount", "10"],
                ["transfer", "--store", str(ww), "--rpc", rpc_arg, "--relayer", relayer, "--to", pb["address"],
                 "--amount", "10", "--expect-fee", "0", "--keeper", keeper]):
        r = cli(bad + auth, ok=False)
        assert "watch-only" in r.stderr
    raw = (ww / "identity.enc").read_bytes() + (ww / "witness-store.enc").read_bytes()
    assert b"master" not in raw
    chk["viewing_key_watch_only_shows_notes_and_cannot_spend"] = {"watch_balance": after}

    # ---- 5. unknown-outcome guard ------------------------------------------------------------------
    import threading
    from http.server import BaseHTTPRequestHandler, HTTPServer

    class Flaky(BaseHTTPRequestHandler):
        """Serves the real relayer's /fees, then fails every submission with HTTP 500 after reading it."""
        def log_message(self, *a):
            pass

        def do_GET(self):
            with urllib.request.urlopen(relayer + self.path, timeout=10) as r:
                body = r.read()
            self.send_response(200)
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def do_POST(self):
            n = int(self.headers.get("Content-Length", "0"))
            self.rfile.read(n)
            self.send_response(500)
            self.send_header("Content-Length", "0")
            self.end_headers()

    flaky_srv = HTTPServer(("127.0.0.1", RELAYER_PORT + 40), Flaky)
    threading.Thread(target=flaky_srv.serve_forever, daemon=True).start()
    dead = f"http://127.0.0.1:{RELAYER_PORT + 40}"
    r = cli(["transfer", "--store", str(wa2), "--rpc", rpc_arg, "--relayer", dead, "--to", pb["address"],
             "--amount", "10", "--expect-fee", "0", "--keeper", keeper] + auth, ok=False)
    assert "outcome unknown" in r.stderr or "relayer" in r.stderr, r.stderr
    r2 = cli(["transfer", "--store", str(wa2), "--rpc", rpc_arg, "--relayer", relayer, "--to", pb["address"],
              "--amount", "10", "--expect-fee", "0", "--keeper", keeper] + auth, ok=False)
    assert "outcome unknown" in r2.stderr, r2.stderr
    bal = cli_json(["balance", "--store", str(wa2)] + auth)
    assert bal["pending_spends"] == 1
    chk["second_payment_blocked_while_outcome_unknown"] = True
    # Advance every lane (public deposits); once the scan shows the pending lane moved, payments resume.
    for lane in range(8):
        deposit(wb, 5, lane=lane)
    tr3 = transfer(wa2, pb["address"], 10)
    assert tr3["verify_cu"] <= 1_299_999
    assert cli_json(["balance", "--store", str(wa2)] + auth)["pending_spends"] == 0
    chk["payment_resumes_after_lane_advance"] = True

    # ---- 6. outgoing recovery, full viewing key, issued addresses, disclosure --------------------
    live = scan(wa2)
    live_total = total(live)
    hist_live = cli_json(["history", "--store", str(wa2)] + auth)
    sent_amounts = sorted(r["amount"] for r in hist_live["outgoing"])
    assert sent_amounts == [10, 100, 500], hist_live["outgoing"]
    assert all(r["payee_source"] == "local-record" or r["payee_source"] == "candidate" for r in hist_live["outgoing"])

    # (a) fresh restore from the phrase: sent history from seed + chain, no local record
    wa3 = GATE_DIR / "wallet-a-restored2"
    cli(["init", "--store", str(wa3), "--phrase-file", str(GATE_DIR / "a.phrase")] + common + auth)
    scan(wa3)
    h0 = cli_json(["history", "--store", str(wa3)] + auth)
    assert sorted(r["amount"] for r in h0["outgoing"]) == [10, 100, 500], h0["outgoing"]
    assert all(r.get("payee") is None for r in h0["outgoing"]), "payees are not on chain: unnamed without candidates"
    payees = GATE_DIR / "payees.txt"
    payees.write_text(f"{pb['address']} bob\n")
    h1 = cli_json(["history", "--store", str(wa3), "--payee-file", str(payees)] + auth)
    assert [r["payee"] for r in h1["outgoing"]] == ["bob"] * 3, h1["outgoing"]
    assert all(r["payee_source"] == "candidate" for r in h1["outgoing"])
    wrong_pf = GATE_DIR / "payees2.txt"
    wrong_pf.write_text(f"{psf['address']} carol\n")
    h2 = cli_json(["history", "--store", str(wa3), "--payee-file", str(wrong_pf)] + auth)
    assert all(r.get("payee") is None for r in h2["outgoing"]), "a wrong candidate must not match"
    assert sorted(r["signature"] for r in h1["outgoing"]) == sorted(r["signature"] for r in hist_live["outgoing"])
    chk["outgoing_history_recovered_from_seed_and_chain"] = {"amounts": sent_amounts}

    # (b) full viewing key: sees spends and the full balance, cannot spend, cannot name payees
    fvk_path = GATE_DIR / "a.fvk"
    cli(["export-fvk", "--store", str(wa2), "--owners", "8", "--out-file", str(fvk_path)] + auth)
    assert stat.S_IMODE(fvk_path.stat().st_mode) == 0o600
    fvk = fvk_path.read_text().strip()
    assert fvk.startswith("aspisfvk1:")
    SECRETS["fvk"] = fvk
    cli(["export-fvk", "--store", str(ww), "--out-file", str(GATE_DIR / "x.fvk")] + auth, ok=False)  # IVK holder cannot mint one
    wf = GATE_DIR / "wallet-fvk"
    pf = cli_json(["init", "--store", str(wf), "--ivk-file", str(fvk_path)] + common + auth)
    assert pf["watch_only"] is True
    fscan = scan(wf)
    assert fscan["spent_status"].startswith("tracked"), fscan["spent_status"]
    assert total(fscan) == live_total, (total(fscan), live_total)
    iscan = scan(ww)
    assert total(iscan) > live_total, "an incoming key cannot see spends: it overcounts"
    fh = cli_json(["history", "--store", str(wf), "--payee-file", str(payees)] + auth)
    assert sorted(r["amount"] for r in fh["outgoing"]) == [10, 100, 500]
    assert all(r.get("payee") is None for r in fh["outgoing"]), "a full viewing key learns amounts, not payees"
    r = cli(["transfer", "--store", str(wf), "--rpc", rpc_arg, "--relayer", relayer, "--to", pb["address"],
             "--amount", "10", "--expect-fee", "0", "--keeper", keeper] + auth, ok=False)
    assert "watch-only" in r.stderr
    raw = (wf / "identity.enc").read_bytes() + (wf / "witness-store.enc").read_bytes()
    assert b"master" not in raw
    chk["full_viewing_key_tracks_spends_and_full_balance"] = {"balance": live_total, "ivk_overcount": total(iscan)}

    # (c) a watch-only host issues addresses; the spending wallet finds the payments
    i0 = cli_json(["issue-address", "--store", str(ww)] + auth)
    i1 = cli_json(["issue-address", "--store", str(ww)] + auth)
    assert (i0["issue_index"], i1["issue_index"]) == (0, 1) and i0["address"] != i1["address"]
    assert i0["address"] != pa["address"]
    cli(["issue-address", "--store", str(wa2)] + auth, ok=False)
    transfer(wb, i0["address"], 7)
    transfer(wb, i1["address"], 9)
    assert total(scan(wa2)) == live_total + 16, "issued-address payments are found by the spending wallet"
    wn = {n["value"]: n["commitment"] for n in scan(ww)["notes"]}
    assert {7, 9} <= set(wn)
    # spend the note paid to an issued address: its key resolves from the spending wallet's root
    onward = cli_json(["transfer", "--store", str(wa2), "--rpc", rpc_arg, "--relayer", relayer,
                       "--to", pb["address"], "--amount", "9", "--note-commitment", wn[9],
                       "--expect-fee", "0", "--keeper", keeper] + auth)
    assert onward["verify_cu"] <= 1_299_999
    chk["watch_host_issues_addresses_spending_wallet_finds_and_spends"] = True

    # (d) disclosure of one payment
    rec = [x for x in cli_json(["history", "--store", str(wa3), "--payee-file", str(payees)] + auth)["outgoing"] if x["amount"] == 100][0]
    pkg = GATE_DIR / "disclosure.json"
    cli(["disclose", "--store", str(wa3), "--signature", rec["signature"], "--payee-file", str(payees),
         "--payee-address", pb["address"], "--out-file", str(pkg)] + auth)
    ver = cli_json(["verify-disclosure", "--package", str(pkg), "--rpc", rpc_arg])
    assert ver["verified"] and ver["value"] == 100 and ver["payee_address_matches_owner"] is True
    assert ver["owner"] == pb["owner"]
    body = json.loads(pkg.read_text())
    assert set(body["note"]) == {"owner", "value", "asset", "salt"}
    for k in ("key", "nullifier", "change", "input", "master", "xwing_seed", "change_key"):
        assert k not in json.dumps(body), k
    bad = json.loads(pkg.read_text())
    bad["note"]["value"] = 101
    badp = GATE_DIR / "disclosure-bad.json"
    badp.write_text(json.dumps(bad))
    assert "reproduce" in cli(["verify-disclosure", "--package", str(badp), "--rpc", rpc_arg], ok=False).stderr
    other = json.loads(pkg.read_text())
    other["signature"] = [x for x in h1["outgoing"] if x["amount"] == 500][0]["signature"]
    otherp = GATE_DIR / "disclosure-other.json"
    otherp.write_text(json.dumps(other))
    assert cli(["verify-disclosure", "--package", str(otherp), "--rpc", rpc_arg], ok=False).returncode != 0
    cli(["verify-disclosure", "--package", str(pkg), "--rpc", rpc_arg, "--pool", "11111111111111111111111111111111"], ok=False)
    no_payee = GATE_DIR / "disclosure-nopayee.json"
    cli(["disclose", "--store", str(wa3), "--signature", rec["signature"], "--out-file", str(no_payee)] + auth, ok=False)
    chk["disclosure_verifies_one_payment_and_rejects_tampering"] = {"value": ver["value"]}

    report["max_verify_cu"] = max(tr["verify_cu"], tr2["verify_cu"], tr3["verify_cu"])
    report["status"] = "PASS"
    report["wall_s"] = round(time.monotonic() - t0, 1)
    OUT_JSON.write_text(json.dumps(report, indent=2))
    print("ALL R10 KEY-HIERARCHY CLI TESTS PASSED", flush=True)


if __name__ == "__main__":
    main()
