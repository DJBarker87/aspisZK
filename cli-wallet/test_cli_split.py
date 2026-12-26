#!/usr/bin/env python3
"""Signed LiteSVM tests for payment splitting in `cli_wallet_v2` (client R13).

When no single note covers amount + fee but the notes together do, `transfer` and `withdraw` pay in
several ordinary one-input payments after one approval of the whole plan. Covered, on both the native
SOL pool and the legacy SPL pool, against the four V2-PIN-6 sBPF v3 ELFs with signature verification
and the 1,299,999-CU budget:

  1. transfer, fee 37, two parts           3. withdrawal, fee 37, two parts
  2. withdrawal, fee 0, three parts        4. transfer, fee 0, three parts
  5. approval: no `--approve-split` on a pipe sends nothing and prints the plan; `--no-split` and a
     balance that is too small keep the old refusal
  6. (SOL) a failure injected before part 2 stops cleanly: part 1 settled, the report names the
     remaining amount, a new payment is refused while the plan is unfinished, nothing is resent, and
     `resume-split` sends the remaining parts
  7. (SOL) crash recovery: SIGKILL after part 1 settled, and SIGKILL during part 1 before submission;
     `resume-split` completes the payment in both cases without paying twice

Every part is an ordinary one-input payment, so its compute units are those of a single payment; each
part's `verify_cu` is recorded and checked against the cap.
"""
import atexit, hashlib, json, os, pathlib, shutil, signal, struct, subprocess, sys, time, urllib.request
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
CAP = 1_299_999

RPC_PORT = int(os.environ.get("SPLIT_RPC_PORT", "29261"))
RELAYER_BASE_PORT = int(os.environ.get("SPLIT_RELAYER_PORT", "29262"))
COSIGNER_PORT = int(os.environ.get("SPLIT_COSIGNER_PORT", "29282"))
RPC_URL = f"http://127.0.0.1:{RPC_PORT}"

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


SECRETS = {}


def run_cli(args, binary=None, expect_ok=True, env_extra=None, timeout=600):
    env = os.environ.copy()
    if env_extra:
        env.update(env_extra)
    res = subprocess.run([binary or CLI_BIN] + args, capture_output=True, text=True, timeout=timeout, env=env,
                         stdin=subprocess.DEVNULL)
    combined = res.stdout + "\n" + res.stderr
    for label, s in SECRETS.items():
        assert s and s not in combined, f"LEAK of {label} in CLI output"
    if expect_ok and res.returncode != 0:
        raise RuntimeError(f"{args[0]} failed rc={res.returncode}: {res.stderr}\n{res.stdout}")
    if not expect_ok and res.returncode == 0:
        raise RuntimeError(f"{args[0]} unexpectedly succeeded: {res.stdout}")
    return res


def json_lines(text):
    out = []
    for line in text.splitlines():
        line = line.strip()
        if line.startswith("{"):
            try:
                out.append(json.loads(line))
            except ValueError:
                pass
    return out


def init_cli(store, extra):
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
    if rc != 0:
        raise RuntimeError(f"init failed rc={rc}: {''.join(err)}")
    return json.loads(out)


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


B58_ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def b58dec(s):
    n = 0
    for ch in s:
        n = n * 58 + B58_ALPHABET.index(ch)
    body = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return b"\x00" * (len(s) - len(s.lstrip("1"))) + body


def pool_settlements():
    """(settlement slot, expiry_slot) of every ASQ2 settlement on the Pool, oldest first."""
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
    pw_str = "aspis-cli-split-passphrase-" + os.urandom(8).hex()
    pw = priv / "pw"
    write_private_file(pw, (pw_str + "\n").encode())
    SECRETS["passphrase"] = pw_str
    SECRETS["rpc_url"] = RPC_URL
    pw_auth = ["--passphrase-file", str(pw)]
    rpc_file = priv / "rpc-url"
    write_private_file(rpc_file, (RPC_URL + "\n").encode())
    rpc_arg = f"@{rpc_file}"

    pool_hash = hashlib.sha256((V2_ELF_DIR / "aspis_pool.so").read_bytes()).hexdigest()
    ver_hash = hashlib.sha256((V2_ELF_DIR / "aspis_r1_cost_probe_program.so").read_bytes()).hexdigest()
    reg_hash = hashlib.sha256((AUX_ELF_DIR / "aspis_registry.so").read_bytes()).hexdigest()
    up_hash = hashlib.sha256((AUX_ELF_DIR / "aspis_upload.so").read_bytes()).hexdigest()
    assert (pool_hash, ver_hash, reg_hash, up_hash) == (PIN_POOL_SHA256, PIN_VERIFIER_SHA256, PIN_REGISTRY_SHA256, PIN_UPLOAD_SHA256)

    val_log = open(GATE_DIR / "validator.log", "w")
    PROCS.append(subprocess.Popen([
        str(SERVICE_BIN_DIR / "v2-litesvm-rpc"), "--listen", f"127.0.0.1:{RPC_PORT}",
        "--cu-limit", str(CAP), "--heap-size", "262144",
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

    setup_bin = str(SERVICE_BIN_DIR / "setup_v2")
    relayer_bin = str(SERVICE_BIN_DIR / "relayer_v2")
    cosigner_bin = str(SERVICE_BIN_DIR / "cosigner_v2")
    report = {"pool_elf_sha256": pool_hash, "verifier_elf_sha256": ver_hash, "plans": [], "failure_and_recovery": {}}

    def run_pool(tag, is_spl, rport0, rport37):
        run_dir = GATE_DIR / f"run-{tag}"
        (run_dir / "private").mkdir(mode=0o700, parents=True)
        for k in ("payer", "governance", "funding", "payout", "user"):
            shutil.copy2(priv / f"{k}.key", run_dir / "private" / f"{k}.key")
        subprocess.run([setup_bin, "setup"] + (["--spl"] if is_spl else []) + [
            "--rpc", RPC_URL, "--key-dir", str(run_dir / "private"), "--record-dir", str(run_dir / "public"),
            "--pool", POOL_ID, "--registry", REGISTRY_ID, "--verifier", VERIFIER_ID, "--upload", UPLOAD_ID,
            "--registry-hash", reg_hash, "--verifier-hash", ver_hash, "--expected-genesis", genesis, "--activation-delay", "12",
        ], check=True)
        demo = json.loads((run_dir / "public/demo.json").read_text())
        unit = demo["unit"]
        payout_pk = demo["payout_token_account"] if is_spl else str(keys["payout"].pubkey())
        rproc0, rurl0 = start_relayer(relayer_bin, f"{tag}-fee0", rport0, demo, priv, payout_pk, 0)
        rproc37, rurl37 = start_relayer(relayer_bin, f"{tag}-fee37", rport37, demo, priv, payout_pk, 37)
        curl = None
        cproc = None
        if is_spl:
            cproc, curl = start_cosigner(cosigner_bin, tag, COSIGNER_PORT, demo, priv)
        relayer = {0: rurl0, 37: rurl37}
        common = ["--pool", POOL_ID, "--mint", demo["mint"], "--registry", REGISTRY_ID,
                  "--verifier", VERIFIER_ID, "--upload", UPLOAD_ID, "--expected-genesis", genesis]
        kcfg = run_dir / "private" / f"keeper-{tag}.json"
        kcfg.write_text(json.dumps({
            "rpc_url": RPC_URL, "allow_loopback_http": True, "pool": POOL_ID, "mint": demo["mint"],
            "payer_key_path": str(run_dir / "private/payer.key"),
            "journal_path": str(run_dir / "private" / f"keeper-{tag}-journal.json"),
            "expected_genesis": genesis, "cu_limit": CAP, "cu_price_micro_lamports": 0, "confirm_timeout_ms": 60_000,
        }))
        keeper = ["--keeper", f"{SERVICE_BIN_DIR / 'keeper_v2'}:{kcfg}"]
        dests = {
            0: demo["dest1_token_account"] if is_spl else str(keys["fresh0"].pubkey()),
            37: demo["dest2_token_account"] if is_spl else str(keys["fresh37"].pubkey()),
        }
        wallets = {}

        def wallet(name):
            if name not in wallets:
                store = GATE_DIR / f"wallet-{tag}-{name}"
                wallets[name] = (store, init_cli(store, common + pw_auth))
            return wallets[name]

        def deposit(name, amount):
            store, _ = wallet(name)
            a = ["deposit", "--store", str(store), "--rpc", rpc_arg, "--payer", str(priv / "user.key"),
                 "--amount", str(amount), "--lane", "0"] + pw_auth
            if is_spl:
                a += ["--cosigner", curl, "--source-ata", demo["source_token_account"]]
            d = json.loads(run_cli(a).stdout)
            assert d["value"] == amount and d["compute_units"] <= CAP

        def total(name):
            store, _ = wallet(name)
            run_cli(["scan", "--store", str(store), "--rpc", rpc_arg] + pw_auth)
            b = json.loads(run_cli(["balance", "--store", str(store)] + pw_auth).stdout)
            t = b["display"]["totals"]
            return int(t[0]["value"]) if t else 0

        def dest_balance(addr):
            if is_spl:
                return int(rpc("getTokenAccountBalance", [addr, {"commitment": "finalized"}])["value"]["amount"]) // unit
            return rpc("getBalance", [addr, {"commitment": "finalized"}])["value"] // unit

        def spend_args(kind, name, fee, amount, to):
            store, _ = wallet(name)
            return [kind, "--store", str(store), "--rpc", rpc_arg, "--relayer", relayer[fee], "--to", to,
                    "--amount", str(amount), "--expect-fee", str(fee)] + keeper + pw_auth

        def check_plan(lines, kind, fee, amount, k):
            kind = "withdrawal" if kind == "withdraw" else kind
            plans = [l["split_plan"] for l in lines if "split_plan" in l and l["split_plan"]]
            assert len(plans) == 1, lines
            plan = plans[0]
            assert plan["kind"] == kind and plan["amount"] == amount and plan["fee_per_part"] == fee
            assert len(plan["parts"]) == k, plan
            assert sum(p["amount"] for p in plan["parts"]) == amount, plan
            assert plan["total_fees"] == fee * k, plan
            assert all(p["fee"] == fee and p["amount"] >= 1 for p in plan["parts"]), plan
            return plan

        def run_plan(label, kind, name, fee, deposits, amount, k, to, recipient=None):
            for d in deposits:
                deposit(name, d)
            before = total(name)
            assert before == sum(deposits), (before, deposits)
            rb = total(recipient) if recipient else dest_balance(to)
            n0 = len(pool_settlements())
            t0 = time.monotonic()
            res = run_cli(spend_args(kind, name, fee, amount, to if not recipient else wallet(recipient)[1]["address"]) + ["--approve-split"])
            wall = round(time.monotonic() - t0, 3)
            lines = json_lines(res.stdout)
            plan = check_plan(lines, kind, fee, amount, k)
            jk = "withdrawal" if kind == "withdraw" else kind
            parts = [l for l in lines if l.get("kind") == jk]
            assert len(parts) == k, lines
            assert [l["fee"] for l in parts] == [fee] * k
            assert all(l["proof_bytes"] == 65372 and l["verify_cu"] <= CAP for l in parts), parts
            assert lines[-1] == {"split_result": "complete", "parts": k}, lines[-1]
            assert len(pool_settlements()) == n0 + k
            assert total(name) == before - amount - fee * k, (total(name), before, amount, fee, k)
            after = total(recipient) if recipient else dest_balance(to)
            assert after == rb + amount, (after, rb, amount)
            report["plans"].append({
                "pool": tag, "case": label, "kind": kind, "fee": fee, "amount": amount, "parts": k,
                "part_amounts": [p["amount"] for p in plan["parts"]], "total_fees": plan["total_fees"],
                "verify_cu_per_part": [l["verify_cu"] for l in parts], "wall_seconds": wall,
            })
            print(f"CLI SPLIT {tag.upper()} {label}: {k} parts {[p['amount'] for p in plan['parts']]} fee {fee}, "
                  f"verify_cu {[l['verify_cu'] for l in parts]}, {wall}s", flush=True)
            return plan

        # 5. Approval and refusals, on a wallet whose largest note is below the amount.
        deposit("ref", 400)
        deposit("ref", 400)
        recip = wallet("recipient")[1]["address"]
        n0 = len(pool_settlements())
        no_split = run_cli(spend_args("transfer", "ref", 37, 600, recip) + ["--no-split"], expect_ok=False)
        assert "no unspent note with value >= 637" in no_split.stderr, no_split.stderr
        small = run_cli(spend_args("transfer", "ref", 37, 5000, recip), expect_ok=False)
        assert "no unspent note with value >=" in small.stderr and "split_plan" not in small.stdout
        unapproved = run_cli(spend_args("transfer", "ref", 37, 600, recip), expect_ok=False)  # stdin is not a terminal
        assert "--approve-split" in unapproved.stderr and "nothing was sent" in unapproved.stderr, unapproved.stderr
        shown = check_plan(json_lines(unapproved.stdout), "transfer", 37, 600, 2)
        assert shown["total_fees"] == 74
        assert len(pool_settlements()) == n0, "a payment was sent without approval"
        assert total("ref") == 800
        status = json.loads(run_cli(["split-status", "--store", str(wallet("ref")[0])] + pw_auth).stdout)
        assert status["split_plan"] is None, "an unapproved plan was saved"
        report["approval"] = {"pool": tag, "no_split_refused": True, "too_small_refused": True, "unapproved_sent_nothing": True}

        # 1-4. The four plans.
        run_plan("transfer-fee37-2parts", "transfer", "t37", 37, [400, 400], 600, 2, None, recipient="recipient")
        run_plan("withdraw-fee0-3parts", "withdraw", "w0", 0, [300, 300, 300], 700, 3, dests[0])
        run_plan("withdraw-fee37-2parts", "withdraw", "w37", 37, [500, 300], 600, 2, dests[37])
        run_plan("transfer-fee0-3parts", "transfer", "t0", 0, [200, 200, 200], 500, 3, None, recipient="recipient")

        if not is_spl:
            # 6. A failure before part 2 stops cleanly; resume-split sends the rest.
            for d in (200, 200, 200):
                deposit("fail", d)
            rb = total("recipient")
            n0 = len(pool_settlements())
            args = spend_args("transfer", "fail", 0, 500, recip) + ["--approve-split"]
            res = run_cli(args, binary=CLI_CRASH_BIN, expect_ok=False, env_extra={"ASPIS_CLI_TEST_SPLIT_FAIL_PART": "2"})
            lines = json_lines(res.stdout)
            plan = check_plan(lines, "transfer", 0, 500, 3)
            stopped = lines[-1]
            assert stopped["split_result"] == "stopped" and stopped["stopped_at_part"] == 2, stopped
            assert stopped["settled_parts"] == [1] and stopped["outcome_unknown_parts"] == []
            assert stopped["remaining_amount"] == 500 - plan["parts"][0]["amount"], (stopped, plan)
            assert "injected failure" in stopped["error"] and "Nothing is resent automatically" in stopped["next"]
            assert len(pool_settlements()) == n0 + 1
            assert total("recipient") == rb + plan["parts"][0]["amount"]
            st = json.loads(run_cli(["split-status", "--store", str(wallet("fail")[0])] + pw_auth).stdout)["split_plan"]
            assert [p["state"] for p in st["parts"]] == ["settled", "planned", "planned"], st
            assert st["remaining_amount"] == stopped["remaining_amount"]
            # No payment runs while the plan is unfinished, and a repeat of the command does not resend anything.
            blocked = run_cli(spend_args("transfer", "fail", 0, 50, recip) + ["--approve-split"], expect_ok=False)
            assert "unfinished" in blocked.stderr, blocked.stderr
            assert len(pool_settlements()) == n0 + 1
            resume = run_cli(["resume-split", "--store", str(wallet("fail")[0]), "--rpc", rpc_arg, "--relayer", rurl0, "--approve-split"]
                             + keeper + pw_auth)
            rl = json_lines(resume.stdout)
            assert rl[-1] == {"split_result": "complete", "parts": 3}, rl
            assert len(pool_settlements()) == n0 + 3
            assert total("recipient") == rb + 500
            assert total("fail") == 600 - 500
            assert json.loads(run_cli(["split-status", "--store", str(wallet("fail")[0])] + pw_auth).stdout)["split_plan"] is None
            report["failure_and_recovery"]["injected_failure_before_part_2"] = {
                "settled_before_stop": 1, "remaining_amount_reported": stopped["remaining_amount"], "resumed_to_completion": True}
            print("CLI SPLIT SOL failure before part 2: stopped cleanly, resumed", flush=True)

            # 7a. SIGKILL after part 1 settled (journal written), then resume.
            for d in (200, 200, 200):
                deposit("crash1", d)
            rb = total("recipient")
            n0 = len(pool_settlements())
            args = spend_args("transfer", "crash1", 0, 500, recip) + ["--approve-split"]
            res = run_cli(args, binary=CLI_CRASH_BIN, expect_ok=False, env_extra={"ASPIS_CLI_TEST_CRASH_POINT": "after_split_part_1"})
            assert res.returncode == -signal.SIGKILL, res.returncode
            assert len(pool_settlements()) == n0 + 1
            st = json.loads(run_cli(["split-status", "--store", str(wallet("crash1")[0])] + pw_auth).stdout)["split_plan"]
            assert [p["state"] for p in st["parts"]].count("settled") == 1 and st["remaining_amount"] < 500
            resume = run_cli(["resume-split", "--store", str(wallet("crash1")[0]), "--rpc", rpc_arg, "--relayer", rurl0, "--approve-split"]
                             + keeper + pw_auth)
            assert json_lines(resume.stdout)[-1] == {"split_result": "complete", "parts": 3}
            assert len(pool_settlements()) == n0 + 3
            assert total("recipient") == rb + 500 and total("crash1") == 100
            report["failure_and_recovery"]["sigkill_after_part_1"] = {"settled_before_crash": 1, "resumed_to_completion": True, "paid_twice": False}
            print("CLI SPLIT SOL SIGKILL after part 1: resumed, paid once", flush=True)

            # 7b. SIGKILL during part 1, after proving and before submission, then resume.
            for d in (200, 200, 200):
                deposit("crash2", d)
            rb = total("recipient")
            n0 = len(pool_settlements())
            args = spend_args("transfer", "crash2", 0, 500, recip) + ["--approve-split"]
            res = run_cli(args, binary=CLI_CRASH_BIN, expect_ok=False, env_extra={"ASPIS_CLI_TEST_CRASH_POINT": "after_reserve_before_submit"})
            assert res.returncode == -signal.SIGKILL, res.returncode
            assert len(pool_settlements()) == n0
            st = json.loads(run_cli(["split-status", "--store", str(wallet("crash2")[0])] + pw_auth).stdout)["split_plan"]
            assert [p["state"] for p in st["parts"]][0] == "submitted" and st["remaining_amount"] == 500
            resume = run_cli(["resume-split", "--store", str(wallet("crash2")[0]), "--rpc", rpc_arg, "--relayer", rurl0, "--approve-split"]
                             + keeper + pw_auth)
            assert json_lines(resume.stdout)[-1] == {"split_result": "complete", "parts": 3}
            assert len(pool_settlements()) == n0 + 3
            assert total("recipient") == rb + 500 and total("crash2") == 100
            report["failure_and_recovery"]["sigkill_before_submission_in_part_1"] = {"settled_before_crash": 0, "resumed_to_completion": True, "paid_twice": False}
            print("CLI SPLIT SOL SIGKILL before submission of part 1: resumed, paid once", flush=True)

            # abandon-split discards a journal.
            for d in (200, 200):
                deposit("aband", d)
            res = run_cli(spend_args("transfer", "aband", 0, 300, recip) + ["--approve-split"], binary=CLI_CRASH_BIN,
                          expect_ok=False, env_extra={"ASPIS_CLI_TEST_SPLIT_FAIL_PART": "1"})
            assert json_lines(res.stdout)[-1]["settled_parts"] == []
            ab = json.loads(run_cli(["abandon-split", "--store", str(wallet("aband")[0])] + pw_auth).stdout)
            assert ab == {"abandoned": True}
            assert json.loads(run_cli(["split-status", "--store", str(wallet("aband")[0])] + pw_auth).stdout)["split_plan"] is None

        for p in (rproc0, rproc37, cproc):
            if p:
                p.terminate()
                p.wait(timeout=5)

    run_pool("sol", False, RELAYER_BASE_PORT, RELAYER_BASE_PORT + 1)
    run_pool("spl", True, RELAYER_BASE_PORT + 10, RELAYER_BASE_PORT + 11)
    assert len(report["plans"]) == 8
    report["max_verify_cu_per_part"] = max(c for p in report["plans"] for c in p["verify_cu_per_part"])
    all_settlements = pool_settlements()
    report["expiry"] = {"settlements": len(all_settlements),
                        "min_slots_before_expiry": min(e - sl for sl, e in all_settlements),
                        "max_slots_before_expiry": max(e - sl for sl, e in all_settlements)}
    assert 0 <= report["expiry"]["min_slots_before_expiry"] and report["expiry"]["max_slots_before_expiry"] <= 900, report["expiry"]
    report["status"] = "PASS"
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
    print("ALL CLI SPLIT TESTS PASSED!", flush=True)


if __name__ == "__main__":
    main()
