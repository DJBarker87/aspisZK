#!/usr/bin/env python3
"""V2-PIN-8-EDGENET-PQ round 2 driver: runs one SOL and one SPL deposit + transfer + withdrawal
on a pool where all five programs (Pool, Verifier, Registry, Upload, Carrier) are deployed under
the ML-DSA-44 upgrade authority, with every transaction fee-paid and signed by ML-DSA-44 v2 signers.

usage: run_edgenetpq2.py WORK_DIR BIN_DIR PQ_OPS_BIN RPC_URL_FILE GENESIS POOL REGISTRY VERIFIER UPLOAD OUT_JSON
"""
import atexit, json, os, pathlib, shutil, subprocess, sys, time, urllib.request

W = pathlib.Path(sys.argv[1]).resolve()
BIN = pathlib.Path(sys.argv[2]).resolve()
PQ_OPS = pathlib.Path(sys.argv[3]).resolve()
RPC_FILE = pathlib.Path(sys.argv[4]).resolve()
GENESIS, POOL, REGISTRY, VERIFIER, UPLOAD = sys.argv[5:10]
OUT = pathlib.Path(sys.argv[10]).resolve()
RPC_URL = RPC_FILE.read_text().strip()
CLI = str(BIN / "cli_wallet_v2")
PRIV = W / "private"
RUN = W / "runpq2"
PROCS = []
EXPIRY_WINDOW = "900"
DOMAIN_HEX = "8200b5a37070e66283f8e05197534257ec9abe2c80b761bb1b6167e681ed9d64"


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
    for k in range(6):
        try:
            body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
            req = urllib.request.Request(RPC_URL, body, {"Content-Type": "application/json"})
            with urllib.request.urlopen(req, timeout=60) as r:
                v = json.load(r)
            if "error" in v:
                raise RuntimeError(f"RPC {method}: {v['error']}")
            return v["result"]
        except RuntimeError:
            raise
        except Exception:
            time.sleep(1 + k)
    raise RuntimeError(f"RPC {method} failed")


def wfile(path, data: bytes):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)


def scrub(text, secrets=()):
    out = text.replace(RPC_URL, "RPC_URL")
    for s in secrets:
        if s:
            out = out.replace(s, "REDACTED")
    return out


def cli(args, expect_ok=True, secrets=()):
    t0 = time.monotonic()
    res = subprocess.run([CLI] + args, capture_output=True, text=True, timeout=900)
    wall = round(time.monotonic() - t0, 3)
    raw_all = res.stdout + "\n" + res.stderr
    for s in secrets:
        assert not s or s not in raw_all, "secret leaked in CLI output"
    out = scrub(raw_all, secrets)
    if expect_ok and res.returncode != 0:
        raise RuntimeError(f"cli {args[0]} rc={res.returncode}: {out[-2000:]}")
    last = res.stdout.strip().splitlines()[-1] if res.stdout.strip() else "{}"
    try:
        js = json.loads(last)
    except Exception:
        js = {}
    return js, wall, res.returncode, out


def init_random_wallet(store, extra):
    if store.exists():
        shutil.rmtree(store)
    phrase = pathlib.Path(str(store) + ".phrase")
    phrase.unlink(missing_ok=True)
    p = subprocess.Popen(
        [CLI, "init", "--store", str(store), "--mode", "random", "--phrase-out-file", str(phrase)] + extra,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    stderr_lines = []
    while True:
        line = p.stderr.readline()
        if not line:
            break
        stderr_lines.append(line)
        if line.startswith("Confirm backup: type word #"):
            n = int(line.split("#")[1].rstrip(":\n"))
            p.stdin.write(phrase.read_text().split()[n - 1] + "\n")
            p.stdin.flush()
    out = p.stdout.read()
    rc = p.wait()
    if rc != 0:
        raise RuntimeError(f"init failed rc={rc}: {''.join(stderr_lines)[-1000:]}")
    os.chmod(phrase, 0o600)
    return json.loads(out), phrase


def start(binname, cfgpath, port):
    log = open(RUN / f"{pathlib.Path(cfgpath).stem}.log", "w")
    p = subprocess.Popen([str(BIN / binname), str(cfgpath)], stdout=log, stderr=subprocess.STDOUT)
    PROCS.append(p)
    for _ in range(60):
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{port}/fees", timeout=2) as r:
                json.load(r)
                return f"http://127.0.0.1:{port}"
        except Exception:
            time.sleep(0.3)
    raise RuntimeError(f"{binname} did not start")


def pq_pubkey(name):
    return subprocess.run(
        [str(PQ_OPS), "pubkey", str(PRIV / f"{name}.key")],
        capture_output=True,
        text=True,
        check=True,
    ).stdout.strip()


def wait_account_finalized(addr, timeout_s=90):
    deadline = time.monotonic() + timeout_s
    while time.monotonic() < deadline:
        v = rpc("getAccountInfo", [addr, {"encoding": "base64", "commitment": "finalized"}])
        if v and v.get("value") is not None:
            return
        time.sleep(1.5)
    raise RuntimeError(f"account {addr} not finalized within {timeout_s}s")


def wait_sig_finalized(sig, timeout_s=90):
    deadline = time.monotonic() + timeout_s
    while time.monotonic() < deadline:
        st = rpc("getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st and st.get("confirmationStatus") == "finalized":
            if st.get("err") is not None:
                raise RuntimeError(f"sig {sig} failed: {st['err']}")
            return
        time.sleep(1.5)
    raise RuntimeError(f"sig {sig} not finalized within {timeout_s}s")


def spent_count(scan_js):
    return sum(1 for n in scan_js.get("notes", []) if n.get("status") == "spent" or n.get("spent"))


def main():
    RUN.mkdir(exist_ok=True)
    report = {"label": "V2-PIN-8-EDGENET-PQ2 (all-ML-DSA-44 programs)", "domain_hex": DOMAIN_HEX, "pools": {}}
    pw_a = RUN / "pw_a"
    pw_b = RUN / "pw_b"
    pw_a_s = "edgenetpq2-passphrase-a-" + os.urandom(8).hex()
    pw_b_s = "edgenetpq2-passphrase-b-" + os.urandom(8).hex()
    wfile(pw_a, (pw_a_s + "\n").encode())
    wfile(pw_b, (pw_b_s + "\n").encode())
    secrets = (RPC_URL, pw_a_s, pw_b_s)
    rpc_arg = f"@{RPC_FILE}"

    for tag, is_spl in (("sol", False), ("spl", True)):
        demo = json.loads((W / f"rec-{tag}" / "demo.json").read_text())
        rep = {"demo_mint": demo["mint"], "asset_id": demo["asset_id"], "unit": demo["unit"], "ops": []}
        report["pools"][tag] = rep
        payout = demo["payout_token_account"] if is_spl else pq_pubkey("payout")
        d37 = demo["dest2_token_account"] if is_spl else pq_pubkey("dest37")
        port37, cport = (29441, 29442) if is_spl else (29431, 29432)
        cfg = RUN / f"relayer-{tag}-fee37.json"
        cfg.write_text(json.dumps({
            "listen": f"127.0.0.1:{port37}", "rpc_url": RPC_URL, "allow_loopback_http": True,
            "funding_key_path": str(PRIV / "funding.key"),
            "pool": POOL, "mint": demo["mint"], "unit": demo["unit"],
            "registry_program": REGISTRY, "verifier": VERIFIER, "upload_program": UPLOAD,
            "payout_account": payout, "fee_table": [[demo["asset_id"], 37, 37]],
        }))
        rurl = start("relayer_v2", cfg, port37)
        curl = None
        if is_spl:
            cc = RUN / f"cosigner-{tag}.json"
            cc.write_text(json.dumps({
                "listen": f"127.0.0.1:{cport}", "rpc_url": RPC_URL, "allow_loopback_http": True,
                "deposit_sponsor_key_path": str(PRIV / "payer.key"),
                "pool": POOL, "mint": demo["mint"], "asset_id": demo["asset_id"], "unit": demo["unit"],
            }))
            curl = start("cosigner_v2", cc, cport)
        kcfg = RUN / f"keeper-{tag}.json"
        kcfg.write_text(json.dumps({
            "rpc_url": RPC_URL, "allow_loopback_http": True, "pool": POOL, "mint": demo["mint"],
            "payer_key_path": str(PRIV / "payer.key"),
            "journal_path": str(RUN / f"keeper-{tag}-journal.json"),
            "expected_genesis": GENESIS, "cu_limit": 1_299_999, "cu_price_micro_lamports": 0,
            "confirm_timeout_ms": 90_000,
        }))
        keeper = f"{BIN / 'keeper_v2'}:{kcfg}"
        common = [
            "--pool", POOL, "--mint", demo["mint"], "--registry", REGISTRY, "--verifier", VERIFIER,
            "--upload", UPLOAD, "--asset-id", str(demo["asset_id"]), "--unit", str(demo["unit"]),
            "--expected-genesis", GENESIS, "--domain-hex", DOMAIN_HEX,
        ]
        wa, wb = RUN / f"wallet-{tag}-a", RUN / f"wallet-{tag}-b"
        pa = ["--passphrase-file", str(pw_a)]
        pb = ["--passphrase-file", str(pw_b)]
        ia, _ = init_random_wallet(wa, common + pa)
        ib, _ = init_random_wallet(wb, common + pb)
        assert ia.get("scheme") == "split-v1" and ia.get("note_format") == "v2-pin8", ia
        assert ib.get("scheme") == "split-v1" and ib.get("note_format") == "v2-pin8", ib

        def rec(name, js, wall):
            rep["ops"].append({"op": name, "wall_s": wall, "result": js})
            print(tag, name, json.dumps(js)[:400], flush=True)
            OUT.write_text(json.dumps(report, indent=1))

        def ensure_checkpoint(label):
            for k in range(8):
                kt0 = time.monotonic()
                kres = subprocess.run([str(BIN / "keeper_v2"), "once", str(kcfg)], capture_output=True, text=True, timeout=300)
                kl = (kres.stdout.strip().splitlines() or ["{}"])[-1]
                try:
                    kjs = json.loads(kl)
                except Exception:
                    kjs = {"raw": scrub(kres.stdout + kres.stderr, secrets)[-500:]}
                rec(f"keeper_once_{label}_try{k}", kjs, round(time.monotonic() - kt0, 3))
                if kjs.get("outcome") in ("finalized", "no_progress"):
                    if "signature" in kjs:
                        wait_sig_finalized(kjs["signature"])
                    return
                time.sleep(15)
            raise RuntimeError("keeper did not reach a final outcome")

        dest37_before = (
            int(rpc("getTokenAccountBalance", [d37, {"commitment": "finalized"}])["value"]["amount"])
            if is_spl
            else int(rpc("getBalance", [d37, {"commitment": "finalized"}])["value"])
        )

        dep = ["deposit", "--store", str(wa), "--rpc", rpc_arg, "--payer", str(PRIV / "user.key"), "--amount", "2000", "--lane", "0"] + pa
        if is_spl:
            dep += ["--cosigner", curl, "--source-ata", demo["source_token_account"]]
        js, wall, _, _ = cli(dep, secrets=secrets)
        rec("deposit_2000", js, wall)
        wait_sig_finalized(js["signature"])
        js, wall, _, _ = cli(["scan", "--store", str(wa), "--rpc", rpc_arg] + pa, secrets=secrets)
        rec("scan_a_after_deposit", js, wall)
        ensure_checkpoint("t37")
        js, wall, _, _ = cli(["transfer", "--store", str(wa), "--rpc", rpc_arg, "--relayer", rurl, "--to", ib["address"],
                              "--amount", "500", "--expect-fee", "37", "--expiry-window", EXPIRY_WINDOW, "--keeper", keeper] + pa, secrets=secrets)
        rec("transfer_fee37_500", js, wall)
        wait_account_finalized(js["settlement"]["marker"])
        js, wall, _, _ = cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + pb, secrets=secrets)
        rec("scan_b_received", js, wall)
        assert js["totals"] == [{"asset": demo["asset_id"], "value": "500"}], js["totals"]
        ensure_checkpoint("w37")
        js, wall, _, _ = cli(["withdraw", "--store", str(wb), "--rpc", rpc_arg, "--relayer", rurl, "--to", d37,
                              "--amount", "200", "--expect-fee", "37", "--expiry-window", EXPIRY_WINDOW, "--keeper", keeper] + pb, secrets=secrets)
        rec("withdraw_fee37_200", js, wall)
        wait_account_finalized(js["settlement"]["marker"])
        a_final, wall, _, _ = cli(["scan", "--store", str(wa), "--rpc", rpc_arg] + pa, secrets=secrets)
        rec("scan_a_final", a_final, wall)
        b_final, wall, _, _ = cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + pb, secrets=secrets)
        rec("scan_b_final", b_final, wall)
        assert a_final["totals"] == [{"asset": demo["asset_id"], "value": "1463"}] and spent_count(a_final) == 1
        assert b_final["totals"] == [{"asset": demo["asset_id"], "value": "263"}] and spent_count(b_final) == 1

        dest37_after = (
            int(rpc("getTokenAccountBalance", [d37, {"commitment": "finalized"}])["value"]["amount"])
            if is_spl
            else int(rpc("getBalance", [d37, {"commitment": "finalized"}])["value"])
        )
        expected_delta = 200 * demo["unit"]
        assert dest37_after - dest37_before == expected_delta, (dest37_before, dest37_after, expected_delta)
        rep["dest37_delta"] = dest37_after - dest37_before
        if is_spl:
            rep["vault_raw"] = rpc("getTokenAccountBalance", [demo["vault"], {"commitment": "finalized"}])["value"]["amount"]
        else:
            rep["vault_lamports"] = rpc("getBalance", [demo["vault"], {"commitment": "finalized"}])["value"]
        OUT.write_text(json.dumps(report, indent=1))
        for p in PROCS:
            p.terminate()
        PROCS.clear()
        time.sleep(1)


if __name__ == "__main__":
    main()
