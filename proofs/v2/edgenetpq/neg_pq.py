#!/usr/bin/env python3
"""V2-PIN-8-EDGENET-PQ payment negatives on chain against the all-ML-DSA-44 deployment.

usage: neg_pq.py WORK_DIR BIN_DIR NEG_RELAYER PQ_OPS_BIN RPC_URL_FILE GENESIS POOL REGISTRY VERIFIER UPLOAD CARRIER2 CARRIER_OLD OUT_JSON

On each pool (SOL, bump-241 SPL), a fresh wallet deposits 600 units, is scanned, and its store is
cloned three times. A 100-unit fee-0 transfer is attempted from each copy through relayer_v2_neg
(ML-DSA-44 v2 transactions, skipPreflight=true, optional ASPIS_NEG_CARRIER):
  expiry           --expiry-window 0 -> PaymentExpired (0x4153203B / 1095966779)
  wrong_carrier    ASPIS_NEG_CARRIER = ML-DSA-44 Carrier2 -> InvalidDeliveryCarrier (0x41532038 / 1095966776)
  old_noop_carrier ASPIS_NEG_CARRIER = legacy SPL Noop ID -> ProgramAccountNotFound

Master, eight lanes and vault are snapshotted before and after every rejection, and every failed
transaction is fetched at finalized commitment with maxSupportedTransactionVersion=2.
"""
import atexit, base64, hashlib, json, os, pathlib, shutil, subprocess, sys, time, urllib.request

W = pathlib.Path(sys.argv[1]).resolve()
BIN = pathlib.Path(sys.argv[2]).resolve()
NEG_RELAYER = pathlib.Path(sys.argv[3]).resolve()
PQ_OPS = pathlib.Path(sys.argv[4]).resolve()
RPC_FILE = pathlib.Path(sys.argv[5]).resolve()
GENESIS, POOL, REGISTRY, VERIFIER, UPLOAD, CARRIER2, CARRIER_OLD = sys.argv[6:13]
OUT = pathlib.Path(sys.argv[13]).resolve()
RPC_URL = RPC_FILE.read_text().strip()
CLI = str(BIN / "cli_wallet_v2")
PRIV = W / "private"
RUN = W / "negpq"
PROCS = []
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
    raise RuntimeError("rpc failed " + method)


def wfile(path, data: bytes):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)


def scrub(text):
    return text.replace(RPC_URL, "RPC_URL")


def pq_pubkey(name):
    return subprocess.run(
        [str(PQ_OPS), "pubkey", str(PRIV / f"{name}.key")],
        capture_output=True,
        text=True,
        check=True,
    ).stdout.strip()


def cli(args, expect_ok=True):
    t0 = time.monotonic()
    res = subprocess.run([CLI] + args, capture_output=True, text=True, timeout=900)
    wall = round(time.monotonic() - t0, 3)
    out = scrub(res.stdout + "\n" + res.stderr)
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
    assert rc == 0, "init failed"
    os.chmod(phrase, 0o600)
    return json.loads(out)


def start(binpath, cfgpath, port, env=None):
    log = open(RUN / f"{pathlib.Path(cfgpath).stem}.log", "w")
    e = dict(os.environ)
    if env:
        e.update(env)
    p = subprocess.Popen([str(binpath), str(cfgpath)], stdout=log, stderr=subprocess.STDOUT, env=e)
    PROCS.append(p)
    for _ in range(60):
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{port}/fees", timeout=2) as r:
                json.load(r)
                return f"http://127.0.0.1:{port}"
        except Exception:
            time.sleep(0.3)
    raise RuntimeError(f"{binpath} did not start")


def snapshot(keys):
    v = rpc("getMultipleAccounts", [keys, {"encoding": "base64", "commitment": "finalized"}])["value"]
    out = {}
    for k, a in zip(keys, v):
        out[k] = None if a is None else {"lamports": a["lamports"], "sha256": hashlib.sha256(base64.b64decode(a["data"][0])).hexdigest()}
    return out


def failed_sigs_since(master, before_sigs):
    sigs = rpc("getSignaturesForAddress", [master, {"commitment": "finalized", "limit": 50}])
    return [s for s in sigs if s["signature"] not in before_sigs]


def wait_sig_finalized(sig, timeout_s=90):
    deadline = time.monotonic() + timeout_s
    while time.monotonic() < deadline:
        st = rpc("getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st and st.get("confirmationStatus") == "finalized":
            return
        time.sleep(1.5)


def main():
    RUN.mkdir(exist_ok=True)
    report = {"label": "V2-PIN-8-EDGENET-PQ2 negatives", "pools": {}}
    pw = RUN / "pw"
    wfile(pw, b"edgenetpqneg-" + os.urandom(8).hex().encode() + b"\n")
    pa = ["--passphrase-file", str(pw)]
    rpc_arg = f"@{RPC_FILE}"
    for tag, is_spl in (("sol", False), ("spl", True)):
        demo = json.loads((W / f"rec-{tag}" / "demo.json").read_text())
        rep = {"cases": []}
        report["pools"][tag] = rep
        payout = demo["payout_token_account"] if is_spl else pq_pubkey("payout")
        base = 29460 if is_spl else 29450
        cfgs = {}
        for name, port, env in (
            ("normal", base, None),
            ("wrongcarrier", base + 1, {"ASPIS_NEG_CARRIER": CARRIER2}),
            ("oldnoop", base + 2, {"ASPIS_NEG_CARRIER": CARRIER_OLD}),
        ):
            cfg = RUN / f"negrelayer-{tag}-{name}.json"
            cfg.write_text(json.dumps({
                "listen": f"127.0.0.1:{port}", "rpc_url": RPC_URL, "allow_loopback_http": True,
                "funding_key_path": str(PRIV / "funding.key"),
                "pool": POOL, "mint": demo["mint"], "unit": demo["unit"],
                "registry_program": REGISTRY, "verifier": VERIFIER, "upload_program": UPLOAD,
                "payout_account": payout, "fee_table": [[demo["asset_id"], 0, 0]],
            }))
            cfgs[name] = start(NEG_RELAYER, cfg, port, env)
        curl = None
        if is_spl:
            cc = RUN / f"cosigner-{tag}.json"
            cc.write_text(json.dumps({
                "listen": f"127.0.0.1:{base + 9}", "rpc_url": RPC_URL, "allow_loopback_http": True,
                "deposit_sponsor_key_path": str(PRIV / "payer.key"),
                "pool": POOL, "mint": demo["mint"], "asset_id": demo["asset_id"], "unit": demo["unit"],
            }))
            curl = start(BIN / "cosigner_v2", cc, base + 9)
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
        wc, wd = RUN / f"wallet-{tag}-c", RUN / f"wallet-{tag}-d"
        init_random_wallet(wc, common + pa)
        idd = init_random_wallet(wd, common + pa)
        dep = ["deposit", "--store", str(wc), "--rpc", rpc_arg, "--payer", str(PRIV / "user.key"), "--amount", "600", "--lane", "0"] + pa
        if is_spl:
            dep += ["--cosigner", curl, "--source-ata", demo["source_token_account"]]
        js, wall, _, _ = cli(dep)
        rep["deposit_600"] = js
        wait_sig_finalized(js["signature"])
        cli(["scan", "--store", str(wc), "--rpc", rpc_arg] + pa)
        for _ in range(8):
            kres = subprocess.run([str(BIN / "keeper_v2"), "once", str(kcfg)], capture_output=True, text=True, timeout=300)
            kjs = json.loads((kres.stdout.strip().splitlines() or ["{}"])[-1] or "{}")
            if kjs.get("outcome") in ("finalized", "no_progress"):
                if "signature" in kjs:
                    wait_sig_finalized(kjs["signature"])
                break
            time.sleep(15)
        master = demo["pool_account"]
        prot = [master] + demo["lanes"] + [demo["vault"]]
        stores = {}
        for name in ("expiry", "wrong_carrier", "old_noop_carrier"):
            stores[name] = RUN / f"wallet-{tag}-c-{name}"
            if stores[name].exists():
                shutil.rmtree(stores[name])
            shutil.copytree(wc, stores[name])
        for name, relayer, window in (
            ("expiry", cfgs["normal"], "0"),
            ("wrong_carrier", cfgs["wrongcarrier"], "900"),
            ("old_noop_carrier", cfgs["oldnoop"], "900"),
        ):
            before = snapshot(prot)
            sigs_before = {s["signature"] for s in rpc("getSignaturesForAddress", [master, {"commitment": "finalized", "limit": 50}])}
            js, wall, rc, out = cli(["transfer", "--store", str(stores[name]), "--rpc", rpc_arg, "--relayer", relayer,
                                     "--to", idd["address"], "--amount", "100", "--expect-fee", "0",
                                     "--expiry-window", window, "--keeper", keeper] + pa, expect_ok=False)
            time.sleep(20)
            after = snapshot(prot)
            new = failed_sigs_since(master, sigs_before)
            row = {"case": name, "expiry_window": window, "cli_rc": rc, "cli_tail": out.strip().splitlines()[-1][:300] if out.strip() else "",
                   "wall_s": wall, "protected_unchanged": before == after, "new_signatures": []}
            for s in new:
                t = rpc("getTransaction", [s["signature"], {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 2}])
                tb = rpc("getTransaction", [s["signature"], {"encoding": "base64", "commitment": "finalized", "maxSupportedTransactionVersion": 2}])
                raw = base64.b64decode(tb["transaction"][0])
                keys = t["transaction"]["message"]["accountKeys"]
                prog = [keys[i["programIdIndex"]] for i in t["transaction"]["message"]["instructions"]]
                row["new_signatures"].append({
                    "signature": s["signature"], "version": t["version"], "wire_bytes": len(raw),
                    "err": t["meta"]["err"], "cu": t["meta"].get("computeUnitsConsumed"),
                    "slot": t["slot"], "programs": prog,
                })
            rep["cases"].append(row)
            print(tag, name, json.dumps(row)[:600], flush=True)
            OUT.write_text(json.dumps(report, indent=1))
        for p in PROCS:
            p.terminate()
        PROCS.clear()
        time.sleep(1)


if __name__ == "__main__":
    main()
