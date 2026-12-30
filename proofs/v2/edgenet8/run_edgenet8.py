#!/usr/bin/env python3
"""V2-PIN-8-EDGENET driver: real wallet payments (client R16 cli_wallet_v2 + relayer_v2 +
cosigner_v2 + keeper_v2) against the public Edgenet RPC, with throwaway keys.

Runs the exact EDGENET7 payment set on both SOL and bump-241 SPL pools (2,000 deposit, 500 fee-37
transfer, 400 fee-0 transfer, 200 fee-37 withdrawal, 150 fee-0 withdrawal, all with --expiry-window
900), plus watch-only aspisfvk2 wallet checks (export, init, issue-address, spend refusal, nullifier
spend detection on scan) and fresh empty-store recovery-phrase rescans.

usage: run_edgenet8.py WORK_DIR BIN_DIR AGAVE_BIN RPC_URL_FILE GENESIS POOL REGISTRY VERIFIER UPLOAD OUT_JSON
WORK_DIR holds private/{payer,governance,funding,payout,user}.key (32-byte seeds, 0600),
keys/*.json (agave keypairs), rec-sol/demo.json and rec-spl/demo.json.  Nothing here prints
the RPC URL or any key.
"""
import atexit, json, os, pathlib, shutil, subprocess, sys, time, urllib.request

W = pathlib.Path(sys.argv[1]).resolve()
BIN = pathlib.Path(sys.argv[2]).resolve()
AGAVE = pathlib.Path(sys.argv[3]).resolve()
RPC_FILE = pathlib.Path(sys.argv[4]).resolve()
GENESIS, POOL, REGISTRY, VERIFIER, UPLOAD = sys.argv[5:10]
OUT = pathlib.Path(sys.argv[10]).resolve()
RPC_URL = RPC_FILE.read_text().strip()
CLI = str(BIN / "cli_wallet_v2")
PRIV = W / "private"
RUN = W / "run8"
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


def keypub(name):
    return subprocess.run(
        [str(AGAVE / "solana-keygen"), "pubkey", str(W / "keys" / f"{name}.json")],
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
    report = {"label": "V2-PIN-8-EDGENET, not the proven pin", "domain_hex": DOMAIN_HEX, "pools": {}}
    pw_a = RUN / "pw_a"
    pw_b = RUN / "pw_b"
    pw_a_s = "edgenet8-passphrase-a-" + os.urandom(8).hex()
    pw_b_s = "edgenet8-passphrase-b-" + os.urandom(8).hex()
    wfile(pw_a, (pw_a_s + "\n").encode())
    wfile(pw_b, (pw_b_s + "\n").encode())
    secrets = (RPC_URL, pw_a_s, pw_b_s)
    rpc_arg = f"@{RPC_FILE}"

    for tag, is_spl in (("sol", False), ("spl", True)):
        demo = json.loads((W / f"rec-{tag}" / "demo.json").read_text())
        rep = {"demo_mint": demo["mint"], "asset_id": demo["asset_id"], "unit": demo["unit"], "ops": []}
        report["pools"][tag] = rep
        payout = demo["payout_token_account"] if is_spl else keypub("payout")
        d37 = demo["dest2_token_account"] if is_spl else keypub("dest37")
        d0 = demo["dest1_token_account"] if is_spl else keypub("dest0")
        port0, port37, cport = (29240, 29241, 29242) if is_spl else (29230, 29231, 29232)
        cfgs = {}
        for name, port, fee in (("fee0", port0, 0), ("fee37", port37, 37)):
            cfg = RUN / f"relayer-{tag}-{name}.json"
            cfg.write_text(json.dumps({
                "listen": f"127.0.0.1:{port}", "rpc_url": RPC_URL, "allow_loopback_http": True,
                "funding_key_path": str(PRIV / "funding.key"),
                "pool": POOL, "mint": demo["mint"], "unit": demo["unit"],
                "registry_program": REGISTRY, "verifier": VERIFIER, "upload_program": UPLOAD,
                "payout_account": payout, "fee_table": [[demo["asset_id"], fee, fee]],
            }))
            cfgs[name] = start("relayer_v2", cfg, port)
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
        ia, phrase_a = init_random_wallet(wa, common + pa)
        ib, phrase_b = init_random_wallet(wb, common + pb)
        assert ia.get("scheme") == "split-v1" and ia.get("note_format") == "v2-pin8", ia
        assert ib.get("scheme") == "split-v1" and ib.get("note_format") == "v2-pin8", ib
        rep["wallet_a_address_prefix"] = ia["address"][:16]
        rep["wallet_b_address_prefix"] = ib["address"][:16]
        rep["wallet_a_scheme"] = ia["scheme"]
        rep["wallet_a_note_format"] = ia["note_format"]

        def read_vault():
            if is_spl:
                return rpc("getTokenAccountBalance", [demo["vault"], {"commitment": "finalized"}])["value"]["amount"]
            return rpc("getBalance", [demo["vault"], {"commitment": "finalized"}])["value"]

        # Watch-only aspisfvk2 setup, address issuing, and spend refusal checks
        fvk_file = RUN / f"{tag}-a.fvk"
        cli(["export-fvk", "--store", str(wa), "--out-file", str(fvk_file)] + pa, secrets=secrets)
        os.chmod(fvk_file, 0o600)
        fvk_txt = fvk_file.read_text().strip()
        assert fvk_txt.startswith("aspisfvk2:"), "expected aspisfvk2 prefix"
        wa_fvk = RUN / f"wallet-{tag}-fvk"
        if wa_fvk.exists():
            shutil.rmtree(wa_fvk)
        fvk_init, _, _, _ = cli(["init", "--store", str(wa_fvk), "--fvk-file", str(fvk_file)] + common + pa, secrets=secrets)
        assert fvk_init.get("watch_only") is True and fvk_init.get("scheme") == "split-watch-fvk", fvk_init
        assert fvk_init["address"] == ia["address"], "watch-only FVK address mismatch"
        issued0, _, _, _ = cli(["issue-address", "--store", str(wa_fvk)] + pa, secrets=secrets)
        assert issued0.get("issue_index") == 0 and issued0["address"].startswith("aspis1"), issued0
        vault_pre_refusal = read_vault()
        _, _, rc_dep, _ = cli(["deposit", "--store", str(wa_fvk), "--rpc", rpc_arg, "--payer", str(PRIV / "user.key"), "--amount", "10", "--lane", "0"] + pa, expect_ok=False, secrets=secrets)
        _, _, rc_tr, _ = cli(["transfer", "--store", str(wa_fvk), "--rpc", rpc_arg, "--relayer", cfgs["fee0"], "--to", ib["address"], "--amount", "10", "--expect-fee", "0", "--keeper", keeper] + pa, expect_ok=False, secrets=secrets)
        _, _, rc_wd, _ = cli(["withdraw", "--store", str(wa_fvk), "--rpc", rpc_arg, "--relayer", cfgs["fee0"], "--to", d0, "--amount", "10", "--expect-fee", "0", "--keeper", keeper] + pa, expect_ok=False, secrets=secrets)
        assert rc_dep != 0 and rc_tr != 0 and rc_wd != 0, (rc_dep, rc_tr, rc_wd)
        assert read_vault() == vault_pre_refusal, "vault changed during watch-only refusal check"
        rep["watch_only_fvk"] = {
            "scheme": fvk_init["scheme"],
            "watch_only": fvk_init["watch_only"],
            "address_match": fvk_init["address"] == ia["address"],
            "issued_index": issued0["issue_index"],
            "issued_address_prefix": issued0["address"][:16],
            "issued_address_len": len(issued0["address"]),
            "refusals": {"deposit_rc": rc_dep, "transfer_rc": rc_tr, "withdraw_rc": rc_wd, "vault_unchanged": True},
        }

        def rec(name, js, wall):
            rep["ops"].append({"op": name, "wall_s": wall, "result": js})
            print(tag, name, json.dumps(js)[:400], flush=True)
            OUT.write_text(json.dumps(report, indent=1))

        dep = ["deposit", "--store", str(wa), "--rpc", rpc_arg, "--payer", str(PRIV / "user.key"), "--amount", "2000", "--lane", "0"] + pa
        if is_spl:
            dep += ["--cosigner", curl, "--source-ata", demo["source_token_account"]]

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

        js, wall, _, _ = cli(dep, secrets=secrets)
        rec("deposit_2000", js, wall)
        wait_sig_finalized(js["signature"])
        js, wall, _, _ = cli(["scan", "--store", str(wa), "--rpc", rpc_arg] + pa, secrets=secrets)
        rec("scan_a_after_deposit", js, wall)
        ensure_checkpoint("t37")
        js, wall, _, _ = cli(["transfer", "--store", str(wa), "--rpc", rpc_arg, "--relayer", cfgs["fee37"], "--to", ib["address"],
                              "--amount", "500", "--expect-fee", "37", "--expiry-window", EXPIRY_WINDOW, "--keeper", keeper] + pa, secrets=secrets)
        rec("transfer_fee37_500", js, wall)
        wait_account_finalized(js["settlement"]["marker"])
        ensure_checkpoint("t0")
        js, wall, _, _ = cli(["transfer", "--store", str(wa), "--rpc", rpc_arg, "--relayer", cfgs["fee0"], "--to", ib["address"],
                              "--amount", "400", "--expect-fee", "0", "--expiry-window", EXPIRY_WINDOW, "--keeper", keeper] + pa, secrets=secrets)
        rec("transfer_fee0_400", js, wall)
        wait_account_finalized(js["settlement"]["marker"])
        js, wall, _, _ = cli(["balance", "--store", str(wa)] + pa, secrets=secrets)
        rec("balance_a", js, wall)
        js, wall, _, _ = cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + pb, secrets=secrets)
        rec("scan_b_received", js, wall)
        ensure_checkpoint("w37")
        js, wall, _, _ = cli(["withdraw", "--store", str(wb), "--rpc", rpc_arg, "--relayer", cfgs["fee37"], "--to", d37,
                              "--amount", "200", "--expect-fee", "37", "--expiry-window", EXPIRY_WINDOW, "--keeper", keeper] + pb, secrets=secrets)
        rec("withdraw_fee37_200", js, wall)
        wait_account_finalized(js["settlement"]["marker"])
        ensure_checkpoint("w0")
        js, wall, _, _ = cli(["withdraw", "--store", str(wb), "--rpc", rpc_arg, "--relayer", cfgs["fee0"], "--to", d0,
                              "--amount", "150", "--expect-fee", "0", "--expiry-window", EXPIRY_WINDOW, "--keeper", keeper] + pb, secrets=secrets)
        rec("withdraw_fee0_150", js, wall)
        wait_account_finalized(js["settlement"]["marker"])
        js, wall, _, _ = cli(["balance", "--store", str(wb)] + pb, secrets=secrets)
        rec("balance_b", js, wall)
        a_final, wall, _, _ = cli(["scan", "--store", str(wa), "--rpc", rpc_arg] + pa, secrets=secrets)
        rec("scan_a_final", a_final, wall)

        # Watch-only aspisfvk2 scan: must recover exact unspent 1,063 and detect both spends by nullifier
        fvk_scan, wall, _, _ = cli(["scan", "--store", str(wa_fvk), "--rpc", rpc_arg] + pa, secrets=secrets)
        rec("watch_only_fvk_scan", fvk_scan, wall)
        assert fvk_scan["totals"] == a_final["totals"] == [{"asset": demo["asset_id"], "value": "1063"}], (fvk_scan["totals"], a_final["totals"])
        assert spent_count(fvk_scan) == spent_count(a_final) == 2, (spent_count(fvk_scan), spent_count(a_final))
        assert fvk_scan.get("spent_status") == "tracked by nullifier (full viewing key)", fvk_scan.get("spent_status")
        rep["watch_only_fvk"]["scan_totals"] = fvk_scan["totals"]
        rep["watch_only_fvk"]["spent_notes"] = spent_count(fvk_scan)
        rep["watch_only_fvk"]["spent_status"] = fvk_scan.get("spent_status")
        rep["watch_only_fvk"]["skipped_payloads"] = fvk_scan.get("skipped_payloads", 0)

        # Fresh rescan from empty stores with the 24-word recovery phrases.
        ra, rb = RUN / f"rescan-{tag}-a", RUN / f"rescan-{tag}-b"
        for rdir in (ra, rb):
            if rdir.exists():
                shutil.rmtree(rdir)
        ira, _, _, _ = cli(["init", "--store", str(ra), "--mode", "random", "--phrase-file", str(phrase_a)] + common + pa, secrets=secrets)
        irb, _, _, _ = cli(["init", "--store", str(rb), "--mode", "random", "--phrase-file", str(phrase_b)] + common + pb, secrets=secrets)
        assert ira["address"] == ia["address"] and irb["address"] == ib["address"]
        js, wall, _, _ = cli(["scan", "--store", str(ra), "--rpc", rpc_arg] + pa, secrets=secrets)
        rec("rescan_a_empty_store", js, wall)
        assert js["totals"] == [{"asset": demo["asset_id"], "value": "1063"}] and spent_count(js) == 2
        js, wall, _, _ = cli(["scan", "--store", str(rb), "--rpc", rpc_arg] + pb, secrets=secrets)
        rec("rescan_b_empty_store", js, wall)
        assert js["totals"] == [{"asset": demo["asset_id"], "value": "513"}] and spent_count(js) == 2

        # Destination and vault balances.
        if is_spl:
            for n, a in (("dest37", d37), ("dest0", d0), ("vault", demo["vault"])):
                rep[n + "_raw"] = rpc("getTokenAccountBalance", [a, {"commitment": "finalized"}])["value"]["amount"]
        else:
            for n, a in (("dest37", d37), ("dest0", d0), ("vault", demo["vault"])):
                rep[n + "_lamports"] = rpc("getBalance", [a, {"commitment": "finalized"}])["value"]
        OUT.write_text(json.dumps(report, indent=1))
        for p in PROCS:
            p.terminate()
        PROCS.clear()
        time.sleep(1)


if __name__ == "__main__":
    main()
