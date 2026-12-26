#!/usr/bin/env python3
"""V2-PIN-6-EDGENET driver: real wallet payments (cli_wallet_v2 + relayer_v2 + cosigner_v2 +
keeper_v2) against the public Edgenet RPC, with throwaway keys.  Client R12: every spend uses --expiry-window 900.  Adapted from the LiteSVM matrix
in docs/v2-128/cli-wallet/test_cli_wallet_matrix.py; here the pools were created by setup_v2
beforehand (record directories rec-sol and rec-spl hold demo.json).

usage: run_edgenet3.py WORK_DIR BIN_DIR AGAVE_BIN RPC_URL_FILE GENESIS POOL REGISTRY VERIFIER UPLOAD OUT_JSON
WORK_DIR holds private/{payer,governance,funding,payout,user}.key (32-byte seeds, 0600),
keys/*.json (agave keypairs), rec-sol/demo.json and rec-spl/demo.json.  Nothing here prints
the RPC URL or any key.
"""
import json, os, pathlib, subprocess, sys, time, urllib.request, shutil, atexit

W = pathlib.Path(sys.argv[1]).resolve()
BIN = pathlib.Path(sys.argv[2]).resolve()
AGAVE = pathlib.Path(sys.argv[3]).resolve()
RPC_FILE = pathlib.Path(sys.argv[4]).resolve()
GENESIS, POOL, REGISTRY, VERIFIER, UPLOAD = sys.argv[5:10]
OUT = pathlib.Path(sys.argv[10]).resolve()
RPC_URL = RPC_FILE.read_text().strip()
CLI = str(BIN / "cli_wallet_v2")
PRIV = W / "private"
RUN = W / "run6"
PROCS = []
EXPIRY_WINDOW = "900"


def cleanup():
    for p in reversed(PROCS):
        try:
            p.terminate(); p.wait(timeout=5)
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


def wfile(path, data: bytes):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)


def scrub(text):
    return text.replace(RPC_URL, "RPC_URL")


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
    return subprocess.run([str(AGAVE / "solana-keygen"), "pubkey", str(W / "keys" / f"{name}.json")],
                          capture_output=True, text=True, check=True).stdout.strip()


def main():
    RUN.mkdir(exist_ok=True)
    report = {"label": "V2-PIN-6-EDGENET, not the proven pin", "pools": {}}
    pw_a = RUN / "pw_a"; pw_b = RUN / "pw_b"
    wfile(pw_a, b"edgenet6-passphrase-a-" + os.urandom(8).hex().encode() + b"\n")
    wfile(pw_b, b"edgenet6-passphrase-b-" + os.urandom(8).hex().encode() + b"\n")
    seed_a = RUN / "seed_a.key"; seed_b = RUN / "seed_b.key"
    wfile(seed_a, os.urandom(32)); wfile(seed_b, os.urandom(32))
    rpc_arg = f"@{RPC_FILE}"
    for tag, is_spl in (("sol", False), ("spl", True)):
        demo = json.loads((W / f"rec-{tag}" / "demo.json").read_text())
        rep = {"demo_mint": demo["mint"], "asset_id": demo["asset_id"], "unit": demo["unit"], "ops": []}
        report["pools"][tag] = rep
        payout = demo["payout_token_account"] if is_spl else keypub("payout")
        port0, port37, cport = (29210, 29211, 29212) if is_spl else (29200, 29201, 29202)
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
            "confirm_timeout_ms": 60_000,
        }))
        keeper = f"{BIN / 'keeper_v2'}:{kcfg}"
        common = ["--pool", POOL, "--mint", demo["mint"], "--registry", REGISTRY, "--verifier", VERIFIER,
                  "--upload", UPLOAD, "--expected-genesis", GENESIS]
        wa, wb = RUN / f"wallet-{tag}-a", RUN / f"wallet-{tag}-b"
        pa = ["--passphrase-file", str(pw_a)]; pb = ["--passphrase-file", str(pw_b)]
        ia, _, _, _ = cli(["init", "--store", str(wa), "--key-file", str(seed_a)] + common + pa)
        ib, _, _, _ = cli(["init", "--store", str(wb), "--key-file", str(seed_b)] + common + pb)
        rep["wallet_a_address_prefix"] = ia["address"][:12]; rep["wallet_b_address_prefix"] = ib["address"][:12]

        def rec(name, js, wall):
            rep["ops"].append({"op": name, "wall_s": wall, "result": js})
            print(tag, name, json.dumps(js)[:400], flush=True)
            OUT.write_text(json.dumps(report, indent=1))

        dep = ["deposit", "--store", str(wa), "--rpc", rpc_arg, "--payer", str(PRIV / "user.key"), "--amount", "2000", "--lane", "0"] + pa
        if is_spl:
            dep += ["--cosigner", curl, "--source-ata", demo["source_token_account"]]
        def ensure_checkpoint(label):
            # Run the keeper until its outcome is final (Edgenet finalises in about ten seconds,
            # so the CLI's single keeper call can return before the checkpoint is final).
            for k in range(8):
                kt0 = time.monotonic()
                kres = subprocess.run([str(BIN / "keeper_v2"), "once", str(kcfg)], capture_output=True, text=True, timeout=300)
                kl = (kres.stdout.strip().splitlines() or ["{}"])[-1]
                try:
                    kjs = json.loads(kl)
                except Exception:
                    kjs = {"raw": scrub(kres.stdout + kres.stderr)[-500:]}
                rec(f"keeper_once_{label}_try{k}", kjs, round(time.monotonic() - kt0, 3))
                if kjs.get("outcome") in ("finalized", "no_progress"):
                    return
                time.sleep(15)
            raise RuntimeError("keeper did not reach a final outcome")

        js, wall, _, _ = cli(dep); rec("deposit_2000", js, wall)
        js, wall, _, _ = cli(["scan", "--store", str(wa), "--rpc", rpc_arg] + pa); rec("scan_a_after_deposit", js, wall)
        ensure_checkpoint("t37")
        js, wall, _, _ = cli(["transfer", "--store", str(wa), "--rpc", rpc_arg, "--relayer", cfgs["fee37"], "--to", ib["address"],
                              "--amount", "500", "--expect-fee", "37", "--expiry-window", EXPIRY_WINDOW, "--keeper", keeper] + pa); rec("transfer_fee37_500", js, wall)
        ensure_checkpoint("t0")
        js, wall, _, _ = cli(["transfer", "--store", str(wa), "--rpc", rpc_arg, "--relayer", cfgs["fee0"], "--to", ib["address"],
                              "--amount", "400", "--expect-fee", "0", "--expiry-window", EXPIRY_WINDOW, "--keeper", keeper] + pa); rec("transfer_fee0_400", js, wall)
        js, wall, _, _ = cli(["balance", "--store", str(wa)] + pa); rec("balance_a", js, wall)
        js, wall, _, _ = cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + pb); rec("scan_b_received", js, wall)
        d37 = demo["dest2_token_account"] if is_spl else keypub("dest37")
        d0 = demo["dest1_token_account"] if is_spl else keypub("dest0")
        ensure_checkpoint("w37")
        js, wall, _, _ = cli(["withdraw", "--store", str(wb), "--rpc", rpc_arg, "--relayer", cfgs["fee37"], "--to", d37,
                              "--amount", "200", "--expect-fee", "37", "--expiry-window", EXPIRY_WINDOW, "--keeper", keeper] + pb); rec("withdraw_fee37_200", js, wall)
        ensure_checkpoint("w0")
        js, wall, _, _ = cli(["withdraw", "--store", str(wb), "--rpc", rpc_arg, "--relayer", cfgs["fee0"], "--to", d0,
                              "--amount", "150", "--expect-fee", "0", "--expiry-window", EXPIRY_WINDOW, "--keeper", keeper] + pb); rec("withdraw_fee0_150", js, wall)
        js, wall, _, _ = cli(["balance", "--store", str(wb)] + pb); rec("balance_b", js, wall)
        js, wall, _, _ = cli(["scan", "--store", str(wa), "--rpc", rpc_arg] + pa); rec("scan_a_final", js, wall)
        # Fresh rescan from empty stores with the same identity seeds.
        ra, rb = RUN / f"rescan-{tag}-a", RUN / f"rescan-{tag}-b"
        cli(["init", "--store", str(ra), "--key-file", str(seed_a)] + common + pa)
        cli(["init", "--store", str(rb), "--key-file", str(seed_b)] + common + pb)
        js, wall, _, _ = cli(["scan", "--store", str(ra), "--rpc", rpc_arg] + pa); rec("rescan_a_empty_store", js, wall)
        js, wall, _, _ = cli(["scan", "--store", str(rb), "--rpc", rpc_arg] + pb); rec("rescan_b_empty_store", js, wall)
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
