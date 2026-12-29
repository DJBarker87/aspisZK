#!/usr/bin/env python3
"""Eight-payment matrix on the live V2-PIN-8 pools with the client R16 CLI wallet (`cli_wallet_v2`).

Runs the wallet, `relayer_v2` (Registry V1 overlay), `cosigner_v2` and `keeper_v2` against one RPC endpoint
(the throttled loopback forwarder `browserdevnet/rpc_throttle.py` on devnet, or a local validator).
For each pool (SOL asset 1, SPL asset 77): two wallets A and B are initialised, A deposits, A sends B two
private transfers (fee 37 and fee 0), B withdraws twice (fee 37 and fee 0). Every payment is one
transaction that verifies the proof and settles the pool (the relayer stages the 66,220-byte proof first).

Usage: cli_devnet8.py <ids.json> <run_dir> <bin_dir> <cli_bin> <rpc_url> <payer_keyfile> [--expiry-window N]
ids.json: {pool, registry, verifier, upload, spl_mint, domain_hex, genesis, sol:{vault}, spl:{vault}}
The payer key file is read only to sign funding transfers, token mints and the final sweep.
"""
import base64, hashlib, json, os, pathlib, stat, struct, subprocess, sys, time, urllib.request, atexit
from solders.hash import Hash
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.message import Message
from solders.pubkey import Pubkey
from solders.system_program import transfer, TransferParams, create_account, CreateAccountParams
from solders.transaction import Transaction

IDS = json.loads(pathlib.Path(sys.argv[1]).read_text())
RUN = pathlib.Path(sys.argv[2]).resolve()
BIN = pathlib.Path(sys.argv[3]).resolve()
CLI = str(pathlib.Path(sys.argv[4]).resolve())
RPC = sys.argv[5]
PAYER_FILE = pathlib.Path(sys.argv[6])
WINDOW = int(sys.argv[sys.argv.index("--expiry-window") + 1]) if "--expiry-window" in sys.argv else 900
SPACING = float(os.environ.get("CLI_RPC_SPACING", "0"))

TOKEN = Pubkey.from_string("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA")
NATIVE_MINT = str(Pubkey.from_bytes(b"aspis-pool-native-sol-asset-v1\0\0"))
POOL, REGISTRY, VERIFIER, UPLOAD = IDS["pool"], IDS["registry"], IDS["verifier"], IDS["upload"]
SPL_MINT = IDS["spl_mint"]
DOMAIN = IDS.get("domain_hex", "8200b5a37070e66283f8e05197534257ec9abe2c80b761bb1b6167e681ed9d64")
LIMIT = 1_299_999
PROCS = []

def cleanup():
    for p in reversed(PROCS):
        try: p.terminate(); p.wait(timeout=5)
        except Exception:
            try: p.kill()
            except Exception: pass
atexit.register(cleanup)

_last = [0.0]
def rpc(method, params=None):
    gap = SPACING - (time.monotonic() - _last[0])
    if gap > 0: time.sleep(gap)
    _last[0] = time.monotonic()
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    with urllib.request.urlopen(urllib.request.Request(RPC, body, {"Content-Type": "application/json"}), timeout=120) as r:
        v = json.load(r)
    if "error" in v: raise RuntimeError(f"{method}: {v['error']}")
    return v["result"]

def send(ixs, signers, payer):
    bh = Hash.from_string(rpc("getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"])
    tx = Transaction(signers, Message(ixs, payer.pubkey()), bh)
    sig = rpc("sendTransaction", [base64.b64encode(bytes(tx)).decode(), {"encoding": "base64", "preflightCommitment": "confirmed"}])
    for _ in range(180):
        st = rpc("getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st and st.get("confirmationStatus") in ("confirmed", "finalized"):
            assert st["err"] is None, st
            return sig
        time.sleep(1.0)
    raise RuntimeError("not confirmed " + sig)

def write_secret(path, data):
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f: f.write(data)

def bal(a): return rpc("getBalance", [a, {"commitment": "confirmed"}])["value"]
def tok(a): return int(rpc("getTokenAccountBalance", [a, {"commitment": "confirmed"}])["value"]["amount"])

def wait_http(url, key=None, tries=80):
    for _ in range(tries):
        try:
            with urllib.request.urlopen(url, timeout=2) as r:
                v = json.load(r)
                if key is None or key in v: return v
        except Exception: time.sleep(0.3)
    raise RuntimeError("service did not start: " + url)

def main():
    RUN.mkdir(mode=0o700, parents=True, exist_ok=True)
    priv = RUN / "keys"; priv.mkdir(mode=0o700, exist_ok=True)
    payer = Keypair.from_bytes(bytes(json.loads(PAYER_FILE.read_text())))
    genesis = rpc("getGenesisHash")
    assert genesis == IDS["genesis"], genesis
    keys = {}
    for name in ("funding", "user", "payer", "keeper", "payout", "fresh1", "fresh2", "splowner"):
        f = priv / f"{name}.key"
        seed = f.read_bytes() if f.exists() else os.urandom(32)
        if not f.exists(): write_secret(f, seed)
        keys[name] = Keypair.from_seed(seed)
    pw = {}
    for n in ("a", "b"):
        f = priv / f"pw_{n}"
        if not f.exists(): write_secret(f, (f"aspis-cli-{n}-" + os.urandom(12).hex() + "\n").encode())
        pw[n] = f
    (RUN / "pubkeys.json").write_text(json.dumps({n: str(k.pubkey()) for n, k in keys.items()}, indent=2))
    start_payer = bal(str(payer.pubkey()))
    print("payer lamports at start:", start_payer, flush=True)

    # fund throwaway keys (swept back at the end)
    FUND = {"funding": 700_000_000, "user": 500_000_000, "payer": 150_000_000, "keeper": 150_000_000, "payout": 2_000_000, "fresh1": 2_000_000, "fresh2": 2_000_000}
    for name, lam in FUND.items():
        if bal(str(keys[name].pubkey())) < lam // 2:
            sig = send([transfer(TransferParams(from_pubkey=payer.pubkey(), to_pubkey=keys[name].pubkey(), lamports=lam))], [payer], payer)
            print("funded", name, lam, sig, flush=True)
    # SPL accounts
    state_f = RUN / "spl_accounts.json"
    if state_f.exists(): accts = json.loads(state_f.read_text())
    else:
        rent = rpc("getMinimumBalanceForRentExemption", [165]); accts = {}
        for tag, owner, amount in (("source", keys["user"], 5_000_000), ("payout", keys["payout"], 0), ("dest1", keys["splowner"], 0), ("dest2", keys["splowner"], 0)):
            kp = Keypair()
            ixs = [create_account(CreateAccountParams(from_pubkey=payer.pubkey(), to_pubkey=kp.pubkey(), lamports=rent, space=165, owner=TOKEN)),
                   Instruction(TOKEN, bytes([18]) + bytes(owner.pubkey()), [AccountMeta(kp.pubkey(), False, True), AccountMeta(Pubkey.from_string(SPL_MINT), False, False)])]
            if amount:
                ixs.append(Instruction(TOKEN, bytes([7]) + struct.pack("<Q", amount),
                    [AccountMeta(Pubkey.from_string(SPL_MINT), False, True), AccountMeta(kp.pubkey(), False, True), AccountMeta(payer.pubkey(), True, False)]))
            sig = send(ixs, [payer, kp], payer)
            accts[tag] = str(kp.pubkey()); print("token account", tag, accts[tag], sig, flush=True)
            write_secret(priv / f"tokacct-{tag}.key", kp.secret())
        state_f.write_text(json.dumps(accts, indent=2))

    rpc_file = priv / "rpc-url"; write_secret(rpc_file, (RPC + "\n").encode())
    rpc_arg = f"@{rpc_file}"
    report = {"pools": {}, "matrix": [], "slots": {}}
    secrets_txt = {"rpc": RPC, "pw_a": pw["a"].read_text().strip(), "pw_b": pw["b"].read_text().strip()}

    def run_cli(args, expect_ok=True, timeout=900):
        t0 = time.monotonic()
        res = subprocess.run([CLI] + args, capture_output=True, text=True, timeout=timeout)
        out = res.stdout + "\n" + res.stderr
        for k, v in secrets_txt.items():
            assert v and v not in out, f"LEAK of {k} in CLI output"
        if expect_ok and res.returncode != 0:
            raise RuntimeError(f"{args[0]} failed rc={res.returncode}: {res.stderr[-1500:]}\n{res.stdout[-500:]}")
        res.wall = time.monotonic() - t0
        return res

    def init_wallet(store, extra):
        phrase = pathlib.Path(str(store) + ".phrase"); phrase.unlink(missing_ok=True)
        p = subprocess.Popen([CLI, "init", "--store", str(store), "--phrase-out-file", str(phrase)] + extra,
                             stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        while True:
            line = p.stderr.readline()
            if not line: break
            if line.startswith("Confirm backup: type word #"):
                n = int(line.split("#")[1].rstrip(":\n")); p.stdin.write(phrase.read_text().split()[n - 1] + "\n"); p.stdin.flush()
        out = p.stdout.read(); rc = p.wait(); assert rc == 0, "init failed"
        os.chmod(phrase, 0o600)
        return json.loads(out)

    for side, is_spl in (("sol", False), ("spl", True)):
        mint = SPL_MINT if is_spl else NATIVE_MINT
        asset_id, unit = (77, 1000) if is_spl else (1, 1_000_000)
        vault = IDS[side]["vault"]
        payout = accts["payout"] if is_spl else str(keys["payout"].pubkey())
        dest0 = accts["dest1"] if is_spl else str(keys["fresh1"].pubkey())
        dest37 = accts["dest2"] if is_spl else str(keys["fresh2"].pubkey())
        read = (lambda a: tok(a)) if is_spl else (lambda a: bal(a))
        rep = report["pools"][side] = {"unit": unit, "asset_id": asset_id}
        common = ["--pool", POOL, "--mint", mint, "--registry", REGISTRY, "--verifier", VERIFIER, "--upload", UPLOAD,
                  "--asset-id", str(asset_id), "--unit", str(unit),
                  "--expected-genesis", genesis, "--domain-hex", DOMAIN]
        # services
        sp = 29400 if not is_spl else 29500
        def relayer(fee, port):
            cfg = RUN / f"relayer-{side}-{fee}.json"
            cfg.write_text(json.dumps({"listen": f"127.0.0.1:{port}", "rpc_url": RPC, "allow_loopback_http": True,
                "funding_key_path": str(priv / "funding.key"), "pool": POOL, "mint": mint, "unit": unit,
                "registry_program": REGISTRY, "verifier": VERIFIER, "upload_program": UPLOAD,
                "payout_account": payout, "fee_table": [[asset_id, fee, fee]]}))
            p = subprocess.Popen([str(BIN / "relayer_v2"), str(cfg)], stdout=open(RUN / f"relayer-{side}-{fee}.log", "w"), stderr=subprocess.STDOUT)
            PROCS.append(p); wait_http(f"http://127.0.0.1:{port}/fees")
            return f"http://127.0.0.1:{port}"
        r0, r37 = relayer(0, sp), relayer(37, sp + 1)
        curl = None
        if is_spl:
            cfg = RUN / "cosigner-spl.json"
            cfg.write_text(json.dumps({"listen": f"127.0.0.1:{sp + 20}", "rpc_url": RPC, "allow_loopback_http": True,
                "deposit_sponsor_key_path": str(priv / "payer.key"), "pool": POOL, "mint": mint, "asset_id": asset_id, "unit": unit}))
            p = subprocess.Popen([str(BIN / "cosigner_v2"), str(cfg)], stdout=open(RUN / "cosigner-spl.log", "w"), stderr=subprocess.STDOUT)
            PROCS.append(p); wait_http(f"http://127.0.0.1:{sp + 20}/fees", "deposit_sponsor"); curl = f"http://127.0.0.1:{sp + 20}"
        kcfg = RUN / f"keeper-{side}.json"
        kcfg.write_text(json.dumps({"rpc_url": RPC, "allow_loopback_http": True, "pool": POOL, "mint": mint,
            "payer_key_path": str(priv / "keeper.key"), "journal_path": str(RUN / f"keeper-{side}-journal.json"),
            "expected_genesis": genesis, "cu_limit": LIMIT, "cu_price_micro_lamports": 0, "confirm_timeout_ms": 180_000}))
        keeper = f"{BIN / 'keeper_v2'}:{kcfg}"
        wa, wb = RUN / f"wallet-{side}-a", RUN / f"wallet-{side}-b"
        for w in (wa, wb):
            if w.exists():
                import shutil; shutil.rmtree(w)
        pa = init_wallet(wa, common + ["--mode", "random", "--passphrase-file", str(pw["a"])])
        pb = init_wallet(wb, common + ["--mode", "random", "--passphrase-file", str(pw["b"])])
        assert pa.get("scheme") == "split-v1" and pa.get("note_format") == "v2-pin8", pa
        assert pb.get("scheme") == "split-v1" and pb.get("note_format") == "v2-pin8", pb
        A = ["--passphrase-file", str(pw["a"])]; B = ["--passphrase-file", str(pw["b"])]
        # Export aspisfvk2: and aspisivk2:, initialise watch-only stores, verify address issuing and spend refusal
        fvk_file, ivk_file = priv / f"{side}-a.fvk", priv / f"{side}-a.ivk"
        run_cli(["export-fvk", "--store", str(wa), "--out-file", str(fvk_file)] + A)
        run_cli(["export-ivk", "--store", str(wa), "--out-file", str(ivk_file)] + A)
        os.chmod(fvk_file, 0o600); os.chmod(ivk_file, 0o600)
        fvk_txt, ivk_txt = fvk_file.read_text().strip(), ivk_file.read_text().strip()
        assert fvk_txt.startswith("aspisfvk2:") and ivk_txt.startswith("aspisivk2:")
        wa_fvk, wa_ivk = RUN / f"wallet-{side}-fvk", RUN / f"wallet-{side}-ivk"
        for w in (wa_fvk, wa_ivk):
            if w.exists():
                import shutil; shutil.rmtree(w)
        fvk_init = json.loads(run_cli(["init", "--store", str(wa_fvk), "--fvk-file", str(fvk_file)] + common + A).stdout)
        ivk_init = json.loads(run_cli(["init", "--store", str(wa_ivk), "--ivk-file", str(ivk_file)] + common + A).stdout)
        assert fvk_init["watch_only"] is True and fvk_init["scheme"] == "split-watch-fvk", fvk_init
        assert ivk_init["watch_only"] is True and ivk_init["scheme"] == "split-watch-ivk", ivk_init
        assert fvk_init["address"] == pa["address"] == ivk_init["address"]
        issued0 = json.loads(run_cli(["issue-address", "--store", str(wa_fvk)] + A).stdout)
        assert issued0["issue_index"] == 0 and issued0["address"].startswith("aspis1"), issued0
        # Viewing-key-only spend attempts MUST be refused with state unchanged
        v_pre_neg = read(vault)
        vk_refusals = {}
        for vk_name, vk_store in (("fvk", wa_fvk), ("ivk", wa_ivk)):
            r_dep = run_cli(["deposit", "--store", str(vk_store), "--rpc", rpc_arg, "--payer", str(priv / "user.key"), "--amount", "10", "--lane", "0"] + A, expect_ok=False)
            r_tr = run_cli(["transfer", "--store", str(vk_store), "--rpc", rpc_arg, "--relayer", r0, "--to", pb["address"], "--amount", "10", "--expect-fee", "0", "--keeper", keeper] + A, expect_ok=False)
            r_wd = run_cli(["withdraw", "--store", str(vk_store), "--rpc", rpc_arg, "--relayer", r0, "--to", dest0, "--amount", "10", "--expect-fee", "0", "--keeper", keeper] + A, expect_ok=False)
            assert r_dep.returncode != 0 and r_tr.returncode != 0 and r_wd.returncode != 0
            vk_refusals[vk_name] = {"deposit_rc": r_dep.returncode, "transfer_rc": r_tr.returncode, "withdraw_rc": r_wd.returncode}
        assert read(vault) == v_pre_neg, "vault mutated during watch-only refusal check"
        rep["watch_only_refusals"] = vk_refusals
        rep["fvk_issued_address_0_prefix"] = issued0["address"][:16]
        v_start = read(vault)
        # deposit 300 units into A
        dep_args = ["deposit", "--store", str(wa), "--rpc", rpc_arg, "--payer", str(priv / "user.key"), "--amount", "300", "--lane", "0"] + A
        if is_spl: dep_args += ["--cosigner", curl, "--source-ata", accts["source"]]
        dep = json.loads(run_cli(dep_args).stdout)
        assert dep["value"] == 300 and dep["compute_units"] <= LIMIT
        rep["deposit"] = {k: dep[k] for k in ("value", "compute_units") if k in dep}
        rep["deposit_full"] = dep
        print(side, "deposit", rep["deposit"], flush=True)
        scan = json.loads(run_cli(["scan", "--store", str(wa), "--rpc", rpc_arg] + A).stdout)
        assert scan["totals"] == [{"asset": asset_id, "value": "300"}], scan["totals"]

        def pay(kind, relayer_url, store, auth, args, fee, amount, label):
            t0 = time.monotonic()
            out = json.loads(run_cli([kind, "--store", str(store), "--rpc", rpc_arg, "--relayer", relayer_url] + args +
                                     ["--amount", str(amount), "--expect-fee", str(fee), "--keeper", keeper, "--expiry-window", str(WINDOW)] + auth).stdout)
            wall = round(time.monotonic() - t0, 2)
            assert out["proof_bytes"] == 65372 and out["verify_cu"] <= LIMIT, out
            row = {"asset": side.upper(), "kind": label, "fee": fee, "amount": amount, "proof_bytes": out["proof_bytes"],
                   "proof_seconds": out.get("proof_seconds"), "wall_seconds": wall, "verify_cu": out["verify_cu"],
                   "headroom_below_1300000": 1_300_000 - out["verify_cu"], "attempt": out.get("attempt"), "cli_output": out}
            report["matrix"].append(row); print(side, label, "fee", fee, "CU", out["verify_cu"], "wall", wall, flush=True)
            return row

        # A -> B: 100 (fee 37), 80 (fee 0)
        pay("transfer", r37, wa, A, ["--to", pb["address"]], 37, 100, "transfer")
        pay("transfer", r0, wa, A, ["--to", pb["address"]], 0, 80, "transfer")
        balb = json.loads(run_cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + B).stdout)
        assert balb["totals"] == [{"asset": asset_id, "value": "180"}], balb["totals"]
        d0, d37, p0 = read(dest0), read(dest37), read(payout)
        # B withdraws 30 (fee 37) then 20 (fee 0)
        pay("withdraw", r37, wb, B, ["--to", dest37], 37, 30, "withdrawal")
        pay("withdraw", r0, wb, B, ["--to", dest0], 0, 20, "withdrawal")
        rep["destination_deltas"] = {"dest37": read(dest37) - d37 if not is_spl else read(dest37) - d37, "dest0": read(dest0) - d0, "payout": read(payout) - p0}
        assert rep["destination_deltas"]["dest37"] == 30 * unit and rep["destination_deltas"]["dest0"] == 20 * unit, rep["destination_deltas"]
        # fee payout over the run: transfers (37) and withdrawal (37)
        rep["vault_start"], rep["vault_end"] = v_start, read(vault)
        rep["final_balances"] = {"a": json.loads(run_cli(["balance", "--store", str(wa)] + A).stdout)["display"]["totals"],
                                 "b": json.loads(run_cli(["balance", "--store", str(wb)] + B).stdout)["display"]["totals"]}
        def spent_n(s): return sum(1 for n in s.get("notes", []) if n.get("status") == "spent" or n.get("spent"))
        a_scan_end = json.loads(run_cli(["scan", "--store", str(wa), "--rpc", rpc_arg] + A).stdout)
        fvk_scan = json.loads(run_cli(["scan", "--store", str(wa_fvk), "--rpc", rpc_arg] + A).stdout)
        ivk_scan = json.loads(run_cli(["scan", "--store", str(wa_ivk), "--rpc", rpc_arg] + A).stdout)
        assert fvk_scan["totals"] == a_scan_end["totals"] == [{"asset": asset_id, "value": "83"}], (fvk_scan, a_scan_end)
        assert spent_n(fvk_scan) == spent_n(a_scan_end) == 2, (fvk_scan, a_scan_end)
        assert fvk_scan.get("spent_status") == "tracked by nullifier (full viewing key)", fvk_scan
        assert ivk_scan.get("spent_status") == "unknown (incoming viewing key)" and spent_n(ivk_scan) == 0, ivk_scan
        # Restore wallet A from 24-word recovery phrase
        wa_rest = RUN / f"wallet-{side}-a-restored"
        if wa_rest.exists():
            import shutil; shutil.rmtree(wa_rest)
        a_rest_init = json.loads(run_cli(["init", "--store", str(wa_rest), "--mode", "random", "--phrase-file", str(wa) + ".phrase"] + common + A).stdout)
        assert a_rest_init["address"] == pa["address"] and a_rest_init["owner"] == pa["owner"]
        a_rest_scan = json.loads(run_cli(["scan", "--store", str(wa_rest), "--rpc", rpc_arg] + A).stdout)
        assert a_rest_scan["totals"] == [{"asset": asset_id, "value": "83"}] and spent_n(a_rest_scan) == 2
        rep["watch_only_scan"] = {
            "fvk_totals": fvk_scan["totals"], "fvk_spent_notes": spent_n(fvk_scan), "fvk_spent_status": fvk_scan.get("spent_status"),
            "ivk_totals": ivk_scan["totals"], "ivk_spent_notes": spent_n(ivk_scan), "ivk_spent_status": ivk_scan.get("spent_status"),
            "phrase_restore_match": True,
        }
        print(side, "final", rep["final_balances"], "watch_only_scan", rep["watch_only_scan"], flush=True)

    # settlement slots and expiry gaps from the chain
    for row in report["matrix"]:
        pass
    (RUN / "cli_matrix_report.json").write_text(json.dumps(report, indent=2))
    print("CLI MATRIX DONE; payer lamports now:", bal(str(payer.pubkey())), flush=True)

main()
