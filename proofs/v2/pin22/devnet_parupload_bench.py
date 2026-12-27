#!/usr/bin/env python3
"""Live Solana devnet benchmark of Client R14 parallel proof staging against the V2-PIN-7 pools.

Runs 4 payments through the shipped Client R14 `relayer_v2` (with Registry V1 devnet overlay),
`cli_wallet_v2`, `cosigner_v2`, and `keeper_v2` against the live V2-PIN-7 pools from DEVNET7.md:
  1. SOL private transfer (fee 37, amount 100)
  2. SOL withdrawal (fee 37, amount 60)
  3. SPL private transfer (fee 37, amount 100, bump-241 mint)
  4. SPL withdrawal (fee 37, amount 60, bump-241 mint)

Records staging seconds (Stage 1+2), upload seconds (Stage 2 + read-back), proving seconds,
total approval-to-settled CLI wall seconds, settlement CU, upload chunk confirmation order and
attempt counts, and settlement transaction signatures. Retains all throwaway keys in <run_dir>/keys
and sweeps all remaining lamports and temporary SPL token accounts back to <payer_keyfile>.

Usage:
  devnet_parupload_bench.py <ids.json> <run_dir> <bins_dir> <relayer_bin> <rpc_url> <payer_keyfile> <out_json>
"""
from __future__ import annotations

import atexit
import base64
import json
import os
import pathlib
import socket
import struct
import subprocess
import sys
import time
import urllib.request

from solders.hash import Hash
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.message import Message
from solders.pubkey import Pubkey
from solders.system_program import CreateAccountParams, TransferParams, create_account, transfer
from solders.transaction import Transaction

IDS = json.loads(pathlib.Path(sys.argv[1]).read_text())
RUN = pathlib.Path(sys.argv[2]).resolve()
BINS = pathlib.Path(sys.argv[3]).resolve()
RELAYER_BIN = pathlib.Path(sys.argv[4]).resolve()
RPC = sys.argv[5]
PAYER_FILE = pathlib.Path(sys.argv[6])
OUT_JSON = pathlib.Path(sys.argv[7]).resolve()

TOKEN = Pubkey.from_string("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA")
NATIVE_MINT = str(Pubkey.from_bytes(b"aspis-pool-native-sol-asset-v1\0\0"))
POOL, REGISTRY, VERIFIER, UPLOAD = IDS["pool"], IDS["registry"], IDS["verifier"], IDS["upload"]
SPL_MINT = IDS["spl_mint"]
DOMAIN = IDS.get("domain_hex", "55" * 32)
LIMIT = 1_299_999
WINDOW = 900
PROCS: list[subprocess.Popen] = []


def cleanup() -> None:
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


def free_port() -> int:
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def rpc(method: str, params=None):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    with urllib.request.urlopen(
        urllib.request.Request(RPC, body, {"Content-Type": "application/json"}), timeout=120
    ) as r:
        v = json.load(r)
    if "error" in v and v["error"] is not None:
        raise RuntimeError(f"{method}: {v['error']}")
    return v["result"]


def send(ixs, signers, payer, commitment: str = "confirmed") -> str:
    bh = Hash.from_string(rpc("getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"])
    tx = Transaction(signers, Message(ixs, payer.pubkey()), bh)
    sig = rpc(
        "sendTransaction",
        [base64.b64encode(bytes(tx)).decode(), {"encoding": "base64", "preflightCommitment": "confirmed"}],
    )
    for _ in range(180):
        st = rpc("getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st and st.get("confirmationStatus") in ((commitment, "finalized") if commitment == "confirmed" else ("finalized",)):
            assert st["err"] is None, st
            return sig
        time.sleep(0.6)
    raise RuntimeError("not confirmed " + sig)


def write_secret(path: pathlib.Path, data: bytes) -> None:
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)


def bal(a: str, commitment: str = "confirmed") -> int:
    return int(rpc("getBalance", [a, {"commitment": commitment}])["value"])


def tok(a: str) -> int:
    return int(rpc("getTokenAccountBalance", [a, {"commitment": "confirmed"}])["value"]["amount"])


def wait_http(url: str, key: str | None = None, tries: int = 80) -> dict:
    for _ in range(tries):
        try:
            with urllib.request.urlopen(url, timeout=2) as r:
                v = json.load(r)
                if key is None or key in v:
                    return v
        except Exception:
            time.sleep(0.25)
    raise RuntimeError("service did not start: " + url)


def main() -> None:
    RUN.mkdir(mode=0o700, parents=True, exist_ok=True)
    priv = RUN / "keys"
    priv.mkdir(mode=0o700, exist_ok=True)
    payer = Keypair.from_bytes(bytes(json.loads(PAYER_FILE.read_text())))

    genesis = rpc("getGenesisHash")
    assert genesis == IDS["genesis"], f"wrong genesis {genesis} != {IDS['genesis']}"

    keys = {}
    for name in ("funding", "user", "payer", "keeper", "payout", "fresh1", "splowner"):
        f = priv / f"{name}.key"
        seed = f.read_bytes() if f.exists() else os.urandom(32)
        if not f.exists():
            write_secret(f, seed)
        keys[name] = Keypair.from_seed(seed)

    pw = {}
    for n in ("a", "b"):
        f = priv / f"pw_{n}"
        if not f.exists():
            write_secret(f, (f"aspis-par-{n}-" + os.urandom(12).hex() + "\n").encode())
        pw[n] = f

    (RUN / "pubkeys.json").write_text(json.dumps({n: str(k.pubkey()) for n, k in keys.items()}, indent=2))
    start_payer = bal(str(payer.pubkey()), "finalized")
    print("devnet payer lamports before:", start_payer, flush=True)

    # Fund throwaway keys (all swept back at the end)
    fund_plan = {
        "funding": 700_000_000,
        "user": 300_000_000,
        "payer": 120_000_000,
        "keeper": 120_000_000,
        "payout": 2_000_000,
        "fresh1": 2_000_000,
    }
    for name, lam in fund_plan.items():
        if bal(str(keys[name].pubkey())) < lam // 2:
            sig = send(
                [transfer(TransferParams(from_pubkey=payer.pubkey(), to_pubkey=keys[name].pubkey(), lamports=lam))],
                [payer],
                payer,
            )
            print("funded", name, lam, sig, flush=True)

    # Create temporary SPL token accounts (burned & closed back to payer at the end)
    state_f = RUN / "spl_accounts.json"
    if state_f.exists():
        accts = json.loads(state_f.read_text())
    else:
        rent = int(rpc("getMinimumBalanceForRentExemption", [165]))
        accts = {}
        for tag, owner, amount in (
            ("source", keys["user"], 1_000_000),
            ("payout", keys["payout"], 0),
            ("dest1", keys["splowner"], 0),
        ):
            kp = Keypair()
            ixs = [
                create_account(
                    CreateAccountParams(
                        from_pubkey=payer.pubkey(),
                        to_pubkey=kp.pubkey(),
                        lamports=rent,
                        space=165,
                        owner=TOKEN,
                    )
                ),
                Instruction(
                    TOKEN,
                    bytes([18]) + bytes(owner.pubkey()),
                    [AccountMeta(kp.pubkey(), False, True), AccountMeta(Pubkey.from_string(SPL_MINT), False, False)],
                ),
            ]
            if amount:
                ixs.append(
                    Instruction(
                        TOKEN,
                        bytes([7]) + struct.pack("<Q", amount),
                        [
                            AccountMeta(Pubkey.from_string(SPL_MINT), False, True),
                            AccountMeta(kp.pubkey(), False, True),
                            AccountMeta(payer.pubkey(), True, False),
                        ],
                    )
                )
            sig = send(ixs, [payer, kp], payer)
            accts[tag] = str(kp.pubkey())
            print("token account", tag, accts[tag], sig, flush=True)
            write_secret(priv / f"tokacct-{tag}.key", kp.secret())
        state_f.write_text(json.dumps(accts, indent=2))

    rpc_file = priv / "rpc-url"
    write_secret(rpc_file, (RPC + "\n").encode())
    rpc_arg = f"@{rpc_file}"
    secrets_txt = {
        "rpc": RPC,
        "pw_a": pw["a"].read_text().strip(),
        "pw_b": pw["b"].read_text().strip(),
    }
    cli_bin = str(BINS / "cli_wallet_v2")
    keeper_bin = str(BINS / "keeper_v2")
    cosigner_bin = str(BINS / "cosigner_v2")

    def run_cli(args: list[str], timeout: int = 300) -> tuple[subprocess.CompletedProcess[str], float]:
        t0 = time.monotonic()
        res = subprocess.run([cli_bin] + args, capture_output=True, text=True, timeout=timeout)
        wall = time.monotonic() - t0
        out = res.stdout + "\n" + res.stderr
        for k, v in secrets_txt.items():
            assert v and v not in out, f"LEAK of {k} in CLI output"
        if res.returncode != 0:
            raise RuntimeError(f"cli {args[0]} failed rc={res.returncode}: {res.stderr[-1500:]}\n{res.stdout[-500:]}")
        return res, wall

    def init_wallet(store: pathlib.Path, extra: list[str]) -> dict:
        phrase = pathlib.Path(str(store) + ".phrase")
        phrase.unlink(missing_ok=True)
        p = subprocess.Popen(
            [cli_bin, "init", "--store", str(store), "--phrase-out-file", str(phrase)] + extra,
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
        assert rc == 0, f"init failed rc={rc}"
        os.chmod(phrase, 0o600)
        return json.loads(out)

    report: dict = {
        "genesis": genesis,
        "programs": {"pool": POOL, "verifier": VERIFIER, "registry": REGISTRY, "upload": UPLOAD},
        "pools": {},
        "payments": [],
    }

    for side, is_spl in (("sol", False), ("spl", True)):
        mint = SPL_MINT if is_spl else NATIVE_MINT
        asset_id, unit = (77, 1000) if is_spl else (1, 1_000_000)
        payout = accts["payout"] if is_spl else str(keys["payout"].pubkey())
        dest = accts["dest1"] if is_spl else str(keys["fresh1"].pubkey())
        read = tok if is_spl else bal
        rep = report["pools"][side] = {"asset_id": asset_id, "unit": unit}

        common = [
            "--pool", POOL, "--mint", mint, "--registry", REGISTRY, "--verifier", VERIFIER,
            "--upload", UPLOAD, "--expected-genesis", genesis, "--domain-hex", DOMAIN,
        ]

        rport = free_port()
        rec_dir = RUN / f"relayer-rec-{side}"
        rec_dir.mkdir(mode=0o700, exist_ok=True)
        rcfg = RUN / f"relayer-{side}.json"
        rcfg.write_text(json.dumps({
            "listen": f"127.0.0.1:{rport}",
            "rpc_url": RPC,
            "allow_loopback_http": True,
            "funding_key_path": str(priv / "funding.key"),
            "pool": POOL, "mint": mint, "unit": unit,
            "registry_program": REGISTRY, "verifier": VERIFIER, "upload_program": UPLOAD,
            "payout_account": payout, "fee_table": [[asset_id, 37, 37]],
            "recovery_directory": str(rec_dir),
        }))
        PROCS.append(
            subprocess.Popen(
                [str(RELAYER_BIN), str(rcfg)],
                stdout=open(RUN / f"relayer-{side}.log", "w"),
                stderr=subprocess.STDOUT,
            )
        )
        wait_http(f"http://127.0.0.1:{rport}/fees")
        relayer_url = f"http://127.0.0.1:{rport}"

        cosign_url = None
        if is_spl:
            cp = free_port()
            ccfg = RUN / "cosigner-spl.json"
            ccfg.write_text(json.dumps({
                "listen": f"127.0.0.1:{cp}", "rpc_url": RPC, "allow_loopback_http": True,
                "deposit_sponsor_key_path": str(priv / "payer.key"), "pool": POOL, "mint": mint,
                "asset_id": asset_id, "unit": unit,
            }))
            PROCS.append(
                subprocess.Popen(
                    [cosigner_bin, str(ccfg)],
                    stdout=open(RUN / "cosigner-spl.log", "w"),
                    stderr=subprocess.STDOUT,
                )
            )
            wait_http(f"http://127.0.0.1:{cp}/fees", "deposit_sponsor")
            cosign_url = f"http://127.0.0.1:{cp}"

        kcfg = RUN / f"keeper-{side}.json"
        kcfg.write_text(json.dumps({
            "rpc_url": RPC, "allow_loopback_http": True, "pool": POOL, "mint": mint,
            "payer_key_path": str(priv / "keeper.key"),
            "journal_path": str(RUN / f"keeper-{side}-journal.json"),
            "expected_genesis": genesis, "cu_limit": LIMIT, "cu_price_micro_lamports": 0,
            "confirm_timeout_ms": 180_000,
        }))
        keeper = f"{keeper_bin}:{kcfg}"

        wa, wb = RUN / f"wallet-{side}-a", RUN / f"wallet-{side}-b"
        pa = init_wallet(wa, common + ["--passphrase-file", str(pw["a"])])
        pb = init_wallet(wb, common + ["--passphrase-file", str(pw["b"])])
        A = ["--passphrase-file", str(pw["a"])]
        B = ["--passphrase-file", str(pw["b"])]

        # Deposit 140 units into A (leaves only 6 units = 0.006 SOL after transfer 100 + withdraw 60 + 2*37 fees!)
        dep_args = ["deposit", "--store", str(wa), "--rpc", rpc_arg, "--payer", str(priv / "user.key"),
                    "--amount", "140", "--lane", "0"] + A
        if is_spl:
            dep_args += ["--cosigner", cosign_url, "--source-ata", accts["source"]]
        dep_res, dep_wall = run_cli(dep_args)
        dep = json.loads(dep_res.stdout)
        assert dep["value"] == 140 and dep["compute_units"] <= LIMIT
        rep["deposit"] = {"value": 140, "compute_units": dep["compute_units"], "wall_seconds": round(dep_wall, 3)}
        print(side, "deposit:", rep["deposit"], flush=True)

        scan_res, _ = run_cli(["scan", "--store", str(wa), "--rpc", rpc_arg] + A)
        assert json.loads(scan_res.stdout)["totals"] == [{"asset": asset_id, "value": "140"}]

        seen_status_files: set[str] = set()

        def pay(kind: str, store: pathlib.Path, auth: list[str], extra: list[str], amount: int, label: str) -> dict:
            res, wall = run_cli(
                [kind, "--store", str(store), "--rpc", rpc_arg, "--relayer", relayer_url]
                + extra
                + ["--amount", str(amount), "--expect-fee", "37", "--keeper", keeper, "--expiry-window", str(WINDOW)]
                + auth
            )
            out = json.loads(res.stdout)
            assert out["proof_bytes"] == 65372 and out["verify_cu"] <= LIMIT, out
            status_files = sorted((rec_dir / "status").glob("*.json"), key=lambda p: p.stat().st_mtime)
            new_files = [p for p in status_files if p.name not in seen_status_files]
            assert len(new_files) == 1, f"expected 1 new status file, got {new_files}"
            sf = new_files[0]
            seen_status_files.add(sf.name)
            st = json.loads(sf.read_text())
            assert st["outcome"] == "settled", st
            up_txs = [t for t in st["txs"] if t["stage"] == "upload"]
            verify_tx = [t for t in st["txs"] if t["stage"] == "verify"][0]
            chunks = [t["chunk"] for t in up_txs]
            assert len(up_txs) == 19 and sorted(chunks) == list(range(19)), chunks
            attempts = [t.get("attempt", 1) for t in up_txs]
            row = {
                "asset": side.upper(),
                "kind": label,
                "fee": 37,
                "amount": amount,
                "proof_bytes": out["proof_bytes"],
                "proof_seconds": round(float(out.get("proof_seconds", 0.0)), 3),
                "staging_seconds": round(float(st["staging_seconds"]), 3),
                "upload_seconds": round(float(st["upload_seconds"]), 3),
                "approval_to_settled_seconds": round(wall, 3),
                "verify_cu": int(out["verify_cu"]),
                "headroom_below_1300000": 1_300_000 - int(out["verify_cu"]),
                "verify_sig": verify_tx["sig"],
                "upload_chunks": len(up_txs),
                "max_chunk_attempt": max(attempts),
                "chunk_confirm_order": chunks,
                "out_of_order_observed": chunks != list(range(19)),
                "swept_lamports": st.get("swept_lamports"),
                "orphan_base_files": len(list(rec_dir.glob("*.base"))),
            }
            report["payments"].append(row)
            print(
                f"PAID {side.upper()} {label}: staging={row['staging_seconds']}s "
                f"(upload={row['upload_seconds']}s) prove={row['proof_seconds']}s "
                f"total={row['approval_to_settled_seconds']}s CU={row['verify_cu']} "
                f"max_att={row['max_chunk_attempt']} ooo={row['out_of_order_observed']} "
                f"sig={row['verify_sig']}",
                flush=True,
            )
            return row

        d0, p0 = read(dest), read(payout)
        pay("transfer", wa, A, ["--to", pb["address"]], 100, "transfer")
        scan_b, _ = run_cli(["scan", "--store", str(wb), "--rpc", rpc_arg] + B)
        assert json.loads(scan_b.stdout)["totals"] == [{"asset": asset_id, "value": "100"}]
        pay("withdraw", wb, B, ["--to", dest], 60, "withdrawal")
        d1, p1 = read(dest), read(payout)
        assert d1 - d0 == 60 * unit, f"dest delta {d1 - d0} != {60 * unit}"
        assert p1 - p0 == 74 * unit, f"payout delta {p1 - p0} != {74 * unit}"
        rep["dest_delta"] = d1 - d0
        rep["payout_delta"] = p1 - p0

    # Stop background processes before sweeping keys back
    cleanup()
    PROCS.clear()

    # Sweep all temporary SPL accounts and throwaway SOL keys back to devnet payer
    sweep_log = {"balances_before_sweep": {n: bal(str(k.pubkey()), "finalized") for n, k in keys.items()}, "txs": []}
    owners = {"source": "user", "payout": "payout", "dest1": "splowner"}
    for tag, acct in accts.items():
        info = rpc("getAccountInfo", [acct, {"encoding": "jsonParsed", "commitment": "finalized"}])["value"]
        if info is None:
            continue
        amount = int(info["data"]["parsed"]["info"]["tokenAmount"]["amount"])
        owner = keys[owners[tag]]
        mint_pk = Pubkey.from_string(info["data"]["parsed"]["info"]["mint"])
        a = Pubkey.from_string(acct)
        ixs = []
        if amount:
            ixs.append(
                Instruction(
                    TOKEN,
                    bytes([8]) + struct.pack("<Q", amount),
                    [AccountMeta(a, False, True), AccountMeta(mint_pk, False, True), AccountMeta(owner.pubkey(), True, False)],
                )
            )
        ixs.append(
            Instruction(
                TOKEN,
                bytes([9]),
                [AccountMeta(a, False, True), AccountMeta(payer.pubkey(), False, True), AccountMeta(owner.pubkey(), True, False)],
            )
        )
        sig = send(ixs, [payer, owner], payer, commitment="finalized")
        sweep_log["txs"].append({"kind": f"burn+close {tag}", "burned_raw": amount, "signature": sig})
        print("closed token acct", tag, amount, sig, flush=True)

    for name, k in keys.items():
        b = bal(str(k.pubkey()), "finalized")
        if b > 5000:
            sig = send(
                [transfer(TransferParams(from_pubkey=k.pubkey(), to_pubkey=payer.pubkey(), lamports=b - 5000))],
                [k],
                k,
                commitment="finalized",
            )
            sweep_log["txs"].append({"kind": f"sweep {name}", "lamports": b - 5000, "signature": sig})
            print("swept", name, b - 5000, sig, flush=True)

    end_payer = bal(str(payer.pubkey()), "finalized")
    report["lamports"] = {
        "payer_before": start_payer,
        "payer_after": end_payer,
        "net_spent_lamports": start_payer - end_payer,
        "sweep": sweep_log,
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
    print(
        f"DEVNET BENCHMARK DONE: payer before={start_payer}, after={end_payer}, net={start_payer - end_payer} lamports",
        flush=True,
    )


if __name__ == "__main__":
    main()
