#!/usr/bin/env python3
"""Orphan-staging rent sweeper for Aspis V2 Kora nodes (Client R17).

Stock Kora is stateless across requests and does not track temporary Aspis V2
staging accounts (`proof_pk` owned by `aspis_upload` and `vcheck_pk` owned by
`aspis_r1_cost_probe_program`, roughly 0.48 SOL combined rent). If a client
disconnects before closing its staging accounts, this sweeper recovers 100% of
that rent purely from on-chain history:

  1. Scans recent confirmed transactions for the Kora signer via
     `getSignaturesForAddress`.
  2. Parses `SystemInstruction::CreateAccountWithSeed` (tag 3) instructions
     whose `base == signer_pubkey` and whose `owner` is the Aspis upload or
     verifier program, extracting the exact `seed` string.
  3. Checks which accounts are older than `--min-age-seconds` and still exist
     on chain with non-zero lamports (`getMultipleAccounts`).
  4. Closes each orphaned `(proof_pk, vcheck_pk)` pair in one transaction
     (`upload_close` tag 2 + `verifier_close_checkpoint` tag 7), returning the
     rent directly to `signer_pubkey`.

Can sign locally with `--signer-keyfile` (64-byte Solana JSON keypair or
32-byte raw seed) OR submit unsigned close transactions through the running
Kora RPC via `--signer-pubkey <PK> --via-kora <URL>`.
"""
from __future__ import annotations

import argparse
import base64
import json
import os
import pathlib
import struct
import subprocess
import sys
import tempfile
import time
import urllib.request
from solders.hash import Hash
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.message import Message
from solders.pubkey import Pubkey
from solders.system_program import TransferParams, transfer as sys_transfer
from solders.transaction import Transaction

SYSTEM_PROGRAM = "11111111111111111111111111111111"
COMPUTE_BUDGET_PROGRAM = "ComputeBudget111111111111111111111111111111"
B58_ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def b58decode(s: str) -> bytes:
    n = 0
    for ch in s:
        n = n * 58 + B58_ALPHABET.index(ch)
    pad = len(s) - len(s.lstrip("1"))
    raw = n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b""
    return b"\x00" * pad + raw


def load_rpc_url(explicit: str | None) -> str:
    if explicit:
        return explicit.strip()
    f = os.environ.get("ASPIS_RPC_URL_FILE")
    if f:
        for line in pathlib.Path(f).read_text().splitlines():
            s = line.strip()
            if s and not s.startswith("#"):
                return s
    u = os.environ.get("ASPIS_RPC_URL", "").strip()
    if u:
        return u
    raise SystemExit("provide --rpc-url, ASPIS_RPC_URL_FILE, or ASPIS_RPC_URL")


def load_keypair(path: pathlib.Path) -> Keypair:
    raw = path.read_bytes()
    if len(raw) == 32:
        return Keypair.from_seed(raw)
    if len(raw) == 64:
        return Keypair.from_bytes(raw)
    arr = json.loads(raw.decode())
    if isinstance(arr, list) and len(arr) == 64:
        return Keypair.from_bytes(bytes(arr))
    if isinstance(arr, list) and len(arr) == 32:
        return Keypair.from_seed(bytes(arr))
    raise SystemExit(f"unsupported keypair format in {path}")


def rpc_call(rpc_url: str, method: str, params=None):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    req = urllib.request.Request(rpc_url, body, {"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=60) as r:
        v = json.load(r)
    if "error" in v and v["error"] is not None:
        raise RuntimeError(f"RPC {method}: {v['error']}")
    return v["result"]


def kora_call(kora_url: str, method: str, params: dict):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
    req = urllib.request.Request(kora_url, body, {"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=60) as r:
        v = json.load(r)
    if "error" in v and v["error"] is not None:
        raise RuntimeError(f"Kora {method}: {v['error']}")
    return v["result"]


def parse_create_account_with_seed(data: bytes):
    """Parse SystemInstruction::CreateAccountWithSeed (tag u32 LE == 3)."""
    if len(data) < 4 + 32 + 8 + 8 + 8 + 32:
        return None
    tag = struct.unpack_from("<I", data, 0)[0]
    if tag != 3:
        return None
    base = str(Pubkey.from_bytes(data[4:36]))
    seed_len = struct.unpack_from("<Q", data, 36)[0]
    if seed_len == 0 or seed_len > 32 or len(data) != 44 + seed_len + 8 + 8 + 32:
        return None
    try:
        seed = data[44 : 44 + seed_len].decode("utf-8")
    except UnicodeDecodeError:
        return None
    off = 44 + seed_len
    lamports, space = struct.unpack_from("<QQ", data, off)
    owner = str(Pubkey.from_bytes(data[off + 16 : off + 48]))
    return {"base": base, "seed": seed, "lamports": lamports, "space": space, "owner": owner}


def upload_close_ix(upload_prog: Pubkey, target: Pubkey, base: Pubkey, seed: str) -> Instruction:
    sb = seed.encode("utf-8")
    data = bytes([2, len(sb)]) + sb
    return Instruction(
        upload_prog,
        data,
        [AccountMeta(target, is_signer=False, is_writable=True), AccountMeta(base, is_signer=True, is_writable=True)],
    )


def verifier_close_ix(verifier_prog: Pubkey, target: Pubkey, base: Pubkey, seed: str) -> Instruction:
    sb = seed.encode("utf-8")
    data = bytes([7, len(sb)]) + sb
    return Instruction(
        verifier_prog,
        data,
        [AccountMeta(target, is_signer=False, is_writable=True), AccountMeta(base, is_signer=True, is_writable=True)],
    )


def compile_v2_unsigned_msg(ixs: list[Instruction], payer: Pubkey, blockhash_bytes: bytes, cu_limit: int = 200_000, heap_bytes: int = 256 * 1024) -> bytes:
    """Compile an unsigned Solana v2 (0x82) message for Kora ML-DSA-44 signing."""
    body = [ix for ix in ixs if str(ix.program_id) != COMPUTE_BUDGET_PROGRAM]
    acct_map: list[list] = [[payer, True, True]]
    for ix in body:
        for meta in ix.accounts:
            for e in acct_map:
                if e[0] == meta.pubkey:
                    e[1] |= meta.is_signer
                    e[2] |= meta.is_writable
                    break
            else:
                acct_map.append([meta.pubkey, meta.is_signer, meta.is_writable])
        for e in acct_map:
            if e[0] == ix.program_id:
                break
        else:
            acct_map.append([ix.program_id, False, False])
    rest = acct_map[1:]
    ws = [e for e in rest if e[1] and e[2]]
    rs = [e for e in rest if e[1] and not e[2]]
    wn = [e for e in rest if not e[1] and e[2]]
    rn = [e for e in rest if not e[1] and not e[2]]
    ordered = [acct_map[0]] + ws + rs + wn + rn
    keys = [e[0] for e in ordered]
    idx = {k: i for i, k in enumerate(keys)}
    num_req = 1 + len(ws) + len(rs)
    num_ro_s = len(rs)
    num_ro_u = len(rn)
    mask = 0x04 | 0x08 | 0x10
    out = bytearray([0x82, num_req, num_ro_s, num_ro_u])
    out += struct.pack("<I", mask)
    out += blockhash_bytes
    out += bytes([len(body), len(keys)])
    for k in keys:
        out += bytes(k)
    out += struct.pack("<III", cu_limit, 8 * 1024 * 1024, heap_bytes)
    for ix in body:
        out += struct.pack("<BBH", idx[ix.program_id], len(ix.accounts), len(ix.data))
    for ix in body:
        for meta in ix.accounts:
            out.append(idx[meta.pubkey])
        out += bytes(ix.data)
    return bytes(out)


def discover_orphans(
    rpc_url: str,
    signer_pk: str,
    upload_prog: str,
    verifier_prog: str,
    min_age_seconds: int,
    limit: int,
    max_tx_version: int = 1,
) -> dict[str, dict]:
    now = int(time.time())
    sigs = rpc_call(rpc_url, "getSignaturesForAddress", [signer_pk, {"limit": limit, "commitment": "confirmed"}])
    candidates: dict[str, dict] = {}  # pubkey -> info

    for row in sigs:
        if row.get("err") is not None:
            continue
        bt = row.get("blockTime")
        if min_age_seconds > 0 and bt is not None and (now - int(bt)) < min_age_seconds:
            continue
        tx = rpc_call(
            rpc_url,
            "getTransaction",
            [row["signature"], {"encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": max_tx_version}],
        )
        if not tx:
            continue
        msg = tx["transaction"]["message"]
        keys = list(msg["accountKeys"])
        loaded = (tx.get("meta") or {}).get("loadedAddresses") or {}
        keys.extend(loaded.get("writable", []))
        keys.extend(loaded.get("readonly", []))
        for ix in msg["instructions"]:
            prog = keys[ix["programIdIndex"]]
            if prog != SYSTEM_PROGRAM:
                continue
            try:
                raw = b58decode(ix["data"])
            except Exception:
                continue
            parsed = parse_create_account_with_seed(raw)
            if not parsed:
                continue
            if parsed["base"] != signer_pk:
                continue
            if parsed["owner"] not in (upload_prog, verifier_prog):
                continue
            if len(ix["accounts"]) < 2:
                continue
            created_pk = keys[ix["accounts"][1]]
            if created_pk not in candidates:
                candidates[created_pk] = {
                    "pubkey": created_pk,
                    "seed": parsed["seed"],
                    "owner": parsed["owner"],
                    "created_slot": tx.get("slot"),
                    "block_time": bt,
                    "open_sig": row["signature"],
                }

    if not candidates:
        return {}

    pks = list(candidates.keys())
    open_by_seed: dict[str, dict] = {}
    for start in range(0, len(pks), 100):
        batch = pks[start : start + 100]
        res = rpc_call(rpc_url, "getMultipleAccounts", [batch, {"encoding": "base64", "commitment": "confirmed"}])
        for pk, info in zip(batch, res["value"]):
            if info is None or int(info.get("lamports", 0)) == 0:
                continue
            owner = info.get("owner")
            if owner not in (upload_prog, verifier_prog):
                continue
            rec = candidates[pk]
            rec["lamports"] = int(info["lamports"])
            seed = rec["seed"]
            grp = open_by_seed.setdefault(seed, {"seed": seed, "proof": None, "vcheck": None})
            if owner == upload_prog:
                grp["proof"] = rec
            elif owner == verifier_prog:
                grp["vcheck"] = rec
    return open_by_seed


def wait_confirm(rpc_url: str, sig: str, timeout_s: int = 90) -> dict:
    deadline = time.monotonic() + timeout_s
    while time.monotonic() < deadline:
        st = rpc_call(rpc_url, "getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st:
            if st.get("err") is not None:
                raise RuntimeError(f"close tx {sig} failed: {st['err']}")
            if st.get("confirmationStatus") in ("confirmed", "finalized"):
                return st
        time.sleep(0.4)
    raise RuntimeError(f"timeout waiting for close tx {sig}")


def sweep_once(
    rpc_url: str,
    signer_pk: str,
    kp: Keypair | None,
    kora_url: str | None,
    upload_prog: str,
    verifier_prog: str,
    min_age_seconds: int,
    limit: int,
    dry_run: bool,
    tx_version: int = 1,
) -> dict:
    orphans = discover_orphans(rpc_url, signer_pk, upload_prog, verifier_prog, min_age_seconds, limit, max_tx_version=tx_version)
    upload_pk = Pubkey.from_string(upload_prog)
    verifier_pk = Pubkey.from_string(verifier_prog)
    base_pk = Pubkey.from_string(signer_pk)

    txs = []
    lamports_expected = 0
    accounts_found = 0
    for seed, grp in orphans.items():
        ixs = [
            # Request 256 KiB heap frame required by the sBPF v3 verifier entrypoint on close.
            Instruction(Pubkey.from_string(COMPUTE_BUDGET_PROGRAM), bytes([1]) + struct.pack("<I", 256 * 1024), []),
        ]
        acct_list = []
        if grp["proof"]:
            accounts_found += 1
            lamports_expected += grp["proof"]["lamports"]
            acct_list.append(grp["proof"]["pubkey"])
            ixs.append(upload_close_ix(upload_pk, Pubkey.from_string(grp["proof"]["pubkey"]), base_pk, seed))
        if grp["vcheck"]:
            accounts_found += 1
            lamports_expected += grp["vcheck"]["lamports"]
            acct_list.append(grp["vcheck"]["pubkey"])
            ixs.append(verifier_close_ix(verifier_pk, Pubkey.from_string(grp["vcheck"]["pubkey"]), base_pk, seed))
        if dry_run:
            txs.append({"seed": seed, "accounts": acct_list, "lamports": lamports_expected, "dry_run": True})
            continue
        bh_str = rpc_call(rpc_url, "getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"]
        bh = Hash.from_string(bh_str)
        if kp is not None:
            msg = Message(ixs, base_pk)
            tx = Transaction([kp], msg, bh)
            b64 = base64.b64encode(bytes(tx)).decode()
            sig = rpc_call(rpc_url, "sendTransaction", [b64, {"encoding": "base64", "preflightCommitment": "confirmed"}])
            wait_confirm(rpc_url, sig)
        elif kora_url:
            if tx_version == 2:
                raw_msg = compile_v2_unsigned_msg(ixs, base_pk, b58decode(bh_str))
                b64 = base64.b64encode(raw_msg).decode()
            else:
                msg_bh = Message.new_with_blockhash(ixs, base_pk, bh)
                tx = Transaction.new_unsigned(msg_bh)
                b64 = base64.b64encode(bytes(tx)).decode()
            res = kora_call(
                kora_url,
                "signAndSendTransaction",
                {"transaction": b64, "signer_key": signer_pk, "respond_after": "confirmed"},
            )
            sig = res["signature"]
            wait_confirm(rpc_url, sig)
        else:
            raise SystemExit("provide either --signer-keyfile or --via-kora")
        txs.append({"seed": seed, "accounts": acct_list, "signature": sig})

    return {
        "signer": signer_pk,
        "orphan_seeds_found": len(orphans),
        "orphan_accounts_found": accounts_found,
        "lamports_expected_recovered": lamports_expected,
        "dry_run": dry_run,
        "txs": txs,
    }


def topup_from_payout(
    rpc_url: str,
    signer_pk: str,
    payout_keyfile: pathlib.Path,
    tx_version: int,
    threshold_lamports: int,
    keep_lamports: int,
    pq_ops: pathlib.Path | None,
    dry_run: bool,
) -> dict:
    """Rebalance accumulated relayer fees from a separate payout key back into the Kora fee payer."""
    if tx_version == 2:
        if not pq_ops:
            raise SystemExit("--topup-pq-ops is required with --topup-payout-keyfile when --tx-version 2")
        payout_pk = subprocess.run(
            [str(pq_ops), "pubkey", str(payout_keyfile)],
            capture_output=True,
            text=True,
            check=True,
        ).stdout.strip()
        bal = int(rpc_call(rpc_url, "getBalance", [payout_pk, {"commitment": "confirmed"}])["value"])
        if bal < threshold_lamports or bal <= keep_lamports + 5_000:
            return {"payout_account": payout_pk, "balance": bal, "transferred": 0}
        amt = bal - keep_lamports - 5_000
        if dry_run:
            return {"payout_account": payout_pk, "balance": bal, "transferred": amt, "dry_run": True}
        with tempfile.TemporaryDirectory() as td:
            tdp = pathlib.Path(td)
            rf = tdp / "rpc.txt"
            rf.write_text(rpc_url + "\n")
            out_json = tdp / "topup.json"
            subprocess.run(
                [str(pq_ops), "transfer", str(rf), str(payout_keyfile), signer_pk, str(amt), str(out_json)],
                check=True,
                stdout=subprocess.DEVNULL,
            )
            doc = json.loads(out_json.read_text()) if out_json.exists() else {}
        return {
            "payout_account": payout_pk,
            "balance": bal,
            "transferred": amt,
            "signature": doc.get("signature"),
        }

    payout_kp = load_keypair(payout_keyfile)
    payout_pk = str(payout_kp.pubkey())
    bal = int(rpc_call(rpc_url, "getBalance", [payout_pk, {"commitment": "confirmed"}])["value"])
    if bal < threshold_lamports or bal <= keep_lamports + 5_000:
        return {"payout_account": payout_pk, "balance": bal, "transferred": 0}
    amt = bal - keep_lamports - 5_000
    if dry_run:
        return {"payout_account": payout_pk, "balance": bal, "transferred": amt, "dry_run": True}
    bh = Hash.from_string(rpc_call(rpc_url, "getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"])
    ix = sys_transfer(TransferParams(from_pubkey=payout_kp.pubkey(), to_pubkey=Pubkey.from_string(signer_pk), lamports=amt))
    tx = Transaction([payout_kp], Message([ix], payout_kp.pubkey()), bh)
    sig = rpc_call(rpc_url, "sendTransaction", [base64.b64encode(bytes(tx)).decode(), {"encoding": "base64", "preflightCommitment": "confirmed"}])
    wait_confirm(rpc_url, sig)
    return {"payout_account": payout_pk, "balance": bal, "transferred": amt, "signature": sig}


def main() -> None:
    ap = argparse.ArgumentParser(description="Sweep orphaned Aspis V2 staging accounts for a Kora signer.")
    ap.add_argument("--rpc-url", default=None, help="Solana RPC URL (or set ASPIS_RPC_URL_FILE / ASPIS_RPC_URL)")
    ap.add_argument("--signer-keyfile", type=pathlib.Path, default=None, help="Kora signer keypair (JSON or 32B raw seed)")
    ap.add_argument("--signer-pubkey", default=None, help="Kora signer pubkey (required if using --via-kora without keyfile)")
    ap.add_argument("--via-kora", default=None, help="Optional Kora RPC URL to sign close transactions instead of local keyfile")
    ap.add_argument("--upload-program", required=True, help="Aspis upload program ID")
    ap.add_argument("--verifier-program", required=True, help="Aspis verifier program ID")
    ap.add_argument("--tx-version", type=int, choices=(1, 2), default=1, help="Transaction version (1 for devnet/mainnet, 2 for Edgenet ML-DSA-44)")
    ap.add_argument("--min-age-seconds", type=int, default=180, help="Skip staging accounts newer than this age (default 180 s)")
    ap.add_argument("--limit", type=int, default=200, help="Number of recent signer signatures to scan (default 200)")
    ap.add_argument("--topup-payout-keyfile", type=pathlib.Path, default=None, help="Optional separate fee-payout keypair to auto-rebalance back into the Kora signer")
    ap.add_argument("--topup-pq-ops", type=pathlib.Path, default=None, help="Path to pq_ops binary when --tx-version 2 and --topup-payout-keyfile is set")
    ap.add_argument("--topup-threshold-lamports", type=int, default=50_000_000, help="Minimum payout balance before sweeping fees to signer (default 0.05 SOL)")
    ap.add_argument("--topup-keep-lamports", type=int, default=2_000_000, help="Rent buffer left on payout account after sweep (default 0.002 SOL)")
    ap.add_argument("--dry-run", action="store_true", help="Report orphaned staging accounts without closing them")
    ap.add_argument("--watch-interval", type=int, default=0, help="If > 0, loop forever sleeping this many seconds between sweeps")
    args = ap.parse_args()

    rpc_url = load_rpc_url(args.rpc_url)
    kp = load_keypair(args.signer_keyfile) if args.signer_keyfile else None
    signer_pk = str(kp.pubkey()) if kp is not None else args.signer_pubkey
    if not signer_pk:
        raise SystemExit("provide --signer-keyfile or --signer-pubkey")

    while True:
        try:
            summary = sweep_once(
                rpc_url=rpc_url,
                signer_pk=signer_pk,
                kp=kp,
                kora_url=args.via_kora,
                upload_prog=args.upload_program,
                verifier_prog=args.verifier_program,
                min_age_seconds=args.min_age_seconds,
                limit=args.limit,
                dry_run=args.dry_run,
                tx_version=args.tx_version,
            )
            if args.topup_payout_keyfile:
                summary["topup"] = topup_from_payout(
                    rpc_url=rpc_url,
                    signer_pk=signer_pk,
                    payout_keyfile=args.topup_payout_keyfile,
                    tx_version=args.tx_version,
                    threshold_lamports=args.topup_threshold_lamports,
                    keep_lamports=args.topup_keep_lamports,
                    pq_ops=args.topup_pq_ops,
                    dry_run=args.dry_run,
                )
            print(json.dumps(summary), flush=True)
        except Exception as e:
            print(json.dumps({"error": str(e)}), flush=True)
            if args.watch_interval <= 0:
                raise
        if args.watch_interval <= 0:
            break
        time.sleep(args.watch_interval)


if __name__ == "__main__":
    main()
