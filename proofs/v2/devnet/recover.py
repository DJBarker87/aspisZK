#!/usr/bin/env python3
"""Deployment-SOL recovery script for Aspis V2 (F5H-A2T) real-RPC runs.

Reads rent_ledger.json produced by run_v2_rpc.py and idempotently closes every
recoverable resource created during the run, returning all recoverable lamports
to the recipient/payer:
  1. Any open aspis-upload staging accounts (upload CLOSE instruction)
  2. Any open verifier checkpoint (vcheck) accounts (verifier tag-7 CLOSE)
  3. Any open test SPL token accounts (burn leftover test tokens + spl-token close)
  4. Any throwaway test SOL accounts (sweep full lamport balance back to payer)
  5. Any open loader-v3 deploy buffers (solana program close --buffers + tracked buffers)
  6. Every deployed upgradeable program (solana program close --bypass-warning)

Updates rent_ledger.json with exact pre/post balances, close signatures,
lamports recovered per item, and unrecoverable PDA/vault/fee reconciliation.

Safety: refuses mainnet genesis unconditionally; refuses devnet genesis unless
--allow-devnet is explicitly passed.
"""
from __future__ import annotations

import argparse
import base64
import json
import os
import subprocess
import time
import urllib.request
from pathlib import Path
from typing import Any

MAINNET_GENESIS = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d"
DEVNET_GENESIS = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"


def log(msg: str) -> None:
    print(f"[{time.strftime('%H:%M:%S')}] {msg}", flush=True)


def rpc_call(url: str, method: str, params: list[Any] | None = None) -> Any:
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    req = urllib.request.Request(url, data=body, headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=60) as resp:
        payload = json.load(resp)
    if "error" in payload and payload["error"] is not None:
        raise RuntimeError(f"RPC {method} error: {payload['error']}")
    return payload["result"]


def get_balance(url: str, pk: str) -> int:
    return int(rpc_call(url, "getBalance", [pk, {"commitment": "confirmed"}])["value"])


def get_account(url: str, pk: str) -> dict[str, Any] | None:
    return rpc_call(url, "getAccountInfo", [pk, {"encoding": "base64", "commitment": "confirmed"}])["value"]


def run_cmd(cmd: list[str], check: bool = True) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(cmd, text=True, capture_output=True)
    if check and proc.returncode != 0:
        raise RuntimeError(f"command failed ({proc.returncode}): {' '.join(cmd)}\nstdout:\n{proc.stdout}\nstderr:\n{proc.stderr}")
    return proc


def call_helper(helper_bin: Path, payload: dict[str, Any]) -> dict[str, Any]:
    proc = subprocess.run([str(helper_bin)], input=json.dumps(payload), text=True, capture_output=True)
    if proc.returncode != 0:
        raise RuntimeError(f"v2_rpc_helper failed: {proc.stderr}")
    return json.loads(proc.stdout)


def send_and_confirm(url: str, wire: bytes) -> str:
    sig = rpc_call(
        url,
        "sendTransaction",
        [base64.b64encode(wire).decode("ascii"), {"encoding": "base64", "skipPreflight": False, "preflightCommitment": "confirmed"}],
    )
    deadline = time.monotonic() + 60.0
    while time.monotonic() < deadline:
        st = rpc_call(url, "getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st is not None and st.get("confirmationStatus") in ("confirmed", "finalized"):
            if st.get("err") is not None:
                raise RuntimeError(f"tx {sig} failed: {st['err']}")
            return sig
        time.sleep(0.15)
    raise TimeoutError(f"timeout confirming {sig}")


def main() -> None:
    ap = argparse.ArgumentParser(description="Recover rent from an Aspis V2 F5H-A2T RPC run")
    ap.add_argument("--ledger", required=True, type=Path, help="Path to rent_ledger.json")
    ap.add_argument("--rpc-url", default="http://127.0.0.1:18899")
    ap.add_argument("--allow-devnet", action="store_true", help="Required if target cluster is devnet")
    ap.add_argument("--authority-keypair", required=True, type=Path)
    ap.add_argument("--payer-keypair", type=Path, default=None)
    ap.add_argument("--recipient", default=None, help="Recipient pubkey (defaults to authority/payer)")
    ap.add_argument("--helper-bin", required=True, type=Path)
    ap.add_argument("--agave-bin", required=True, type=Path)
    args = ap.parse_args()

    solana_bin = str(args.agave_bin / "solana")
    keygen_bin = str(args.agave_bin / "solana-keygen")
    spl_bin = str(args.agave_bin / "spl-token")

    genesis = rpc_call(args.rpc_url, "getGenesisHash")
    if genesis == MAINNET_GENESIS:
        raise SystemExit("REFUSING recovery on mainnet!")
    if genesis == DEVNET_GENESIS and not args.allow_devnet:
        raise SystemExit("REFUSING recovery on devnet without --allow-devnet!")

    auth_kp = args.authority_keypair.resolve()
    payer_kp = (args.payer_keypair or auth_kp).resolve()
    auth_pk = run_cmd([keygen_bin, "pubkey", str(auth_kp)]).stdout.strip()
    payer_pk = run_cmd([keygen_bin, "pubkey", str(payer_kp)]).stdout.strip()
    recipient = args.recipient or payer_pk

    ledger = json.loads(args.ledger.read_text())
    auth_before = get_balance(args.rpc_url, auth_pk)
    payer_before = get_balance(args.rpc_url, payer_pk)
    recip_before = get_balance(args.rpc_url, recipient)
    log(f"Starting recovery: recipient={recipient} balance_before={recip_before}")

    # 1 & 2. Close any still-open upload staging or vcheck accounts
    for acct in ledger.get("accounts", []):
        if acct.get("status") == "closed" or not acct.get("recoverable"):
            continue
        kind = acct.get("kind")
        addr = acct["address"]
        info = get_account(args.rpc_url, addr)
        if info is None or int(info["lamports"]) == 0:
            acct["status"] = "closed"
            continue

        if kind in ("upload_staging", "verifier_checkpoint"):
            helper_kind = "upload" if kind == "upload_staging" else "checkpoint"
            ix = call_helper(
                args.helper_bin,
                {
                    "action": "build_close_seeded",
                    "payer": payer_pk,
                    "program": acct["owner"],
                    "seed": acct["seed"],
                    "kind": helper_kind,
                },
            )["instruction"]
            bh = rpc_call(args.rpc_url, "getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"]
            signed = call_helper(
                args.helper_bin,
                {
                    "action": "sign_tx_v1",
                    "keypair_paths": [str(payer_kp)],
                    "instructions": [ix],
                    "blockhash": bh,
                    "cu_limit": 50_000,
                },
            )
            lamports = int(info["lamports"])
            sig = send_and_confirm(args.rpc_url, bytes.fromhex(signed["wire_hex"]))
            acct["status"] = "closed"
            acct["lamports_recovered"] = lamports
            acct["close_signature"] = sig
            log(f"Closed {kind} {addr}: recovered {lamports} lamports (sig={sig[:16]}..)")

        elif kind == "spl_token_account":
            owner_kp = acct["owner_keypair_path"]
            data = base64.b64decode(info["data"][0])
            tok_amount = int.from_bytes(data[64:72], "little")
            if tok_amount > 0:
                run_cmd([
                    spl_bin, "-u", args.rpc_url, "burn", addr, f"{tok_amount / 1e6:.6f}",
                    "--owner", owner_kp, "--fee-payer", str(payer_kp),
                ])
            lamports = int(info["lamports"])
            res = run_cmd([
                spl_bin, "-u", args.rpc_url, "close", "--address", addr,
                "--owner", owner_kp, "--recipient", recipient, "--fee-payer", str(payer_kp),
            ])
            sig = ""
            for line in res.stdout.splitlines():
                if "Signature:" in line:
                    sig = line.split("Signature:")[-1].strip()
            acct["status"] = "closed"
            acct["lamports_recovered"] = lamports
            acct["close_signature"] = sig
            log(f"Closed SPL token account {acct['name']} ({addr}): recovered {lamports} lamports")

        elif kind == "test_sol_account":
            kp_path = acct["keypair_path"]
            lamports = int(info["lamports"])
            if lamports > 0:
                res = run_cmd([
                    solana_bin, "-u", args.rpc_url, "transfer", recipient, str(lamports / 1e9),
                    "--from", kp_path, "--fee-payer", str(payer_kp), "--allow-unfunded-recipient",
                    "--output", "json",
                ])
                sig = json.loads(res.stdout).get("signature", "")
                acct["status"] = "closed"
                acct["lamports_recovered"] = lamports
                acct["close_signature"] = sig
                log(f"Swept test SOL account {acct['name']} ({addr}): recovered {lamports} lamports (sig={sig[:16]}..)")

    # 3. Close any remaining open buffers belonging to authority
    buf_res = run_cmd(
        [
            solana_bin, "-u", args.rpc_url, "program", "close", "--buffers",
            "--authority", str(auth_kp), "--recipient", recipient, "--keypair", str(auth_kp),
        ],
        check=False,
    )
    if buf_res.returncode == 0 and buf_res.stdout.strip():
        log(f"Closed open buffers: {buf_res.stdout.strip().splitlines()[-1]}")
    for b in ledger.get("buffers", []):
        info = get_account(args.rpc_url, b["address"])
        if info is None or int(info["lamports"]) == 0:
            if b.get("status") != "consumed_by_deploy":
                b["status"] = "closed"

    # 4. Close every deployed UPGRADEABLE program (in reverse order: verifier, pool, upload, registry)
    for prog in reversed(ledger.get("programs", [])):
        if prog.get("status") == "closed":
            continue
        pid = prog["program_id"]
        pd = prog["programdata_address"]
        pd_info = get_account(args.rpc_url, pd)
        if pd_info is None or int(pd_info["lamports"]) == 0:
            prog["status"] = "closed"
            continue
        pd_lamports = int(pd_info["lamports"])
        b0 = get_balance(args.rpc_url, recipient)
        res = run_cmd([
            solana_bin, "-u", args.rpc_url, "program", "close", pid,
            "--bypass-warning", "--authority", str(auth_kp), "--recipient", recipient,
            "--keypair", str(auth_kp), "--output", "json",
        ])
        b1 = get_balance(args.rpc_url, recipient)
        # Note: program close returns ProgramData rent (program account itself stays with its tiny 36-byte rent, or is closed depending on Agave version)
        sig = ""
        try:
            out_j = json.loads(res.stdout)
            sig = out_j.get("signature", "")
            if not sig and isinstance(out_j.get("closed"), list) and out_j["closed"]:
                sig = out_j["closed"][0].get("signature", "")
        except Exception:
            for line in res.stdout.splitlines():
                if "Signature:" in line:
                    sig = line.split("Signature:")[-1].strip()
        if not sig:
            try:
                sigs = rpc_call(args.rpc_url, "getSignaturesForAddress", [pd, {"limit": 1, "commitment": "confirmed"}])
                if isinstance(sigs, list) and sigs:
                    sig = sigs[0].get("signature", "")
            except Exception:
                pass
        prog["status"] = "closed"
        prog["lamports_recovered"] = max(0, b1 - b0)
        prog["programdata_lamports_before_close"] = pd_lamports
        prog["close_signature"] = sig
        log(
            f"Closed program {prog['name']} ({pid}): pd_before={pd_lamports}, "
            f"net_recipient_delta={b1 - b0} lamports (sig={sig[:16]}..)"
        )

    # Verify zero remaining open buffers for authority
    open_bufs = json.loads(
        run_cmd([solana_bin, "-u", args.rpc_url, "program", "show", "--buffers", "--buffer-authority", auth_pk, "--output", "json"]).stdout
    )
    assert len(open_bufs.get("buffers", [])) == 0, f"buffers still open: {open_bufs}"

    auth_after = get_balance(args.rpc_url, auth_pk)
    payer_after = get_balance(args.rpc_url, payer_pk)
    recip_after = get_balance(args.rpc_url, recipient)

    # Reconciliation summary
    prog_rent_total = sum(p["programdata_rent_lamports"] + p["program_rent_lamports"] for p in ledger["programs"])
    prog_recovered = sum(p.get("lamports_recovered", 0) for p in ledger["programs"])
    acct_recoverable = sum(a["rent_lamports"] for a in ledger["accounts"] if a.get("recoverable"))
    acct_recovered = sum(a.get("lamports_recovered", 0) for a in ledger["accounts"] if a.get("recoverable"))
    acct_unrecoverable = sum(a["rent_lamports"] for a in ledger["accounts"] if not a.get("recoverable"))

    ledger["recovery"] = {
        "completed_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "recipient": recipient,
        "authority_balance_before": auth_before,
        "authority_balance_after": auth_after,
        "payer_balance_before": payer_before,
        "payer_balance_after": payer_after,
        "recipient_balance_before": recip_before,
        "recipient_balance_after": recip_after,
        "recipient_net_recovered_during_script": recip_after - recip_before,
        "open_buffers_remaining": 0,
        "summary_lamports": {
            "programs_deployed_rent": prog_rent_total,
            "programs_recovered": prog_recovered,
            "recoverable_accounts_rent": acct_recoverable,
            "recoverable_accounts_recovered": acct_recovered,
            "unrecoverable_pdas_and_mint_rent": acct_unrecoverable,
            "total_net_spent_by_authority_and_payer": (
                (ledger["meta"]["authority_balance_start"] - auth_after)
                if auth_pk == payer_pk
                else (ledger["meta"]["authority_balance_start"] - auth_after)
                + (ledger["meta"]["payer_balance_start"] - payer_after)
            ),
        },
    }

    tmp = args.ledger.with_suffix(".tmp")
    tmp.write_text(json.dumps(ledger, indent=2) + "\n")
    os.replace(tmp, args.ledger)
    log(
        f"Recovery COMPLETE: recipient gained {recip_after - recip_before} lamports "
        f"({(recip_after - recip_before) / 1e9:.6f} SOL); total net spent across whole run = "
        f"{ledger['recovery']['summary_lamports']['total_net_spent_by_authority_and_payer']} lamports "
        f"({ledger['recovery']['summary_lamports']['total_net_spent_by_authority_and_payer'] / 1e9:.6f} SOL)."
    )


if __name__ == "__main__":
    main()
