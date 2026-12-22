#!/usr/bin/env python3
"""Deployment-SOL and staging-account recovery script for Aspis V2-PIN-5R.

Ports V1 recovery paths (aspis-upload CLOSE 0x02, verifier close_checkpoint
tag 7, deploy-buffer close, test SPL token account burn/close, throwaway SOL
sweep, and upgradeable program close) with full runtime parameterisation.

Immutability handling:
  - Under the V1/V2 production authority policy, verifier, registry, and upload
    are finalised immutable (upgradeAuthority == null). Their ProgramData and
    program accounts cannot be closed and are recorded explicitly under
    ``immutable_locked`` so reconciliation accounts for every lamport.
  - Pool retains upgrade authority and is only closed when --close-programs is
    passed explicitly (preventing accidental closure during routine staging or
    buffer cleanup).

Also supports standalone single-account recovery flags (--close-upload-seed,
--close-vcheck-seed, --close-buffer) for crash cleanup without a ledger.

Safety:
  - Refuses mainnet genesis unconditionally.
  - Refuses devnet genesis unless --allow-devnet is explicitly passed.
  - Idempotent: re-running after completion performs zero transfers and passes
    all assertions.
"""
from __future__ import annotations

import argparse
import base64
import json
import os
import subprocess
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path
from typing import Any

MAINNET_GENESIS = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d"
DEVNET_GENESIS = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"
LOADER_V3 = "BPFLoaderUpgradeab1e11111111111111111111111"
B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def log(msg: str) -> None:
    print(f"[{time.strftime('%H:%M:%S')}] {msg}", flush=True)


def b58encode(raw: bytes) -> str:
    n = int.from_bytes(raw, "big")
    out = ""
    while n:
        n, rem = divmod(n, 58)
        out = B58[rem] + out
    return "1" * (len(raw) - len(raw.lstrip(b"\x00"))) + out


def rpc_call(url: str, method: str, params: list[Any] | None = None) -> Any:
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    last_err: Exception | None = None
    for attempt in range(8):
        req = urllib.request.Request(url, data=body, headers={"Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=60) as resp:
                payload = json.load(resp)
        except urllib.error.HTTPError as e:
            last_err = e
            if e.code in (429, 500, 502, 503, 504):
                time.sleep(min(30.0, 1.5 * (2**attempt)))
                continue
            raise
        except (urllib.error.URLError, TimeoutError, ConnectionResetError, OSError) as e:
            last_err = e
            time.sleep(min(30.0, 1.5 * (2**attempt)))
            continue
        if payload.get("error") is not None:
            err = payload["error"]
            msg = str(err)
            if "429" in msg or "Too Many Requests" in msg or "rate" in msg.lower():
                last_err = RuntimeError(f"RPC {method} error: {err}")
                time.sleep(min(30.0, 1.5 * (2**attempt)))
                continue
            raise RuntimeError(f"RPC {method} error: {err}")
        return payload["result"]
    raise RuntimeError(f"RPC {method} exhausted retries: {last_err}")


def get_balance(url: str, pk: str) -> int:
    return int(rpc_call(url, "getBalance", [pk, {"commitment": "confirmed"}])["value"])


def get_account(url: str, pk: str) -> dict[str, Any] | None:
    return rpc_call(url, "getAccountInfo", [pk, {"encoding": "base64", "commitment": "confirmed"}])["value"]


def run_cmd(cmd: list[str], check: bool = True) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(cmd, text=True, capture_output=True)
    if check and proc.returncode != 0:
        raise RuntimeError(
            f"command failed ({proc.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc


def call_helper(helper_bin: Path, payload: dict[str, Any]) -> dict[str, Any]:
    proc = subprocess.run([str(helper_bin)], input=json.dumps(payload), text=True, capture_output=True)
    if proc.returncode != 0:
        raise RuntimeError(f"v2_ops_helper failed: {proc.stderr}")
    return json.loads(proc.stdout)


def send_and_confirm(url: str, wire: bytes) -> tuple[str, int]:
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
            tx = rpc_call(url, "getTransaction", [sig, {"encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": 1}])
            fee = int(tx["meta"]["fee"]) if tx and tx.get("meta") else 0
            return sig, fee
        time.sleep(0.15)
    raise TimeoutError(f"timeout confirming {sig}")


def close_seeded_account(
    url: str,
    helper_bin: Path,
    payer_kp: Path,
    payer_pk: str,
    program_id: str,
    seed: str,
    helper_kind: str,
) -> tuple[str, int, int]:
    derived = call_helper(
        helper_bin,
        {
            "action": "build_close_seeded",
            "payer": payer_pk,
            "program": program_id,
            "seed": seed,
            "kind": helper_kind,
        },
    )
    ix = derived["instruction"]
    target = derived["target"]
    info = get_account(url, target)
    if info is None or int(info["lamports"]) == 0:
        return "", 0, 0
    lamports = int(info["lamports"])
    bh = rpc_call(url, "getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"]
    signed = call_helper(
        helper_bin,
        {
            "action": "sign_tx_v1",
            "keypair_paths": [str(payer_kp)],
            "instructions": [ix],
            "blockhash": bh,
            "cu_limit": 50_000,
        },
    )
    sig, fee = send_and_confirm(url, bytes.fromhex(signed["wire_hex"]))
    return sig, lamports, fee


def get_programdata_authority(url: str, program_id: str, programdata_addr: str) -> tuple[int, str | None, bool]:
    info = get_account(url, programdata_addr)
    if info is None or int(info["lamports"]) == 0:
        return 0, None, False
    data = base64.b64decode(info["data"][0], validate=True)
    if data[:4] != b"\x03\x00\x00\x00" or len(data) < 45:
        raise RuntimeError(f"Unexpected ProgramData header for {program_id} ({programdata_addr})")
    auth = b58encode(data[13:45]) if data[12] == 1 else None
    return int(info["lamports"]), auth, True


def save_json_atomic(path: Path, data: dict[str, Any]) -> None:
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(data, indent=2) + "\n")
    os.replace(tmp, path)


def parse_args() -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Recover SOL from an Aspis V2 RPC run")
    ap.add_argument("--rpc-url", required=True, help="Solana JSON-RPC endpoint URL")
    ap.add_argument("--allow-devnet", action="store_true", help="Required if target cluster is devnet")
    ap.add_argument("--authority-keypair", required=True, type=Path)
    ap.add_argument("--payer-keypair", type=Path, default=None)
    ap.add_argument("--recipient", default=None, help="Recipient pubkey (defaults to payer)")
    ap.add_argument("--helper-bin", required=True, type=Path)
    ap.add_argument("--agave-bin", required=True, type=Path)
    ap.add_argument("--ledger", type=Path, default=None, help="Path to rent_ledger.json")
    ap.add_argument("--close-programs", action="store_true", help="Close upgradeable programs in ledger (immutable programs are skipped)")

    # Standalone crash-recovery options (no ledger required)
    ap.add_argument("--close-upload-program", default=None)
    ap.add_argument("--close-upload-seed", action="append", default=[])
    ap.add_argument("--close-verifier-program", default=None)
    ap.add_argument("--close-vcheck-seed", action="append", default=[])
    ap.add_argument("--close-buffer", action="append", default=[])
    return ap.parse_args()


def main() -> None:
    args = parse_args()
    solana_bin = str(args.agave_bin / "solana")
    keygen_bin = str(args.agave_bin / "solana-keygen")
    spl_bin = str(args.agave_bin / "spl-token")

    parsed_rpc = urllib.parse.urlparse(args.rpc_url)
    if (parsed_rpc.hostname not in ("127.0.0.1", "localhost", "::1")) and not args.allow_devnet:
        raise SystemExit(
            f"REFUSING non-loopback RPC host {parsed_rpc.hostname!r}: local-validator-only by default (pass --allow-devnet for devnet)."
        )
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

    if args.ledger is None and not (args.close_upload_seed or args.close_vcheck_seed or args.close_buffer):
        raise SystemExit("Supply --ledger or at least one standalone --close-* option")

    auth_before = get_balance(args.rpc_url, auth_pk)
    payer_before = get_balance(args.rpc_url, payer_pk)
    recip_before = get_balance(args.rpc_url, recipient)
    log(f"Starting recovery: recipient={recipient} balance_before={recip_before}")

    standalone_fees = 0

    # Standalone upload staging closes
    if args.close_upload_seed:
        if not args.close_upload_program:
            raise SystemExit("--close-upload-seed requires --close-upload-program")
        for seed in args.close_upload_seed:
            sig, lam, fee = close_seeded_account(
                args.rpc_url, args.helper_bin, payer_kp, payer_pk, args.close_upload_program, seed, "upload"
            )
            standalone_fees += fee
            log(f"Standalone upload close seed={seed}: recovered={lam} fee={fee} sig={sig[:16]}..")

    # Standalone verifier checkpoint closes
    if args.close_vcheck_seed:
        if not args.close_verifier_program:
            raise SystemExit("--close-vcheck-seed requires --close-verifier-program")
        for seed in args.close_vcheck_seed:
            sig, lam, fee = close_seeded_account(
                args.rpc_url, args.helper_bin, payer_kp, payer_pk, args.close_verifier_program, seed, "checkpoint"
            )
            standalone_fees += fee
            log(f"Standalone vcheck close seed={seed}: recovered={lam} fee={fee} sig={sig[:16]}..")

    # Standalone deploy-buffer closes
    for buf_addr in args.close_buffer:
        info = get_account(args.rpc_url, buf_addr)
        if info is None or int(info["lamports"]) == 0:
            log(f"Buffer {buf_addr}: already closed")
            continue
        b0 = get_balance(args.rpc_url, recipient)
        run_cmd([
            solana_bin, "-u", args.rpc_url, "program", "close", buf_addr,
            "--authority", str(auth_kp), "--recipient", recipient, "--keypair", str(payer_kp),
        ])
        b1 = get_balance(args.rpc_url, recipient)
        log(f"Standalone buffer close {buf_addr}: net_recipient_delta={b1 - b0}")

    if args.ledger is None:
        return

    ledger = json.loads(args.ledger.read_text())
    recovery_fees = standalone_fees

    # 1 & 2. Close still-open upload staging and verifier checkpoint accounts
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
            sig, lamports, fee = close_seeded_account(
                args.rpc_url, args.helper_bin, payer_kp, payer_pk, acct["owner"], acct["seed"], helper_kind
            )
            recovery_fees += fee
            acct["status"] = "closed"
            acct["lamports_recovered"] = lamports
            acct["close_fee_lamports"] = fee
            acct["close_signature"] = sig
            log(f"Closed {kind} {addr}: recovered={lamports} fee={fee} sig={sig[:16]}..")

        elif kind == "spl_token_account":
            owner_kp = acct["owner_keypair_path"]
            data = base64.b64decode(info["data"][0], validate=True)
            tok_amount = int.from_bytes(data[64:72], "little")
            if tok_amount > 0:
                decimals = int(acct.get("decimals", 6))
                # Use exact integer decimal formatting without float rounding
                whole, frac = divmod(tok_amount, 10 ** decimals)
                amt_str = f"{whole}.{frac:0{decimals}d}" if decimals > 0 else str(whole)
                run_cmd([
                    spl_bin, "-u", args.rpc_url, "burn", addr, amt_str,
                    "--owner", owner_kp, "--fee-payer", str(payer_kp),
                ])
                recovery_fees += 5000
            lamports = int(info["lamports"])
            res = run_cmd([
                spl_bin, "-u", args.rpc_url, "close", "--address", addr,
                "--owner", owner_kp, "--recipient", recipient, "--fee-payer", str(payer_kp),
            ])
            sig = ""
            for line in res.stdout.splitlines():
                if "Signature:" in line:
                    sig = line.split("Signature:")[-1].strip()
            recovery_fees += 5000
            acct["status"] = "closed"
            acct["lamports_recovered"] = lamports
            acct["close_signature"] = sig
            log(f"Closed SPL token account {acct['name']} ({addr}): recovered={lamports}")

        elif kind == "test_sol_account":
            kp_path = acct["keypair_path"]
            lamports = int(info["lamports"])
            if lamports > 0:
                res = run_cmd([
                    solana_bin, "-u", args.rpc_url, "transfer", recipient, f"{lamports / 1e9:.9f}",
                    "--from", kp_path, "--fee-payer", str(payer_kp), "--allow-unfunded-recipient",
                    "--output", "json",
                ])
                sig = json.loads(res.stdout).get("signature", "")
                recovery_fees += 5000
                acct["status"] = "closed"
                acct["lamports_recovered"] = lamports
                acct["close_signature"] = sig
                log(f"Swept test SOL account {acct['name']} ({addr}): recovered={lamports} sig={sig[:16]}..")

    # 3. Close all open deploy buffers belonging to authority (both tracked and untracked)
    open_bufs_before = json.loads(
        run_cmd([
            solana_bin, "-u", args.rpc_url, "program", "show", "--buffers",
            "--buffer-authority", auth_pk, "--output", "json",
        ]).stdout
    ).get("buffers", [])
    buf_lamports_before = {b["address"]: int(b["lamports"]) for b in open_bufs_before}
    if open_bufs_before:
        b0 = get_balance(args.rpc_url, recipient)
        run_cmd([
            solana_bin, "-u", args.rpc_url, "program", "close", "--buffers",
            "--authority", str(auth_kp), "--recipient", recipient, "--keypair", str(payer_kp),
        ])
        b1 = get_balance(args.rpc_url, recipient)
        log(f"Closed {len(open_bufs_before)} open buffer(s): net_recipient_delta={b1 - b0}")
        for b in ledger.get("buffers", []):
            if b["address"] in buf_lamports_before:
                b["status"] = "closed"
                b["lamports_recovered"] = buf_lamports_before[b["address"]]
                recovery_fees += 5000
    else:
        for b in ledger.get("buffers", []):
            if b.get("status") != "consumed_by_deploy":
                info = get_account(args.rpc_url, b["address"])
                if info is None or int(info["lamports"]) == 0:
                    b["status"] = "closed"

    # 4. Handle programs: close upgradeable only when --close-programs is supplied;
    #    record immutable programs explicitly as non-recoverable.
    for prog in reversed(ledger.get("programs", [])):
        if prog.get("status") == "closed":
            continue
        pid = prog["program_id"]
        pd = prog["programdata_address"]
        pd_lamports, onchain_auth, exists = get_programdata_authority(args.rpc_url, pid, pd)
        if not exists:
            prog["status"] = "closed"
            continue
        if onchain_auth is None:
            prog["status"] = "immutable_locked"
            prog["recoverable"] = False
            prog["immutable_locked_lamports"] = pd_lamports + int(prog.get("program_rent_lamports", 0))
            log(f"Skipping immutable program {prog['name']} ({pid}): {prog['immutable_locked_lamports']} lamports locked permanently")
            continue
        if not args.close_programs:
            log(f"Leaving upgradeable program {prog['name']} ({pid}) open (pass --close-programs to close)")
            continue
        if onchain_auth != auth_pk:
            raise RuntimeError(f"Program {prog['name']} ({pid}) authority {onchain_auth} != {auth_pk}")
        prog_acct_info = get_account(args.rpc_url, pid)
        prog_acct_lamports = int(prog_acct_info["lamports"]) if prog_acct_info else 0
        b0 = get_balance(args.rpc_url, recipient)
        res = run_cmd([
            solana_bin, "-u", args.rpc_url, "program", "close", pid,
            "--bypass-warning", "--authority", str(auth_kp), "--recipient", recipient,
            "--keypair", str(payer_kp), "--output", "json",
        ])
        b1 = get_balance(args.rpc_url, recipient)
        prog_acct_after = get_account(args.rpc_url, pid)
        prog_shell_after = int(prog_acct_after["lamports"]) if prog_acct_after else 0
        sig = ""
        try:
            out_j = json.loads(res.stdout)
            sig = out_j.get("signature", "")
            if not sig and isinstance(out_j.get("closed"), list) and out_j["closed"]:
                sig = out_j["closed"][0].get("signature", "")
        except Exception:
            pass
        if not sig:
            sigs = rpc_call(args.rpc_url, "getSignaturesForAddress", [pd, {"limit": 1, "commitment": "confirmed"}])
            if isinstance(sigs, list) and sigs:
                sig = sigs[0].get("signature", "")
        prog["status"] = "closed"
        prog["programdata_lamports_before_close"] = pd_lamports
        prog["program_shell_lamports_before_close"] = prog_acct_lamports
        prog["program_shell_lamports_after_close"] = prog_shell_after
        prog["lamports_recovered"] = max(0, b1 - b0)
        prog["close_signature"] = sig
        log(
            f"Closed upgradeable program {prog['name']} ({pid}): "
            f"pd_before={pd_lamports} shell_after={prog_shell_after} net_delta={b1 - b0} sig={sig[:16]}.."
        )

    # Verify zero open deploy buffers remain
    open_bufs_after = json.loads(
        run_cmd([
            solana_bin, "-u", args.rpc_url, "program", "show", "--buffers",
            "--buffer-authority", auth_pk, "--output", "json",
        ]).stdout
    ).get("buffers", [])
    assert len(open_bufs_after) == 0, f"buffers still open: {open_bufs_after}"

    # Verify zero open recoverable staging / checkpoint accounts remain
    for acct in ledger.get("accounts", []):
        if acct.get("recoverable") and acct.get("kind") in ("upload_staging", "verifier_checkpoint"):
            info = get_account(args.rpc_url, acct["address"])
            assert info is None or int(info["lamports"]) == 0, f"recoverable account still open: {acct['address']}"

    auth_after = get_balance(args.rpc_url, auth_pk)
    payer_after = get_balance(args.rpc_url, payer_pk)
    recip_after = get_balance(args.rpc_url, recipient)

    immutable_locked = sum(int(p.get("immutable_locked_lamports", 0)) for p in ledger.get("programs", []))
    open_upgradeable = 0
    for p in ledger.get("programs", []):
        if p.get("status") == "deployed_upgradeable":
            open_upgradeable += int(p.get("programdata_rent_lamports", 0)) + int(p.get("program_rent_lamports", 0))
    closed_shell_rent = sum(int(p.get("program_shell_lamports_after_close", 0)) for p in ledger.get("programs", []))
    prog_recovered = sum(int(p.get("lamports_recovered", 0)) for p in ledger.get("programs", []))
    acct_recoverable = sum(int(a.get("rent_lamports", 0)) for a in ledger.get("accounts", []) if a.get("recoverable"))
    acct_recovered = sum(int(a.get("lamports_recovered", 0)) for a in ledger.get("accounts", []) if a.get("recoverable"))
    acct_unrecoverable = sum(int(a.get("rent_lamports", 0)) for a in ledger.get("accounts", []) if not a.get("recoverable"))
    buf_recovered = sum(int(b.get("lamports_recovered", 0)) for b in ledger.get("buffers", []))

    start_total = int(ledger["meta"]["authority_balance_start"])
    end_total = auth_after
    if auth_pk != payer_pk:
        start_total += int(ledger["meta"]["payer_balance_start"])
        end_total += payer_after

    total_net_spent = start_total - end_total
    known_locked = immutable_locked + open_upgradeable + closed_shell_rent + acct_unrecoverable
    implied_fees = total_net_spent - known_locked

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
            "immutable_programs_locked": immutable_locked,
            "open_upgradeable_programs_rent": open_upgradeable,
            "closed_program_shell_rent": closed_shell_rent,
            "upgradeable_programs_recovered": prog_recovered,
            "buffers_recovered": buf_recovered,
            "recoverable_accounts_rent": acct_recoverable,
            "recoverable_accounts_recovered": acct_recovered,
            "unrecoverable_pdas_and_mint_rent": acct_unrecoverable,
            "total_net_spent": total_net_spent,
            "implied_tx_fees_and_deposits": implied_fees,
        },
    }
    save_json_atomic(args.ledger, ledger)
    log(
        f"Recovery complete: recipient_delta={recip_after - recip_before} lamports "
        f"immutable_locked={immutable_locked} closed_shells={closed_shell_rent} "
        f"unrecoverable_pdas={acct_unrecoverable} total_net_spent={total_net_spent}"
    )


if __name__ == "__main__":
    main()
