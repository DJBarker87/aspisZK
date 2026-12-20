#!/usr/bin/env python3
"""End-to-end local validator test for Aspis V2-PIN-2 deployment, authority
auditing, single-transaction lifecycle, and full SOL recovery.

Uses fresh throwaway keypairs only, talks strictly to a loopback RPC URL, and
never touches any existing wallet or simulator keys.

Usage:
  run_local_e2e.py \\
    --rpc-url http://127.0.0.1:18999 \\
    --agave-bin <agave_bin_dir> \\
    --helper-bin <v2_ops_helper_bin> \\
    --pool-so <aspis_pool.so> \\
    --verifier-so <verifier_id_bound.so> \\
    --registry-so <aspis_registry.so> \\
    --upload-so <aspis_upload.so> \\
    --work-dir <scratch_work_dir> \\
    --out-json <evidence_out.json>
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
import subprocess
import sys
import time
import urllib.request
from pathlib import Path
from typing import Any

MAINNET_GENESIS = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d"
DEVNET_GENESIS = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"
DOMAIN_HEX = "55" * 32
SETTLE_CU_LIMIT = 1_299_999
UPLOAD_HEADER_PLUS_PROOF_STAGING_BYTES = 848 + 65_372  # 66,220 bytes
VCHECK_BYTES = 1768
LOADER_V3_BUFFER_HEADER = 37


def log(msg: str) -> None:
    print(f"[{time.strftime('%H:%M:%S')}] {msg}", flush=True)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def rpc_call(url: str, method: str, params: list[Any] | None = None) -> Any:
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode()
    req = urllib.request.Request(url, data=body, headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=60) as resp:
        payload = json.load(resp)
    if payload.get("error") is not None:
        raise RuntimeError(f"RPC {method} error: {payload['error']}")
    return payload["result"]


def get_balance(url: str, pk: str) -> int:
    return int(rpc_call(url, "getBalance", [pk, {"commitment": "confirmed"}])["value"])


def get_rent_min(url: str, space: int) -> int:
    return int(rpc_call(url, "getMinimumBalanceForRentExemption", [space]))


def get_account_info(url: str, pk: str) -> dict[str, Any] | None:
    return rpc_call(url, "getAccountInfo", [pk, {"encoding": "base64", "commitment": "confirmed"}])["value"]


def get_account_bytes(url: str, pk: str) -> bytes | None:
    info = get_account_info(url, pk)
    if info is None:
        return None
    return base64.b64decode(info["data"][0], validate=True)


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


def send_and_confirm(url: str, wire: bytes, skip_preflight: bool = False) -> dict[str, Any]:
    sig = rpc_call(
        url,
        "sendTransaction",
        [
            base64.b64encode(wire).decode("ascii"),
            {"encoding": "base64", "skipPreflight": skip_preflight, "preflightCommitment": "confirmed"},
        ],
    )
    deadline = time.monotonic() + 60.0
    while time.monotonic() < deadline:
        st = rpc_call(url, "getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st is not None and st.get("confirmationStatus") in ("confirmed", "finalized"):
            tx = rpc_call(
                url,
                "getTransaction",
                [sig, {"encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": 1}],
            )
            if tx is not None:
                return tx
        time.sleep(0.15)
    raise TimeoutError(f"timeout confirming {sig}")


def send_ixs(
    url: str,
    helper_bin: Path,
    signers: list[Path],
    ixs: list[dict[str, Any]],
    cu_limit: int = 400_000,
    expect_fail: bool = False,
) -> tuple[str, int, int, bytes]:
    bh = rpc_call(url, "getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"]
    signed = call_helper(
        helper_bin,
        {
            "action": "sign_tx_v1",
            "keypair_paths": [str(p) for p in signers],
            "instructions": ixs,
            "blockhash": bh,
            "cu_limit": cu_limit,
        },
    )
    wire = bytes.fromhex(signed["wire_hex"])
    if expect_fail:
        try:
            tx = send_and_confirm(url, wire, skip_preflight=True)
        except Exception:
            return signed["signature"], 0, 0, b""
        if tx["meta"]["err"] is None:
            raise AssertionError(f"Expected failure but tx succeeded: {signed['signature']}")
        return signed["signature"], int(tx["meta"].get("computeUnitsConsumed", 0)), int(tx["meta"]["fee"]), b""
    tx = send_and_confirm(url, wire, skip_preflight=False)
    if tx["meta"]["err"] is not None:
        raise RuntimeError(f"Transaction failed: {tx['meta']['err']}\nlogs={tx['meta'].get('logMessages')}")
    ret = b""
    rd = tx["meta"].get("returnData")
    if rd and rd.get("data"):
        ret = base64.b64decode(rd["data"][0], validate=True)
    return signed["signature"], int(tx["meta"].get("computeUnitsConsumed", 0)), int(tx["meta"]["fee"]), ret


def wait_for_slot(url: str, target_slot: int) -> None:
    while int(rpc_call(url, "getSlot", [{"commitment": "confirmed"}])) < target_slot:
        time.sleep(0.4)


def gen_keypair(keygen_bin: str, path: Path) -> str:
    if not path.exists():
        run_cmd([keygen_bin, "new", "--no-bip39-passphrase", "--silent", "-o", str(path)])
        os.chmod(path, 0o600)
    return run_cmd([keygen_bin, "pubkey", str(path)]).stdout.strip()


def save_json_atomic(path: Path, data: dict[str, Any]) -> None:
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(data, indent=2) + "\n")
    os.replace(tmp, path)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--rpc-url", required=True)
    ap.add_argument("--agave-bin", required=True, type=Path)
    ap.add_argument("--helper-bin", required=True, type=Path)
    ap.add_argument("--pool-so", required=True, type=Path)
    ap.add_argument("--verifier-so", required=True, type=Path)
    ap.add_argument("--registry-so", required=True, type=Path)
    ap.add_argument("--upload-so", required=True, type=Path)
    ap.add_argument("--work-dir", required=True, type=Path)
    ap.add_argument("--out-json", required=True, type=Path)
    ap.add_argument("--pool-keypair", type=Path, default=None, help="Pre-generated throwaway pool keypair")
    ap.add_argument("--registry-keypair", type=Path, default=None, help="Pre-generated throwaway registry keypair")
    args = ap.parse_args()

    # Safety: loopback only, refuse mainnet and devnet unconditionally
    if "127.0.0.1" not in args.rpc_url and "localhost" not in args.rpc_url:
        raise SystemExit("run_local_e2e.py only permits loopback RPC URLs")
    genesis = rpc_call(args.rpc_url, "getGenesisHash")
    if genesis in (MAINNET_GENESIS, DEVNET_GENESIS):
        raise SystemExit(f"REFUSING to run local e2e against live cluster genesis {genesis}")

    ops_dir = Path(__file__).resolve().parent
    solana_bin = str(args.agave_bin / "solana")
    keygen_bin = str(args.agave_bin / "solana-keygen")

    work = args.work_dir.resolve()
    keys_dir = work / "keys"
    buf_dir = work / "buffers"
    cache_dir = work / "proof-cache"
    keys_dir.mkdir(parents=True, exist_ok=True)
    os.chmod(keys_dir, 0o700)
    buf_dir.mkdir(parents=True, exist_ok=True)
    cache_dir.mkdir(parents=True, exist_ok=True)

    ledger_path = work / "rent_ledger.json"
    manifest_path = work / "deploy_manifest.json"
    snapshot_path = work / "authorities.json"
    hashes_path = work / "expected_hashes.json"

    # Generate throwaway keypairs (distinct governance authority for Registry V2)
    auth_kp = keys_dir / "authority.json"
    auth_pk = gen_keypair(keygen_bin, auth_kp)
    reg_auth_kp = keys_dir / "registry_governance.json"
    reg_auth_pk = gen_keypair(keygen_bin, reg_auth_kp)
    pool_kp = args.pool_keypair.resolve() if args.pool_keypair else (keys_dir / "pool.json")
    registry_kp = args.registry_keypair.resolve() if args.registry_keypair else (keys_dir / "registry.json")
    pool_pk = gen_keypair(keygen_bin, pool_kp)
    verifier_kp = keys_dir / "verifier.json"
    verifier_pk = gen_keypair(keygen_bin, verifier_kp)
    registry_pk = gen_keypair(keygen_bin, registry_kp)
    upload_kp = keys_dir / "upload.json"
    upload_pk = gen_keypair(keygen_bin, upload_kp)

    dest_kp = keys_dir / "test_sol_dest.json"
    dest_pk = gen_keypair(keygen_bin, dest_kp)
    wrong_dest_kp = keys_dir / "test_sol_wrong_dest.json"
    wrong_dest_pk = gen_keypair(keygen_bin, wrong_dest_kp)
    payout_kp = keys_dir / "test_sol_payout.json"
    payout_pk = gen_keypair(keygen_bin, payout_kp)
    abandoned_buf_kp = buf_dir / "buffer-abandoned.json"
    abandoned_buf_pk = gen_keypair(keygen_bin, abandoned_buf_kp)

    # Airdrop 50 SOL to authority
    log(f"Airdropping 50 SOL to throwaway authority {auth_pk}...")
    run_cmd([solana_bin, "-u", args.rpc_url, "airdrop", "50", auth_pk])
    start_bal = get_balance(args.rpc_url, auth_pk)
    log(f"Authority starting balance: {start_bal} lamports")

    pool_sha = sha256_file(args.pool_so)
    verifier_sha = sha256_file(args.verifier_so)
    registry_sha = sha256_file(args.registry_so)
    upload_sha = sha256_file(args.upload_so)
    hashes_path.write_text(json.dumps({
        "aspis_pool": pool_sha,
        "aspis_r1_cost_probe_program": verifier_sha,
        "aspis_registry": registry_sha,
        "aspis_upload": upload_sha,
    }, indent=2) + "\n")

    # 1. Deploy all 4 programs using deploy_v2.py (verifier/registry/upload immutable; pool upgradeable)
    log("Running deploy_v2.py...")
    run_cmd([
        sys.executable, str(ops_dir / "deploy_v2.py"),
        "--rpc-url", args.rpc_url,
        "--agave-bin", str(args.agave_bin),
        "--authority-keypair", str(auth_kp),
        "--buffer-dir", str(buf_dir),
        "--ledger", str(ledger_path),
        "--out-manifest", str(manifest_path),
        "--pool-so", str(args.pool_so),
        "--pool-keypair", str(pool_kp),
        "--expected-pool-sha256", pool_sha,
        "--verifier-so", str(args.verifier_so),
        "--verifier-keypair", str(verifier_kp),
        "--expected-verifier-sha256", verifier_sha,
        "--registry-so", str(args.registry_so),
        "--registry-keypair", str(registry_kp),
        "--expected-registry-sha256", registry_sha,
        "--upload-so", str(args.upload_so),
        "--upload-keypair", str(upload_kp),
        "--expected-upload-sha256", upload_sha,
    ])
    manifest = json.loads(manifest_path.read_text())
    bal_after_deploy = get_balance(args.rpc_url, auth_pk)
    log(f"Deploy OK; authority balance after deploy: {bal_after_deploy} lamports")

    # 2. Derive addresses and initialise native SOL pool + Registry V2
    dummy_mint = "11111111111111111111111111111111"
    addrs = call_helper(args.helper_bin, {
        "action": "derive_addresses",
        "pool_program": pool_pk,
        "verifier_program": verifier_pk,
        "registry_program": registry_pk,
        "spl_mint": dummy_mint,
    })
    sol_info = addrs["sol"]
    master_pk = sol_info["master"]
    vault_pk = sol_info["vault"]

    init_out = call_helper(args.helper_bin, {
        "action": "build_init_w24",
        "pool_program": pool_pk,
        "registry_program": registry_pk,
        "payer": auth_pk,
        "native": True,
        "domain_hex": DOMAIN_HEX,
        "asset_id": 1,
    })
    _, init_cu, init_fee, _ = send_ixs(args.rpc_url, args.helper_bin, [auth_kp], [init_out["instruction"]], cu_limit=300_000)
    log(f"AS2I native SOL init OK: CU={init_cu} fee={init_fee}")

    # Registry V2 lifecycle: InitializeV2 -> ScheduleProfileV2 -> ActivateV2 -> FreezeV2
    cur_slot = int(rpc_call(args.rpc_url, "getSlot", [{"commitment": "confirmed"}]))
    act_slot = cur_slot + 10
    reg_out = call_helper(args.helper_bin, {
        "action": "build_registry_v2",
        "registry_program": registry_pk,
        "verifier_program": verifier_pk,
        "master": master_pk,
        "authority": reg_auth_pk,
        "payer": auth_pk,
        "activation_slot": act_slot,
        "min_delay_slots": 1,
        "registry_executable_hash_hex": registry_sha,
        "verifier_executable_hash_hex": verifier_sha,
    })
    _, reg_init_cu, reg_init_fee, _ = send_ixs(args.rpc_url, args.helper_bin, [auth_kp, reg_auth_kp], [reg_out["init_ix"]], cu_limit=600_000)
    _, reg_sched_cu, reg_sched_fee, _ = send_ixs(args.rpc_url, args.helper_bin, [auth_kp, reg_auth_kp], [reg_out["schedule_ix"]], cu_limit=1_400_000)
    wait_for_slot(args.rpc_url, act_slot + 1)
    _, reg_act_cu, reg_act_fee, _ = send_ixs(args.rpc_url, args.helper_bin, [auth_kp, reg_auth_kp], [reg_out["activate_ix"]], cu_limit=200_000)
    _, reg_freeze_cu, reg_freeze_fee, _ = send_ixs(args.rpc_url, args.helper_bin, [auth_kp, reg_auth_kp], [reg_out["freeze_ix"]], cu_limit=200_000)
    log(f"Registry V2 Init/Schedule/Activate/Freeze OK: cu=({reg_init_cu},{reg_sched_cu},{reg_act_cu},{reg_freeze_cu}) reg={reg_out['registry_pda']} entry={reg_out['entry_pda']}")

    # 3. Verify authorities.py (positive snapshot write + re-verify + 3 negative tests)
    auth_cmd_base = [
        sys.executable, str(ops_dir / "authorities.py"),
        "--rpc-url", args.rpc_url,
        "--commitment", "confirmed",
        "--pool-program", pool_pk,
        "--verifier-program", verifier_pk,
        "--registry-program", registry_pk,
        "--upload-program", upload_pk,
        "--master", master_pk,
        "--registry-account", reg_out["registry_pda"],
        "--entry-account", reg_out["entry_pda"],
        "--expected-hashes", str(hashes_path),
        "--require-pool-authority", auth_pk,
    ]
    run_cmd([*auth_cmd_base, "--write-snapshot", str(snapshot_path)])
    run_cmd([*auth_cmd_base, "--snapshot", str(snapshot_path)])
    log("authorities.py positive write + verify PASS")

    # Negative check 1: wrong hash
    bad_hashes = work / "bad_hashes.json"
    bad_hashes.write_text(json.dumps({"aspis_r1_cost_probe_program": "00" * 32}) + "\n")
    neg_hash = run_cmd([
        sys.executable, str(ops_dir / "authorities.py"),
        "--rpc-url", args.rpc_url, "--commitment", "confirmed",
        "--pool-program", pool_pk, "--verifier-program", verifier_pk,
        "--registry-program", registry_pk, "--upload-program", upload_pk,
        "--master", master_pk, "--registry-account", reg_out["registry_pda"],
        "--entry-account", reg_out["entry_pda"],
        "--expected-hashes", str(bad_hashes),
    ], check=False)
    assert neg_hash.returncode != 0, "authorities.py accepted wrong hash"

    # Negative check 2: tampered snapshot
    bad_snap = work / "bad_snapshot.json"
    snap_data = json.loads(snapshot_path.read_text())
    snap_data["programs"]["aspis_r1_cost_probe_program"]["upgradeAuthority"] = auth_pk
    bad_snap.write_text(json.dumps(snap_data) + "\n")
    neg_snap = run_cmd([*auth_cmd_base, "--snapshot", str(bad_snap)], check=False)
    assert neg_snap.returncode != 0, "authorities.py accepted tampered snapshot"

    # Negative check 3: wrong required pool authority
    neg_pool_auth = run_cmd([
        sys.executable, str(ops_dir / "authorities.py"),
        "--rpc-url", args.rpc_url, "--commitment", "confirmed",
        "--pool-program", pool_pk, "--verifier-program", verifier_pk,
        "--registry-program", registry_pk, "--upload-program", upload_pk,
        "--master", master_pk, "--registry-account", reg_out["registry_pda"],
        "--entry-account", reg_out["entry_pda"],
        "--require-pool-authority", verifier_pk,
    ], check=False)
    assert neg_pool_auth.returncode != 0, "authorities.py accepted wrong pool authority"
    log("authorities.py negative checks (3/3) PASS")

    # 4. Fund test SOL accounts + deposit 1 note (with 32-byte encrypted-note payload) + checkpoint 0
    ledger = json.loads(ledger_path.read_text())
    test_sol_fund = 10_000_000  # 0.01 SOL each
    for name, kp, pk in (
        ("test_sol_dest", dest_kp, dest_pk),
        ("test_sol_wrong_dest", wrong_dest_kp, wrong_dest_pk),
        ("test_sol_payout", payout_kp, payout_pk),
    ):
        run_cmd([solana_bin, "-u", args.rpc_url, "transfer", pk, f"{test_sol_fund / 1e9:.9f}", "--from", str(auth_kp), "--allow-unfunded-recipient"])
        ledger["accounts"].append({
            "name": name,
            "kind": "test_sol_account",
            "address": pk,
            "keypair_path": str(kp),
            "rent_lamports": test_sol_fund,
            "recoverable": True,
            "status": "open",
        })

    # Record unrecoverable Pool/Registry PDAs created during init/registry
    for label, addr in (
        ("sol_master", master_pk),
        ("sol_vault", vault_pk),
        ("sol_registry_v2", reg_out["registry_pda"]),
        ("sol_entry_v2", reg_out["entry_pda"]),
    ):
        info = get_account_info(args.rpc_url, addr)
        ledger["accounts"].append({
            "name": label, "kind": "pda", "address": addr,
            "rent_lamports": int(info["lamports"]), "recoverable": False, "status": "open",
        })
    for i, lobj in enumerate(sol_info["lanes"]):
        info = get_account_info(args.rpc_url, lobj["address"])
        ledger["accounts"].append({
            "name": f"sol_lane_{i}", "kind": "pda", "address": lobj["address"],
            "rent_lamports": int(info["lamports"]), "recoverable": False, "status": "open",
        })

    lane_counts = [0] * 8
    lane_cms: list[list[str]] = [[] for _ in range(8)]
    enc_payload_hex = ("ab" * 32)
    dep_out = call_helper(args.helper_bin, {
        "action": "build_deposit_w24",
        "pool_program": pool_pk,
        "payer": auth_pk,
        "native": True,
        "asset_id": 1,
        "note_seed": 0x12345678,
        "amount": 1000,
        "encrypted_payload_hex": enc_payload_hex,
        "lane_leaf_counts": lane_counts,
    })
    _, dep_cu, dep_fee, _ = send_ixs(args.rpc_url, args.helper_bin, [auth_kp], [dep_out["instruction"]], cu_limit=900_000)
    dep_lane = int(dep_out["lane_id"])
    lane_counts[dep_lane] += 1
    lane_cms[dep_lane].append(dep_out["note"]["commitment_hex"])
    page0_info = get_account_info(args.rpc_url, dep_out["page0_address"])
    ledger["accounts"].append({
        "name": f"sol_page0_lane_{dep_lane}", "kind": "pda", "address": dep_out["page0_address"],
        "rent_lamports": int(page0_info["lamports"]), "recoverable": False, "status": "open",
    })
    log(f"AS2D deposit 1 (32B payload) OK: lane={dep_lane} CU={dep_cu}")

    # Populate all remaining lanes (0..7) so page0 exists on every lane before AS2C/ASQ2
    # (matching V2-PIN-2 genesis setup; ASQ2 requires an existing Pool-owned page0).
    extra_seed = 0x20000001
    extra_dep_count = 0
    while any(c == 0 for c in lane_counts) and extra_dep_count < 64:
        cand = call_helper(args.helper_bin, {
            "action": "build_deposit_w24",
            "pool_program": pool_pk,
            "payer": auth_pk,
            "native": True,
            "asset_id": 1,
            "note_seed": extra_seed,
            "amount": 100,
            "encrypted_payload_hex": "",
            "lane_leaf_counts": lane_counts,
        })
        extra_seed += 1
        cl = int(cand["lane_id"])
        if lane_counts[cl] > 0:
            continue
        _, ed_cu, _, _ = send_ixs(args.rpc_url, args.helper_bin, [auth_kp], [cand["instruction"]], cu_limit=900_000)
        lane_counts[cl] += 1
        lane_cms[cl].append(cand["note"]["commitment_hex"])
        ep_info = get_account_info(args.rpc_url, cand["page0_address"])
        ledger["accounts"].append({
            "name": f"sol_page0_lane_{cl}", "kind": "pda", "address": cand["page0_address"],
            "rent_lamports": int(ep_info["lamports"]), "recoverable": False, "status": "open",
        })
        extra_dep_count += 1
    assert all(c == 1 for c in lane_counts), f"failed to populate all 8 lanes: {lane_counts}"
    log(f"Populated all 8 lanes with 1 AS2D deposit each (extra={extra_dep_count})")

    ckpt_out = call_helper(args.helper_bin, {
        "action": "build_checkpoint_w24",
        "pool_program": pool_pk,
        "master": master_pk,
        "payer": auth_pk,
        "next_checkpoint_sequence": 0,
    })
    _, ckpt_cu, ckpt_fee, _ = send_ixs(args.rpc_url, args.helper_bin, [auth_kp], [ckpt_out["instruction"]], cu_limit=500_000)
    ckpt_info = get_account_info(args.rpc_url, ckpt_out["checkpoint"])
    ledger["accounts"].append({
        "name": "sol_checkpoint_0", "kind": "pda", "address": ckpt_out["checkpoint"],
        "rent_lamports": int(ckpt_info["lamports"]), "recoverable": False, "status": "open",
    })
    log(f"AS2C checkpoint 0 OK: CU={ckpt_cu}")

    # 5. Prove fresh V2-PIN-2 SOL withdrawal fee 37, upload, negative tests, settle in one TxV1
    proof_rent = get_rent_min(args.rpc_url, UPLOAD_HEADER_PLUS_PROOF_STAGING_BYTES)
    vcheck_rent = get_rent_min(args.rpc_url, VCHECK_BYTES)
    ckpt_raw = get_account_bytes(args.rpc_url, ckpt_out["checkpoint"])
    assert ckpt_raw is not None
    # Derive output lane via a pre-probe or use prove_payment directly (it checks live lane!)
    # We read all 8 lane accounts so helper gets whichever output lane nullifier maps to.
    # For single-note demo, compute output lane by checking prove_payment with dummy then real lane:
    all_lanes_raw = [get_account_bytes(args.rpc_url, l["address"]).hex() for l in sol_info["lanes"]]
    # Find output lane by probing once with lane 0; simpler: helper computes output_lane from nullifier!
    # Pass output_lane_data_hex map? Actually let's check which lane has the nullifier after helper call:
    # We'll try lanes 0..7? No, better to pass lane_data_hex[0] and read from matching lane!
    # Wait: v2_ops_helper only uses live_lane_raw of the actual output_lane, and all 8 lanes are empty right now
    # (deposits don't touch output lanes? Wait: deposit DOES touch dep_lane!).
    # So pass dep_lane data if output_lane matches dep_lane — just try dep_lane first, and if wrong, pass lane 0.
    # Wait: let's pass an empty lane; if nullifier hashes to dep_lane, prove_payment's on-chain tx would fail root check.
    # Instead, quickly probe using python? Better: pass dep_lane first OR pick note_seed whose lane != dep_lane.
    # We can check lane 0..7 right after reading prove_payment's output_lane!
    probe = call_helper(args.helper_bin, {
        "action": "prove_payment",
        "pool_program": pool_pk,
        "verifier_program": verifier_pk,
        "registry_program": registry_pk,
        "upload_program": upload_pk,
        "payer": auth_pk,
        "native": True,
        "withdrawal": True,
        "fee": 37,
        "amount": 250,
        "asset_id": 1,
        "domain_hex": DOMAIN_HEX,
        "destination": dest_pk,
        "wrong_destination": wrong_dest_pk,
        "fee_payout": payout_pk,
        "output_seed": 0x9999,
        "stage_tag": "ops1",
        "proof_rent": proof_rent,
        "vcheck_rent": vcheck_rent,
        "proof_cache_dir": str(cache_dir),
        "checkpoint_data_hex": ckpt_raw.hex(),
        "all_lanes_at_ckpt_commitments": lane_cms,
        "note": dep_out["note"],
        "output_lane_data_hex": all_lanes_raw[0],
    })
    out_lane = int(probe["output_lane"])
    if out_lane != 0:
        log(f"Re-proving with actual output lane {out_lane}")
        prove_out = call_helper(args.helper_bin, {
            "action": "prove_payment",
            "pool_program": pool_pk,
            "verifier_program": verifier_pk,
            "registry_program": registry_pk,
            "upload_program": upload_pk,
            "payer": auth_pk,
            "native": True,
            "withdrawal": True,
            "fee": 37,
            "amount": 250,
            "asset_id": 1,
            "domain_hex": DOMAIN_HEX,
            "destination": dest_pk,
            "wrong_destination": wrong_dest_pk,
            "fee_payout": payout_pk,
            "output_seed": 0x9999,
            "stage_tag": "ops1",
            "proof_rent": proof_rent,
            "vcheck_rent": vcheck_rent,
            "proof_cache_dir": str(cache_dir),
            "checkpoint_data_hex": ckpt_raw.hex(),
            "all_lanes_at_ckpt_commitments": lane_cms,
            "note": dep_out["note"],
            "output_lane_data_hex": all_lanes_raw[out_lane],
        })
    else:
        prove_out = probe
    log(
        f"Proved V2-PIN-2 SOL-withdrawal-fee37: proof={prove_out['proof_bytes']}B "
        f"staged={prove_out['staged_bytes']}B prove_ms={prove_out['prove_ms']} "
        f"output_lane={out_lane} marker={prove_out['marker_address']}"
    )

    # Create staging accounts (proof + vcheck) and upload in parallel chunks
    send_ixs(args.rpc_url, args.helper_bin, [auth_kp], prove_out["create_staging_ixs"], cu_limit=100_000)
    ledger["accounts"].append({
        "name": "upload_staging_ops1", "kind": "upload_staging",
        "address": prove_out["proof_address"], "owner": upload_pk,
        "seed": prove_out["proof_seed"], "rent_lamports": proof_rent,
        "recoverable": True, "status": "open",
    })
    ledger["accounts"].append({
        "name": "vcheck_ops1", "kind": "verifier_checkpoint",
        "address": prove_out["vcheck_address"], "owner": verifier_pk,
        "seed": prove_out["vcheck_seed"], "rent_lamports": vcheck_rent,
        "recoverable": True, "status": "open",
    })
    for idx, wix in enumerate(prove_out["upload_write_ixs"]):
        send_ixs(args.rpc_url, args.helper_bin, [auth_kp], [wix], cu_limit=100_000)
    log(f"Staged {prove_out['staged_bytes']} B via {len(prove_out['upload_write_ixs'])} aspis-upload writes")

    # Negative tests before settlement
    send_ixs(args.rpc_url, args.helper_bin, [auth_kp], prove_out["wrong_dest_ixs"], cu_limit=SETTLE_CU_LIMIT, expect_fail=True)
    send_ixs(args.rpc_url, args.helper_bin, [auth_kp], [prove_out["flip_proof_ix"]], cu_limit=50_000)
    send_ixs(args.rpc_url, args.helper_bin, [auth_kp], prove_out["settle_ixs"], cu_limit=SETTLE_CU_LIMIT, expect_fail=True)
    send_ixs(args.rpc_url, args.helper_bin, [auth_kp], [prove_out["restore_proof_ix"]], cu_limit=50_000)
    log("Negative tests (wrong_destination, altered_proof) rejected OK")

    # Settle in ONE TxV1 transaction
    v_before = get_balance(args.rpc_url, vault_pk)
    d_before = get_balance(args.rpc_url, dest_pk)
    p_before = get_balance(args.rpc_url, payout_pk)
    settle_sig, settle_cu, settle_fee, ret_data = send_ixs(
        args.rpc_url, args.helper_bin, [auth_kp], prove_out["settle_ixs"], cu_limit=SETTLE_CU_LIMIT
    )
    assert settle_cu <= SETTLE_CU_LIMIT, f"CU {settle_cu} > {SETTLE_CU_LIMIT}"
    ret_sha = hashlib.sha256(ret_data).hexdigest()
    assert len(ret_data) == 888 and ret_sha == prove_out["expected_return_data_sha256"], "ASR24V01 return data mismatch"

    v_after = get_balance(args.rpc_url, vault_pk)
    d_after = get_balance(args.rpc_url, dest_pk)
    p_after = get_balance(args.rpc_url, payout_pk)
    unit = 1_000_000
    assert (v_before - v_after) == (250 + 37) * unit
    assert (d_after - d_before) == 250 * unit
    assert (p_after - p_before) == 37 * unit
    marker_info = get_account_info(args.rpc_url, prove_out["marker_address"])
    assert marker_info is not None
    marker_raw = get_account_bytes(args.rpc_url, prove_out["marker_address"])
    assert marker_raw is not None and len(marker_raw) == 48 and marker_raw[:8] == b"ASNF24V1"
    ledger["accounts"].append({
        "name": "sol_marker_ops1", "kind": "pda", "address": prove_out["marker_address"],
        "rent_lamports": int(marker_info["lamports"]), "recoverable": False, "status": "open",
    })
    # Account for out_lane page0 only if not already tracked
    out_page_name = f"sol_page0_lane_{out_lane}"
    if not any(a["name"] == out_page_name for a in ledger["accounts"]):
        op_info = get_account_info(args.rpc_url, prove_out["page_address"])
        ledger["accounts"].append({
            "name": out_page_name, "kind": "pda", "address": prove_out["page_address"],
            "rent_lamports": int(op_info["lamports"]), "recoverable": False, "status": "open",
        })
    # Replay rejection
    send_ixs(args.rpc_url, args.helper_bin, [auth_kp], prove_out["settle_ixs"], cu_limit=SETTLE_CU_LIMIT, expect_fail=True)
    assert get_balance(args.rpc_url, vault_pk) == v_after
    log(f"ASQ2 settled in ONE TxV1: CU={settle_cu}/{SETTLE_CU_LIMIT} ret_sha256={ret_sha[:16]}.. replay_rejected=True")

    # 6. Deliberately open an abandoned deploy buffer (to verify buffer recovery!)
    buf_bytes = args.upload_so.read_bytes()
    buf_rent = get_rent_min(args.rpc_url, LOADER_V3_BUFFER_HEADER + len(buf_bytes))
    run_cmd([
        solana_bin, "-u", args.rpc_url, "program", "write-buffer",
        str(args.upload_so),
        "--buffer", str(abandoned_buf_kp),
        "--keypair", str(auth_kp),
        "--buffer-authority", str(auth_kp),
        "--max-len", str(len(buf_bytes)),
    ])
    ledger["buffers"].append({
        "name": "abandoned_test_buffer",
        "address": abandoned_buf_pk,
        "keypair_path": str(abandoned_buf_kp),
        "rent_lamports": buf_rent,
        "status": "open_failed",
    })
    save_json_atomic(ledger_path, ledger)
    bal_before_recovery = get_balance(args.rpc_url, auth_pk)
    log(
        f"Before recovery: authority={bal_before_recovery} lamports; "
        f"open upload={proof_rent}, open vcheck={vcheck_rent}, open buffer={buf_rent}, "
        f"3 test SOL accts (with dest+payout inflows)"
    )

    # 7. Run recover.py --close-programs (first pass)
    run_cmd([
        sys.executable, str(ops_dir / "recover.py"),
        "--rpc-url", args.rpc_url,
        "--authority-keypair", str(auth_kp),
        "--helper-bin", str(args.helper_bin),
        "--agave-bin", str(args.agave_bin),
        "--ledger", str(ledger_path),
        "--close-programs",
    ])
    bal_after_recovery_1 = get_balance(args.rpc_url, auth_pk)
    assert get_account_info(args.rpc_url, prove_out["proof_address"]) is None
    assert get_account_info(args.rpc_url, prove_out["vcheck_address"]) is None
    assert get_account_info(args.rpc_url, abandoned_buf_pk) is None
    assert get_balance(args.rpc_url, dest_pk) == 0
    assert get_balance(args.rpc_url, wrong_dest_pk) == 0
    assert get_balance(args.rpc_url, payout_pk) == 0

    # 8. Re-run recover.py to prove idempotency
    run_cmd([
        sys.executable, str(ops_dir / "recover.py"),
        "--rpc-url", args.rpc_url,
        "--authority-keypair", str(auth_kp),
        "--helper-bin", str(args.helper_bin),
        "--agave-bin", str(args.agave_bin),
        "--ledger", str(ledger_path),
        "--close-programs",
    ])
    bal_after_recovery_2 = get_balance(args.rpc_url, auth_pk)
    assert bal_after_recovery_2 == bal_after_recovery_1, "recover.py not idempotent"

    # Re-read final ledger and verify exact vault balance left inside unrecoverable native SOL vault PDA
    ledger_final = json.loads(ledger_path.read_text())
    vault_final_lamports = get_balance(args.rpc_url, vault_pk)
    rec = ledger_final["recovery"]
    snap = json.loads(snapshot_path.read_text())
    vault_rent_only = next(a["rent_lamports"] for a in ledger_final["accounts"] if a["name"] == "sol_vault")
    vault_deposited_change = vault_final_lamports - vault_rent_only
    exact_tx_fees = rec["summary_lamports"]["implied_tx_fees_and_deposits"] - vault_deposited_change

    evidence = {
        "cluster": "local_solana_test_validator",
        "agave_version": run_cmd([solana_bin, "--version"]).stdout.strip(),
        "immutability_policy": {
            "aspis_pool_upgrade_authority_present": snap["programs"]["aspis_pool"]["upgradeAuthority"] is not None,
            "aspis_r1_cost_probe_program_immutable": snap["programs"]["aspis_r1_cost_probe_program"]["upgradeAuthority"] is None,
            "aspis_registry_immutable": snap["programs"]["aspis_registry"]["upgradeAuthority"] is None,
            "aspis_upload_immutable": snap["programs"]["aspis_upload"]["upgradeAuthority"] is None,
            "registry_v2_frozen": snap["registry"]["authority"] is None,
        },
        "authorities_negative_checks": {
            "wrong_hash_rejected": neg_hash.returncode != 0,
            "tampered_snapshot_rejected": neg_snap.returncode != 0,
            "wrong_pool_authority_rejected": neg_pool_auth.returncode != 0,
        },
        "elf_hashes": {
            "aspis_pool": pool_sha,
            "aspis_r1_cost_probe_program_id_bound": verifier_sha,
            "aspis_registry": registry_sha,
            "aspis_upload": upload_sha,
        },
        "lifecycle": {
            "as2i_cu": init_cu,
            "registry_v2_init_cu": reg_init_cu,
            "registry_v2_schedule_cu": reg_sched_cu,
            "registry_v2_activate_cu": reg_act_cu,
            "registry_v2_freeze_cu": reg_freeze_cu,
            "as2d_32b_payload_cu": dep_cu,
            "as2c_cu": ckpt_cu,
            "asq2_sol_withdrawal_fee37_cu": settle_cu,
            "asq2_cu_limit": SETTLE_CU_LIMIT,
            "asq2_cu_headroom": SETTLE_CU_LIMIT - settle_cu,
            "proof_bytes": prove_out["proof_bytes"],
            "staged_bytes": prove_out["staged_bytes"],
            "upload_writes": len(prove_out["upload_write_ixs"]),
            "return_data_bytes": len(ret_data),
            "return_data_sha256": ret_sha,
            "marker_bytes": len(marker_raw),
            "marker_magic": "ASNF24V1",
            "wrong_dest_rejected": True,
            "altered_proof_rejected": True,
            "replay_rejected_state_unchanged": True,
        },
        "lamport_accounting": {
            "authority_start": start_bal,
            "authority_after_deploy": bal_after_deploy,
            "authority_before_recovery": bal_before_recovery,
            "authority_after_recovery_pass1": bal_after_recovery_1,
            "authority_after_recovery_pass2": bal_after_recovery_2,
            "idempotent_delta": bal_after_recovery_2 - bal_after_recovery_1,
            "recovered_during_script": bal_after_recovery_1 - bal_before_recovery,
            "summary": rec["summary_lamports"],
            "native_vault_rent_lamports": vault_rent_only,
            "native_vault_deposited_change_lamports": vault_deposited_change,
            "native_vault_final_lamports_inc_deposited_change": vault_final_lamports,
            "exact_total_tx_fees_lamports": exact_tx_fees,
            "unexplained_lamports": (
                (start_bal - bal_after_recovery_2)
                - (
                    rec["summary_lamports"]["immutable_programs_locked"]
                    + rec["summary_lamports"]["closed_program_shell_rent"]
                    + rec["summary_lamports"]["unrecoverable_pdas_and_mint_rent"]
                    + vault_deposited_change
                    + exact_tx_fees
                )
            ),
            "per_program": [
                {
                    "name": p["name"],
                    "elf_bytes": p["elf_bytes"],
                    "immutable": p["immutable"],
                    "status": p["status"],
                    "program_rent_lamports": p["program_rent_lamports"],
                    "programdata_rent_lamports": p["programdata_rent_lamports"],
                    "immutable_locked_lamports": p.get("immutable_locked_lamports", 0),
                    "lamports_recovered": p.get("lamports_recovered", 0),
                    "shell_after_close": p.get("program_shell_lamports_after_close", 0),
                }
                for p in ledger_final["programs"]
            ],
            "recoverable_items_closed": {
                "upload_staging_closed": get_account_info(args.rpc_url, prove_out["proof_address"]) is None,
                "upload_staging_lamports": proof_rent,
                "vcheck_closed": get_account_info(args.rpc_url, prove_out["vcheck_address"]) is None,
                "vcheck_lamports": vcheck_rent,
                "abandoned_buffer_closed": get_account_info(args.rpc_url, abandoned_buf_pk) is None,
                "abandoned_buffer_lamports": buf_rent,
                "test_sol_accounts_zeroed": True,
                "open_buffers_remaining": rec["open_buffers_remaining"],
            },
        },
    }
    save_json_atomic(args.out_json, evidence)
    log(f"E2E PASS; evidence written to {args.out_json}")


if __name__ == "__main__":
    main()
