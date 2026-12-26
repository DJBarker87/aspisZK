#!/usr/bin/env python3
"""End-to-end local Agave 4.4.2 validator test for the Aspis V2 finalised indexer.

Deploys the V2-PIN-5R programs using fresh throwaway keypairs on a loopback
`solana-test-validator`, executes AS2I, 8 AS2D v2 deposits, AS2C checkpoint 0,
and one ASQ2 native SOL withdrawal (fee 37) in a single TxV1 transaction, then
runs `indexer_v2` (sync, snapshot, serve, tamper refusal) and reconciles the
exported finalised rescan bundle against on-chain lane roots, markers,
checkpoints, and vault balance.

Never touches existing wallet or simulator keys; never prints rpc_url.
"""
import argparse
import base64
import json
import subprocess
import sys
import time
import urllib.request
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "ops"))
import run_local_e2e as e2e  # noqa: E402

DOMAIN_HEX = "55" * 32
NATIVE_MINT = "11111111111111111111111111111111"


def wait_finalized_slot(rpc_url: str, target_slot: int, timeout_s: float = 90.0) -> int:
    deadline = time.time() + timeout_s
    while time.time() < deadline:
        slot = int(e2e.rpc_call(rpc_url, "getSlot", [{"commitment": "finalized"}]))
        if slot >= target_slot:
            return slot
        time.sleep(0.5)
    raise RuntimeError(f"timed out waiting for finalized slot {target_slot}")


def wait_finalized_sig(rpc_url: str, sig: str, timeout_s: float = 90.0) -> int:
    deadline = time.time() + timeout_s
    while time.time() < deadline:
        st = e2e.rpc_call(
            rpc_url,
            "getSignatureStatuses",
            [[sig], {"searchTransactionHistory": True}],
        )
        val = (st.get("value") or [None])[0]
        if val and val.get("confirmationStatus") == "finalized":
            if val.get("err") is not None:
                raise RuntimeError(f"transaction {sig} finalized with error: {val['err']}")
            return int(val["slot"])
        time.sleep(0.5)
    raise RuntimeError(f"timed out waiting for finalized signature {sig}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--rpc-url", required=True)
    ap.add_argument("--agave-bin", required=True, type=Path)
    ap.add_argument("--work-dir", required=True, type=Path)
    ap.add_argument("--pool-so", required=True, type=Path)
    ap.add_argument("--verifier-so", required=True, type=Path)
    ap.add_argument("--registry-so", required=True, type=Path)
    ap.add_argument("--upload-so", required=True, type=Path)
    ap.add_argument("--helper-bin", required=True, type=Path)
    ap.add_argument("--indexer-bin", required=True, type=Path)
    ap.add_argument("--serve-port", type=int, default=18424)
    ap.add_argument("--out-json", required=True, type=Path)
    args = ap.parse_args()

    ops_dir = Path(__file__).resolve().parent.parent / "ops"
    work = args.work_dir.resolve()
    work.mkdir(parents=True, exist_ok=True)
    keys_dir = work / "keys"
    keys_dir.mkdir(exist_ok=True)
    buf_dir = work / "buffers"
    buf_dir.mkdir(exist_ok=True)

    solana_bin = str(args.agave_bin / "solana")
    keygen_bin = str(args.agave_bin / "solana-keygen")

    def mk_key(name: str) -> tuple[Path, str]:
        kp = keys_dir / f"{name}.json"
        if not kp.exists():
            e2e.run_cmd([keygen_bin, "new", "--no-bip39-passphrase", "--silent", "-o", str(kp)])
        pk = e2e.run_cmd([keygen_bin, "pubkey", str(kp)]).stdout.strip()
        return kp, pk

    auth_kp, auth_pk = mk_key("authority")
    reg_auth_kp, reg_auth_pk = mk_key("reg_auth")
    pool_kp, pool_pk = mk_key("pool")
    verifier_kp, verifier_pk = mk_key("verifier")
    registry_kp, registry_pk = mk_key("registry")
    upload_kp, upload_pk = mk_key("upload")
    dest_kp, dest_pk = mk_key("dest")
    payout_kp, payout_pk = mk_key("payout")

    e2e.run_cmd([solana_bin, "-u", args.rpc_url, "airdrop", "50", auth_pk])
    for pk in (dest_pk, payout_pk):
        e2e.run_cmd([
            solana_bin, "-u", args.rpc_url, "transfer", pk, "0.01",
            "--from", str(auth_kp), "--allow-unfunded-recipient",
        ])

    e2e.run_cmd([
        sys.executable, str(ops_dir / "deploy_v2.py"),
        "--rpc-url", args.rpc_url,
        "--agave-bin", str(args.agave_bin),
        "--authority-keypair", str(auth_kp),
        "--buffer-dir", str(buf_dir),
        "--ledger", str(work / "rent_ledger.json"),
        "--out-manifest", str(work / "manifest.json"),
        "--pool-so", str(args.pool_so),
        "--pool-keypair", str(pool_kp),
        "--expected-pool-sha256", e2e.sha256_file(args.pool_so),
        "--verifier-so", str(args.verifier_so),
        "--verifier-keypair", str(verifier_kp),
        "--expected-verifier-sha256", e2e.sha256_file(args.verifier_so),
        "--registry-so", str(args.registry_so),
        "--registry-keypair", str(registry_kp),
        "--expected-registry-sha256", e2e.sha256_file(args.registry_so),
        "--upload-so", str(args.upload_so),
        "--upload-keypair", str(upload_kp),
        "--expected-upload-sha256", e2e.sha256_file(args.upload_so),
    ])

    addrs = e2e.call_helper(args.helper_bin, {
        "action": "derive_addresses",
        "pool_program": pool_pk,
        "verifier_program": verifier_pk,
        "registry_program": registry_pk,
        "spl_mint": NATIVE_MINT,
    })
    master_pk = addrs["sol"]["master"]
    vault_pk = addrs["sol"]["vault"]

    init_out = e2e.call_helper(args.helper_bin, {
        "action": "build_init_w24",
        "pool_program": pool_pk,
        "registry_program": registry_pk,
        "payer": auth_pk,
        "native": True,
        "domain_hex": DOMAIN_HEX,
        "asset_id": 1,
    })
    e2e.send_ixs(args.rpc_url, args.helper_bin, [auth_kp], [init_out["instruction"]], cu_limit=300_000)

    cur_slot = int(e2e.rpc_call(args.rpc_url, "getSlot", [{"commitment": "confirmed"}]))
    act_slot = cur_slot + 10
    reg_out = e2e.call_helper(args.helper_bin, {
        "action": "build_registry_v2",
        "registry_program": registry_pk,
        "verifier_program": verifier_pk,
        "master": master_pk,
        "authority": reg_auth_pk,
        "payer": auth_pk,
        "activation_slot": act_slot,
        "min_delay_slots": 1,
        "registry_executable_hash_hex": e2e.sha256_file(args.registry_so),
        "verifier_executable_hash_hex": e2e.sha256_file(args.verifier_so),
    })
    e2e.send_ixs(args.rpc_url, args.helper_bin, [auth_kp, reg_auth_kp], [reg_out["init_ix"]], cu_limit=600_000)
    e2e.send_ixs(args.rpc_url, args.helper_bin, [auth_kp, reg_auth_kp], [reg_out["schedule_ix"]], cu_limit=1_400_000)
    e2e.wait_for_slot(args.rpc_url, act_slot + 1)
    e2e.send_ixs(args.rpc_url, args.helper_bin, [auth_kp, reg_auth_kp], [reg_out["activate_ix"]], cu_limit=200_000)
    e2e.send_ixs(args.rpc_url, args.helper_bin, [auth_kp, reg_auth_kp], [reg_out["freeze_ix"]], cu_limit=200_000)

    lane_counts = [0] * 8
    lane_cms: list[list[str]] = [[] for _ in range(8)]
    dep0_note = None
    total_deposited_units = 0
    for lane_id in range(8):
        amount = 1000 if lane_id == 0 else 100
        dep = e2e.call_helper(args.helper_bin, {
            "action": "build_deposit_w24",
            "pool_program": pool_pk,
            "payer": auth_pk,
            "native": True,
            "asset_id": 1,
            "lane_id": lane_id,
            "note_seed": (0x12345678 if lane_id == 0 else 0x20000001 + lane_id),
            "amount": amount,
            "encrypted_payload_hex": ("ab" * 32 if lane_id == 0 else ""),
            "lane_leaf_counts": lane_counts,
        })
        e2e.send_ixs(args.rpc_url, args.helper_bin, [auth_kp], [dep["instruction"]], cu_limit=900_000)
        lane_counts[lane_id] += 1
        lane_cms[lane_id].append(dep["note"]["commitment_hex"])
        if lane_id == 0:
            dep0_note = dep["note"]
        total_deposited_units += amount

    ckpt_out = e2e.call_helper(args.helper_bin, {
        "action": "build_checkpoint_w24",
        "pool_program": pool_pk,
        "master": master_pk,
        "payer": auth_pk,
        "next_checkpoint_sequence": 0,
    })
    e2e.send_ixs(args.rpc_url, args.helper_bin, [auth_kp], [ckpt_out["instruction"]], cu_limit=500_000)

    # Prove and settle one native SOL withdrawal (fee 37)
    ckpt_raw = e2e.get_account_bytes(args.rpc_url, ckpt_out["checkpoint"])
    all_lanes_raw = [e2e.get_account_bytes(args.rpc_url, l["address"]).hex() for l in addrs["sol"]["lanes"]]
    wd_amount = 250
    wd_fee = 37
    proof_rent = e2e.get_rent_min(args.rpc_url, e2e.UPLOAD_HEADER_PLUS_PROOF_STAGING_BYTES)
    vcheck_rent = e2e.get_rent_min(args.rpc_url, e2e.VCHECK_BYTES)
    cache_dir = work / "proof_cache"
    cache_dir.mkdir(exist_ok=True)
    prove_out = e2e.call_helper(args.helper_bin, {
        "action": "prove_payment",
        "pool_program": pool_pk,
        "verifier_program": verifier_pk,
        "registry_program": registry_pk,
        "upload_program": upload_pk,
        "payer": auth_pk,
        "native": True,
        "withdrawal": True,
        "fee": wd_fee,
        "amount": wd_amount,
        "asset_id": 1,
        "domain_hex": DOMAIN_HEX,
        "destination": dest_pk,
        "wrong_destination": payout_pk,
        "fee_payout": payout_pk,
        "output_seed": 0x9999,
        "stage_tag": "idx1",
        "proof_rent": proof_rent,
        "vcheck_rent": vcheck_rent,
        "proof_cache_dir": str(cache_dir),
        "checkpoint_data_hex": ckpt_raw.hex(),
        "all_lanes_at_ckpt_commitments": lane_cms,
        "note": dep0_note,
        "all_lanes_data_hex": all_lanes_raw,
    })
    e2e.send_ixs(args.rpc_url, args.helper_bin, [auth_kp], prove_out["create_staging_ixs"], cu_limit=100_000)
    for wix in prove_out["upload_write_ixs"]:
        e2e.send_ixs(args.rpc_url, args.helper_bin, [auth_kp], [wix], cu_limit=100_000)
    asq2_sig, asq2_cu, _, _ = e2e.send_ixs(
        args.rpc_url, args.helper_bin, [auth_kp], prove_out["settle_ixs"], cu_limit=1_299_999
    )
    finalized_slot = wait_finalized_sig(args.rpc_url, asq2_sig)
    wait_finalized_slot(args.rpc_url, finalized_slot)

    # Check on-chain vault balance after withdrawal + fee.
    vault_info = e2e.rpc_call(
        args.rpc_url, "getAccountInfo", [vault_pk, {"encoding": "base64", "commitment": "finalized"}]
    )
    vault_lamports = int(vault_info["value"]["lamports"])
    rent_min_vault = e2e.get_rent_min(args.rpc_url, 0)
    expected_outstanding_units = total_deposited_units - wd_amount - wd_fee
    expected_vault_lamports = rent_min_vault + expected_outstanding_units * 1_000_000
    assert vault_lamports == expected_vault_lamports, (
        f"vault mismatch: got {vault_lamports}, expected {expected_vault_lamports}"
    )

    # Write indexer config (finalized-only; loopback test flag enabled explicitly).
    state_path = work / "indexer_state.json"
    cfg_path = work / "indexer_cfg.json"
    bundle_path = work / "rescan_bundle.json"
    cfg_path.write_text(json.dumps({
        "rpc_url": args.rpc_url,
        "allow_loopback_http": True,
        "state_path": str(state_path),
        "listen": f"127.0.0.1:{args.serve_port}",
        "pool": pool_pk,
        "master": master_pk,
        "mint": NATIVE_MINT,
        "domain_hex": DOMAIN_HEX,
        "asset_id": 1,
    }))

    t0 = time.time()
    sync_proc = subprocess.run(
        [str(args.indexer_bin), "sync", str(cfg_path)],
        capture_output=True, text=True, check=True,
    )
    sync_s = time.time() - t0
    sync_json = json.loads(sync_proc.stdout)
    assert sync_json["commitment"] == "finalized"
    assert sync_json["deposits"] == 8
    assert sync_json["spends"] == 1
    assert sync_json["checkpoint_count"] == 1
    assert sync_json["marker_count"] == 1
    assert sync_json["root_page_count"] == 8
    assert sum(sync_json["lane_counts"]) == 9

    snap_proc = subprocess.run(
        [str(args.indexer_bin), "snapshot", str(cfg_path), str(bundle_path)],
        capture_output=True, text=True, check=True,
    )
    snap_json = json.loads(snap_proc.stdout)
    bundle = json.loads(bundle_path.read_text())
    assert bundle["commitment"] == "finalized"
    assert len(bundle["transactions"]) == 11
    assert bundle["lane_counts"] == sync_json["lane_counts"]
    assert len(bundle["checkpoints"]) == 1
    assert bundle["marker_count"] == 1

    # Negative: 1-byte tamper in persisted state file must fail closed.
    raw_state = bytearray(state_path.read_bytes())
    raw_state[len(raw_state) // 2] ^= 0x01
    bad_state_path = work / "tampered_state.json"
    bad_state_path.write_bytes(bytes(raw_state))
    bad_cfg = json.loads(cfg_path.read_text())
    bad_cfg["state_path"] = str(bad_state_path)
    bad_cfg_path = work / "bad_cfg.json"
    bad_cfg_path.write_text(json.dumps(bad_cfg))
    bad_proc = subprocess.run(
        [str(args.indexer_bin), "sync", str(bad_cfg_path)],
        capture_output=True, text=True, check=False,
    )
    assert bad_proc.returncode != 0, "indexer_v2 accepted tampered state file"

    # Serve HTTP loopback API and verify /health + /wallet-rescan.
    srv = subprocess.Popen(
        [str(args.indexer_bin), "serve", str(cfg_path)],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
    )
    try:
        base = f"http://127.0.0.1:{args.serve_port}"
        health = None
        for _ in range(30):
            try:
                with urllib.request.urlopen(f"{base}/health", timeout=2) as r:
                    health = json.loads(r.read().decode())
                break
            except Exception:
                time.sleep(0.2)
        assert health and health["status"] == "ok" and health["commitment"] == "finalized"
        with urllib.request.urlopen(f"{base}/wallet-rescan", timeout=15) as r:
            rescan = json.loads(r.read().decode())
        assert rescan["commitment"] == "finalized"
        assert rescan["lane_roots_hex"] == sync_json["lane_roots_hex"]
        assert rescan["lane_counts"] == sync_json["lane_counts"]
    finally:
        srv.terminate()
        srv.wait(timeout=5)

    # Confirm zero rpc_url leakage in outputs/bundles.
    leak_hits = 0
    for txt in (sync_proc.stdout, sync_proc.stderr, snap_proc.stdout, snap_proc.stderr, bundle_path.read_text()):
        if args.rpc_url in txt:
            leak_hits += 1
    assert leak_hits == 0, "rpc_url leaked"

    report = {
        "status": "PASS",
        "commitment": "finalized",
        "asq2_cu": asq2_cu,
        "finalized_slot": finalized_slot,
        "sync_seconds": round(sync_s, 3),
        "applied_txs": sync_json["applied_txs"],
        "lane_counts": sync_json["lane_counts"],
        "deposits": sync_json["deposits"],
        "spends": sync_json["spends"],
        "checkpoint_count": sync_json["checkpoint_count"],
        "marker_count": sync_json["marker_count"],
        "root_page_count": sync_json["root_page_count"],
        "bundle_tx_count": len(bundle["transactions"]),
        "bundle_account_count": len(bundle["accounts_snapshot"]),
        "vault_lamports": vault_lamports,
        "expected_vault_lamports": expected_vault_lamports,
        "outstanding_units": expected_outstanding_units,
        "tampered_state_rejected": True,
        "http_health_and_rescan_ok": True,
        "rpc_url_leaks": leak_hits,
    }
    args.out_json.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
