#!/usr/bin/env python3
"""Edgenet carrier negatives for V2-PIN-5-EDGENET (throwaway keys, public Edgenet RPC only).

Takes the SOL-withdrawal-fee37 statement (note index 3, whose nullifier is already spent), stages its
proof again, and sends the settlement transaction with the carrier instruction addressed to
  (a) a second no-op program deployed from the same ELF at another address (Gs1LC2bD...),
  (b) the SPL Noop id that the unmodified V2-PIN-5 Pool requires and that Edgenet lacks.
Each is sent with skipPreflight.  The protected accounts must be byte-identical before and after.
Reuses the functions of run_edgenet2.py; arguments mirror its command line.
"""
import argparse, base64, copy, json, secrets, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_edgenet2 as R

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rpc-url", required=True); ap.add_argument("--agave-bin", type=Path, required=True)
    ap.add_argument("--helper-bin", type=Path, required=True); ap.add_argument("--run-dir", type=Path, required=True)
    ap.add_argument("--keys-dir", type=Path, required=True); ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--wrong-carrier", required=True)
    a = ap.parse_args()
    rpc = R.RpcClient(a.rpc_url, min_interval=0.1)
    assert rpc.get_genesis_hash() not in (R.MAINNET_GENESIS, R.DEVNET_GENESIS)
    kg = str(a.agave_bin / "solana-keygen")
    pk = lambda p: R.run_cmd([kg, "pubkey", str(p)]).stdout.strip()
    K = a.keys_dir
    payer_kp = K / "payer.json"; payer = pk(payer_kp)
    pool, verifier, registry, upload = (pk(K / f"{n}.json") for n in ("pool", "verifier", "registry", "upload"))
    rk = a.run_dir / "keys"
    mint = pk(rk / "spl_mint.json"); dest = pk(rk / "sol_dest.json"); wrong = pk(rk / "sol_wrong_dest.json"); payout = pk(rk / "sol_payout.json")
    addrs = R.call_helper(a.helper_bin, {"action": "derive_addresses", "pool_program": pool, "verifier_program": verifier,
                                         "registry_program": registry, "spl_mint": mint})
    ledger = json.loads((a.run_dir / "rent_ledger.json").read_text())
    ck_addr = next(x["address"] for x in ledger["accounts"] if x["name"] == "sol_checkpoint_0")
    ck_raw = base64.b64decode(rpc.get_account_info(ck_addr)["data"][0]).hex()
    commits = [[] for _ in range(8)]; notes = []; counts = [0] * 8
    for lane in range(8):
        d = R.call_helper(a.helper_bin, {"action": "build_deposit_w24", "pool_program": pool, "payer": payer, "native": True,
            "asset_id": 1, "lane_id": lane, "note_seed": 0x10000000 + lane + 1, "amount": 50 if lane < 4 else 1,
            "encrypted_payload_hex": ("ab" * 32) if lane == 0 else "", "lane_leaf_counts": counts})
        counts[lane] += 1; commits[lane].append(d["note"]["commitment_hex"])
        if lane < 4: notes.append(d["note"])
    pinfo = addrs["sol"]
    proof_rent = rpc.get_rent_min(R.UPLOAD_HEADER_PLUS_PROOF_STAGING_BYTES); vcheck_rent = rpc.get_rent_min(R.VCHECK_BYTES)
    lanes_raw = [rpc.get_account_bytes(l["address"]).hex() for l in pinfo["lanes"]]
    p = R.call_helper(a.helper_bin, {"action": "prove_payment", "pool_program": pool, "verifier_program": verifier,
        "registry_program": registry, "upload_program": upload, "payer": payer, "native": True, "withdrawal": True, "fee": 37,
        "amount": 10, "asset_id": 1, "domain_hex": R.DOMAIN_HEX, "destination": dest, "wrong_destination": wrong,
        "fee_payout": payout, "output_seed": 0x9000 + 7, "stage_tag": "e5x", "proof_rent": proof_rent, "vcheck_rent": vcheck_rent,
        "proof_cache_dir": str(a.run_dir / "proof-cache"), "checkpoint_data_hex": ck_raw, "all_lanes_at_ckpt_commitments": commits,
        "note": notes[3], "all_lanes_data_hex": lanes_raw, "immutable_deployment": False, "prove_seed_hex": secrets.token_hex(32)})
    R.log("staging proof")
    R.send_tx_v1(rpc, a.helper_bin, [payer_kp], p["create_staging_ixs"], cu_limit=100_000)
    for w in p["upload_write_ixs"]:
        R.send_tx_v1(rpc, a.helper_bin, [payer_kp], [w], cu_limit=100_000)
    protected = {"master": pinfo["master"], "checkpoint": ck_addr, "lane": p["lane_address"], "page0": p["page_address"],
                 "marker": p["marker_address"], "vault": pinfo["vault"], "dest": dest, "wrong_dest": wrong, "payout": payout}
    OLD_NOOP = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV"
    results = []
    for name, carrier in (("carrier_other_program", a.wrong_carrier), ("carrier_spl_noop_absent_on_edgenet", OLD_NOOP)):
        ixs = copy.deepcopy(p["settle_ixs"]); assert ixs[0]["program"] != carrier
        ixs[0]["program"] = carrier
        before = R.snapshot_accounts(rpc, protected)
        t = R.send_tx_v1(rpc, a.helper_bin, [payer_kp], ixs, cu_limit=R.SETTLE_CU_LIMIT, expect_fail=True)
        after = R.snapshot_accounts(rpc, protected)
        results.append({"case": name, "carrier": carrier, "signature": t["signature"], "slot": t["slot"], "cu_consumed": t["cu_consumed"],
                        "err": t["err"], "state_unchanged": before == after})
        R.log(f"{name}: err={t['err']} CU={t['cu_consumed']} unchanged={before == after} sig={t['signature']}")
    R.send_tx_v1(rpc, a.helper_bin, [payer_kp], p["close_staging_ixs"], cu_limit=100_000)
    a.out.write_text(json.dumps(results, indent=1) + "\n")

main()
