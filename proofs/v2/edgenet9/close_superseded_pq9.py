#!/usr/bin/env python3
"""Close superseded ML-DSA-44 programs on Edgenet using SIMD-0759 v2 transactions via `pq_ops send-raw`.

Closes the four superseded upgradeable ML-DSA-44 programs from EDGENETPQ (V2-PIN-8 round 2 Pool
and Verifier plus round 1 Pool and Verifier), leaving the active V2-PIN-9 Pool and Verifier and
the reused ML-DSA-44 Registry, Upload, Carrier, and Carrier2 programs open and executable.

Usage:
  close_superseded_pq9.py WORK_DIR PQ_OPS_BIN RPC_URL_FILE PAYER_KEY DEPLOY_POOL_JSON DEPLOY_VERIFIER_JSON OUT_JSON
"""
import base64
import json
import struct
import subprocess
import sys
import time
import urllib.request
from pathlib import Path

BPF_LOADER_UPGRADEABLE = "BPFLoaderUpgradeab1e11111111111111111111111"

SUPERSEDED = [
    {
        "label": "pin8_pq_round2_pool",
        "program_id": "4JYA7zX155msKZiXa9M66cZTdCREQJaxWUwNfBvd8dUs",
        "programdata": "6oRti3EthbGx9cTzdRrXrooUy9ZdK51aL99j1k7RE289",
    },
    {
        "label": "pin8_pq_round2_verifier",
        "program_id": "34euTDcLJi8dYAHvsoEGv8qKX9EyTXCddkGiwzw21fVe",
        "programdata": "3zLuj1xr1vuo6Bg4EG9deFrUWeT3SSuujDq1DJhddrks",
    },
    {
        "label": "pin8_pq_round1_pool",
        "program_id": "5WqzxANef3xepdNUqhUGgaPsZhMKeu6f2j8RgBjLEKzx",
        "programdata": "Fq8DjPPacKG75PsPpCajAALT2n2rWrXRuvBggvC5VWdb",
    },
    {
        "label": "pin8_pq_round1_verifier",
        "program_id": "HCm1ZBUS6VGY8fNqKTLK26MJEQtvUykfo5aos1pJrzh4",
        "programdata": "GUntnZViCeNVGQ99sk5vfbHyaKh8qp4bp3GLegm9cRiy",
    },
]

ACTIVE_REUSED = {
    "registry": "68yiDoLEye3WwbNfqscsMimdLEyDrDsUB91skkUZ2jxU",
    "upload": "HdF6SrqhJLyDqFo82GjjYL7s9jVNoYCQPY2VENNrFhoo",
    "carrier": "BnhsW8pPs7ueDwo3z2dKvPyUxSDyuzn1bD326F2Tdrh1",
    "carrier2": "ENeVyyhhqz16TTcxs6MVfr1YXj1MdMDoV44E1rSGJFZW",
}


def rpc_call(url: str, method: str, params=None):
    for attempt in range(6):
        try:
            req = urllib.request.Request(
                url,
                json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode(),
                {"Content-Type": "application/json"},
            )
            with urllib.request.urlopen(req, timeout=60) as r:
                val = json.load(r)
            if "error" in val:
                raise RuntimeError(json.dumps(val["error"]))
            return val["result"]
        except RuntimeError:
            raise
        except Exception:
            time.sleep(1 + attempt)
    raise RuntimeError(f"rpc failed: {method}")


def audit_v2_wire(url: str, sig: str):
    tx = rpc_call(
        url,
        "getTransaction",
        [sig, {"encoding": "base64", "commitment": "finalized", "maxSupportedTransactionVersion": 2}],
    )
    raw = base64.b64decode(tx["transaction"][0])
    assert raw[0] == 0x82 and raw[1] == 1
    sig_off = len(raw) - 3734
    assert raw[sig_off] == 0x01
    return {
        "tx_version": tx["version"],
        "wire_bytes": len(raw),
        "message_bytes": sig_off,
        "signer_scheme": "ML-DSA-44",
        "ed25519_signers": 0,
    }


def main():
    work_dir = Path(sys.argv[1]).resolve()
    pq_ops = Path(sys.argv[2]).resolve()
    rpc_file = Path(sys.argv[3]).resolve()
    payer_key = Path(sys.argv[4]).resolve()
    deploy_pool = json.loads(Path(sys.argv[5]).read_text())
    deploy_ver = json.loads(Path(sys.argv[6]).read_text())
    out_json = Path(sys.argv[7]).resolve()

    url = rpc_file.read_text().strip()
    payer = subprocess.run(
        [str(pq_ops), "pubkey", str(payer_key)],
        capture_output=True,
        text=True,
        check=True,
    ).stdout.strip()

    # Safety check: never close any active PIN-9 or reused program
    active = {
        "pool": deploy_pool["program_id"],
        "verifier": deploy_ver["program_id"],
        **ACTIVE_REUSED,
    }
    for entry in SUPERSEDED:
        assert entry["program_id"] not in active.values(), f"refusing to close active program {entry}"

    bal_before = rpc_call(url, "getBalance", [payer, {"commitment": "finalized"}])["value"]
    closed = []
    close_data_hex = struct.pack("<I", 5).hex()  # UpgradeableLoaderInstruction::Close

    for entry in SUPERSEDED:
        label = entry["label"]
        pid = entry["program_id"]
        pd = entry["programdata"]

        pd_info = rpc_call(url, "getAccountInfo", [pd, {"encoding": "base64", "commitment": "finalized"}])["value"]
        assert pd_info is not None, f"ProgramData already missing for {label} ({pd})"
        pd_lamports = int(pd_info["lamports"])

        spec_path = work_dir / f"close_spec_{label}.json"
        res_path = work_dir / f"close_res_{label}.json"
        spec_path.write_text(json.dumps({
            "instructions": [
                {
                    "program": BPF_LOADER_UPGRADEABLE,
                    "accounts": [
                        [pd, False, True],
                        [payer, False, True],
                        [payer, True, False],
                        [pid, False, True],
                    ],
                    "data_hex": close_data_hex,
                }
            ],
            "cu_limit": 200_000,
            "skip_preflight": False,
            "simulate_only": False,
        }))

        subprocess.run(
            [str(pq_ops), "send-raw", str(rpc_file), str(payer_key), str(spec_path), str(res_path)],
            check=True,
        )
        res = json.loads(res_path.read_text())
        assert res["err"] is None, f"close failed for {label}: {res}"
        wire = audit_v2_wire(url, res["signature"])

        # Confirm ProgramData is gone at finalized commitment
        pd_after = rpc_call(url, "getAccountInfo", [pd, {"encoding": "base64", "commitment": "finalized"}])["value"]
        assert pd_after is None, f"ProgramData still exists after close for {label}"
        prog_after = rpc_call(url, "getAccountInfo", [pid, {"encoding": "base64", "commitment": "finalized"}])["value"]
        shell_lamports = int(prog_after["lamports"]) if prog_after else 0

        fee = int(res["fee"])
        row = {
            "label": label,
            "program_id": pid,
            "programdata": pd,
            "programdata_lamports_before": pd_lamports,
            "shell_lamports_after": shell_lamports,
            "net_returned_lamports": pd_lamports - fee,
            "fee_lamports": fee,
            "cu": res["cu"],
            "slot": res["slot"],
            "signature": res["signature"],
            **wire,
        }
        closed.append(row)
        print(
            f"[{label}] CLOSED pd={pd} returned_net={pd_lamports - fee} cu={res['cu']} "
            f"wire={wire['wire_bytes']}B tx={res['signature'][:16]}...",
            flush=True,
        )

    bal_after = rpc_call(url, "getBalance", [payer, {"commitment": "finalized"}])["value"]

    # Confirm all 6 active PIN-9 PQ programs remain executable
    active_exec = {}
    for k, pid in active.items():
        info = rpc_call(url, "getAccountInfo", [pid, {"encoding": "base64", "commitment": "finalized"}])["value"]
        active_exec[k] = bool(info and info.get("executable"))
        assert active_exec[k], f"active program {k} ({pid}) not executable!"

    report = {
        "payer": payer,
        "payer_balance_before": bal_before,
        "payer_balance_after": bal_after,
        "payer_net_delta_lamports": bal_after - bal_before,
        "closed_programs": closed,
        "active_programs_executable": active_exec,
    }
    out_json.write_text(json.dumps(report, indent=2) + "\n")
    print(f"CLOSE COMPLETE: net_delta={bal_after - bal_before} lamports ({(bal_after - bal_before)/1e9:.6f} SOL)", flush=True)


if __name__ == "__main__":
    main()
