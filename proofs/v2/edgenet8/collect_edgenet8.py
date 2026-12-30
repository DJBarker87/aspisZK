#!/usr/bin/env python3
"""Collect on-chain evidence for the EDGENET8 driver results.

usage: collect_edgenet8.py RESULTS_JSON RPC_URL_FILE CARRIER_ID OUT_JSON
For each transfer/withdrawal in RESULTS_JSON it finds the settlement signature through the
nullifier-marker PDA's signature list, reads the finalised transaction and records the
chain-reported compute units, size class, the instruction before the Pool instruction (program,
magic, length) and the slot.
"""
import hashlib, json, sys, urllib.request

res = json.load(open(sys.argv[1]))
url = open(sys.argv[2]).read().strip()
carrier = sys.argv[3]


def rpc(m, p):
    r = urllib.request.Request(url, json.dumps({"jsonrpc": "2.0", "id": 1, "method": m, "params": p}).encode(),
                               {"Content-Type": "application/json"})
    v = json.load(urllib.request.urlopen(r, timeout=60))
    if "error" in v:
        raise RuntimeError(v["error"])
    return v["result"]


B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def un58(s):
    n = 0
    for c in s:
        n = n * 58 + B58.index(c)
    raw = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return b"\0" * (len(s) - len(s.lstrip("1"))) + raw


out = {"label": "V2-PIN-8-EDGENET, not the proven pin", "carrier": carrier, "pools": {}}
for tag, pool in res["pools"].items():
    rows = []
    for o in pool["ops"]:
        r = o["result"]
        row = {"op": o["op"], "wall_s": o["wall_s"]}
        if o["op"] == "deposit_2000":
            row.update(cu_cli=r["compute_units"], signature=r["signature"], lane=r["lane"], leaf_index=r["leaf_index"])
            tx = rpc("getTransaction", [r["signature"], {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}])
            row.update(cu_chain=tx["meta"]["computeUnitsConsumed"], slot=tx["slot"])
        elif o["op"].startswith("keeper_once") and "signature" in r:
            row.update(signature=r["signature"], cu=r["cu"], sequence=r["sequence"])
        elif o["op"].startswith(("transfer", "withdraw")):
            marker = r["settlement"]["marker"]
            sigs = rpc("getSignaturesForAddress", [marker, {"commitment": "finalized"}])
            sigs = [s for s in sigs if s["err"] is None]
            assert len(sigs) == 1, (marker, len(sigs))
            sig = sigs[0]["signature"]
            tx = rpc("getTransaction", [sig, {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}])
            msg = tx["transaction"]["message"]
            keys = msg["accountKeys"]
            ixs = msg["instructions"]
            carrier_pos = [i for i, ix in enumerate(ixs) if keys[ix["programIdIndex"]] == carrier]
            assert len(carrier_pos) == 1
            cix = ixs[carrier_pos[0]]
            data = un58(cix["data"])
            row.update(
                signature=sig,
                cu_chain=tx["meta"]["computeUnitsConsumed"],
                cu_relayer=r["verify_cu"],
                slot=tx["slot"],
                fee=r["fee"],
                proof_seconds=r["proof_seconds"],
                carrier_program=keys[cix["programIdIndex"]],
                carrier_data_bytes=len(data),
                carrier_magic=data[:4].decode(),
                carrier_version=data[4] if len(data) > 4 else None,
                carrier_precedes_pool_ix=(carrier_pos[0] + 1 < len(ixs) and keys[ixs[carrier_pos[0] + 1]["programIdIndex"]] != carrier),
                instruction_count=len(ixs),
                carrier_digest_sha256=hashlib.sha256(data).hexdigest(),
            )
        else:
            continue
        rows.append(row)
    out["pools"][tag] = rows
json.dump(out, open(sys.argv[4], "w"), indent=1)
print("ok")
