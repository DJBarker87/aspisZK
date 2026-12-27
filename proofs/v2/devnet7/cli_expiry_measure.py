#!/usr/bin/env python3
"""For each CLI-matrix payment, read the settlement transaction (found through its nullifier marker account) and
report expiry slot, landing slot and the slots from expiry-set to landing (window minus slots before expiry).

usage: cli_expiry_measure.py cli_matrix_report.json rpc_url pool_program_id window_slots out.json
"""
import json, sys, time, urllib.request

report, rpc_url, pool, window, out = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5]
B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"

def rpc(method, params):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
    with urllib.request.urlopen(urllib.request.Request(rpc_url, body, {"Content-Type": "application/json"}), timeout=120) as r:
        v = json.load(r)
    if "error" in v: raise RuntimeError(v["error"])
    return v["result"]

def b58dec(s):
    n = 0
    for ch in s: n = n * 58 + B58.index(ch)
    raw = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return b"\0" * (len(s) - len(s.lstrip("1"))) + raw

rows = []
for m in json.load(open(report))["matrix"]:
    marker = m["cli_output"]["settlement"]["marker"]
    sigs = rpc("getSignaturesForAddress", [marker, {"limit": 10, "commitment": "finalized"}])
    sig = sorted(sigs, key=lambda s: s["slot"])[0]["signature"]
    t = rpc("getTransaction", [sig, {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}])
    msg = t["transaction"]["message"]; keys = msg["accountKeys"]
    expiry = None
    for ix in msg["instructions"]:
        if keys[ix["programIdIndex"]] == pool:
            d = b58dec(ix["data"])
            if d[:4] == b"ASQ2": expiry = int.from_bytes(d[425:429], "little")
    rows.append({"asset": m["asset"], "kind": m["kind"], "fee": m["fee"], "signature": sig, "landing_slot": t["slot"], "expiry_slot": expiry,
                 "window_slots": window, "slots_before_expiry": expiry - t["slot"], "slots_from_expiry_set_to_landing": window - (expiry - t["slot"]),
                 "wall_seconds": m["wall_seconds"], "proof_seconds": m["proof_seconds"]})
    print(rows[-1], flush=True)
json.dump(rows, open(out, "w"), indent=2)
