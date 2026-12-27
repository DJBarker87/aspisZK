#!/usr/bin/env python3
"""Recompute the expected SOL note sets of the browser wallet from the successful operations of every SOL phase
attempt, then compare them with the fresh-profile rescan.

The browser wallet runs with coin selection `largest` (one note per payment, largest first). Only operations with a
confirmed main signature and no error count; each signature is counted once across all attempt files. A shield adds a
note of its amount; a private transfer or withdrawal spends the largest note of account 0 and leaves change
(note - amount - fee); a transfer adds a note of its amount to account 1.

usage: rescan_expected.py rescan.json out.json result.json [result.json ...]
amounts are in display units of 0.001 SOL (1 unit = 1,000,000 lamports)
"""
import json, sys

rescan = json.load(open(sys.argv[1]))["audits"]
ops, seen = [], set()
for path in sys.argv[3:]:
    for o in json.load(open(path))["ops"]:
        sig = o.get("main_signature"); tx = o.get("main_tx") or {}
        if not sig or sig in seen or tx.get("err") is not None or "slot" not in tx: continue
        seen.add(sig)
        ops.append({"op": o["op"], "fee": o.get("fee") or 0, "amount": round(float(o["amount_ui"]) * 1000), "slot": tx["slot"], "signature": sig})
ops.sort(key=lambda o: o["slot"])
w1, w2, trail = [], [], []
for o in ops:
    if o["op"].startswith("shield"):
        w1.append(o["amount"])
    else:
        n = max(w1); w1.remove(n)
        change = n - o["amount"] - o["fee"]; assert change >= 0
        if change: w1.append(change)
        if o["op"].startswith("transfer"): w2.append(o["amount"])
    trail.append({**o, "account0_after": sorted(w1, reverse=True), "account1_after": sorted(w2, reverse=True)})
out = {"operations_in_order": trail, "expected_account0": sorted(w1), "expected_account1": sorted(w2),
       "rescan_account0": sorted(rescan["main_unspent_rescan"]), "rescan_account1": sorted(rescan["wallet2_unspent_rescan"]),
       "account0_match": sorted(w1) == sorted(rescan["main_unspent_rescan"]), "account1_match": sorted(w2) == sorted(rescan["wallet2_unspent_rescan"])}
json.dump(out, open(sys.argv[2], "w"), indent=2)
print(json.dumps({k: v for k, v in out.items() if k != "operations_in_order"}))
