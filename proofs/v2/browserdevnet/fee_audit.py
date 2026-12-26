#!/usr/bin/env python3
"""Sum the transaction fees of every transaction in the run window that touches a throwaway key,
the upload, pool or verifier program, or the devnet payer (reconciliation input, not a proof).

Usage: fee_audit.py <rpc_url> <run_dir> <first_slot> <devnet_payer_pubkey>
"""
import json, pathlib, sys, time, urllib.error, urllib.request
RPC, RUN, LOW, DN = sys.argv[1], pathlib.Path(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
def rpc(m, p):
    delay = 1.0
    for _ in range(12):
        time.sleep(1.1 if m == "getTransaction" else 0.3)
        try:
            r = urllib.request.urlopen(urllib.request.Request(RPC, json.dumps(dict(jsonrpc="2.0", id=1, method=m, params=p)).encode(), {"Content-Type": "application/json"}), timeout=120)
            return json.load(r)["result"]
        except urllib.error.HTTPError as e:
            if e.code != 429: raise
            time.sleep(max(delay, 10)); delay = min(delay * 2, 20)
    raise RuntimeError("rate limited")
addrs = list(json.loads((RUN / "pubkeys.json").read_text()).values()) + [DN,
    "DvVHkSfvYg8URQGEF8mhowRU22DVQNgJbD7LtCbQXC9y", "E8BrFNn5eYHaBY7z78u8MBpS7ow3XKtQ3jkSu5AzEC2e", "GqLmXAwZ8zkGCYdp1uWcoqwzphaZQnYQC9Rc7qLPtSfp"]
sigs = {}
for a in addrs:
    before = None
    while True:
        o = {"limit": 1000, "commitment": "finalized"}
        if before: o["before"] = before
        page = rpc("getSignaturesForAddress", [a, o])
        for r in page:
            if r["slot"] >= LOW: sigs[r["signature"]] = r["slot"]
        if len(page) < 1000 or page[-1]["slot"] < LOW: break
        before = page[-1]["signature"]
tot = nsig = fail = 0; slots = []
for s in sigs:
    t = rpc("getTransaction", [s, {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}])
    tot += t["meta"]["fee"]; slots.append(t["slot"])
    nsig += t["transaction"]["message"].get("header", {}).get("numRequiredSignatures", len(t["transaction"]["signatures"]))
    fail += 1 if t["meta"]["err"] else 0
out = {"first_slot_filter": LOW, "txs": len(sigs), "signatures": nsig, "fees_lamports": tot, "failed_txs": fail, "first_slot": min(slots), "last_slot": max(slots)}
(RUN / "results" / "fee_audit.json").write_text(json.dumps(out)); print(out)
