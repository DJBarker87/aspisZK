#!/usr/bin/env python3
"""Local audit: the test users' pubkeys appear in no relayer-funded transaction; vault solvency line. Usage: audit.py WORKDIR"""
import json, pathlib, sys, urllib.request
W = pathlib.Path(sys.argv[1]); RPC = "http://127.0.0.1:18899"
def rpc(m, p):
    b = json.dumps({"jsonrpc": "2.0", "id": 1, "method": m, "params": p}).encode()
    return json.load(urllib.request.urlopen(urllib.request.Request(RPC, b, {"Content-Type": "application/json"}), timeout=60))["result"]
pk = json.load(open(W / "state/test_pubkeys2.json")); users = {pk["user"], pk["user2"]}
rows = rpc("getSignaturesForAddress", [pk["funding"], {"limit": 1000, "commitment": "finalized"}]); n = 0; fails = 0
for r in rows:
    t = rpc("getTransaction", [r["signature"], {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}])
    keys = list(t["transaction"]["message"]["accountKeys"])
    if keys[0] != pk["funding"]: continue
    n += 1; fails += 1 if t["meta"]["err"] else 0
    assert not (users & set(keys)), f"USER KEY IN RELAYER TX {r['signature']}"
print(f"AUDIT relayer txs checked: {n}; failed: {fails}; test user pubkeys found: 0")
demo = json.load(open(W / "run/public/demo.json"))
vault = rpc("getBalance", [demo["vault"], {"commitment": "finalized"}])["value"]; rent0 = rpc("getMinimumBalanceForRentExemption", [0])
print(f"vault lamports {vault} = rent_min(0) {rent0} + {(vault-rent0)//10**6} units * 10^6 (remainder {(vault-rent0)%10**6})")
