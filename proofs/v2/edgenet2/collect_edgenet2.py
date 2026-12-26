#!/usr/bin/env python3
"""Build edgenet2_evidence.json from run2.log (runner output) and public Edgenet RPC (slot, fee, CU, carrier instruction)."""
import hashlib, json, re, sys, urllib.request
RPC = "https://edgenet.solana.com"
CARRIER = "H6mpxYJ8neJVDgANajj94TRssbaybkcTCMbug7a7Wdbq"
B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
def b58d(s):
    n = 0
    for c in s: n = n * 58 + B58.index(c)
    raw = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return b"\0" * (len(s) - len(s.lstrip("1"))) + raw
def rpc(m, p):
    r = urllib.request.Request(RPC, json.dumps({"jsonrpc": "2.0", "id": 1, "method": m, "params": p}).encode(), {"Content-Type": "application/json"})
    return json.load(urllib.request.urlopen(r))["result"]
log = open(sys.argv[1]).read().splitlines()
settled, negs, case = [], [], None
for l in log:
    m = re.search(r"SETTLED (\S+): CU=(\d+) .*sig=(\S+)", l)
    if m: settled.append({"case": m[1], "cu": int(m[2]), "signature": m[3]}); case = m[1]
    m = re.search(r"NEG (\S+) rejected: CU=(\d+) err=(.*) sig=(\S+)$", l)
    if m: negs.append({"kind": m[1], "cu": int(m[2]), "err": m[3], "signature": m[4]})
# negatives are logged before the SETTLED line of their case
order = []; ci = 0
cur = []
for l in log:
    if "NEG " in l and "rejected" in l: cur.append(1)
    if "SETTLED" in l: order.append(len(cur)); cur = []
k = 0
for s, n in zip(settled, order):
    for _ in range(n): negs[k]["case"] = s["case"]; k += 1
DOM = None
for s in settled:
    t = rpc("getTransaction", [s["signature"], {"maxSupportedTransactionVersion": 1, "encoding": "json", "commitment": "confirmed"}])
    msg = t["transaction"]["message"]; keys = msg["accountKeys"]
    ix0 = msg["instructions"][0]
    s["slot"] = t["slot"]; s["fee"] = t["meta"]["fee"]; s["cu_chain"] = t["meta"]["computeUnitsConsumed"]
    s["carrier_ix_program"] = keys[ix0["programIdIndex"]]; data = b58d(ix0["data"])
    s["carrier_ix_program_is_new_carrier"] = s["carrier_ix_program"] == CARRIER
    s["carrier_data_bytes"] = len(data); s["carrier_magic"] = data[:4].decode("latin1"); s["carrier_version"] = data[4]; s["carrier_kind"] = data[5]
    s["carrier_data_sha256"] = hashlib.sha256(data).hexdigest()
for n in negs:
    t = rpc("getTransaction", [n["signature"], {"maxSupportedTransactionVersion": 1, "encoding": "json", "commitment": "confirmed"}])
    n["slot"] = t["slot"]
json.dump({"carrier": CARRIER, "matrix": settled, "negatives": negs}, open(sys.argv[2], "w"), indent=1)
print(len(settled), len(negs))
