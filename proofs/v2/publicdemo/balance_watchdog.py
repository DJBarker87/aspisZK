#!/usr/bin/env python3
"""Aspis V2 demo balance watchdog (operations tool, nothing proved).

Reads the public balances of the demo relayer, keeper, and Edgenet faucet accounts on devnet and
Edgenet, the checkpoint state of each demo pool, the keepers' loopback /health counters, and the
status of the demo services, and writes one JSON status document (public addresses and on-chain /
service health facts only; no keys, no RPC URLs, no internal endpoints).

usage: balance_watchdog.py CONFIG_JSON
CONFIG_JSON: {"out": [paths...], "clusters": {name: {"rpc_url" | "rpc_url_file", "pool", "mint",
              "keeper_health": url, "accounts": [{"role", "address", "low_sol"}...]}},
              "services": [{"unit", "role", "cluster", "http_probe" | "rpc_health"}...]}
"""
import base64, json, os, pathlib, struct, subprocess, sys, tempfile, time, urllib.request
from solders.pubkey import Pubkey

CFG = json.loads(pathlib.Path(sys.argv[1]).read_text())

def call(url, method, params):
    req = urllib.request.Request(url, json.dumps(dict(jsonrpc="2.0", id=1, method=method, params=params)).encode(),
                                 {"Content-Type": "application/json", "User-Agent": "aspis-status"})
    with urllib.request.urlopen(req, timeout=30) as r:
        v = json.loads(r.read())
    if "error" in v:
        raise RuntimeError(method)
    return v["result"]

def pool_state(url, pool, mint):
    prog, mint = Pubkey.from_string(pool), Pubkey.from_string(mint)
    master = Pubkey.find_program_address([b"aspis-pair-forest-master-v1", bytes(mint)], prog)[0]
    lanes = [Pubkey.find_program_address([b"aspis-pair-forest-lane-v1", bytes(master), bytes([i])], prog)[0] for i in range(8)]
    r = call(url, "getMultipleAccounts", [[str(master)] + [str(l) for l in lanes], {"encoding": "base64", "commitment": "finalized"}])
    m = base64.b64decode(r["value"][0]["data"][0])
    nxt = struct.unpack_from("<Q", m, 40)[0]
    last = struct.unpack_from("<8Q", m, 320)
    live = [struct.unpack_from("<Q", base64.b64decode(v["data"][0]), 80)[0] for v in r["value"][1:]]
    out = dict(pool=pool, master=str(master), finalized_slot=r["context"]["slot"],
               last_checkpoint_sequence=(nxt - 1) if nxt else None,
               uncheckpointed_leaves=sum(max(0, a - b) for a, b in zip(live, last)))
    if nxt:
        ck = Pubkey.find_program_address([b"aspis-pair-forest-checkpoint-v1", bytes(master), (nxt - 1).to_bytes(8, "little")], prog)[0]
        s = call(url, "getSignaturesForAddress", [str(ck), {"limit": 1000, "commitment": "finalized"}])
        if s:
            out["last_checkpoint_slot"] = s[-1]["slot"]  # oldest = the AS2C that created it
            out["last_checkpoint_time"] = s[-1].get("blockTime")
    return out

def health(url):
    try:
        with urllib.request.urlopen(url, timeout=5) as r:
            h = json.loads(r.read())
        return {k: h.get(k) for k in ("status", "ticks", "total_finalized", "total_errors", "last_sequence", "last_cu", "pending")}
    except Exception:
        return dict(status="unreachable")

def check_service(svc):
    unit = svc["unit"]
    try:
        res = subprocess.run(["systemctl", "--user", "is-active", unit], capture_output=True, text=True, timeout=5)
        active = (res.returncode == 0 and res.stdout.strip() == "active")
    except Exception:
        active = False
    probe_ok = True
    if svc.get("http_probe"):
        try:
            with urllib.request.urlopen(svc["http_probe"], timeout=5) as r:
                probe_ok = (r.status == 200)
        except Exception:
            probe_ok = False
    elif svc.get("rpc_health"):
        try:
            probe_ok = (call(svc["rpc_health"], "getHealth", []) == "ok")
        except Exception:
            probe_ok = False
    return dict(unit=unit, role=svc["role"], cluster=svc["cluster"], active=active, probe_ok=probe_ok, ok=(active and probe_ok))

now = int(time.time())
doc = dict(generated_at=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(now)), generated_unix=now, interval="hourly", entries=[], pools=[], services=[])
all_ok = True
for name, c in CFG["clusters"].items():
    url = c.get("rpc_url") or pathlib.Path(os.path.expanduser(c["rpc_url_file"])).read_text().strip()
    try:
        ps = pool_state(url, c["pool"], c["mint"]); ps["cluster"] = name
        h = health(c["keeper_health"]) if c.get("keeper_health") else None
        if h is not None:
            ps["keeper"] = h
        ps["ok"] = (h is None or h.get("status") == "ok")
    except Exception as e:
        ps = dict(cluster=name, pool=c["pool"], ok=False, error=type(e).__name__)
    all_ok &= ps["ok"]
    doc["pools"].append(ps)
    addrs = [a["address"] for a in c["accounts"]]
    try:
        vals = call(url, "getMultipleAccounts", [addrs, {"encoding": "base64", "dataSlice": {"offset": 0, "length": 0}}])["value"]
        bals = [0 if v is None else v["lamports"] for v in vals]
    except Exception:
        bals = [None] * len(addrs)
    for a, b in zip(c["accounts"], bals):
        low = None if (b is None or a.get("low_sol") is None) else b < int(a["low_sol"] * 1e9)
        e = dict(cluster=name, role=a["role"], address=a["address"], balance_lamports=b,
                 balance_sol=None if b is None else round(b / 1e9, 6), low_threshold_sol=a.get("low_sol"),
                 low=low, ok=(b is not None and not low))
        if e["role"].endswith("keeper") and "last_checkpoint_slot" in ps:
            e["last_checkpoint_slot"] = ps["last_checkpoint_slot"]
            e["last_checkpoint_sequence"] = ps.get("last_checkpoint_sequence")
        all_ok &= e["ok"]
        doc["entries"].append(e)
for svc in CFG.get("services", []):
    s = check_service(svc)
    all_ok &= s["ok"]
    doc["services"].append(s)
doc["ok"] = all_ok
body = (json.dumps(doc, indent=1) + "\n").encode()
for out in CFG["out"]:
    out = pathlib.Path(os.path.expanduser(out))
    fd, tmp = tempfile.mkstemp(dir=out.parent, prefix=".status-")
    with os.fdopen(fd, "wb") as f:
        f.write(body)
    os.chmod(tmp, 0o644)
    os.replace(tmp, out)
print("ok" if all_ok else "attention", flush=True)
