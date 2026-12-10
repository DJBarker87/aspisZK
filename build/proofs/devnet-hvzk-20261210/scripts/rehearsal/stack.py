#!/usr/bin/env python3
"""Relayer and demo-server configs for the rehearsal stack (the live layout, local ports). demo.json comes from setup_sol --record-dir."""
import json, pathlib, sys
W = pathlib.Path(sys.argv[1]); OUT = W.parent / "out"
demo = json.load(open(W / "run/public/demo.json")); pub = json.load(open(W / "state/test_pubkeys2.json"))
d = W / "run/new"; (d / "recovery").mkdir(parents=True, exist_ok=True); (d / "recovery").chmod(0o700); (d / "receipts").mkdir(exist_ok=True)
(W / "run/rpc-url").write_text("http://127.0.0.1:18899\n")
(d / "relayer.json").write_text(json.dumps({
    "listen": "127.0.0.1:18791", "rpc_url": "http://127.0.0.1:18899",
    "funding_key_path": str(W / "run/private/funding.key"), "recovery_directory": str(d / "recovery"),
    "pool": demo["pool"], "registry_program": demo["registry"], "verifier": demo["verifier"], "upload_program": demo["upload"],
    "payout_account": pub["payout"], "fee_table": [[77, 3, 3]], "max_in_flight": 3,
    "limits": {"submit_per_hour": 500, "spend_lamports_per_hour": 5_000_000_000}}, indent=1))
(d / "server.json").write_text(json.dumps({
    "port": 18790, "web": str((OUT / "web").resolve()), "run": str(W / "run"), "rpc_url_file": str(W / "run/rpc-url"),
    "receipts": str(d / "receipts"), "relayer": "127.0.0.1:18791", "public_hosts": ["127.0.0.1"],
    "setup_binary": str(OUT / "bin/setup_sol"), "cluster": "localnet",
    "limits": {"relay_read": [2000, 5000], "submit": [100, 200], "checkpoint": [100, 200], "rpc": [5000, 10000], "send": [200, 500], "receipt": [500, 1000]}}, indent=1))
print("stack configs written")
