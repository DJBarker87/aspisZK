#!/usr/bin/env python3
"""Write ids.json (program ids, pool addresses, genesis, mint) from a run directory of run_devnet6.py.

usage: make_ids.py RUN_DIR OUT.json RPC_URL   (reads deploy_manifest.json, rent_ledger.json and setup_state.json)
"""
import json, pathlib, sys, urllib.request

run = pathlib.Path(sys.argv[1])
man = json.loads((run / "deploy_manifest.json").read_text())["programs"]
st = json.loads((run / "setup_state.json").read_text())
ids = {
    "pool": man["aspis_pool"]["program_id"], "verifier": man["aspis_r1_cost_probe_program"]["program_id"],
    "registry": man["aspis_registry"]["program_id"], "upload": man["aspis_upload"]["program_id"],
    "domain_hex": "8200b5a37070e66283f8e05197534257ec9abe2c80b761bb1b6167e681ed9d64",
    "sol": {"master": st["addrs"]["sol"]["master"], "vault": st["addrs"]["sol"]["vault"]},
    "spl": {"master": st["addrs"]["spl"]["master"], "vault": st["addrs"]["spl"]["vault"]},
}
ids["spl_mint"] = json.loads((run / "rent_ledger.json").read_text())
ids["spl_mint"] = next(a["address"] for a in ids["spl_mint"]["accounts"] if a["name"] == "spl_mint")
ids["genesis"] = json.loads(urllib.request.urlopen(urllib.request.Request(sys.argv[3], json.dumps({"jsonrpc": "2.0", "id": 1, "method": "getGenesisHash"}).encode(), {"Content-Type": "application/json"})).read())["result"]
pathlib.Path(sys.argv[2]).write_text(json.dumps(ids, indent=2) + "\n")
print(json.dumps(ids, indent=2))
