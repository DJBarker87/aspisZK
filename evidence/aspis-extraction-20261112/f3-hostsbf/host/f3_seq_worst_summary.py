#!/usr/bin/env python3
"""Lane F3: summaries of the deposit sequence (f3_pool_seq) and of the worst-case settlements (one_tx_worst) per Pool.

usage: f3_seq_worst_summary.py <seq.json> <out.json> <label=worst.json>...
"""
import json
import sys

seq = json.load(open(sys.argv[1]))
out = {"sequence": {"comparison": seq["comparison"], "per_elf": {}}, "settlements": {}}
for r in seq["results"]:
    steps = r["steps"]
    cu = {s["step"]: s["transaction_cu"] for s in steps}
    dep = [s for s in steps if s["step"].startswith("deposit-into-")]
    same_page = [s for s in dep if s["step"] not in ("deposit-into-0", "deposit-into-255")]
    out["sequence"]["per_elf"][r["label"]] = {
        "elf_sha256": r["elf_sha256"],
        "failures": [(s["step"], s["error"]) for s in steps if s["error"] is not None],
        "pool-initialize": cu["pool-initialize"], "forest-checkpoint": cu["forest-checkpoint"],
        "deposit_into": {n: cu["deposit-into-%d" % n] for n in (0, 1, 2, 3, 7, 15, 254, 255)},
        "same_page_min_max": [min(s["transaction_cu"] for s in same_page), max(s["transaction_cu"] for s in same_page)],
        "deposits_over_1400000": sum(1 for s in dep if not s["fits_1400000"]),
        "final_lane_data_sha256": r["final_lane_data_sha256"],
    }
base = None
for spec in sys.argv[3:]:
    label, path = spec.split("=", 1)
    w = json.load(open(path))
    rows = []
    for res in w["results"]:
        for e in res["elfs"]:
            for run in e["runs"]:
                rows.append({"scenario": res["scenario"], "page_path": res["page_path"], "verifier": e["elf"], "variant": run["variant"], "error": run["error"], "transaction_cu": run["transaction_cu"], "pool_cu": run.get("pool_cu"), "post_state_sha256": run["post_state_sha256"], "state_all_ok": (run.get("state") or {}).get("all")})
    out["settlements"][label] = {"pool_elf_sha256": w["pool_elf_sha256"], "runs": rows}
    if base is None:
        base = (label, rows)
    else:
        same = [a["post_state_sha256"] == b["post_state_sha256"] and a["error"] == b["error"] for a, b in zip(base[1], rows)] if len(base[1]) == len(rows) else [False]
        out["settlements"][label]["same_as_" + base[0]] = all(same)
json.dump(out, open(sys.argv[2], "w"), indent=1)
print(json.dumps(out["sequence"], indent=1)[:4000])
for k, v in out["settlements"].items():
    print(k, v["pool_elf_sha256"][:12], [(r["scenario"], r["error"], r["transaction_cu"], r["post_state_sha256"][:12]) for r in v["runs"]], {kk: vv for kk, vv in v.items() if kk.startswith("same_as")})
