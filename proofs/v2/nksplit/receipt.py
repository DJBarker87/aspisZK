"""Collect public measurements and require a signed replay of every browser proof."""
import hashlib
import json
import re
from pathlib import Path
from statistics import median

logs = Path("logs")
out = {}
for name in ("matrix","replay","worst"):
    run = json.loads((logs/(name+".json")).read_text())
    for field in ("pool_elf_sha256","verifier_elf_sha256"):
        assert out.setdefault(field,run[field]) == run[field]
    if name == "worst":
        assert run["max_trials_per_case"] == 1500000 and len(run["cases"])==11
        assert all(c["strict_pass"] and c["cu"] < 1300000 for c in run["cases"])
        out["stress_cu"] = {c["case"]:c["cu"] for c in run["cases"] if not c["adapter_only"]}
        assert len(out["stress_cu"]) == 8
        continue
    assert run["signed_cu_limit"] == 1299999 and len(run["cases"])==8
    for c in run["cases"]:
        assert c["replay_unchanged"] and c["proof_bytes"]==65372 and c["transaction_cu"]<1300000
        expiry = c["expiry"]
        assert expiry["expiry_slot"] == 300 and all(expiry.values())
        d = out.setdefault("payments",{}).setdefault(c["case"],{})
        d[name+"_cu"] = c["transaction_cu"]
        d[name+"_sha256"] = c["proof_sha256"]

elf = Path("elf/aspis_r1_cost_probe_program.so")
assert hashlib.sha256(elf.read_bytes()).hexdigest()==out["verifier_elf_sha256"]
out["verifier_bytes"] = elf.stat().st_size
out["wasm_sha256"] = hashlib.sha256(Path("pkg/v2_browser_wallet_bg.wasm").read_bytes()).hexdigest()
assert "proved " not in (logs/"replay.log").read_text()
for row in map(json.loads,(logs/"browser.jsonl").read_text().splitlines()):
    d = out["payments"][row["case"]]
    assert row["bytes"]==65372 and row["sha256"]==d["replay_sha256"]
    d.update(ms=row["ms"], attempt=row["attempt"])
out["median_ms"] = median(d["ms"] for d in out["payments"].values())
rejects = re.findall(r"^split negative (\d+) SPL-(transfer|withdrawal)-fee37 rejected by verifier, unchanged$",
                     (logs/"rejections.log").read_text(),re.M)
assert rejects == [(str(i),kind) for i in range(1,12) for kind in ("transfer","withdrawal")]
out["negative_cases"] = rejects
out["checks"] = (logs/"check.log").read_text().splitlines()
assert len(out["checks"]) == 6
for job in ("sbf","build1","build2","build_harness","matrix","rejections","worst",
            "wasm","bindgen","browser","replay","check"):
    path = logs/(job+".time")
    if job in ("build1","build2") and not path.exists():
        continue
    status, sec, rss, swaps = path.read_text().split()
    assert status==swaps=="0"
    out.setdefault("resources",{})[job] = dict(exit=int(status),seconds=float(sec),
                                              maxrss_KiB=int(rss),swaps=int(swaps))
print(json.dumps(out,indent=2,sort_keys=True))
