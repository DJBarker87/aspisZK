"""Collect the signed outcomes, excluding private paths and raw simulator logs."""
import json
from pathlib import Path
from hashlib import sha256
import sys

root = Path(sys.argv[1])
out = root / "receipts"
out.mkdir(exist_ok=True)
pool, verifier = (sha256((root / "elf" / f"aspis_{name}.so").read_bytes()).hexdigest()
                  for name in ("pool", "r1_cost_probe_program"))
runs = ["standard", "probes", "record", "negative", "search", "lifecycle", "sweep"]
for name in ("pool", "verifier"):
    runs.append(name)
for path in sorted((root / "evidence").glob("*.json")):
    tag = path.stem
    data = json.loads(path.read_text())
    assert data["pool_elf_sha256"] == pool
    if tag != "negative":
        assert data["verifier_elf_sha256"] == verifier
    if tag in ("negative", "record"):
        for row in data["tests"]:
            row.pop("error", None)
    if tag.startswith(("matrix-", "rollover-")):
        runs.append(tag)
    if tag.startswith("matrix-"):
        data["faults"] = path.with_suffix(".txt").read_text().splitlines()
    if tag.startswith("rollover-"):
        # The two payments use the same proof. Retain its digest and path statistics once.
        cases = data.pop("cases")
        assert len(cases) % 2 == 0
        data["pairs"] = []
        for a, b in zip(cases[::2], cases[1::2]):
            assert (a["registry"], b["registry"]) == (2, 1)
            assert a["case"] == b["case"] and a["stats"] == b["stats"]
            for c in (a, b):
                assert c["strict_pass"] and c["strict_limit"] == 1299999
                assert c["rollover"] and c["prefund_marker"] and not c["adapter_only"]
            stats = a["stats"]
            data["pairs"].append(dict(case=a["case"], cu_v1=b["cu"], cu_v2=a["cu"],
                **{k: stats[k] for k in ("proof_sha256", "used_sibs", "total_parents", "total_odd_sibs", "queries")}))
    (out / path.name).write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
for name, count in {"keeper": 4, "authority": 1, "codec": 13, "registry": 8, "init": 2}.items():
    assert f"test result: ok. {count} passed; 0 failed;" in (root / "logs" / (name + ".log")).read_text()
with (out / "times.tsv").open("w") as f:
    print("job", "exit", "wall_s", "peak_rss_KiB", "swaps", sep="\t", file=f)
    for name in runs + ["keeper", "wallet", "cli", "authority", "codec", "registry", "init"]:
        path = root / "logs" / (name + ".time")
        if name in ("pool", "verifier"):
            path = root / "out/candidate" / name / "time"
        status, wall, rss, swaps = path.read_text().split()
        assert status == swaps == "0"
        print(name, status, wall, rss, swaps, sep="\t", file=f)
