"""Collect timings and signed results in the isolated workspace."""
from pathlib import Path
from hashlib import sha256
import json

out = Path("receipts")
out.mkdir(exist_ok=True)
times = ["target\texit\twall_s\tpeak_rss_kib\tswap"]


def timing(name, path):
    code, wall, rss, swap = path.read_text().split()
    assert code == swap == "0" and float(wall) > 0 and int(rss) > 0
    times.append("\t".join([name, code, wall, rss, swap]))


for program in ("pool", "verifier", "registry", "upload"):
    d = Path("out/candidate") / program
    so, = d.glob("*.so")
    assert so.read_bytes() == (Path("elf") / so.name).read_bytes()
    timing("sbf/" + program, d / "time")
for job in ("lifecycle", "build_fuzz6", "run_fuzz6", "capture-build", "capture-241", "capture-254",
            "build_rejections", "record", "negative", "build_observe", "observe"):
    timing(job, Path("logs", job + ".time"))
for path in sorted(Path("evidence").glob("matrix-*.json")):
    timing(path.stem, Path("logs", path.stem + ".time"))
    data = json.loads(path.read_text())
    data["faults"] = path.with_suffix(".txt").read_text().splitlines()
    (out / path.name).write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
(out / "signed.tsv").write_text("\n".join(times) + "\n")
(out / "fuzz6.json").write_bytes(Path("evidence/fuzz6.json").read_bytes())
with (out / "matrix.sha256").open("w") as f:
    for path in sorted(out.glob("matrix-*.json")):
        print(sha256(path.read_bytes()).hexdigest(), "", path.name, file=f)

for tag, label, kind, reject, count in [("record", "test", "expect", "reject", 87),
                                        ("negative", "name", "kind", "negative", 176)]:
    data = json.loads(Path("evidence", tag + ".json").read_text())
    tests = data["tests"]
    assert sum(r[kind] == reject for r in tests) == count
    assert all(r["passed"] and (r["state_unchanged"] if r[kind] == reject else r["cu"] < 1300000)
               for r in tests)
    for row in tests:
        row.pop("error", None)
    (out / (tag + ".json")).write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
