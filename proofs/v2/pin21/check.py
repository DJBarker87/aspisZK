"""Verify the reconstructed PIN-7 source trees, R13 and signed receipts."""
import argparse
import subprocess
import sys
import tempfile
import csv
from hashlib import sha256
import json
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable Python assertions")
p = Path(__file__).resolve().parent
v = p.parent
args = argparse.ArgumentParser()
args.add_argument("work", type=Path)
args.add_argument("--elf-dir", type=Path)
args.add_argument("--lean-dir", type=Path)
args.add_argument("--emission-dir", type=Path)
args.add_argument("--cone-src", type=Path)
a = args.parse_args()


def manifest(file):
    rows = [line.split(maxsplit=1) for line in (v / file).read_text().splitlines()]
    d = {name.removeprefix("./"): digest for digest, name in rows}
    assert len(d) == len(rows) and all(len(bytes.fromhex(h)) == 32 for h in d.values())
    return d


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


if (v.parent.name == "proofs" and (a.work / "proofs/v2").resolve() == v
        and (a.work / "docs/v2-128").is_symlink()):
    subprocess.run([sys.executable, "-I", v / "pin7close/public_pin.py", a.work], check=True)
else:
    trees = manifest(p / "trees.sha256")
    assert set(trees) == {"src6", "src6n", "src6pr"}
    for name, want in trees.items():
        root = a.work / name
        files = {f.relative_to(root).as_posix(): digest(f) for f in root.rglob("*") if f.is_file()}
        text = "".join(f"{files[k]}  ./{k}\n" for k in sorted(files))
        assert sha256(text.encode()).hexdigest() == want, name
        if name == "src6pr":
            assert files == manifest("pin18/pin18-prover-sources.sha256")
        elif name == "src6":
            assert files == manifest("pin18/pin18-sources.sha256") | manifest("vaultbump/src6.sha256")
        print(name, len(files), want)

    client = (manifest("pin18/pin18-client-r12.sha256") | manifest("pin20/pin20-client-r13.sha256")
              | manifest("xclient6/closure-sources6.sha256") | manifest("vaultbump/src6.sha256")
              | manifest(p / "client-delta.sha256"))
    for name, want in client.items():
        assert digest(a.work / "client" / name) == want, name
    print("R13 with master v5", len(client), "files")

with (p / "pin21-elf.tsv").open() as stream:
    elfs = {row["artifact"]: dict(bytes=int(row["bytes"]), sha256=row["sha256"])
            for row in csv.DictReader(stream, delimiter="\t")}
assert len(elfs) == 4
if a.elf_dir:
    for name, row in elfs.items():
        path = a.elf_dir / name
        assert path.stat().st_size == row["bytes"] and digest(path) == row["sha256"], name
    print("Four compiled programs match")

receipts = p / "receipts"
targets = {"sbf/pool", "sbf/verifier", "sbf/registry", "sbf/upload", "lifecycle",
           "build_fuzz6", "run_fuzz6", "capture-build", "capture-241", "capture-254",
           "build_rejections", "record", "negative", "build_observe", "observe"}
matrices = manifest(receipts / "matrix.sha256")
assert set(matrices) == {f"matrix-{b}-{r}.json" for b in (241, 254) for r in (1, 2)}
for name, expected in matrices.items():
    path = v / "vaultbump/receipts" / name
    assert digest(path) == expected
    m = json.loads(path.read_text())
    assert m["pool_elf_sha256"] == elfs["aspis_pool.so"]["sha256"]
    assert m["verifier_elf_sha256"] == elfs["aspis_r1_cost_probe_program.so"]["sha256"]
    assert name == f"matrix-{m['spl_bump']}-{m['registry']}.json"
    assert not m["preseeded_pool_state"] and m["signed_cu_limit"] == 1_299_999
    assert len(m["faults"]) == len(set(m["faults"])) == 32
    assert all(r.startswith("REJECT ") and r.endswith(" unchanged") for r in m["faults"])
    assert len(m["cases"]) == len({c["case"] for c in m["cases"]}) == 8
    for c in m["cases"]:
        assert c["proof_bytes"] == 65372 and c["replay_unchanged"]
        assert c["transaction_cu"] <= c["signed_cu_limit"] == m["signed_cu_limit"]
        assert all(c["expiry"][field] for field in ("expired_rejected_payment_expired",
                   "state_unchanged", "tampered_expiry_rejected_by_verifier", "boundary_slot_equals_expiry_ok"))
    targets.add(path.stem)
    print(path.stem, "8 settlements, 32 rejections, peak", max(c["transaction_cu"] for c in m["cases"]))

fuzz = json.loads((receipts / "fuzz6.json").read_text())
old = json.loads((v / "fuzz6/evidence/fuzz6_results.json").read_text())
assert fuzz["elfs"] == elfs and not fuzz["anomalies"]
for field in ("fuzz_seed", "signed_cu_limit_valid", "signed_cu_limit_neg"):
    assert fuzz[field] == old[field]
assert fuzz["categories"].keys() == old["categories"].keys()
for name, row in fuzz["categories"].items():
    for field in ("total", "accepted", "rejected", "anomalies", "cu_budget_hits_on_neg"):
        assert row[field] == old["categories"][name][field]
totals = fuzz["totals"]
assert [totals[k] for k in ("total_cases", "accepted", "rejected", "anomalies",
                             "cu_budget_hits_on_neg")] == [3056, 82, 2974, 0, 0]
assert len(fuzz["accepted_cases"]) == 82
assert max(c["cu"] for c in fuzz["accepted_cases"]) == totals["max_cu_overall"] < 1_300_000
print("FUZZ6", totals)
with (receipts / "signed.tsv").open() as f:
    rows = list(csv.DictReader(f, delimiter="\t"))
assert len(rows) == len(targets) and {r["target"] for r in rows} == targets
for r in rows:
    assert r["exit"] == r["swap"] == "0" and float(r["wall_s"]) > 0
    assert 0 < int(r["peak_rss_kib"]) < 8 * 1024**2

lean = manifest(p / "pin21-lean.sha256")
raw = manifest(p / "pin21-raw-lean.sha256")
joint = manifest(p / "joint.sha256")
assert len(raw) == 12 and len(lean) == 6 and len(joint) == 13
assert {name.split("/", 2)[2]: sha for name, sha in raw.items()
        if name.endswith(("/Types.lean", "/Funs.lean"))} == lean
assert all(joint[name] == sha for name, sha in lean.items())
previous = manifest("pin18/pin18-lean.sha256")
for name, want in lean.items():
    assert (previous[name] == want) == name.startswith("AspisV2Prover/")
    if a.lean_dir:
        assert digest(a.lean_dir / name) == want, name
with (p / "pin21-llbc.tsv").open() as f:
    llbc = list(csv.DictReader(f, delimiter="\t"))
assert [r["program"] for r in llbc] == ["pool", "verifier"]
with (receipts / "emission.tsv").open() as f:
    runs = list(csv.DictReader(f, delimiter="\t"))
assert len(runs) == 14 and {r["target"] for r in runs} == {
    t + "/" + stage for t in ("pool", "verifier")
    for stage in ("charon", "inventory", "aeneas", "TypesExternal", "Types", "FunsExternal", "Funs")}
for row in runs:
    assert row["exit"] == row["swap"] == "0" and float(row["wall_s"]) > 0
    assert 0 < int(row["peak_rss_kib"]) < 8 * 1024**2
if a.emission_dir:
    subprocess.run([sys.executable, "-I", p / "emission_check.py", a.emission_dir], check=True)
print("PIN-7 translations", lean["AspisV2Pool/Funs.lean"], lean["AspisV2/Funs.lean"])

rejections = manifest(receipts / "rejections.sha256")
assert set(rejections) == {"negative.json", "record.json"}
for name, kind, reject, count, total in [("negative.json", "kind", "negative", 176, 198),
                                         ("record.json", "expect", "reject", 87, 95)]:
    file = v / "vaultbump/receipts" / name
    assert digest(file) == rejections[name]
    result = json.loads(file.read_bytes())
    assert result["pool_elf_sha256"] == elfs["aspis_pool.so"]["sha256"]
    if name == "record.json":
        assert result["verifier_elf_sha256"] == elfs["aspis_r1_cost_probe_program.so"]["sha256"]
    tests = result["tests"]
    assert len(tests) == total and sum(r[kind] == reject for r in tests) == count
    assert all(r["passed"] and (r["state_unchanged"] if r[kind] == reject else r["cu"] < 1300000)
               for r in tests)
    print(name, total, "cases,", count, "unchanged-state rejections")
record = json.loads((receipts / "observation.json").read_bytes())
assert (record["transfer_cu"], record["withdrawal_cu"]) == (1254710, 1265595)

overlay = manifest(p / "cone-output.sha256")
assert len(overlay) == 52 and all(overlay[n] == h for n, h in joint.items())
for folder, n in [("closeout7", 17), ("jointwit", 8)]:
    sources = {folder + "/" + path.name: digest(path) for path in (v / folder).glob("*.lean")}
    assert len(sources) == n and all(overlay[name] == h for name, h in sources.items())
assert overlay["Vault7.lean"] == digest(p / "proofs/Vault7.lean")
if a.cone_src:
    if not a.lean_dir:
        args.error("--cone-src requires --lean-dir joint/src")
    with tempfile.TemporaryDirectory(dir=v, prefix=".opening-reproduce-7.") as tmp:
        report = subprocess.check_output([sys.executable, "-B", p / "cone.py", a.cone_src,
                                          a.lean_dir, Path(tmp) / "port"])
        assert report == (p / "cone-output.sha256").read_bytes()
    print("52 translation and proof sources match")
