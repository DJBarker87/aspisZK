"""Reconstruct every observed byte and verify the full signed trace digest."""
from pathlib import Path
from hashlib import sha256
import csv
import json
import sys

if not __debug__:
    raise SystemExit("Enable assertions")
p = Path(__file__).resolve().parent
base = p.parent / "compose6/evidence"
out = Path(sys.argv[1])
blobs = out / "bytes"
blobs.mkdir(parents=True)
record = json.loads((p / "receipts/observation.json").read_text())
pins = {r["artifact"]: bytes.fromhex(r["sha256"]) for r in
        csv.DictReader((p / "pin21-elf.tsv").open(), delimiter="\t")}
trace = json.loads((base / "trace.json").read_bytes())
accounts = trace["pool"]["pre"]["accounts"]
old, new = (bytes.fromhex(k) for k in (accounts[5]["key"], record["payer"]))
changes = {}
for i in [0, 7, 8, 18]:
    digest = accounts[i]["sha256"]
    b = bytearray((base / "bytes" / digest).read_bytes())
    assert sha256(b).hexdigest() == digest
    if i == 0:
        assert [b[j] for j in (4,20,50)] == [4,4,0]
        b[4], b[20], b[50] = 5,5,254
    elif i == 7:
        b[216:248] = pins["aspis_pool.so"]
    elif i == 8:
        b[200:232] = pins["aspis_r1_cost_probe_program.so"]
    else:
        assert b.count(old) == 2
        b = b.replace(old, new)
    changes[digest] = sha256(b).hexdigest()
    (blobs / changes[digest]).write_bytes(b)
for call in trace.values():
    for phase in call.values():
        for a in phase["accounts"]:
            if a["key"] == old.hex():
                a["key"] = new.hex()
            a["sha256"] = changes.get(a["sha256"], a["sha256"])
        for digest in [phase["instruction"], phase["return_sha256"], *(a["sha256"] for a in phase["accounts"])]:
            f = blobs / digest
            if not f.exists():
                f.write_bytes((base / "bytes" / digest).read_bytes())
            assert sha256(f.read_bytes()).hexdigest() == digest
raw = (json.dumps(trace, indent=2) + "\n").encode()
assert sha256(raw).hexdigest() == record["trace"]
(out / "trace.json").write_bytes(raw)
(out / "SHA256SUMS").write_text("".join(f"{sha256(f.read_bytes()).hexdigest()}  {f.relative_to(out)}\n"
    for f in [*sorted(blobs.iterdir()), out / "trace.json"]))
print("Reconstructed six signed instruction contexts", record["trace"])
