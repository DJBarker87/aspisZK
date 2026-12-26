"""Check the signed receipt and deduplicate the six instruction snapshots by SHA-256."""
from hashlib import sha256
import json
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions required")
base = Path(__file__).resolve().parents[1]
receipt = json.loads(Path("withdrawal.json").read_text())
old = json.loads((base / "funds9/withdrawal.json").read_text())
timing = receipt["signed_run"].pop()
old["signed_run"].pop()
assert receipt == old
root = Path("evidence")
root.mkdir()
blobs = root / "bytes"
blobs.mkdir()
def store(b):
    digest = sha256(b).hexdigest()
    (blobs / digest).write_bytes(b)
    return digest

def capture(folder):
    def read(name):
        return (folder / name).read_bytes()
    accounts = []
    for i in range(len(list(folder.glob("*.meta")))):
        m = read(f"{i}.meta")
        assert len(m) == 83 and max(m[80:]) <= 1
        data = read(f"{i}.data")
        accounts.append(dict(index=i, key=m[:32].hex(), owner=m[32:64].hex(),
                             lamports=int.from_bytes(m[64:72], "little"),
                             rent_epoch=int.from_bytes(m[72:80], "little"),
                             signer=bool(m[80]), writable=bool(m[81]), executable=bool(m[82]),
                             length=len(data), sha256=store(data)))
    return dict(program=read("program").hex(), instruction=store(read("instruction")),
                return_id=read("return-id").hex(), return_sha256=store(read("return")),
                accounts=accounts)

names = ["carrier", "pool", "marker", "verifier", "recipient", "fee"]
trace = {name: {phase: capture(Path("observed", f"{i}-{phase}"))
                for phase in ("pre", "post")} for i, name in enumerate(names)}
for call in trace.values():
    for field in ("instruction", "program"):
        assert call["pre"][field] == call["post"][field]
    assert [a["key"] for a in call["pre"]["accounts"]] == [a["key"] for a in call["post"]["accounts"]]

def data(a):
    return (blobs / a["sha256"]).read_bytes()
def image(name, phase):
    return trace[name][phase]["accounts"]

pre, post = (image("pool", t) for t in ("pre", "post"))
assert len(pre) == len(set(a["key"] for a in pre)) == 19
assert [i for i in range(19) if pre[i] != post[i]] == [2, 3, 4, 5, 12, 13, 16]
pool, cpi = (trace[n]["post"] for n in ("pool", "verifier"))
assert pool["return_id"] == pool["program"] == "41"*32
assert cpi["return_id"] == cpi["program"] == pre[9]["key"] == "46"*32
assert cpi["return_sha256"] == pool["return_sha256"] == receipt["sha256"]["step3_withdrawal_C1_to_C2.return_data.bin"]
request = (blobs / pool["instruction"]).read_bytes()
assert pool["instruction"] == receipt["sha256"]["withdrawal.ix"]
assert (blobs / cpi["instruction"]).read_bytes() == request[:429]
assert pre[10]["sha256"] == receipt["sha256"]["before-buf.bin"]
ret = (blobs / cpi["return_sha256"]).read_bytes()
assert len(ret) == 888 and ret[:8] == b"ASR24V01" and ret[40:] == data(pre[10])[:848]
assert data(post[2])[80:] == ret[40:]
assert image("verifier","pre") == cpi["accounts"]
assert len(cpi["accounts"]) == 7
for a, i in zip(cpi["accounts"], [10,0,1,2,7,8,17]):
    assert a == dict(pre[i], index=a["index"], writable=False, signer=False)
for leg, i, before, after, debit in [("recipient",13,970000,720000,250000),("fee",16,720000,683000,37000)]:
    a, b = (image(leg,t) for t in ("pre","post"))
    assert [x["key"] for x in a] == [pre[k]["key"] for k in (12,11,i,14)]
    assert data(a[2]) == data(pre[i]) and data(b[2]) == data(post[i])
    assert (blobs / trace[leg]["pre"]["instruction"]).read_bytes() == b"\x0c"+debit.to_bytes(8,"little")+b"\x06"
    for j, diff in [(0,-debit),(2,debit)]:
        x, y = data(a[j]), data(b[j])
        assert len(x) == len(y) == 165 and x[:64]+x[72:] == y[:64]+y[72:]
        assert int.from_bytes(x[64:72],"little")+diff == int.from_bytes(y[64:72],"little")
    assert int.from_bytes(data(a[0])[64:72],"little") == before
    assert int.from_bytes(data(b[0])[64:72],"little") == after
assert image("recipient","post")[0] == image("fee","pre")[0]
assert data(pre[12]) == data(image("recipient","pre")[0])
assert data(post[12]) == data(image("fee","post")[0])
(root/"trace.json").write_text(json.dumps(trace, indent=2)+"\n")
(root/"run.txt").write_text(Path("build.log").read_text().splitlines()[-1]+"\n"+timing+"\n")
(root/"SHA256SUMS").write_text("".join(f"{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(root)}\n"
    for p in sorted(root.rglob("*")) if p.is_file()))
