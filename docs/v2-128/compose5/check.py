"""Independent SHA-256 checks on the public capture and REFINE10 table."""
import json
from hashlib import sha256
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit("Assertions required")
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "b3replay"))
import replay_data as rd

e = here / "evidence"
for line in (e / "SHA256SUMS").read_text().splitlines():
    digest, name = line.split()
    assert sha256((e / name).read_bytes()).hexdigest() == digest
r = json.loads((e / "trace.json").read_text())

def blob(k):
    b = (e / "bytes" / k).read_bytes()
    assert sha256(b).hexdigest() == k
    return b

for call in r.values():
    for record in call.values():
        blob(record["instruction"])
        blob(record["return_sha256"])
        for a in record["accounts"]:
            assert len(blob(a["sha256"])) == a["length"]

pre, post = (r["pool"][phase]["accounts"] for phase in ("pre", "post"))
req = blob(r["verifier"]["pre"]["instruction"])
ret = blob(r["verifier"]["post"]["return_sha256"])
assert len(req) == 429 and len(ret) == 888
assert ret == blob(r["pool"]["post"]["return_sha256"])
assert req == blob(r["pool"]["pre"]["instruction"])[:429]
_, wd = rd.load_both()
pub = wd["pub_bytes"]
assert pub[8:324] == req[113:]
assert pub[341:1189] == blob(pre[2]["sha256"])[80:]
assert pub[1189:] == ret[40:]
assert blob(pre[10]["sha256"]) == ret[40:] + wd["proof_bytes"]
pairs = [(q["key"], q["digest"]) for q in wd["trans_qs"]] + [q[:2] for q in wd["merkle_qs"]]
assert len(pairs) == 1263
for k, d in pairs:
    assert sha256(k).digest() == d
table = (here.parent / "refine/iff/Pin3TraceData.lean").read_text()
chunks = table.split("def frozenDigestNatG0",1)[1].split("def frozenDigestNatChunk",1)[0]
words = re.findall(r"^\s*\| \d+ => 0x([0-9a-f]+)", chunks, re.M)
assert b"".join(int(w,16).to_bytes(256,"little") for w in words) == b"".join(
    d for _, d in pairs) + bytes(32)
binding = b"ASPIS:V2:F5W24:ASR24-BINDING" + req[8:104] + bytes([85])*32
assert sha256(binding + req[104:113] + (1).to_bytes(8,"little") + req[113:]).digest() == ret[8:40]
carrier = blob(r["carrier"]["pre"]["instruction"])
assert r["carrier"]["pre"]["program"] == "0bbc0fc0bb47ca2f74c4112e94ab13cfa3c634e5dc17eacb03cd1a23cd7e787c"
assert len(carrier) == 400 and carrier[:6] == b"ASC8\x02\x02" and carrier[12]
assert sha256(b"aspis-delivery-digest-v1" + carrier[208:]).digest() == req[393:425]
master = bytes.fromhex(pre[0]["key"])
serial = blob(post[4]["sha256"])[8:]
assert len(serial) == 40 and serial == req[237:277]
seed_hash = sha256(b"aspis-marker-seed-24" + master + serial).digest()
seed = bytes((int.from_bytes(seed_hash[:28],"big") >> (7*i)) & 127 for i in reversed(range(32)))
assert seed == blob(r["marker"]["pre"]["instruction"])[44:76]
assert sha256(master + seed + bytes.fromhex(r["pool"]["pre"]["program"])).hexdigest() == pre[4]["key"]
print("Verified 1263 SHA-256 answers, statement, proof, return binding, carrier and marker.")

# Compare the complete Pool delta, including rents, flags and unchanged bytes.
def image(i):
    return blob(pre[i]["sha256"])

def key(i):
    return bytes.fromhex(pre[i]["key"])

def le(n, size=8):
    return n.to_bytes(size, "little")

pool = bytes.fromhex(r["pool"]["pre"]["program"])
assert req[:8] == b"ASQ24V01" and req[72:113] == pool + bytes([3]) + le(1)
assert ret[:8] == b"ASR24V01" and ret[40:48] == le(2)
assert len(pre) == len(post) == 19 and len(set(map(key,range(19)))) == 19
assert image(2)[:80] == b"ASPF24L1" + bytes([3,3,255]) + bytes(29) + master + bytes(8)
assert image(2)[80:88] == le(1)
assert image(3)[8:40] == key(2) and image(3)[104:144] == image(2)[88:128]
assert image(3)[144:] == bytes(5040) and image(3)[56:58] == le(2,2)
assert image(4) == b"" and pre[4]["lamports"] == 0
rent = 1224960
assert blob(r["marker"]["pre"]["instruction"]) == (
    le(3,4) + master + le(32) + seed + le(rent) + le(48) + pool)
expected = [dict(a) for a in pre]

def replace(i, b):
    expected[i].update(length=len(b), sha256=sha256(b).hexdigest())

replace(2, image(2)[:80]+ret[40:])
replace(3, image(3)[:56]+le(3,2)+image(3)[58:144]+ret[48:88]+image(3)[184:])
replace(4, b"ASNF24V1"+serial)
expected[4].update(owner=pool.hex(), lamports=rent)
expected[5]["lamports"] -= rent
for i, start, end in [(12,970000,683000),(13,23000,273000),(16,54000,91000)]:
    assert len(image(i)) == 165 and image(i)[64:72] == le(start)
    replace(i, image(i)[:64]+le(end)+image(i)[72:])
assert expected == post

# Compare the recorded request with the account fields used by the decoders.
domain = bytes([85])*32
generation = le(1)
sequences = b"".join(le(i) for i in [1,1,2,1,1,1,1,1])
registry = bytes.fromhex(pre[7]["owner"])
loader = bytes.fromhex(pre[9]["owner"])
assert req[113:197] == b"ASP24WD1"+master+domain+le(1)+le(77,4)
assert req[277:313] == le(250,4)+key(13) and req[357:393] == le(37,4)+key(16)
assert image(0)[64:208] == (
    b"ASPI"+le(1,4)+master+key(11)+key(15)+le(77)+domain)
assert image(0)[208:320] == b"ASPP"+bytes([1,3,0,0])+registry+bytes(32)+bytes([7])*32+bytes(8)
assert image(0)[320:] == sequences
assert image(1) == b"ASPF24C3"+master+domain+le(1)+req[197:237]+sequences+bytes([254])+bytes(15)
assert image(7)[8:104] == master+bytes(32)+bytes([7])*32
assert image(7)[104:184] == generation+le(1)+registry+loader
assert image(8)[8:168] == master+key(9)+req[8:72]+loader
assert image(8)[168:200] == image(9)[4:]
# The harness uses different mock executable hashes for the registry and verifier.
assert image(7)[216:248] == bytes([0xa5])*32 and image(8)[200:232] == bytes([0x5a])*32
assert pre[8]["owner"] == registry.hex() and pre[9]["executable"]
assert image(8)[280:312] == bytes([7])*32
print("Verified all 19 post-images and the selected master, checkpoint and registry fields.")
